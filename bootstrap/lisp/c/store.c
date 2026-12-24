/* The term store: hash-consed terms, metavariables bound with an undo trail, checkpoints, and
   unification with definition unfolding, as (ya store) describes it to Lisp.
   A state token names the store's current state: every call
   checks it and each call that may change the state, or add a term, returns a new one. A term
   handle carries its node and the node's epoch, so a handle to a node a rollback removed is
   rejected */

#define _POSIX_C_SOURCE 200809L

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "ext.h"
#include "fasl.h"
#include "hash.h"
#include "vm.h"

enum { APP, LVAR, META, FORMAL }; /* node kinds, numbered as store-view reports them */
enum { HAS_META = 1, HAS_FORMAL = 2 };
enum { CLASH = 1, OCCURS, FUEL };

#define MAXARGS              255
#define MAXDEPTH             10000 /* of the recursion in instance and resolve */
#define MAXMETAS             ((uint32_t)FMAX + 1) /* their indices are fixnums */
#define START_FUEL           ((uint64_t)1 << 32)
/* a term handle's payload: the epoch above the node; the hash table, kept at most half full,
   then has at most 2^31 entries */
#define NODE_BITS            30
#define EPOCH_BITS           (48 - NODE_BITS)
#ifndef MAXNODES
#define MAXNODES             (((uint32_t)1 << NODE_BITS) - 1)
#endif
_Static_assert(MAXNODES < (uint32_t)1 << NODE_BITS, "a node index fits its bits in a handle");

static void *grow(void *p, uint32_t *cap, uint64_t need, size_t size) {
   if (need <= *cap)
      return p;
   if (need > MAXNODES) {
      fputs("error: term store full\n", stderr);
      exit(1);
   }
   uint64_t n = *cap ? *cap : 256;
   while (n < need)
      n *= 2;
   *cap = n > MAXNODES ? MAXNODES : n;
   if (!(p = realloc(p, (size_t)*cap * size))) {
      fputs("error: out of memory\n", stderr);
      exit(1);
   }
   return p;
}

/* as grow, the new entries 0 */
static uint32_t *grow_zeroed(uint32_t *p, uint32_t *cap, uint64_t need) {
   uint32_t old = *cap;
   p = grow(p, cap, need, sizeof *p);
   if (*cap > old)
      memset(p + old, 0, (size_t)(*cap - old) * sizeof *p);
   return p;
}

static void push(struct store_data *s, Id x) {
   s->stack = grow(s->stack, &s->cap_stack, (uint64_t)s->ns + 1, sizeof *s->stack);
   s->stack[s->ns++] = x;
}

/*** Hash Consing ***/

static uint32_t hash(byte kind, uint32_t head, const Id *a, uint32_t n) {
   uint64_t h = (uint64_t)kind << 32 | head;
   for (uint32_t i = 0; i < n; i++)
      h = (h ^ a[i]) * 0x9E3779B97F4A7C15u, h ^= h >> 29;
   h *= 0x9E3779B97F4A7C15u;
   return h >> 32;
}

static uint32_t node_hash(const struct store_data *s, Id x) {
   return hash(s->nodes[x].kind, s->nodes[x].head, s->args + s->nodes[x].args, s->nodes[x].nargs);
}

static void table_put(struct store_data *s, Id x) {
   uint32_t i = node_hash(s, x) & s->table_mask;
   while (s->table[i])
      i = (i + 1) & s->table_mask;
   s->table[i] = x;
}

static void rehash(struct store_data *s) {
   uint32_t size = s->table ? 2 * (s->table_mask + 1) : 1024;
   free(s->table);
   if (!(s->table = calloc(size, sizeof *s->table))) {
      fputs("error: out of memory\n", stderr);
      exit(1);
   }
   s->table_mask = size - 1;
   for (Id x = 1; x <= s->nn; x++)
      table_put(s, x);
}

/* backward shift deletion: no tombstones */
static void table_del(struct store_data *s, Id x) {
   uint32_t i = node_hash(s, x) & s->table_mask, j;
   while (s->table[i] != x)
      i = (i + 1) & s->table_mask;
   for (j = i;;) {
      j = (j + 1) & s->table_mask;
      if (!s->table[j])
         break;
      uint32_t home = node_hash(s, s->table[j]) & s->table_mask;
      if (i <= j ? (home <= i || home > j) : (home <= i && home > j)) {
         s->table[i] = s->table[j];
         i = j;
      }
   }
   s->table[i] = 0;
}

/* the node, made if new; a may point into stack */
static Id mknode(struct store_data *s, byte kind, uint32_t head, const Id *a, uint32_t n) {
   uint32_t h = hash(kind, head, a, n), i;
   for (i = h & s->table_mask; s->table[i]; i = (i + 1) & s->table_mask) {
      Node *t = s->nodes + s->table[i];
      if (t->kind == kind && t->head == head && t->nargs == n && !memcmp(s->args + t->args, a, n * sizeof *a))
         return s->table[i];
   }
   byte flags = kind == META ? HAS_META : kind == FORMAL ? HAS_FORMAL : 0;
   for (uint32_t k = 0; k < n; k++)
      flags |= s->nodes[a[k]].flags;
   s->nodes = grow(s->nodes, &s->cap_nodes, (uint64_t)s->nn + 2, sizeof *s->nodes);
   if (s->cap_memo < s->cap_nodes) {
      uint32_t old = s->cap_memo, cap = s->cap_memo;
      s->memo_at = grow(s->memo_at, &cap, s->cap_nodes, sizeof *s->memo_at);
      s->memo = grow(s->memo, &s->cap_memo, s->cap_nodes, sizeof *s->memo);
      memset(s->memo_at + old, 0, (s->cap_memo - old) * sizeof *s->memo_at);
   }
   s->args = grow(s->args, &s->cap_args, (uint64_t)s->na + n, sizeof *s->args);
   memcpy(s->args + s->na, a, n * sizeof *a);
   s->nodes[++s->nn] = (Node){ head, s->na, s->epoch, n, kind, flags };
   s->na += n;
   if (2 * (uint64_t)s->nn > s->table_mask)
      rehash(s);
   else
      s->table[i] = s->nn;
   return s->nn;
}

/* a new epoch, so handles to removed nodes die; 0 when they are used up, as a wrapped epoch
   would revive old handles */
static int next_epoch(struct store_data *s) {
   if (cur_vm->store_epoch + 1 == (uint32_t)1 << EPOCH_BITS)
      return ext_fail("the epochs of term handles are used up", F(cur_vm->store_epoch)), 0;
   s->epoch = ++cur_vm->store_epoch;
   return 1;
}

/* remove the nodes past n, newest first */
static void truncate_nodes(struct store_data *s, uint32_t n, uint32_t nargs) {
   while (s->nn > n)
      table_del(s, s->nn--);
   s->na = nargs;
}

/*** Handles ***/

static word term(const struct store_data *s, Id x) {
   return make_ud(TAG_TERM, (word)s->nodes[x].epoch << NODE_BITS | x);
}

/* the node of a term handle, or 0 */
static Id node_of(const struct store_data *s, word t) {
   word p = ud_payload(t);
   Id x = p & (((word)1 << NODE_BITS) - 1);
   return udp(t, TAG_TERM) && x && x <= s->nn && s->nodes[x].epoch == p >> NODE_BITS ? x : 0;
}

static void attach(struct store_data *s) {
   struct store *owner = malloc(sizeof *owner);
   if (!owner || (word)owner > UD_MAX) {
      fputs("error: cannot allocate store userdata\n", stderr);
      exit(1);
   }
   *owner = (struct store){ s, cur_vm->stores };
   cur_vm->stores = s->owner = owner;
}

static word next(struct store_data *s) {
   if (s->generation == FMAX) {
      s->owner->data = NULL;
      attach(s);
      s->generation = 0;
   }
   return ext_cons(make_ud(TAG_STORE, s->owner), F(++s->generation));
}

static struct store_data *state_data(word st) {
   struct store *owner = (struct store *)ud_payload(G(st, 1));
   for (struct store *p = cur_vm->stores; p; p = p->next)
      if (p == owner)
         return p->data && p->data->generation == immval(G(st, 2)) ? p->data : NULL;
   return NULL;
}

static word pair(word a, word d) {
   return ext_cons(a, d);
}

/* nodes of a list of term handles onto the stack, → their count, or -1 failed by ext_fail */
static int64_t push_terms(struct store_data *s, word lst) {
   int64_t n = 0;
   for (; pairp(lst); lst = G(lst, 2), n++) {
      Id x = node_of(s, G(lst, 1));
      if (!x || n == MAXARGS)
         return ext_fail(x ? "more than 255 arguments" : "not a term", G(lst, 1)), -1;
      push(s, x);
   }
   return n;
}

/*** Unification ***/

static Id deref(const struct store_data *s, Id x) {
   while (s->nodes[x].kind == META && s->metas[s->nodes[x].head].binding)
      x = s->metas[s->nodes[x].head].binding;
   return x;
}

/* a new stamp, so no memo holds */
static void restamp(struct store_data *s) {
   if (!++s->stamp)
      memset(s->memo_at, 0, s->cap_nodes * sizeof *s->memo_at), s->stamp = 1;
}

static int occurs(struct store_data *s, Id v, Id y) {
   uint32_t base = s->ns;
   restamp(s);
   push(s, y);
   while (s->ns > base) {
      Id x = deref(s, s->stack[--s->ns]);
      if (x == v) {
         s->ns = base;
         return 1;
      }
      if (!(s->nodes[x].flags & HAS_META) || s->memo_at[x] == s->stamp)
         continue;
      s->memo_at[x] = s->stamp;
      for (uint32_t i = 0; i < s->nodes[x].nargs; i++)
         push(s, s->args[s->nodes[x].args + i]);
   }
   return 0;
}

static int bind(struct store_data *s, Id m, Id t) {
   if (occurs(s, m, t))
      return 0;
   s->trail = grow(s->trail, &s->cap_trail, (uint64_t)s->nt + 1, sizeof *s->trail);
   s->trail[s->nt++] = s->nodes[m].head;
   s->metas[s->nodes[m].head].binding = t;
   return 1;
}

static void undo(struct store_data *s, uint32_t to) {
   while (s->nt > to)
      s->metas[s->trail[--s->nt]].binding = 0;
}

/* a new metavariable in state st, or 0 failed by ext_fail naming st, as the reference does */
static Id new_meta(struct store_data *s, word st) {
   if (s->nm == MAXMETAS)
      return ext_fail("more than 16777216 metavariables", st), 0;
   s->metas = grow(s->metas, &s->cap_metas, (uint64_t)s->nm + 1, sizeof *s->metas);
   s->metas[s->nm] = (Meta){ 0, 0 };
   Id x = mknode(s, META, s->nm, NULL, 0);
   s->metas[s->nm++].term = x;
   return x;
}

static Id instance(struct store_data *s, Id t, const Id *a, uint32_t n, word dummies, uint32_t depth);

static Id instance_of(struct store_data *s, Id t, const Id *a, uint32_t n, word dummies) {
   restamp(s);
   return instance(s, t, a, n, dummies, 0);
}

/* t with formal i replaced by a[i], or 0 failed by ext_fail; a must not point into stack. With
   dummies the state to make them in (else 0), a formal past a is a dummy of a definition: 1 new
   metavariable each */
static Id instance(struct store_data *s, Id t, const Id *a, uint32_t n, word dummies, uint32_t depth) {
   Node x = s->nodes[t];
   if (!(x.flags & HAS_FORMAL))
      return t;
   if (x.kind == FORMAL && x.head < n)
      return a[x.head];
   if (x.kind == FORMAL && !dummies)
      return ext_fail("a formal without an argument", term(s, t)), 0;
   if (s->memo_at[t] == s->stamp)
      return s->memo[t];
   if (x.kind == FORMAL) {
      Id m = new_meta(s, dummies);
      if (m)
         s->memo_at[t] = s->stamp, s->memo[t] = m;
      return m;
   }
   if (depth == MAXDEPTH)
      return ext_fail("a term deeper than 10000", term(s, t)), 0;
   uint32_t base = s->ns;
   for (uint32_t i = 0; i < x.nargs; i++) {
      Id y = instance(s, s->args[x.args + i], a, n, dummies, depth + 1);
      if (!y)
         return s->ns = base, 0;
      push(s, y);
   }
   Id r = mknode(s, APP, x.head, s->stack + base, x.nargs);
   s->ns = base;
   s->memo_at[t] = s->stamp;
   return s->memo[t] = r;
}

static Id resolve(struct store_data *s, Id t, uint32_t depth) {
   t = deref(s, t);
   Node x = s->nodes[t];
   if (!(x.flags & HAS_META) || x.kind == META)
      return t;
   if (s->memo_at[t] == s->stamp)
      return s->memo[t];
   if (depth == MAXDEPTH)
      return ext_fail("a term deeper than 10000", term(s, t)), 0;
   uint32_t base = s->ns;
   for (uint32_t i = 0; i < x.nargs; i++) {
      Id y = resolve(s, s->args[x.args + i], depth + 1);
      if (!y)
         return s->ns = base, 0;
      push(s, y);
   }
   Id r = mknode(s, x.kind, x.head, s->stack + base, x.nargs);
   s->ns = base;
   s->memo_at[t] = s->stamp;
   return s->memo[t] = r;
}

static uint32_t rank(const struct store_data *s, Id x) {
   return s->nodes[x].kind == APP && s->nodes[x].head < s->cap_def_of && s->def_of[s->nodes[x].head] ? s->rank_of[s->nodes[x].head] : 0;
}

/* whether x is an app of a head that f_close defined */
static int closed(const struct store_data *s, Id x) {
   return rank(s, x) && !s->defs[s->def_of[s->nodes[x].head] - 1].body;
}

/* x with its definition unfolded, a new metavariable in state st for each dummy, or 0 failed by
   ext_fail */
static Id unfold(struct store_data *s, Id x, word st) {
   Id a[MAXARGS];
   Node t = s->nodes[x];
   memcpy(a, s->args + t.args, t.nargs * sizeof *a);
   s->unfolds++;
   return instance_of(s, s->defs[s->def_of[t.head] - 1].body, a, t.nargs, st);
}

/* → 0 on success, else CLASH, OCCURS or FUEL with *cx, *cy the failing pair, or -1 failed by
   ext_fail; the bindings are kept on success and undone otherwise */
static int unify(struct store_data *s, word st, Id a, Id b, Id *cx, Id *cy) {
   uint32_t base = s->ns, at = s->nt;
   int fail = 0;
   push(s, a), push(s, b);
   while (s->ns > base && !fail) {
      Id y = s->stack[--s->ns], x = s->stack[--s->ns], u;
      if (!s->fuel) {
         fail = FUEL, x = y = 0;
         break;
      }
      s->fuel--, s->steps++;
      x = deref(s, x), y = deref(s, y);
      if (x == y)
         continue;
      Node p = s->nodes[x], q = s->nodes[y];
      if (p.kind == META) {
         fail = bind(s, x, y) ? 0 : OCCURS;
      } else if (q.kind == META) {
         fail = bind(s, y, x) ? 0 : OCCURS, u = x, x = y, y = u;
      } else if (p.kind == APP && q.kind == APP && p.head == q.head) {
         if (p.nargs != q.nargs)
            fail = CLASH;
         for (uint32_t i = p.nargs; i-- && !fail;)
            push(s, s->args[p.args + i]), push(s, s->args[q.args + i]);
      } else if (closed(s, rank(s, x) > rank(s, y) ? x : y)) {
         s->steps += s->fuel, s->fuel = 0;
         fail = FUEL;
      } else if (rank(s, x) > rank(s, y)) {
         if ((u = unfold(s, x, st)))
            push(s, u), push(s, y);
         else
            fail = -1;
      } else if (rank(s, y)) {
         if ((u = unfold(s, y, st)))
            push(s, x), push(s, u);
         else
            fail = -1;
      } else {
         fail = CLASH;
      }
      *cx = x, *cy = y;
   }
   s->ns = base;
   if (fail)
      undo(s, at);
   return fail;
}

/*** The Declared Functions ***/

#define TERM                 (K_UD + TAG_TERM)
#define GET_STATE(s, st)     struct store_data *s = state_data(st); if (!s) return ext_fail("a stale or foreign state", st)
#define MARK                 (K_UD + TAG_MARK)
#define CHECK_TERM(s, x, t)  do { if (!(x = node_of(s, t))) return ext_fail("a foreign or removed term", t); } while (0)

static word f_new(const word *a) {
   (void)a;
   struct store_data *s = calloc(1, sizeof *s);
   if (!s) {
      fputs("error: out of memory\n", stderr);
      exit(1);
   }
   if (!next_epoch(s)) {
      free(s);
      return 0;
   }
   attach(s);
   s->initial = s->owner;
   rehash(s);
   s->fuel = START_FUEL;
   return next(s);
}

/* a call that may add terms returns its result with a new state */
static word with_state(struct store_data *s, word x) {
   return pair(x, next(s));
}

/* state head (term ...) → (term . state) */
static word f_app(const word *a) {
   GET_STATE(s, a[0]);
   uint32_t base = s->ns;
   int64_t n = push_terms(s, a[2]);
   if (n < 0)
      return s->ns = base, 0;
   Id x = mknode(s, APP, immval(a[1]), s->stack + base, n);
   s->ns = base;
   return with_state(s, term(s, x));
}

static word f_lvar(const word *a) {
   GET_STATE(s, a[0]);
   return with_state(s, term(s, mknode(s, LVAR, immval(a[1]), NULL, 0)));
}

static word f_formal(const word *a) {
   GET_STATE(s, a[0]);
   return with_state(s, term(s, mknode(s, FORMAL, immval(a[1]), NULL, 0)));
}

/* state term → (kind head-or-index term ...) */
static word f_view(const word *a) {
   GET_STATE(s, a[0]);
   Id x;
   CHECK_TERM(s, x, a[1]);
   word lst = INULL;
   for (uint32_t i = s->nodes[x].nargs; i--;)
      lst = pair(term(s, s->args[s->nodes[x].args + i]), lst);
   return pair(F(s->nodes[x].kind), pair(F(s->nodes[x].head), lst));
}

static word f_deref(const word *a) {
   GET_STATE(s, a[0]);
   Id x;
   CHECK_TERM(s, x, a[1]);
   return term(s, deref(s, x));
}

/* state template (term ...) → (term . state) */
static word f_instance(const word *a) {
   GET_STATE(s, a[0]);
   Id x, v[MAXARGS];
   uint32_t base = s->ns;
   CHECK_TERM(s, x, a[1]);
   int64_t n = push_terms(s, a[2]);
   if (n < 0)
      return s->ns = base, 0;
   memcpy(v, s->stack + base, n * sizeof *v);
   s->ns = base;
   x = instance_of(s, x, v, n, 0);
   return x ? with_state(s, term(s, x)) : 0;
}

static word f_resolve(const word *a) {
   GET_STATE(s, a[0]);
   Id x;
   CHECK_TERM(s, x, a[1]);
   restamp(s);
   x = resolve(s, x, 0);
   return x ? with_state(s, term(s, x)) : 0;
}

/* whether head occurs in t */
static int mentions(struct store_data *s, Id t, uint32_t head) {
   uint32_t base = s->ns;
   push(s, t);
   while (s->ns > base) {
      Id x = s->stack[--s->ns];
      if (s->nodes[x].kind != APP || s->memo_at[x] == s->stamp)
         continue;
      if (s->nodes[x].head == head) {
         s->ns = base;
         return 1;
      }
      s->memo_at[x] = s->stamp;
      for (uint32_t i = 0; i < s->nodes[x].nargs; i++)
         push(s, s->args[s->nodes[x].args + i]);
   }
   return 0;
}

/* mentioned_by of each head in body t: to where it is from */
static void set_mentioned(struct store_data *s, Id t, uint32_t from, uint32_t to) {
   uint32_t base = s->ns;
   restamp(s);
   push(s, t);
   while (s->ns > base) {
      Id x = s->stack[--s->ns];
      if (s->nodes[x].kind != APP || s->memo_at[x] == s->stamp)
         continue;
      s->memo_at[x] = s->stamp;
      uint32_t head = s->nodes[x].head;
      s->mentioned_by = grow_zeroed(s->mentioned_by, &s->cap_mentioned_by, (uint64_t)head + 1);
      if (s->mentioned_by[head] == from)
         s->mentioned_by[head] = to;
      for (uint32_t i = 0; i < s->nodes[x].nargs; i++)
         push(s, s->args[s->nodes[x].args + i]);
   }
}

/* a[1] defined by body x, or by none when x is 0: definitions stay acyclic, so unfolding ends: a body
   mentions neither its head nor a head defined later */
static word define(struct store_data *s, const word *a, Id x) {
   uint32_t head = immval(a[1]);
   if (head < s->cap_def_of && s->def_of[head])
      return ext_fail("a head defined already", a[1]);
   if (x && s->nodes[x].flags & HAS_META)
      return ext_fail("a definition with a metavariable", a[2]);
   restamp(s);
   if (x && mentions(s, x, head))
      return ext_fail("a definition that mentions its head", a[1]);
   if (head < s->cap_mentioned_by && s->mentioned_by[head])
      return ext_fail("a head an earlier definition mentions", a[1]);
   s->def_of = grow_zeroed(s->def_of, &s->cap_def_of, (uint64_t)head + 1);
   s->rank_of = grow(s->rank_of, &s->cap_rank_of, s->cap_def_of, sizeof *s->rank_of);
   s->defs = grow(s->defs, &s->cap_defs, (uint64_t)s->nd + 1, sizeof *s->defs);
   s->defs[s->nd++] = (Def){ head, x };
   s->def_of[head] = s->rank_of[head] = s->nd;
   if (x)
      set_mentioned(s, x, 0, s->nd);
   return next(s);
}

/* state head body → state */
static word f_define(const word *a) {
   GET_STATE(s, a[0]);
   Id x;
   CHECK_TERM(s, x, a[2]);
   return define(s, a, x);
}

/* state head → state: head has a definition that is not here; unify spends all its fuel where it would unfold it */
static word f_close(const word *a) {
   GET_STATE(s, a[0]);
   return define(s, a, 0);
}

/* state head rank → state: unify unfolds the higher ranked of 2 definitions first; a definition's
   rank starts as its number in definition order */
static word f_rank(const word *a) {
   GET_STATE(s, a[0]);
   uint32_t head = immval(a[1]), rank = immval(a[2]);
   if (!(head < s->cap_def_of && s->def_of[head]))
      return ext_fail("not a defined head", a[1]);
   if (!rank)
      return ext_fail("a rank below 1", a[2]);
   s->rank_of[head] = rank;
   return next(s);
}

/* state → (meta . state) */
static word f_fresh(const word *a) {
   GET_STATE(s, a[0]);
   Id x = new_meta(s, a[0]);
   return x ? pair(term(s, x), next(s)) : 0;
}

/* state a b → (#true | (failure term term) . state) */
static word f_unify(const word *a) {
   GET_STATE(s, a[0]);
   Id x, y;
   CHECK_TERM(s, x, a[1]);
   CHECK_TERM(s, y, a[2]);
   for (int i = 1; i <= 2; i++)
      if (s->nodes[i == 1 ? x : y].flags & HAS_FORMAL)
         return ext_fail("a formal outside a template", a[i]);
   int fail = unify(s, a[0], x, y, &x, &y);
   if (fail < 0)
      return 0;
   if (!fail)
      return pair(ITRUE, next(s));
   return pair(pair(F(fail), fail == FUEL ? INULL : pair(term(s, x), pair(term(s, y), INULL))), next(s));
}

static word f_checkpoint(const word *a) {
   GET_STATE(s, a[0]);
   s->marks = grow(s->marks, &s->cap_marks, (uint64_t)s->nmk + 1, sizeof *s->marks);
   if (cur_vm->mark_serial == UD_MAX)
      return ext_fail("the checkpoint serials are used up", a[0]);
   word serial = ++cur_vm->mark_serial;
   s->marks[s->nmk++] = (Mark){ s->nn, s->na, s->nm, s->nt, s->nd, serial };
   return pair(make_ud(TAG_MARK, serial), next(s));
}

/* the index of a live mark, or -1 */
static int64_t find_mark(const struct store_data *s, word mark) {
   for (int64_t i = s->nmk; i--;)
      if (s->marks[i].serial == ud_payload(mark))
         return i;
   return -1;
}

static word f_rollback(const word *a) {
   GET_STATE(s, a[0]);
   int64_t i = find_mark(s, a[1]);
   if (i < 0)
      return ext_fail("not a live checkpoint", a[1]);
   Mark k = s->marks[i];
   if (k.nodes < s->nn && !next_epoch(s))
      return 0;
   undo(s, k.trail);
   for (; s->nd > k.defs; s->nd--) {
      Def d = s->defs[s->nd - 1];
      s->def_of[d.head] = 0;
      if (d.body)
         set_mentioned(s, d.body, s->nd, 0);
   }
   s->nm = k.metas;
   truncate_nodes(s, k.nodes, k.args);
   s->nmk = i;
   return next(s);
}

static word f_commit(const word *a) {
   GET_STATE(s, a[0]);
   int64_t i = find_mark(s, a[1]);
   if (i < 0)
      return ext_fail("not a live checkpoint", a[1]);
   s->nmk = i;
   return next(s);
}

/* state hi lo → state, with hi · 2^24 + lo steps of fuel */
static word f_set_fuel(const word *a) {
   GET_STATE(s, a[0]);
   s->fuel = (uint64_t)immval(a[1]) << FBITS | immval(a[2]);
   return next(s);
}

/* state → (steps unfolds metas terms), each as hi lo fixnums */
static word f_stats(const word *a) {
   GET_STATE(s, a[0]);
   uint64_t v[] = { s->steps, s->unfolds, s->nm, s->nn };
   word lst = INULL;
   for (int i = 4; i--;)
      lst = pair(F(v[i] >> FBITS & FMAX), pair(F(v[i] & FMAX), lst));
   return lst;
}

/* () → (hi lo), the microseconds of a monotonic clock as hi · 2^24 + lo: sys-clock, for reports
   only. Not a store function; the declared functions all live in this table */
static word f_clock(const word *a) {
   (void)a;
   struct timespec t;
   clock_gettime(CLOCK_MONOTONIC, &t);
   uint64_t us = (uint64_t)t.tv_sec * 1000000 + (uint64_t)t.tv_nsec / 1000;
   return pair(F(us >> FBITS & FMAX), pair(F(us & FMAX), INULL));
}

static void free_data(struct store_data *s) {
   free(s->nodes), free(s->args), free(s->table), free(s->metas), free(s->trail), free(s->defs);
   free(s->def_of), free(s->rank_of), free(s->mentioned_by), free(s->marks), free(s->stack), free(s->memo_at), free(s->memo);
   free(s);
}

static word f_free(const word *a) {
   GET_STATE(s, a[0]);
   s->owner->data = NULL;
   free_data(s);
   return ITRUE;
}

/* Scope cleanup uses the initial identity, even after serial rollover or explicit free. */
static word f_end_scope(const word *a) {
   struct store *initial = (struct store *)ud_payload(a[0]);
   for (struct store *p = cur_vm->stores; p; p = p->next)
      if (p->data && p->data->initial == initial) {
         free_data(p->data);
         p->data = NULL;
         break;
      }
   return ITRUE;
}

void stores_free(struct vm *v) {
   while (v->stores) {
      struct store *p = v->stores;
      v->stores = p->next;
      if (p->data)
         free_data(p->data);
      free(p);
   }
   v->store_epoch = 0;
   v->mark_serial = 0;
}

#define VIEW_ROOM            (3 * (MAXARGS + 2))

const struct ext exts[] = {
   { "ext-describe", 1, { K_FIX }, 24, ext_describe },
   { "store-new", 0, { 0 }, 3, f_new },
   { "store-app", 3, { K_STATE, K_FIX, K_LIST }, 6, f_app },
   { "store-lvar", 2, { K_STATE, K_FIX }, 6, f_lvar },
   { "store-formal", 2, { K_STATE, K_FIX }, 6, f_formal },
   { "store-view", 2, { K_STATE, TERM }, VIEW_ROOM, f_view },
   { "store-deref", 2, { K_STATE, TERM }, 0, f_deref },
   { "store-instance", 3, { K_STATE, TERM, K_LIST }, 6, f_instance },
   { "store-resolve", 2, { K_STATE, TERM }, 6, f_resolve },
   { "store-define", 3, { K_STATE, K_FIX, TERM }, 3, f_define },
   { "store-close", 2, { K_STATE, K_FIX }, 3, f_close },
   { "store-rank", 3, { K_STATE, K_FIX, K_FIX }, 3, f_rank },
   { "store-fresh", 1, { K_STATE }, 6, f_fresh },
   { "store-unify", 3, { K_STATE, TERM, TERM }, 18, f_unify },
   { "store-checkpoint", 1, { K_STATE }, 6, f_checkpoint },
   { "store-rollback", 2, { K_STATE, MARK }, 3, f_rollback },
   { "store-commit", 2, { K_STATE, MARK }, 3, f_commit },
   { "store-set-fuel", 3, { K_STATE, K_FIX, K_FIX }, 3, f_set_fuel },
   { "store-stats", 1, { K_STATE }, 24, f_stats },
   { "clock", 0, { 0 }, 6, f_clock },
   { "fasl-encode", 1, { K_ANY }, 0, fasl_encode, fasl_encode_room },
   { "fasl-symbols", 1, { K_LIST }, 0, fasl_symbols, fasl_symbols_room },
   { "fasl-decode", 2, { K_LIST, K_LIST }, 0, fasl_decode, fasl_decode_room },
   { "blake3", 1, { K_ANY }, 8, hash_blake3 },
   { "hash32", 1, { K_ANY }, 8, hash_hash32 },
   { "image-hash", 0, { 0 }, 8, hash_image },
   { "fasl-symbols-or-false", 1, { K_ANY }, 0, fasl_symbols_or_false, fasl_symbols_room },
   { "fasl-decode-or", 3, { K_ANY, K_LIST, K_ANY }, 0, fasl_decode_or, fasl_decode_room },
   { "fasl-encode-with", 2, { K_ANY, K_LIST }, 0, fasl_encode_with, fasl_encode_with_room },
   { "fasl-symbols-with", 1, { K_ANY }, 0, fasl_symbols_with, fasl_symbols_with_room },
   { "fasl-decode-with", 3, { K_ANY, K_LIST, K_LIST }, 3, fasl_decode_with, fasl_decode_with_room },
   { "fasl-table", 3, { K_ANY, K_LIST, K_ANY }, 0, fasl_table_new, fasl_table_room },
   { "fasl-format", 0, { 0 }, 0, fasl_format },
   { "par-jobs", 0, { 0 }, 0, par_jobs },
   { "par-run", 3, { K_ANY, K_ANY, K_ANY }, 0, par_run, par_run_room },
   { "par-take", 0, { 0 }, 0, par_take, par_take_room },
   { "par-put", 3, { K_ANY, K_ANY, K_ANY }, 0, par_put },
   { "par-save", 2, { K_ANY, K_ANY }, 0, par_save },
   { "image-encode", 1, { K_ANY }, 0, image_encode, image_encode_room },
   { "image-symbols", 1, { K_ANY }, 0, image_symbols, image_symbols_room },
   { "store-free", 1, { K_STATE }, 0, f_free },
   { "store-end-scope", 1, { K_UD + TAG_STORE }, 0, f_end_scope },
   { "bytevector-join", 1, { K_LIST }, 0, bytes_join, bytes_join_room },
   { "bytevector-uint-le", 2, { K_ANY, K_FIX }, 1 + (8 + W - 1) / W, bytes_uint_le },
   { "string-leaf-utf8", 1, { K_ANY }, 0, bytes_utf8, bytes_utf8_room },
   { "string-join-ascii", 1, { K_ANY }, 0, string_join, string_join_room },
   { "image-digest", 1, { K_ANY }, 8, image_digest },
};

const uint nexts = sizeof exts / sizeof *exts;

const char *const ext_tags[] = { "term", "store state", "checkpoint" };
