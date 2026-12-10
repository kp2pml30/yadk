/* The term store: hash-consed terms, metavariables bound with an undo trail, checkpoints, and
   unification with definition unfolding, as (ya store) describes it to Lisp. One store per
   process; store-start empties it. A state token names the store's current state: every call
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

typedef uint32_t Id; /* a node, 0 is none */

enum { APP, LVAR, META, FORMAL }; /* node kinds, numbered as store-view reports them */
enum { HAS_META = 1, HAS_FORMAL = 2 };
enum { TAG_TERM, TAG_STATE, TAG_MARK };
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

typedef struct {
   uint32_t head; /* APP: the head, else the index */
   uint32_t args; /* APP: the first argument in args */
   uint32_t epoch;
   byte nargs, kind, flags;
} Node;

typedef struct { Id term, binding; } Meta;
typedef struct { uint32_t head; Id body; } Def;
typedef struct { uint32_t nodes, args, metas, trail, defs; word serial; } Mark;

static Node *nodes;      /* nodes[1..nn] */
static Id *args;         /* the arguments of APP nodes */
static Id *table;        /* hash table of nodes, open addressing, 0 is free */
static Meta *metas;
static uint32_t *trail;  /* bound metas, oldest first */
static Def *defs;
static uint32_t *def_of; /* head → its definition + 1 */
static uint32_t *rank_of; /* head → its rank in unify, while it has a definition */
static Mark *marks;
static Id *stack;        /* unify's pairs, occurs' nodes, instance's and resolve's arguments */
static uint32_t *memo_at, *memo; /* per call memo: memo[n] holds while memo_at[n] == stamp */

static uint32_t nn, na, nm, nt, nd, nmk, ns, table_mask, stamp;
static uint32_t cap_nodes, cap_args, cap_metas, cap_trail, cap_defs, cap_def_of, cap_rank_of, cap_marks, cap_stack, cap_memo;
static uint32_t epoch; /* below 2^EPOCH_BITS: one more truncation is refused */
static word generation, serials;
static uint64_t fuel, steps, unfolds;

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

static void push(Id x) {
   stack = grow(stack, &cap_stack, (uint64_t)ns + 1, sizeof *stack);
   stack[ns++] = x;
}

/*** Hash Consing ***/

static uint32_t hash(byte kind, uint32_t head, const Id *a, uint32_t n) {
   uint64_t h = (uint64_t)kind << 32 | head;
   for (uint32_t i = 0; i < n; i++)
      h = (h ^ a[i]) * 0x9E3779B97F4A7C15u, h ^= h >> 29;
   h *= 0x9E3779B97F4A7C15u;
   return h >> 32;
}

static uint32_t node_hash(Id x) {
   return hash(nodes[x].kind, nodes[x].head, args + nodes[x].args, nodes[x].nargs);
}

static void table_put(Id x) {
   uint32_t i = node_hash(x) & table_mask;
   while (table[i])
      i = (i + 1) & table_mask;
   table[i] = x;
}

static void rehash(void) {
   uint32_t size = table ? 2 * (table_mask + 1) : 1024;
   free(table);
   if (!(table = calloc(size, sizeof *table))) {
      fputs("error: out of memory\n", stderr);
      exit(1);
   }
   table_mask = size - 1;
   for (Id x = 1; x <= nn; x++)
      table_put(x);
}

/* backward shift deletion: no tombstones */
static void table_del(Id x) {
   uint32_t i = node_hash(x) & table_mask, j;
   while (table[i] != x)
      i = (i + 1) & table_mask;
   for (j = i;;) {
      j = (j + 1) & table_mask;
      if (!table[j])
         break;
      uint32_t home = node_hash(table[j]) & table_mask;
      if (i <= j ? (home <= i || home > j) : (home <= i && home > j)) {
         table[i] = table[j];
         i = j;
      }
   }
   table[i] = 0;
}

/* the node, made if new; a may point into stack */
static Id mknode(byte kind, uint32_t head, const Id *a, uint32_t n) {
   uint32_t h = hash(kind, head, a, n), i;
   for (i = h & table_mask; table[i]; i = (i + 1) & table_mask) {
      Node *t = nodes + table[i];
      if (t->kind == kind && t->head == head && t->nargs == n && !memcmp(args + t->args, a, n * sizeof *a))
         return table[i];
   }
   byte flags = kind == META ? HAS_META : kind == FORMAL ? HAS_FORMAL : 0;
   for (uint32_t k = 0; k < n; k++)
      flags |= nodes[a[k]].flags;
   nodes = grow(nodes, &cap_nodes, (uint64_t)nn + 2, sizeof *nodes);
   if (cap_memo < cap_nodes) {
      uint32_t old = cap_memo, cap = cap_memo;
      memo_at = grow(memo_at, &cap, cap_nodes, sizeof *memo_at);
      memo = grow(memo, &cap_memo, cap_nodes, sizeof *memo);
      memset(memo_at + old, 0, (cap_memo - old) * sizeof *memo_at);
   }
   args = grow(args, &cap_args, (uint64_t)na + n, sizeof *args);
   memcpy(args + na, a, n * sizeof *a);
   nodes[++nn] = (Node){ head, na, epoch, n, kind, flags };
   na += n;
   if (2 * (uint64_t)nn > table_mask)
      rehash();
   else
      table[i] = nn;
   return nn;
}

/* a new epoch, so handles to removed nodes die; 0 when they are used up, as a wrapped epoch
   would revive old handles */
static int next_epoch(void) {
   if (epoch + 1 == (uint32_t)1 << EPOCH_BITS)
      return ext_fail("the epochs of term handles are used up", F(epoch)), 0;
   epoch++;
   return 1;
}

/* remove the nodes past n, newest first */
static void truncate_nodes(uint32_t n, uint32_t nargs) {
   while (nn > n)
      table_del(nn--);
   na = nargs;
}

/*** Handles ***/

static word term(Id x) {
   return make_ud(TAG_TERM, (word)nodes[x].epoch << NODE_BITS | x);
}

/* the node of a term handle, or 0 */
static Id node_of(word t) {
   word p = ud_payload(t);
   Id x = p & (((word)1 << NODE_BITS) - 1);
   return udp(t, TAG_TERM) && x && x <= nn && nodes[x].epoch == p >> NODE_BITS ? x : 0;
}

static word token(void) {
   return make_ud(TAG_STATE, generation);
}

static word next(void) {
   generation = (generation + 1) & UD_MAX;
   return token();
}

static int stale(word st) {
   return !table || ud_payload(st) != generation;
}

static word pair(word a, word d) {
   return ext_cons(a, d);
}

/* nodes of a list of term handles onto the stack, → their count, or -1 with ext_error set */
static int64_t push_terms(word lst) {
   int64_t n = 0;
   for (; pairp(lst); lst = G(lst, 2), n++) {
      Id x = node_of(G(lst, 1));
      if (!x || n == MAXARGS)
         return ext_fail(x ? "more than 255 arguments" : "not a term", G(lst, 1)), -1;
      push(x);
   }
   return n;
}

/*** Unification ***/

static Id deref(Id x) {
   while (nodes[x].kind == META && metas[nodes[x].head].binding)
      x = metas[nodes[x].head].binding;
   return x;
}

static int occurs(Id v, Id y) {
   uint32_t base = ns;
   if (!++stamp)
      memset(memo_at, 0, cap_nodes * sizeof *memo_at), stamp = 1;
   push(y);
   while (ns > base) {
      Id x = deref(stack[--ns]);
      if (x == v) {
         ns = base;
         return 1;
      }
      if (!(nodes[x].flags & HAS_META) || memo_at[x] == stamp)
         continue;
      memo_at[x] = stamp;
      for (uint32_t i = 0; i < nodes[x].nargs; i++)
         push(args[nodes[x].args + i]);
   }
   return 0;
}

static int bind(Id m, Id t) {
   if (occurs(m, t))
      return 0;
   trail = grow(trail, &cap_trail, (uint64_t)nt + 1, sizeof *trail);
   trail[nt++] = nodes[m].head;
   metas[nodes[m].head].binding = t;
   return 1;
}

static void undo(uint32_t to) {
   while (nt > to)
      metas[trail[--nt]].binding = 0;
}

/* a new metavariable in state st, or 0 with ext_error set naming st, as the reference does */
static Id new_meta(word st) {
   if (nm == MAXMETAS)
      return ext_fail("more than 16777216 metavariables", st), 0;
   metas = grow(metas, &cap_metas, (uint64_t)nm + 1, sizeof *metas);
   metas[nm] = (Meta){ 0, 0 };
   Id x = mknode(META, nm, NULL, 0);
   metas[nm++].term = x;
   return x;
}

static Id instance(Id t, const Id *a, uint32_t n, word dummies, uint32_t depth);

static Id instance_of(Id t, const Id *a, uint32_t n, word dummies) {
   if (!++stamp)
      memset(memo_at, 0, cap_nodes * sizeof *memo_at), stamp = 1;
   return instance(t, a, n, dummies, 0);
}

/* t with formal i replaced by a[i], or 0 with ext_error set; a must not point into stack. With
   dummies the state to make them in (else 0), a formal past a is a dummy of a definition: 1 new
   metavariable each */
static Id instance(Id t, const Id *a, uint32_t n, word dummies, uint32_t depth) {
   Node x = nodes[t];
   if (!(x.flags & HAS_FORMAL))
      return t;
   if (x.kind == FORMAL && x.head < n)
      return a[x.head];
   if (x.kind == FORMAL && !dummies)
      return ext_fail("a formal without an argument", term(t)), 0;
   if (memo_at[t] == stamp)
      return memo[t];
   if (x.kind == FORMAL) {
      Id m = new_meta(dummies);
      if (m)
         memo_at[t] = stamp, memo[t] = m;
      return m;
   }
   if (depth == MAXDEPTH)
      return ext_fail("a term deeper than 10000", term(t)), 0;
   uint32_t base = ns;
   for (uint32_t i = 0; i < x.nargs; i++) {
      Id y = instance(args[x.args + i], a, n, dummies, depth + 1);
      if (!y)
         return ns = base, 0;
      push(y);
   }
   Id r = mknode(APP, x.head, stack + base, x.nargs);
   ns = base;
   memo_at[t] = stamp;
   return memo[t] = r;
}

static Id resolve(Id t, uint32_t depth) {
   t = deref(t);
   Node x = nodes[t];
   if (!(x.flags & HAS_META) || x.kind == META)
      return t;
   if (memo_at[t] == stamp)
      return memo[t];
   if (depth == MAXDEPTH)
      return ext_fail("a term deeper than 10000", term(t)), 0;
   uint32_t base = ns;
   for (uint32_t i = 0; i < x.nargs; i++) {
      Id y = resolve(args[x.args + i], depth + 1);
      if (!y)
         return ns = base, 0;
      push(y);
   }
   Id r = mknode(x.kind, x.head, stack + base, x.nargs);
   ns = base;
   memo_at[t] = stamp;
   return memo[t] = r;
}

static uint32_t rank(Id x) {
   return nodes[x].kind == APP && nodes[x].head < cap_def_of && def_of[nodes[x].head] ? rank_of[nodes[x].head] : 0;
}

/* x with its definition unfolded, a new metavariable in state st for each dummy, or 0 with
   ext_error set */
static Id unfold(Id x, word st) {
   Id a[MAXARGS];
   Node t = nodes[x];
   memcpy(a, args + t.args, t.nargs * sizeof *a);
   unfolds++;
   return instance_of(defs[def_of[t.head] - 1].body, a, t.nargs, st);
}

/* → 0 on success, else CLASH, OCCURS or FUEL with *cx, *cy the failing pair, or -1 with ext_error
   set; the bindings are kept on success and undone otherwise */
static int unify(word st, Id a, Id b, Id *cx, Id *cy) {
   uint32_t base = ns, at = nt;
   int fail = 0;
   push(a), push(b);
   while (ns > base && !fail) {
      Id y = stack[--ns], x = stack[--ns], u;
      if (!fuel) {
         fail = FUEL, x = y = 0;
         break;
      }
      fuel--, steps++;
      x = deref(x), y = deref(y);
      if (x == y)
         continue;
      Node p = nodes[x], q = nodes[y];
      if (p.kind == META) {
         fail = bind(x, y) ? 0 : OCCURS;
      } else if (q.kind == META) {
         fail = bind(y, x) ? 0 : OCCURS, u = x, x = y, y = u;
      } else if (p.kind == APP && q.kind == APP && p.head == q.head) {
         if (p.nargs != q.nargs)
            fail = CLASH;
         for (uint32_t i = p.nargs; i-- && !fail;)
            push(args[p.args + i]), push(args[q.args + i]);
      } else if (rank(x) > rank(y)) {
         if ((u = unfold(x, st)))
            push(u), push(y);
         else
            fail = -1;
      } else if (rank(y)) {
         if ((u = unfold(y, st)))
            push(x), push(u);
         else
            fail = -1;
      } else {
         fail = CLASH;
      }
      *cx = x, *cy = y;
   }
   ns = base;
   if (fail)
      undo(at);
   return fail;
}

/*** The Declared Functions ***/

#define TERM                 (K_UD + TAG_TERM)
#define STATE                (K_UD + TAG_STATE)
#define MARK                 (K_UD + TAG_MARK)
#define CHECK_STATE(st)      do { if (stale(st)) return ext_fail("a stale or foreign state", st); } while (0)
#define CHECK_TERM(x, t)     do { if (!(x = node_of(t))) return ext_fail("a term a rollback or start removed", t); } while (0)

/* () → state, the store emptied */
static word f_start(const word *a) {
   (void)a;
   if (!next_epoch())
      return 0;
   nn = na = nm = nt = nd = nmk = 0;
   if (table)
      memset(table, 0, (table_mask + 1) * sizeof *table);
   else
      rehash();
   if (def_of)
      memset(def_of, 0, cap_def_of * sizeof *def_of);
   fuel = START_FUEL;
   steps = unfolds = 0;
   return next();
}

/* a call that may add terms returns its result with a new state */
static word with_state(word x) {
   return pair(x, next());
}

/* state head (term ...) → (term . state) */
static word f_app(const word *a) {
   uint32_t base = ns;
   CHECK_STATE(a[0]);
   int64_t n = push_terms(a[2]);
   if (n < 0)
      return ns = base, 0;
   Id x = mknode(APP, immval(a[1]), stack + base, n);
   ns = base;
   return with_state(term(x));
}

static word f_lvar(const word *a) {
   CHECK_STATE(a[0]);
   return with_state(term(mknode(LVAR, immval(a[1]), NULL, 0)));
}

static word f_formal(const word *a) {
   CHECK_STATE(a[0]);
   return with_state(term(mknode(FORMAL, immval(a[1]), NULL, 0)));
}

/* state term → (kind head-or-index term ...) */
static word f_view(const word *a) {
   Id x;
   CHECK_STATE(a[0]);
   CHECK_TERM(x, a[1]);
   word lst = INULL;
   for (uint32_t i = nodes[x].nargs; i--;)
      lst = pair(term(args[nodes[x].args + i]), lst);
   return pair(F(nodes[x].kind), pair(F(nodes[x].head), lst));
}

static word f_deref(const word *a) {
   Id x;
   CHECK_STATE(a[0]);
   CHECK_TERM(x, a[1]);
   return term(deref(x));
}

/* state template (term ...) → (term . state) */
static word f_instance(const word *a) {
   Id x, v[MAXARGS];
   uint32_t base = ns;
   CHECK_STATE(a[0]);
   CHECK_TERM(x, a[1]);
   int64_t n = push_terms(a[2]);
   if (n < 0)
      return ns = base, 0;
   memcpy(v, stack + base, n * sizeof *v);
   ns = base;
   x = instance_of(x, v, n, 0);
   return x ? with_state(term(x)) : 0;
}

static word f_resolve(const word *a) {
   Id x;
   CHECK_STATE(a[0]);
   CHECK_TERM(x, a[1]);
   if (!++stamp)
      memset(memo_at, 0, cap_nodes * sizeof *memo_at), stamp = 1;
   x = resolve(x, 0);
   return x ? with_state(term(x)) : 0;
}

/* whether head occurs in t */
static int mentions(Id t, uint32_t head) {
   uint32_t base = ns;
   push(t);
   while (ns > base) {
      Id x = stack[--ns];
      if (nodes[x].kind != APP || memo_at[x] == stamp)
         continue;
      if (nodes[x].head == head) {
         ns = base;
         return 1;
      }
      memo_at[x] = stamp;
      for (uint32_t i = 0; i < nodes[x].nargs; i++)
         push(args[nodes[x].args + i]);
   }
   return 0;
}

/* state head body → state; definitions stay acyclic, so unfolding ends: a body mentions neither
   its head nor a head defined later */
static word f_define(const word *a) {
   Id x;
   uint32_t head = immval(a[1]);
   CHECK_STATE(a[0]);
   CHECK_TERM(x, a[2]);
   if (head < cap_def_of && def_of[head])
      return ext_fail("a head defined already", a[1]);
   if (nodes[x].flags & HAS_META)
      return ext_fail("a definition with a metavariable", a[2]);
   if (!++stamp)
      memset(memo_at, 0, cap_nodes * sizeof *memo_at), stamp = 1;
   if (mentions(x, head))
      return ext_fail("a definition that mentions its head", a[1]);
   for (uint32_t i = 0; i < nd; i++)
      if (mentions(defs[i].body, head))
         return ext_fail("a head an earlier definition mentions", a[1]);
   if (head >= cap_def_of) {
      uint32_t old = cap_def_of;
      def_of = grow(def_of, &cap_def_of, (uint64_t)head + 1, sizeof *def_of);
      memset(def_of + old, 0, (cap_def_of - old) * sizeof *def_of);
      rank_of = grow(rank_of, &cap_rank_of, cap_def_of, sizeof *rank_of);
   }
   defs = grow(defs, &cap_defs, (uint64_t)nd + 1, sizeof *defs);
   defs[nd++] = (Def){ head, x };
   def_of[head] = rank_of[head] = nd;
   return next();
}

/* state head rank → state: unify unfolds the higher ranked of 2 definitions first; a definition's
   rank starts as its number in definition order */
static word f_rank(const word *a) {
   uint32_t head = immval(a[1]), rank = immval(a[2]);
   CHECK_STATE(a[0]);
   if (!(head < cap_def_of && def_of[head]))
      return ext_fail("not a defined head", a[1]);
   if (!rank)
      return ext_fail("a rank below 1", a[2]);
   rank_of[head] = rank;
   return next();
}

/* state → (meta . state) */
static word f_fresh(const word *a) {
   CHECK_STATE(a[0]);
   Id x = new_meta(a[0]);
   return x ? pair(term(x), next()) : 0;
}

/* state a b → (#true | (failure term term) . state) */
static word f_unify(const word *a) {
   Id x, y;
   CHECK_STATE(a[0]);
   CHECK_TERM(x, a[1]);
   CHECK_TERM(y, a[2]);
   for (int i = 1; i <= 2; i++)
      if (nodes[i == 1 ? x : y].flags & HAS_FORMAL)
         return ext_fail("a formal outside a template", a[i]);
   int fail = unify(a[0], x, y, &x, &y);
   if (fail < 0)
      return 0;
   if (!fail)
      return pair(ITRUE, next());
   return pair(pair(F(fail), fail == FUEL ? INULL : pair(term(x), pair(term(y), INULL))), next());
}

static word f_checkpoint(const word *a) {
   CHECK_STATE(a[0]);
   marks = grow(marks, &cap_marks, (uint64_t)nmk + 1, sizeof *marks);
   serials = (serials + 1) & UD_MAX;
   marks[nmk++] = (Mark){ nn, na, nm, nt, nd, serials };
   return pair(make_ud(TAG_MARK, serials), next());
}

/* the index of a live mark, or -1 */
static int64_t find_mark(word mark) {
   for (int64_t i = nmk; i--;)
      if (marks[i].serial == ud_payload(mark))
         return i;
   return -1;
}

static word f_rollback(const word *a) {
   CHECK_STATE(a[0]);
   int64_t i = find_mark(a[1]);
   if (i < 0)
      return ext_fail("not a live checkpoint", a[1]);
   Mark k = marks[i];
   if (k.nodes < nn && !next_epoch())
      return 0;
   undo(k.trail);
   while (nd > k.defs)
      def_of[defs[--nd].head] = 0;
   nm = k.metas;
   truncate_nodes(k.nodes, k.args);
   nmk = i;
   return next();
}

static word f_commit(const word *a) {
   CHECK_STATE(a[0]);
   int64_t i = find_mark(a[1]);
   if (i < 0)
      return ext_fail("not a live checkpoint", a[1]);
   nmk = i;
   return next();
}

/* state hi lo → state, with hi · 2^24 + lo steps of fuel */
static word f_set_fuel(const word *a) {
   CHECK_STATE(a[0]);
   fuel = (uint64_t)immval(a[1]) << FBITS | immval(a[2]);
   return next();
}

/* state → (steps unfolds metas terms), each as hi lo fixnums */
static word f_stats(const word *a) {
   uint64_t v[] = { steps, unfolds, nm, nn };
   word lst = INULL;
   CHECK_STATE(a[0]);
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

#define VIEW_ROOM            (3 * (MAXARGS + 2))

const struct ext exts[] = {
   { "ext-describe", 1, { K_FIX }, 24, ext_describe },
   { "store-start", 0, { 0 }, 0, f_start },
   { "store-app", 3, { STATE, K_FIX, K_LIST }, 3, f_app },
   { "store-lvar", 2, { STATE, K_FIX }, 3, f_lvar },
   { "store-formal", 2, { STATE, K_FIX }, 3, f_formal },
   { "store-view", 2, { STATE, TERM }, VIEW_ROOM, f_view },
   { "store-deref", 2, { STATE, TERM }, 0, f_deref },
   { "store-instance", 3, { STATE, TERM, K_LIST }, 3, f_instance },
   { "store-resolve", 2, { STATE, TERM }, 3, f_resolve },
   { "store-define", 3, { STATE, K_FIX, TERM }, 0, f_define },
   { "store-rank", 3, { STATE, K_FIX, K_FIX }, 0, f_rank },
   { "store-fresh", 1, { STATE }, 3, f_fresh },
   { "store-unify", 3, { STATE, TERM, TERM }, 15, f_unify },
   { "store-checkpoint", 1, { STATE }, 3, f_checkpoint },
   { "store-rollback", 2, { STATE, MARK }, 0, f_rollback },
   { "store-commit", 2, { STATE, MARK }, 0, f_commit },
   { "store-set-fuel", 3, { STATE, K_FIX, K_FIX }, 0, f_set_fuel },
   { "store-stats", 1, { STATE }, 24, f_stats },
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
};

const uint nexts = sizeof exts / sizeof *exts;

const char *const ext_tags[] = { "term", "store state", "checkpoint" };
