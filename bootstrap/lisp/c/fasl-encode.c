#include <stdlib.h>
#include <string.h>
#include "fasl.h"
#include "hash.h"
#include "blake3/blake3.h"
#include "vm.h"

#define CHUNK (8u << 20)
enum { SYMBOL = 4, DISPATCH = 21, WIDE = 22, BIG = 40, NBIG, RAT, COMPLEX, MAX_DEPTH = 128 };

struct map_entry { word node; uint depth; };
struct map { struct map_entry *entries; size_t n, cap; };
struct frame { word obj, field; struct map map; };
struct entry { word obj, pos; };
struct index {
   struct entry *tab;
   size_t cap, count, used; /* objects numbered, and entered */
};

/* one call's walks: what fn of the encoders needs is in out */
struct enc {
   struct fasl_out *out;
   /* the objects written so far, which order content-tied map entries */
   const struct index *ranks;
   /* whether a content tie of a map's entries went by key address */
   int by_address;
   /* whether the extern codec writes, which encodes procedures */
   int externs;
   /* the extern tables of an encoding, or those a new table stops at */
   struct { word *t; size_t n; } tables;
   /* the shape of a table's walk: each object's header, or a map's count, and its fields as
      immediates or positions, or its bytes, or a symbol's name. Equal shapes number the same
      objects the same */
   blake3_hasher shape;
   struct { word w[512]; size_t n; } staged;
};

/* the walk whose map entries qsort orders, as qsort passes its comparison no context */
static _Thread_local struct enc *sorting;

/* the position of an object of table t numbered k, after every own number of a table */
#define FOREIGN(t, k) ((word)1 << 48 | (word)(t) << 24 | (k))

enum mode { NUMBER, SHAPE, EMIT };

static void clear_output(struct fasl_out *out) {
   free(out->bytes);
   free(out->path);
   memset(out, 0, sizeof *out);
}

static int append(struct fasl_out *out, const void *src, size_t n) {
   if (n > SIZE_MAX - out->len)
      return 0;
   if (out->len + n > out->cap) {
      size_t cap = out->cap <= SIZE_MAX / 2 ? out->cap * 2 : SIZE_MAX;
      if (cap < 64) cap = 64;
      if (cap < out->len + n) cap = out->len + n;
      byte *p = realloc(out->bytes, cap);
      if (!p) return 0;
      out->bytes = p;
      out->cap = cap;
   }
   memcpy(out->bytes + out->len, src, n);
   out->len += n;
   return 1;
}

static int number(struct fasl_out *out, word n) {
   byte buf[sizeof(word) * 8 / 7 + 2], *p = buf + sizeof buf;
   *--p = n & 127;
   if (n >= 128) {
      /* Owl's send-biggish-num recurs once more for a leading 127. */
      while ((n >>= 7) >= 127)
         *--p = 128 | (n & 127);
      *--p = 128 | n;
   }
   return append(out, p, buf + sizeof buf - p);
}

static uint type(word hdr) {
   return hdr >> TPOS & 63;
}

static int immediate(struct fasl_out *out, word x) {
   byte head[] = { 0, type(x) };
   return append(out, head, sizeof head) && number(out, immval(x));
}

static struct entry *slot(const struct index *idx, word obj) {
   word h = obj / W;
   h ^= h >> 17;
   h *= UINT64_C(0x9e3779b97f4a7c15);
   size_t i = (h ^ (h >> 23)) & (idx->cap - 1);
   while (idx->tab[i].obj && idx->tab[i].obj != obj)
      i = (i + 1) & (idx->cap - 1);
   return idx->tab + i;
}

static int enter(struct index *idx, word obj, word pos) {
   if (idx->used >= idx->cap - idx->cap / 4) {
      size_t old = idx->cap;
      if (old > SIZE_MAX / sizeof(struct entry) / 2) return 0;
      size_t cap = old ? old * 2 : 64;
      struct entry *tab = calloc(cap, sizeof *tab);
      if (!tab) return 0;
      struct entry *prev = idx->tab;
      idx->tab = tab;
      idx->cap = cap;
      for (size_t i = 0; i < old; i++)
         if (prev[i].obj)
            *slot(idx, prev[i].obj) = prev[i];
      free(prev);
   }
   *slot(idx, obj) = (struct entry){ .obj = obj, .pos = pos };
   idx->used++;
   return 1;
}

/* obj numbered next */
static int record(struct index *idx, word obj) {
   if (!enter(idx, obj, idx->count)) return 0;
   idx->count++;
   return 1;
}

static int ff(uint t) { return t == TFFR || t == TFFB; }

/* Node shapes are forgeable; a real red-black tree cannot have repeated nodes. */
static int collect(struct enc *en, struct map *m, word obj, word lo, word hi, uint level, uint depth) {
   if (obj == IFALSE) return 1;
   if (level > MAX_DEPTH || immediatep(obj) || !ff(type(V(obj))) ||
       V(obj) != make_header(5, type(V(obj))) ||
       (lo && prim_less(lo, G(obj, 2)) != ITRUE) || (hi && prim_less(G(obj, 2), hi) != ITRUE)) {
      en->out->error = "cannot encode malformed map";
      return 0;
   }
   if (m->n == m->cap) {
      if (m->cap > SIZE_MAX / sizeof *m->entries / 2) return 0;
      size_t cap = m->cap ? m->cap * 2 : 8;
      struct map_entry *p = realloc(m->entries, cap * sizeof *p);
      if (!p) return 0;
      m->entries = p;
      m->cap = cap;
   }
   m->entries[m->n] = (struct map_entry){ obj, depth };
   m->n++;
   return collect(en, m, G(obj, 1), lo, G(obj, 2), level + 1, depth) &&
          collect(en, m, G(obj, 4), G(obj, 2), hi, level + 1, depth);
}

static int cmp(word a, word b) { return (a > b) - (a < b); }
static int compare(struct enc *en, word a, word b, uint depth);

static int entry_content(struct enc *en, const struct map_entry *x, const struct map_entry *y) {
   int c = compare(en, G(x->node, 2), G(y->node, 2), x->depth);
   if (!c) c = compare(en, G(x->node, 3), G(y->node, 3), x->depth);
   return c;
}

static word rank(const struct enc *en, word x) {
   if (immediatep(x) || !en->ranks || !en->ranks->cap) return UINTPTR_MAX;
   struct entry *e = slot(en->ranks, x);
   return e->obj ? e->pos : UINTPTR_MAX;
}

/* Content ties go by the position written, or numbered, of key, then value, then by key address */
static int entry_order(const void *a, const void *b) {
   struct enc *en = sorting;
   const struct map_entry *x = a, *y = b;
   int c = entry_content(en, x, y);
   if (!c) c = cmp(rank(en, G(x->node, 2)), rank(en, G(y->node, 2)));
   if (!c) c = cmp(rank(en, G(x->node, 3)), rank(en, G(y->node, 3)));
   if (c) return c;
   if (!x->depth && x->node != y->node) en->by_address = 1;
   return cmp(G(x->node, 2), G(y->node, 2));
}

static int map_view(struct enc *en, struct map *m, word obj, uint depth) {
   int ok = collect(en, m, obj, 0, 0, 0, depth);
   if (!ok && !en->out->error) en->out->error = "out of memory";
   if (ok) {
      sorting = en;
      qsort(m->entries, m->n, sizeof *m->entries, entry_order);
   }
   return ok && !en->out->error;
}

static word map_field(const struct map *m, word i) {
   return G(m->entries[(i - 1) / 2].node, 2 + (i - 1) % 2);
}

static uint keytype(word h) {
   uint t = type(h);
   return t == DISPATCH || t == WIDE ? TSTRING : ff(t) ? TFFB : t;
}

static int compare(struct enc *en, word a, word b, uint depth) {
   if (a == b || en->out->error) return 0;
   if (depth >= MAX_DEPTH) { en->out->error = "map key nesting too deep"; return 0; }
   if (immediatep(a) || immediatep(b)) {
      if (allocp(a) || allocp(b)) return allocp(a) ? 1 : -1;
      int c = cmp(type(a), type(b));
      return c ? c : cmp(immval(a), immval(b));
   }
   word x = V(a), y = V(b);
   uint t = keytype(x);
   int c = cmp(t, keytype(y));
   if (c) return c;
   if (t == TSTRING || t == SYMBOL) {
      if (t == SYMBOL) {
         if (x != make_header(2, SYMBOL) || y != x) { en->out->error = "malformed symbol"; return 0; }
         a = G(a, 1); b = G(b, 1);
      }
      if (!fasl_string_order(a, b, &c)) en->out->error = "invalid map key string";
      return c;
   }
   if (t == TFFB) {
      struct map l = {0}, r = {0};
      if (map_view(en, &l, a, depth + 1) && map_view(en, &r, b, depth + 1)) {
         c = cmp(l.n, r.n);
         for (size_t i = 1; !c && !en->out->error && i <= 2 * l.n; i++)
            c = compare(en, map_field(&l, i), map_field(&r, i), depth + 1);
      }
      free(l.entries); free(r.entries);
      return c;
   }
   if (rawp(x) != rawp(y)) return cmp(rawp(x), rawp(y));
   if (rawp(x)) {
      size_t n = payl_len(x), m = payl_len(y);
      c = memcmp((word *)a + 1, (word *)b + 1, n < m ? n : m);
      return c ? c : cmp(n, m);
   }
   c = cmp(objsize(x), objsize(y));
   for (word i = 1; !c && !en->out->error && i < objsize(x); i++)
      c = compare(en, G(a, i), G(b, i), depth + 1);
   return c;
}

static word frame_field(struct frame *f, word i) {
   return f->map.entries ? map_field(&f->map, i) : G(f->obj, i);
}

static void shape_flush(struct enc *en) {
   blake3_hasher_update(&en->shape, en->staged.w, en->staged.n * sizeof *en->staged.w);
   en->staged.n = 0;
}

static void shape_word(struct enc *en, word x) {
   if (en->staged.n == sizeof en->staged.w / sizeof *en->staged.w) shape_flush(en);
   en->staged.w[en->staged.n++] = x;
}

/* tagged 01, which no header, immediate or position is */
static void shape_rune(void *en, word r) {
   shape_word(en, r << 2 | 1);
}

static void shaped(struct enc *en, const struct index *idx, struct frame *f) {
   word obj = f->obj, hdr = V(obj), n = rawp(hdr) ? payl_len(hdr) : objsize(hdr) - 1;
   if (f->map.entries) {
      shape_word(en, 3);
      shape_word(en, n = 2 * f->map.n);
   } else shape_word(en, hdr);
   if (rawp(hdr)) {
      shape_flush(en);
      blake3_hasher_update(&en->shape, (word *)obj + 1, n);
   } else for (word i = 1; i <= n; i++) {
      word x = frame_field(f, i);
      /* a userdata's payload is C memory */
      shape_word(en, immediatep(x) ? (type(x) == TUSER ? x & 0xFFFF : x) : slot(idx, x)->pos << 2);
   }
}

static int allocated(struct enc *en, struct index *idx, struct frame *f, enum mode mode) {
   word obj = f->obj, hdr = V(obj), n = rawp(hdr) ? payl_len(hdr) : objsize(hdr) - 1;
   if (mode != EMIT) {
      if (mode == SHAPE) shaped(en, idx, f);
      return record(idx, obj);
   }
   if (f->map.entries) {
      if (!append(en->out, (byte[]){3}, 1) || !number(en->out, f->map.n)) return 0;
      n = 2 * f->map.n;
   } else {
      byte head[] = { rawp(hdr) ? 2 : 1, type(hdr) };
      if (!append(en->out, head, sizeof head) || !number(en->out, n)) return 0;
   }
   if (rawp(hdr)) {
      if (!append(en->out, (word *)obj + 1, n)) return 0;
   } else for (word i = 1; i <= n; i++) {
      word x = frame_field(f, i);
      if (!(immediatep(x) ? immediate(en->out, x) : number(en->out, idx->count - slot(idx, x)->pos)))
         return 0;
   }
   return record(idx, obj);
}

static const char *refusal(const struct enc *en, word obj) {
   uint t = type(immediatep(obj) ? obj : V(obj));
   if (en->externs && allocp(obj) && rawp(V(obj)) && t != TSTRING && t != TBVEC && t != TBYTECODE)
      return "cannot encode a raw object of this type";
   switch (t) {
      case TUSER: return "cannot encode userdata";
      case TPORT: return "cannot encode port";
      case TBYTECODE: case TPROC: case TCLOS: return en->externs ? NULL : "cannot encode procedure";
      default: return NULL;
   }
}

/* the decoder needs the content of these objects' fields, which an extern does not give it */
static int typed(word hdr) {
   switch (type(hdr)) {
      case SYMBOL: case DISPATCH: case WIDE: case BIG: case NBIG: case RAT: case COMPLEX: return 1;
      default: return 0;
   }
}

static size_t branch_path(word obj, word node, word *p) {
   size_t n = 0;
   while (obj != node) {
      word i = prim_less(G(node, 2), G(obj, 2)) == ITRUE ? 1 : 4;
      p[n++] = i;
      obj = G(obj, i);
   }
   return n;
}

static void save_path(struct enc *en, struct frame *stack, size_t depth) {
   size_t cap = depth;
   for (size_t i = 0; i < depth; i++) if (stack[i].map.entries) {
      if (cap > SIZE_MAX - MAX_DEPTH) goto oom;
      cap += MAX_DEPTH;
   }
   if (cap > SIZE_MAX / sizeof *en->out->path || !(en->out->path = malloc(cap * sizeof *en->out->path))) goto oom;
   for (size_t i = 0; i < depth; i++) {
      struct frame *f = stack + i;
      word k = f->field;
      if (f->map.entries) {
         word node = f->map.entries[(k - 1) / 2].node;
         en->out->depth += branch_path(f->obj, node, en->out->path + en->out->depth);
         k = 2 + (k - 1) % 2;
      }
      en->out->path[en->out->depth++] = k;
   }
   return;
oom:
   en->out->error = "out of memory";
}

static int known(const struct index *idx, word obj) {
   return idx->cap && slot(idx, obj)->obj;
}

static word table_object(word t, word order, size_t i) {
   return G(t, 3 + immval(G(order, 1 + i)));
}

/* the number k of obj in table t, the first of the tables that has it, by its address order */
static int lookup(const struct enc *en, word obj, word *t, word *k) {
   for (size_t i = 0; i < en->tables.n; i++) {
      word tab = en->tables.t[i], order = G(tab, 2);
      size_t lo = 0, hi = objsize(V(order)) - 1;
      if (!hi || obj < table_object(tab, order, 0) || obj > table_object(tab, order, hi - 1)) continue;
      while (lo < hi) {
         size_t mid = lo + (hi - lo) / 2;
         word x = table_object(tab, order, mid);
         if (x == obj) {
            *t = i;
            *k = immval(G(order, 1 + mid));
            return 1;
         }
         if (x < obj) lo = mid + 1;
         else hi = mid;
      }
   }
   return 0;
}

/* Writes obj's objects not in idx, one of the tables as 4 <table> <number>, and numbers them in
   idx; else only numbers those not in the tables, with SHAPE hashing the walk */
static int walk(struct enc *en, word obj, struct index *idx, enum mode mode) {
   en->ranks = idx;
   struct frame *stack = NULL;
   size_t depth = 0, cap = 0;
   int ok = 0;
   for (;;) {
      word t, k;
      en->out->error = mode == EMIT ? refusal(en, obj) : NULL;
      if (!en->out->error && mode == EMIT && depth && allocp(obj) && typed(V(stack[depth - 1].obj)) &&
          lookup(en, obj, &t, &k))
         en->out->error = "cannot encode an import's object as a typed field";
      if (en->out->error) {
         if (depth) save_path(en, stack, depth);
         break;
      }
      if (immediatep(obj)) {
         if (!depth) {
            ok = mode != EMIT || immediate(en->out, obj);
            break;
         }
      } else if (known(idx, obj)) {
      } else if (lookup(en, obj, &t, &k)) {
         if (mode == EMIT ? !append(en->out, (byte[]){4}, 1) || !number(en->out, t) || !number(en->out, k) || !record(idx, obj)
                          : !enter(idx, obj, FOREIGN(t, k)))
            break;
      } else if (mode != EMIT && V(obj) == make_header(2, SYMBOL)) {
         /* interned by name; which string interned it first depends on the process */
         if (mode == SHAPE) {
            shape_word(en, V(obj));
            if (!fasl_string_runes(G(obj, 1), shape_rune, en)) {
               en->out->error = "malformed symbol";
               break;
            }
         }
         if (!record(idx, obj)) break;
      } else {
         if (depth == cap) {
            if (cap > SIZE_MAX / sizeof *stack / 2) break;
            cap = cap ? cap * 2 : 64;
            struct frame *p = realloc(stack, cap * sizeof *p);
            if (!p) break;
            stack = p;
         }
         struct frame *f = &stack[depth++];
         *f = (struct frame){ .obj = obj };
         if (ff(type(V(obj))) && !map_view(en, &f->map, obj, 0)) goto done;
      }
      while (depth) {
         struct frame *f = &stack[depth - 1];
         word hdr = V(f->obj);
         word n = f->map.entries ? 2 * f->map.n : objsize(hdr) - 1;
         if (!rawp(hdr) && ++f->field <= n) {
            obj = frame_field(f, f->field);
            break;
         }
         if (!allocated(en, idx, f, mode)) goto done;
         free(f->map.entries);
         depth--;
      }
      if (!depth) {
         ok = mode != EMIT || append(en->out, (byte[]){ 0 }, 1);
         break;
      }
   }
done:
   while (depth) free(stack[--depth].map.entries);
   free(stack);
   en->ranks = NULL;
   if (!ok && !en->out->error) en->out->error = "out of memory";
   return ok;
}

int fasl_table(word t) {
   if (immediatep(t) || rawp(V(t)) || !is_type(V(t), TTUPLE) || objsize(V(t)) < 3) return 0;
   word s = G(t, 1), order = G(t, 2);
   return allocp(s) && rawp(V(s)) && is_type(V(s), TBVEC) && payl_len(V(s)) == HASH_BYTES &&
          allocp(order) && !rawp(V(order)) && is_type(V(order), TTUPLE) && objsize(V(order)) == objsize(V(t)) - 2;
}

static void drop_tables(struct enc *en) {
   free(en->tables.t);
   en->tables.t = NULL;
   en->tables.n = 0;
}

/* the tables of a list of them, for this call */
static int use_tables(struct enc *en, word list) {
   size_t n = 0;
   drop_tables(en);
   for (word p = list; pairp(p); p = G(p, 2)) n++;
   if (!(en->tables.t = malloc((n ? n : 1) * sizeof *en->tables.t))) return 0;
   for (word p = list; pairp(p); p = G(p, 2)) {
      if (!fasl_table(G(p, 1))) return 0;
      en->tables.t[en->tables.n++] = G(p, 1);
   }
   return 1;
}

/* Numbers root's objects but those of the tables in DFS post-order, as an encoding would write
   them, with print hashing the walk's shape. A content tie that only addresses order would number
   differently in another process */
static int number_table(struct enc *en, word root, struct index *idx, byte *print) {
   en->by_address = 0;
   if (print) {
      blake3_hasher_init(&en->shape);
      en->staged.n = 0;
   }
   if (!walk(en, root, idx, print ? SHAPE : NUMBER)) return 0;
   if (print) {
      shape_flush(en);
      blake3_hasher_finalize(&en->shape, print, HASH_BYTES);
   }
   return !en->by_address;
}

static void encode(struct enc *en, word obj, word list) {
   struct index idx = {0};
   clear_output(en->out);
   en->externs = list != 0;
   int ok = !en->externs || use_tables(en, list);
   if (!ok) en->out->error = "not a list of extern tables";
   ok = ok && walk(en, obj, &idx, EMIT);
   if (ok && en->externs) {
      /* the decoder's tables must have the same shapes */
      byte hash[HASH_BYTES];
      blake3_hasher h;
      blake3_hasher_init(&h);
      for (size_t i = 0; i < en->tables.n; i++)
         blake3_hasher_update(&h, (byte *)G(en->tables.t[i], 1) + W, HASH_BYTES);
      blake3_hasher_finalize(&h, hash, HASH_BYTES);
      ok = append(en->out, hash, HASH_BYTES);
      if (ok) {
         blake3_hasher_init(&h);
         blake3_hasher_update(&h, en->out->bytes, en->out->len);
         blake3_hasher_finalize(&h, hash, HASH_BYTES);
         ok = append(en->out, hash, HASH_BYTES);
      }
   }
   drop_tables(en);
   free(idx.tab);
   if (!ok) {
      if (!en->out->error) en->out->error = "out of memory";
      free(en->out->bytes);
      en->out->bytes = NULL;
      en->out->len = 0;
   }
}

static word room(const struct fasl_out *out) {
   /* One header and a three-word pair per chunk; only the final chunk has padding. */
   return out->len ? (out->len - 1) / W + 1 + 4 * ((out->len - 1) / CHUNK + 1) : 0;
}

static word chunks(struct fasl_out *out) {
   word list = INULL;
   while (out->len) {
      size_t n = (out->len - 1) % CHUNK + 1;
      word bv = ext_raw(TBVEC, n);
      out->len -= n;
      memcpy((word *)bv + 1, out->bytes + out->len, n);
      list = ext_cons(bv, list);
   }
   clear_output(out);
   return list;
}

word fasl_encode_room(const word *args) {
   struct enc en = { .out = &cur_vm->enc };
   encode(&en, args[0], 0);
   return room(en.out);
}

word fasl_encode_with_room(const word *args) {
   struct enc en = { .out = &cur_vm->enc };
   encode(&en, args[0], args[1]);
   return room(en.out);
}

word fasl_encode_with(const word *args) {
   struct fasl_out *out = &cur_vm->enc;
   if (out->error) {
      clear_output(out);
      return IFALSE;
   }
   return chunks(out);
}

word fasl_encode(const word *args) {
   struct fasl_out *out = &cur_vm->enc;
   if (out->error) {
      word obj = args[0];
      const char *error = out->error;
      for (size_t i = 0; i < out->depth; i++) obj = G(obj, out->path[i]);
      clear_output(out);
      return ext_fail(error, obj);
   }
   return chunks(out);
}

word fasl_format(const word *args) {
   (void)args;
   return F(FASL_FORMAT);
}

/* the objects numbered in idx, by number */
static word *objects(const struct index *idx) {
   word *objs = malloc((idx->count ? idx->count : 1) * sizeof *objs);
   if (objs)
      for (size_t i = 0; i < idx->cap; i++)
         if (idx->tab[i].obj && idx->tab[i].pos < idx->count) objs[idx->tab[i].pos] = idx->tab[i].obj;
   return objs;
}

static int bytes32(word x) {
   return allocp(x) && rawp(V(x)) && is_type(V(x), TBVEC) && payl_len(V(x)) == HASH_BYTES;
}

/* With a pin, a 32-byte bytevector of what fixes root's objects, the shape is the BLAKE3 of the
   pin and the count, not of the walk */
word fasl_table_room(const word *args) {
   struct vm *v = cur_vm;
   struct fasl_made *made = &v->made;
   struct enc en = { .out = &v->enc };
   struct index idx = {0};
   int pinned = bytes32(args[2]);
   free(made->objs);
   made->objs = NULL;
   made->ok = (pinned || args[2] == IFALSE) && use_tables(&en, args[1]) &&
              number_table(&en, args[0], &idx, pinned ? NULL : made->shape) && idx.count + 3 <= MAXOBJ &&
              (made->objs = objects(&idx)) != NULL;
   made->n = idx.count;
   made->collections = v->collections;
   if (made->ok && pinned) {
      blake3_hasher h;
      blake3_hasher_init(&h);
      blake3_hasher_update(&h, (byte *)args[2] + W, HASH_BYTES);
      blake3_hasher_update(&h, &made->n, sizeof made->n);
      blake3_hasher_finalize(&h, made->shape, HASH_BYTES);
   }
   free(idx.tab);
   drop_tables(&en);
   clear_output(en.out);
   return made->ok ? (HASH_BYTES + W - 1) / W + 1 + (made->n + 1) + (made->n + 3) : 0;
}

struct numbered { word obj, num; };

static int by_address_of(const void *a, const void *b) {
   return cmp(((const struct numbered *)a)->obj, ((const struct numbered *)b)->obj);
}

/* the same walk again, if a collection moved the objects */
word fasl_table_new(const word *args) {
   struct vm *v = cur_vm;
   struct fasl_made *made = &v->made;
   struct enc en = { .out = &v->enc };
   struct index idx = {0};
   struct numbered *nums = NULL;
   word result = IFALSE, n = made->n;
   if (made->ok && made->collections != v->collections) {
      free(made->objs);
      made->objs = NULL;
      made->ok = use_tables(&en, args[1]) && number_table(&en, args[0], &idx, NULL) && idx.count == n &&
                 (made->objs = objects(&idx)) != NULL;
   }
   if (made->ok && (nums = malloc((n ? n : 1) * sizeof *nums))) {
      for (word i = 0; i < n; i++) nums[i] = (struct numbered){ made->objs[i], i };
      qsort(nums, n, sizeof *nums, by_address_of);
      word shape = ext_raw(TBVEC, HASH_BYTES);
      memcpy((byte *)shape + W, made->shape, HASH_BYTES);
      word *order = ext_alloc(n + 1), *t = ext_alloc(n + 3);
      order[0] = make_header(n + 1, TTUPLE);
      for (word i = 0; i < n; i++) order[i + 1] = F(nums[i].num);
      t[0] = make_header(n + 3, TTUPLE);
      t[1] = shape;
      t[2] = (word)order;
      for (word i = 0; i < n; i++) t[i + 3] = made->objs[i];
      result = (word)t;
   }
   free(made->objs);
   free(nums);
   free(idx.tab);
   drop_tables(&en);
   clear_output(en.out);
   made->objs = NULL;
   made->ok = 0;
   return result;
}
