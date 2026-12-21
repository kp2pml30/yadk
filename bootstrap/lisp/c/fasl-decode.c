#include "fasl.h"
#include "hash.h"
#include "blake3/blake3.h"
#include "vm.h"
#include <stdlib.h>
#include <string.h>

enum { SYMBOL = 4, RECORD = 5, DISPATCH = 21, WIDE = 22, NEG = 32,
   BIG = 40, NBIG, RAT, COMPLEX, MAP = 64, EXTERN };

struct fasl_node {
   size_t pos; /* payload in the copied stream */
   word value; /* magnitude/length while checking, an extern's table << 32 | number, heap value while building */
   uint len;
   byte type, needed;
};

static void clear(struct fasl_plan *plan) {
   free(plan->data);
   free(plan->nodes);
   free(plan->tables);
   memset(plan, 0, sizeof *plan);
}

/* the stream without its trailing hash, if that is the hash of the rest */
static int verified(struct fasl_plan *plan) {
   byte hash[HASH_BYTES];
   blake3_hasher h;
   if (plan->size <= HASH_BYTES) return 0;
   plan->size -= HASH_BYTES;
   blake3_hasher_init(&h);
   blake3_hasher_update(&h, plan->data, plan->size);
   blake3_hasher_finalize(&h, hash, HASH_BYTES);
   return !memcmp(hash, plan->data + plan->size, HASH_BYTES);
}

static void *grow(void *p, size_t *cap, size_t width) {
   size_t n = *cap ? *cap * 2 : 32;
   if (n <= *cap || n > SIZE_MAX / width || !(p = realloc(p, n * width)))
      return NULL;
   *cap = n;
   return p;
}

static int flatten(struct fasl_plan *plan, word chunks) {
   word p, x;
   size_t at = 0;
   for (p = chunks; pairp(p); p = G(p, 2)) {
      x = G(p, 1);
      if (immediatep(x) || !rawp(V(x)) || !is_type(V(x), TBVEC)) return 0;
      size_t n = payl_len(V(x));
      if (n > SIZE_MAX - plan->size) return 0;
      plan->size += n;
   }
   if (p != INULL || !plan->size || !(plan->data = malloc(plan->size))) return 0;
   for (p = chunks; pairp(p); p = G(p, 2)) {
      x = G(p, 1);
      size_t n = payl_len(V(x));
      memcpy(plan->data + at, (byte *)x + W, n);
      at += n;
   }
   return 1;
}

static int getbyte(struct fasl_plan *plan) {
   return plan->pos < plan->size ? plan->data[plan->pos++] : -1;
}

static int natural(struct fasl_plan *plan, int b, word *out) {
   word n = 0;
   for (; b >= 0; b = getbyte(plan)) {
      if (n > UINTPTR_MAX >> 7) break;
      n = (n << 7) | (b & 127);
      if (b < 128) {
         *out = n;
         return 1;
      }
   }
   return 0;
}

static word immediate(struct fasl_plan *plan) {
   int t = getbyte(plan);
   word n;
   if (!natural(plan, getbyte(plan), &n) || n > FMAX) return 0;
   if (t == TNUM || (t == NEG && n) || (t == TCONST && (n <= 2 || n == 4)))
      return make_immediate(n, t);
   if (plan->externs && t > 0 && t < 64 && t != NEG && t != TUSER && t != TPORT)
      return make_immediate(n, t);
   return 0;
}

/* Internal references are (index + 1) << 2, so zero denotes failure. */
static word field(struct fasl_plan *plan, size_t i) {
   int b = getbyte(plan);
   word d;
   if (!b) return immediate(plan);
   if (!natural(plan, b, &d) || !d || d > i) return 0;
   return (i - d + 1) << 2;
}

static struct fasl_node *node(struct fasl_plan *plan, word f) {
   return &plan->nodes[(f >> 2) - 1];
}

static uint type(struct fasl_plan *plan, word f) {
   return immediatep(f) ? (f >> TPOS) & 63 : node(plan, f)->type;
}

static int stringtype(uint t) { return t == TSTRING || t == WIDE || t == DISPATCH; }
static int integer(uint t) { return t == TNUM || t == NEG || t == BIG || t == NBIG; }
static int raw(uint t) { return t == TSTRING || t == TBVEC || t == TBYTECODE; }

static int shape(struct fasl_plan *plan, int kind, int t, word n) {
   /* bytecode from the cache is trusted, as procedures can come only from there */
   if (kind == 2) return raw(t) && (t != TBYTECODE || plan->externs) && n <= MAXPAYL;
   if (kind != 1 || n >= MAXOBJ) return 0;
   if (plan->externs && t != TFFB && t != TFFR && !raw(t) && t >= 0 && t < 64)
      switch (t) {
      case SYMBOL: case DISPATCH: case WIDE: case BIG: case NBIG: case RAT: case COMPLEX: break;
      default: return 1;
      }
   switch (t) {
   case TTUPLE: return 1;
   case RECORD: case WIDE: return n >= 1;
   case DISPATCH: return n >= 3 && n <= 5;
   case SYMBOL: return n == 1;
   case TPAIR: case BIG: case NBIG: case RAT: case COMPLEX: return n == 2;
   default: return 0;
   }
}

static int check(struct fasl_plan *plan, size_t i, struct fasl_node *ob) {
   uint t = ob->type;
   word length = 0, first = 0;
   if (raw(t)) {
      if (ob->len > plan->size - plan->pos) return 0;
      plan->pos += ob->len;
      ob->value = ob->len;
      return 1;
   }
   for (uint k = 0; k < ob->len; k++) {
      word f = field(plan, i);
      if (!f) return 0;
      uint ft = type(plan, f);
      if (!k) first = f;
      switch (t) {
      case RECORD:
         if (!k && ft != SYMBOL && !plan->externs) return 0;
         break;
      case SYMBOL:
         if (!stringtype(ft)) return 0;
         node(plan, f)->needed = 1;
         break;
      case WIDE:
         /* owl/unicode's encode-point handles unsigned 21-bit runes. */
         if (!fixnump(f) || immval(f) >= (1u << 21)) return 0;
         ob->value = ob->len;
         break;
      case DISPATCH:
         if (!k) {
            if (ft != TNUM && ft != BIG) return 0;
         } else {
            if (!stringtype(ft) || node(plan, f)->value >= UINTPTR_MAX - length) return 0;
            length += node(plan, f)->value;
         }
         break;
      case BIG: case NBIG:
         if (!k && ft != TNUM) return 0;
         if (k) {
            if (f == INULL) {
               if (first == F(0)) return 0;
               ob->value = immval(first);
            } else {
               if (ft != BIG) return 0;
               word hi = node(plan, f)->value;
               ob->value = hi > UINTPTR_MAX >> FBITS ? UINTPTR_MAX : hi << FBITS | immval(first);
            }
         }
         break;
      case RAT:
         if (!integer(ft) || (k && (f == F(0) || ft == NEG || ft == NBIG))) return 0;
         break;
      case COMPLEX:
         if (!integer(ft) && ft != RAT) return 0;
         break;
      }
   }
   if (t == DISPATCH) {
      ob->value = length;
      return length == (immediatep(first) ? immval(first) : node(plan, first)->value);
   }
   return 1;
}

static int parse(struct fasl_plan *plan, word chunks) {
   if (!flatten(plan, chunks) || (plan->externs && !verified(plan))) return 0;
   for (;;) {
      int kind = getbyte(plan);
      if (!kind) {
         if (!plan->count && !(plan->root = immediate(plan))) return 0;
         if (plan->externs) {
            if (plan->size - plan->pos != HASH_BYTES) return 0;
            memcpy(plan->shape, plan->data + plan->pos, HASH_BYTES);
            plan->pos += HASH_BYTES;
         }
         return plan->pos == plan->size;
      }
      int t;
      word len;
      word ext = 0;
      if (kind == 3) {
         t = MAP;
         if (!natural(plan, getbyte(plan), &len) || !len || len > UINT32_MAX / 2 || len > (plan->size - plan->pos) / 2) return 0;
         len *= 2;
      } else if (kind == 4 && plan->externs) {
         word table;
         t = EXTERN;
         len = 0;
         if (!natural(plan, getbyte(plan), &table) || table > UINT32_MAX || !natural(plan, getbyte(plan), &ext) || ext > UINT32_MAX)
            return 0;
         ext |= table << 32;
      } else {
         t = getbyte(plan);
         if (!natural(plan, getbyte(plan), &len) || !shape(plan, kind, t, len)) return 0;
      }
      if (plan->count == plan->cap) {
         struct fasl_node *p = grow(plan->nodes, &plan->cap, sizeof *p);
         if (!p) return 0;
         plan->nodes = p;
      }
      size_t i = plan->count++;
      struct fasl_node *ob = &plan->nodes[i];
      *ob = (struct fasl_node){ .pos = plan->pos, .len = len, .type = t, .value = ext };
      if (!check(plan, i, ob)) return 0;
   }
}

static word prepare(const word *args, int names, int externs) {
   struct fasl_plan *plan = &cur_vm->dec;
   word room = 0, syms = args[1];
   clear(plan);
   plan->externs = externs;
   if (!parse(plan, args[0])) goto bad;
   for (size_t i = plan->count; i--;) {
      struct fasl_node *ob = &plan->nodes[i];
      if (ob->type == EXTERN) {
      } else if (ob->type == SYMBOL) {
         if (names) room += 3;
         else {
            if (!pairp(syms)) goto bad;
            word s = G(syms, 1);
            if (immediatep(s) || V(s) != make_header(2, SYMBOL)) goto bad;
            syms = G(syms, 2);
         }
      } else if (!names || ob->needed) {
         if (ob->type == MAP) room += (word)(ob->len / 2) * 5;
         else room += 1 + (raw(ob->type) ? (ob->len + W - 1) / W : ob->len);
         if (names && !raw(ob->type)) {
            plan->pos = ob->pos;
            for (uint k = 0; k < ob->len; k++) {
               word f = field(plan, i);
               if (!immediatep(f)) node(plan, f)->needed = 1;
            }
         }
      }
      if (room > INTPTR_MAX / W) goto bad;
   }
   if (!names && syms != INULL) goto bad;
   plan->valid = 1;
   return room;
bad:
   clear(plan);
   return 0;
}

/* An interned name can have a different split into leaves. */
struct frame { word s; uint pos; };
struct iter { struct frame *stack; size_t n, cap; };

static int push(struct iter *it, word s) {
   if (it->n == it->cap) {
      struct frame *p = grow(it->stack, &it->cap, sizeof *p);
      if (!p) return 0;
      it->stack = p;
   }
   it->stack[it->n++] = (struct frame){ s, 0 };
   return 1;
}

static int rune(struct iter *it) {
   while (it->n) {
      struct frame *p = &it->stack[it->n - 1];
      word s = p->s, h = immediatep(s) ? 0 : V(s);
      uint k = p->pos++;
      if (is_type(h, TSTRING) && rawp(h)) {
         if (k < payl_len(h)) return ((byte *)s)[W + k];
      } else if (is_type(h, WIDE) && !rawp(h)) {
         if (k + 1 < objsize(h)) {
            word f = G(s, k + 1);
            return fixnump(f) ? (int)immval(f) : -2;
         }
      } else if (is_type(h, DISPATCH) && !rawp(h)) {
         if (k + 2 < objsize(h)) {
            if (!push(it, G(s, k + 2))) return -2;
            continue;
         }
      } else return -2;
      it->n--;
   }
   return -1;
}

int fasl_string_order(word a, word b, int *order) {
   struct iter x = {0}, y = {0};
   int ok = 0;
   if (immediatep(a) || immediatep(b)) return 0;
   if (rawp(V(a)) && is_type(V(a), TSTRING) && rawp(V(b)) && is_type(V(b), TSTRING)) {
      size_t n = payl_len(V(a)), m = payl_len(V(b));
      *order = memcmp((byte *)a + W, (byte *)b + W, n < m ? n : m);
      if (!*order) *order = (n > m) - (n < m);
      return 1;
   }
   if (push(&x, a) && push(&y, b)) {
      int c, d;
      do { c = rune(&x); d = rune(&y); } while (c == d && c >= 0);
      ok = c != -2 && d != -2;
      *order = (c > d) - (c < d);
   }
   free(x.stack);
   free(y.stack);
   return ok;
}

int fasl_string_runes(word s, void (*f)(void *, word), void *ctx) {
   struct iter it = {0};
   int c = -2;
   if (push(&it, s))
      while ((c = rune(&it)) >= 0) f(ctx, c);
   free(it.stack);
   return c == -1;
}

struct entry { word key, value; };

static int compare_keys(const void *a, const void *b) {
   word x = ((const struct entry *)a)->key, y = ((const struct entry *)b)->key;
   return x == y ? 0 : prim_less(x, y) == ITRUE ? -1 : 1;
}

/* Median splits put leaves on at most two levels. Color the extra level red. */
static word tree(const struct entry *a, size_t n, unsigned red_level) {
   if (!n) return IFALSE;
   size_t m = n / 2;
   word l = tree(a, m, red_level - 1), r = tree(a + m + 1, n - m - 1, red_level - 1);
   word *p = ext_alloc(5);
   p[0] = make_header(5, red_level ? TFFB : TFFR);
   p[1] = l; p[2] = a[m].key; p[3] = a[m].value; p[4] = r;
   return (word)p;
}

static word value(struct fasl_plan *plan, size_t i) {
   word f = field(plan, i);
   return immediatep(f) ? f : node(plan, f)->value;
}

static word build_map(struct fasl_plan *plan, size_t i, size_t n) {
   struct entry *a = malloc(n * sizeof *a);
   if (!a) return 0;
   for (size_t k = 0; k < n; k++) {
      a[k].key = value(plan, i);
      a[k].value = value(plan, i);
   }
   qsort(a, n, sizeof *a, compare_keys);
   word map = 0;
   for (size_t k = 1; k < n; k++)
      if (a[k - 1].key == a[k].key) goto done;
   unsigned red_level = 0;
   for (size_t m = n + 1; m > 1; m >>= 1) red_level++;
   map = tree(a, n, red_level);
done:
   free(a);
   return map;
}

static word build(const word *args, int names) {
   struct fasl_plan *plan = &cur_vm->dec;
   word result = names ? INULL : plan->root, syms = args[1];
   if (!plan->valid) return ext_fail("invalid fasl", args[0]);
   if (!names && plan->externs) {
      byte shape[HASH_BYTES];
      size_t n = 0;
      for (word p = args[2]; pairp(p); p = G(p, 2)) n++;
      if (!(plan->tables = malloc((n ? n : 1) * sizeof *plan->tables))) {
         clear(plan);
         return ext_fail("out of memory", args[2]);
      }
      blake3_hasher h;
      blake3_hasher_init(&h);
      for (word p = args[2]; pairp(p); p = G(p, 2)) {
         if (!fasl_table(G(p, 1))) {
            clear(plan);
            return ext_fail("not an extern table", G(p, 1));
         }
         plan->tables[plan->ntables++] = G(p, 1);
         blake3_hasher_update(&h, (byte *)G(G(p, 1), 1) + W, HASH_BYTES);
      }
      blake3_hasher_finalize(&h, shape, HASH_BYTES);
      if (memcmp(shape, plan->shape, HASH_BYTES)) {
         clear(plan);
         return ext_fail("fasl externs not those encoded", args[2]);
      }
   }
   for (size_t i = 0; i < plan->count; i++) {
      struct fasl_node *ob = &plan->nodes[i];
      plan->pos = ob->pos;
      if (ob->type == EXTERN) {
         if (names) continue;
         word t = ob->value >> 32, k = ob->value & UINT32_MAX;
         if (t >= plan->ntables || k + 3 >= objsize(V(plan->tables[t]))) {
            clear(plan);
            return ext_fail("fasl extern out of range", args[0]);
         }
         ob->value = G(plan->tables[t], k + 3);
      } else if (ob->type == SYMBOL) {
         word name = node(plan, field(plan, i))->value;
         if (names) ob->value = name;
         else {
            ob->value = G(syms, 1);
            int order;
            if (!fasl_string_order(name, G(ob->value, 1), &order) || order) {
               clear(plan);
               return ext_fail("fasl symbol name mismatch", args[1]);
            }
            syms = G(syms, 2);
         }
      } else if (!names || ob->needed) {
         if (ob->type == MAP) {
            if (!(ob->value = build_map(plan, i, ob->len / 2))) {
               clear(plan);
               return ext_fail("invalid fasl map", args[0]);
            }
         } else if (raw(ob->type)) {
            ob->value = ext_raw(ob->type, ob->len);
            memcpy((byte *)ob->value + W, plan->data + ob->pos, ob->len);
         } else {
            word *p = ext_alloc(ob->len + 1);
            *p = make_header(ob->len + 1, ob->type);
            for (uint k = 1; k <= ob->len; k++) p[k] = value(plan, i);
            ob->value = (word)p;
         }
      }
   }
   if (names) {
      for (size_t i = plan->count; i--;)
         if (plan->nodes[i].type == SYMBOL) result = ext_cons(plan->nodes[i].value, result);
   } else if (plan->count) result = plan->nodes[plan->count - 1].value;
   clear(plan);
   return result;
}

word fasl_symbols_room(const word *args) { return prepare(args, 1, 0); }
word fasl_symbols(const word *args) { return build(args, 1); }
word fasl_decode_room(const word *args) { return prepare(args, 0, 0); }
word fasl_decode(const word *args) { return build(args, 0); }
word fasl_symbols_or_false(const word *args) { word r = build(args, 1); return r ? r : IFALSE; }
word fasl_decode_or(const word *args) { word r = build(args, 0); return r ? r : args[2]; }
word fasl_symbols_with_room(const word *args) { return prepare(args, 1, 1); }
word fasl_symbols_with(const word *args) { word r = build(args, 1); return r ? r : IFALSE; }
word fasl_decode_with_room(const word *args) { return prepare(args, 0, 1); }
/* → (value) | #false */
word fasl_decode_with(const word *args) { word r = build(args, 0); return r ? ext_cons(r, INULL) : IFALSE; }
