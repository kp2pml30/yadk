#include <stdlib.h>
#include <string.h>
#include "fasl.h"

#define CHUNK (8u << 20)
enum { SYMBOL = 4, DISPATCH = 21, WIDE = 22, MAX_DEPTH = 128 };

struct map_entry { word node; size_t order; uint depth; };
struct map { struct map_entry *entries; size_t n, cap; };
struct frame { word obj, field; struct map map; };
struct entry { word obj, pos; int shared; };
struct index {
   struct entry *tab;
   size_t cap, count;
};

/* Only bytes and field indices survive the collection between room_of and fn. */
static struct {
   byte *bytes;
   size_t len, cap;
   const char *error;
   word *path;
   size_t depth;
} out;

static void clear_output(void) {
   free(out.bytes);
   free(out.path);
   memset(&out, 0, sizeof out);
}

static int append(const void *src, size_t n) {
   if (n > SIZE_MAX - out.len)
      return 0;
   if (out.len + n > out.cap) {
      size_t cap = out.cap <= SIZE_MAX / 2 ? out.cap * 2 : SIZE_MAX;
      if (cap < 64) cap = 64;
      if (cap < out.len + n) cap = out.len + n;
      byte *p = realloc(out.bytes, cap);
      if (!p) return 0;
      out.bytes = p;
      out.cap = cap;
   }
   memcpy(out.bytes + out.len, src, n);
   out.len += n;
   return 1;
}

static int number(word n) {
   byte buf[sizeof(word) * 8 / 7 + 2], *p = buf + sizeof buf;
   *--p = n & 127;
   if (n >= 128) {
      /* Owl's send-biggish-num recurs once more for a leading 127. */
      while ((n >>= 7) >= 127)
         *--p = 128 | (n & 127);
      *--p = 128 | n;
   }
   return append(p, buf + sizeof buf - p);
}

static uint type(word hdr) {
   return hdr >> TPOS & 63;
}

static int immediate(word x) {
   byte head[] = { 0, type(x) };
   return append(head, sizeof head) && number(immval(x));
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

static int record(struct index *idx, word obj) {
   if (idx->count >= idx->cap - idx->cap / 4) {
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
   *slot(idx, obj) = (struct entry){ .obj = obj, .pos = idx->count++ };
   return 1;
}

static int ff(uint t) { return t == TFFR || t == TFFB; }

/* Node shapes are forgeable; a real red-black tree cannot have repeated nodes. */
static int collect(struct map *m, word obj, word lo, word hi, uint level, uint depth) {
   if (obj == IFALSE) return 1;
   if (level > MAX_DEPTH || immediatep(obj) || !ff(type(V(obj))) ||
       V(obj) != make_header(5, type(V(obj))) ||
       (lo && prim_less(lo, G(obj, 2)) != ITRUE) || (hi && prim_less(G(obj, 2), hi) != ITRUE)) {
      out.error = "cannot encode malformed map";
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
   m->entries[m->n] = (struct map_entry){ obj, m->n, depth };
   m->n++;
   return collect(m, G(obj, 1), lo, G(obj, 2), level + 1, depth) &&
          collect(m, G(obj, 4), G(obj, 2), hi, level + 1, depth);
}

static int cmp(word a, word b) { return (a > b) - (a < b); }
static int compare(word a, word b, uint depth);

static int entry_content(const struct map_entry *x, const struct map_entry *y) {
   int c = compare(G(x->node, 2), G(y->node, 2), x->depth);
   if (!c) c = compare(G(x->node, 3), G(y->node, 3), x->depth);
   return c;
}

static int entry_order(const void *a, const void *b) {
   const struct map_entry *x = a, *y = b;
   int c = entry_content(x, y);
   return c ? c : cmp(x->order, y->order);
}

static int map_view(struct map *m, word obj, uint depth) {
   int ok = collect(m, obj, 0, 0, 0, depth);
   if (!ok && !out.error) out.error = "out of memory";
   if (ok) qsort(m->entries, m->n, sizeof *m->entries, entry_order);
   return ok && !out.error;
}

static word map_field(const struct map *m, word i) {
   return G(m->entries[(i - 1) / 2].node, 2 + (i - 1) % 2);
}

static uint keytype(word h) {
   uint t = type(h);
   return t == DISPATCH || t == WIDE ? TSTRING : ff(t) ? TFFB : t;
}

static int compare(word a, word b, uint depth) {
   if (a == b || out.error) return 0;
   if (depth >= MAX_DEPTH) { out.error = "map key nesting too deep"; return 0; }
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
         if (x != make_header(2, SYMBOL) || y != x) { out.error = "malformed symbol"; return 0; }
         a = G(a, 1); b = G(b, 1);
      }
      if (!fasl_string_order(a, b, &c)) out.error = "invalid map key string";
      return c;
   }
   if (t == TFFB) {
      struct map l = {0}, r = {0};
      if (map_view(&l, a, depth + 1) && map_view(&r, b, depth + 1)) {
         c = cmp(l.n, r.n);
         for (size_t i = 1; !c && !out.error && i <= 2 * l.n; i++)
            c = compare(map_field(&l, i), map_field(&r, i), depth + 1);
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
   for (word i = 1; !c && !out.error && i < objsize(x); i++)
      c = compare(G(a, i), G(b, i), depth + 1);
   return c;
}

static word frame_field(struct frame *f, word i) {
   return f->map.entries ? map_field(&f->map, i) : G(f->obj, i);
}

static int allocated(struct index *idx, struct frame *f) {
   word obj = f->obj, hdr = V(obj), n = rawp(hdr) ? payl_len(hdr) : objsize(hdr) - 1;
   if (f->map.entries) {
      if (!append((byte[]){3}, 1) || !number(f->map.n)) return 0;
      n = 2 * f->map.n;
   } else {
      byte head[] = { rawp(hdr) ? 2 : 1, type(hdr) };
      if (!append(head, sizeof head) || !number(n)) return 0;
   }
   if (rawp(hdr)) {
      if (!append((word *)obj + 1, n)) return 0;
   } else for (word i = 1; i <= n; i++) {
      word x = frame_field(f, i);
      if (!(immediatep(x) ? immediate(x) : number(idx->count - slot(idx, x)->pos)))
         return 0;
   }
   return record(idx, obj);
}

static const char *refusal(word obj) {
   switch (type(immediatep(obj) ? obj : V(obj))) {
      case TUSER: return "cannot encode userdata";
      case TPORT: return "cannot encode port";
      case TBYTECODE: case TPROC: case TCLOS: return "cannot encode procedure";
      default: return NULL;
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

static void save_path(struct frame *stack, size_t depth) {
   size_t cap = depth;
   for (size_t i = 0; i < depth; i++) if (stack[i].map.entries) {
      if (cap > SIZE_MAX - MAX_DEPTH) goto oom;
      cap += MAX_DEPTH;
   }
   if (cap > SIZE_MAX / sizeof *out.path || !(out.path = malloc(cap * sizeof *out.path))) goto oom;
   for (size_t i = 0; i < depth; i++) {
      struct frame *f = stack + i;
      word k = f->field;
      if (f->map.entries) {
         word node = f->map.entries[(k - 1) / 2].node;
         out.depth += branch_path(f->obj, node, out.path + out.depth);
         k = 2 + (k - 1) % 2;
      }
      out.path[out.depth++] = k;
   }
   return;
oom:
   out.error = "out of memory";
}

struct tie {
   word map;
   size_t start, n;
   struct map_entry *entries;
};
struct choices {
   struct index maps;
   struct tie *ties;
   size_t n, cap;
   int replay;
};

static int arrange(struct choices *cs, word obj, struct map *m) {
   if (cs->replay) {
      struct entry *e = slot(&cs->maps, obj);
      if (e->obj) for (size_t i = e->pos; i < cs->n && cs->ties[i].map == obj; i++) {
         struct tie *t = &cs->ties[i];
         memcpy(m->entries + t->start, t->entries, t->n * sizeof *t->entries);
      }
      return 1;
   }
   size_t first = cs->n;
   for (size_t i = 0; i < m->n;) {
      size_t j = i + 1;
      while (j < m->n && !entry_content(m->entries + i, m->entries + j)) j++;
      if (out.error) return 0;
      if (j > i + 1) {
         if (cs->n == cs->cap) {
            if (cs->cap > SIZE_MAX / sizeof *cs->ties / 2) return 0;
            size_t cap = cs->cap ? cs->cap * 2 : 8;
            struct tie *p = realloc(cs->ties, cap * sizeof *p);
            if (!p) return 0;
            cs->ties = p; cs->cap = cap;
         }
         struct tie *t = &cs->ties[cs->n++];
         *t = (struct tie){ .map = obj, .start = i, .n = j - i };
         size_t bytes = t->n * sizeof *t->entries;
         if (!(t->entries = malloc(bytes))) return 0;
         memcpy(t->entries, m->entries + i, bytes);
      }
      i = j;
   }
   if (cs->n != first) {
      if (!record(&cs->maps, obj)) return 0;
      slot(&cs->maps, obj)->pos = first;
   }
   return 1;
}

/* Exchanging private non-map keys with identical outgoing edges (or raw bytes)
   and the very same value is an automorphism: no other field can tell them apart. */
static int interchangeable(const struct index *idx, word a, word b) {
   word k = G(a, 2), l = G(b, 2);
   if (immediatep(k) || immediatep(l) || G(a, 3) != G(b, 3) || V(k) != V(l) ||
       ff(type(V(k))) || slot(idx, k)->shared || slot(idx, l)->shared) return 0;
   word h = V(k);
   return !memcmp((word *)k + 1, (word *)l + 1, rawp(h) ? payl_len(h) : (objsize(h) - 1) * W);
}

static int rank_order(const void *a, const void *b) {
   return cmp(((const struct map_entry *)a)->order, ((const struct map_entry *)b)->order);
}

static void rank_ties(struct choices *cs, const struct index *idx) {
   for (size_t g = 0; g < cs->n; g++) {
      struct tie *t = &cs->ties[g];
      for (size_t i = 0; i < t->n; i++) {
         struct map_entry *e = &t->entries[i];
         e->order = i;
         if (!slot(idx, G(e->node, 2))->shared) {
            for (size_t j = 0; j < i; j++) if (interchangeable(idx, e->node, t->entries[j].node)) {
               e->order = t->entries[j].order;
               break;
            }
         }
      }
      qsort(t->entries, t->n, sizeof *t->entries, rank_order);
   }
}

static void swap(struct map_entry *a, struct map_entry *b) {
   struct map_entry x = *a; *a = *b; *b = x;
}

/* Lexicographic successor of the product of multiset permutations. */
static int advance(struct choices *cs) {
   for (size_t g = cs->n; g--;) {
      struct tie *t = &cs->ties[g];
      struct map_entry *a = t->entries;
      size_t i = t->n - 1, j = t->n - 1;
      while (i && a[i-1].order >= a[i].order) i--;
      if (i) {
         while (a[i-1].order >= a[j].order) j--;
         swap(&a[i-1], &a[j]);
      }
      for (size_t l = i, r = t->n - 1; l < r; l++, r--) swap(&a[l], &a[r]);
      if (i) return 1;
   }
   return 0;
}

static int encode(word obj, struct choices *cs) {
   struct index idx = {0};
   struct frame *stack = NULL;
   size_t depth = 0, cap = 0;
   int ok = 0;
   for (;;) {
      out.error = refusal(obj);
      if (out.error) {
         if (depth) save_path(stack, depth);
         break;
      }
      if (immediatep(obj)) {
         if (!depth) {
            ok = immediate(obj);
            break;
         }
      } else if (idx.cap && slot(&idx, obj)->obj) {
         if (!cs->replay) slot(&idx, obj)->shared = 1;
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
         if (ff(type(V(obj))) && (!map_view(&f->map, obj, 0) || !arrange(cs, obj, &f->map))) goto done;
      }
      while (depth) {
         struct frame *f = &stack[depth - 1];
         word hdr = V(f->obj);
         word n = f->map.entries ? 2 * f->map.n : objsize(hdr) - 1;
         if (!rawp(hdr) && ++f->field <= n) {
            obj = frame_field(f, f->field);
            break;
         }
         if (!allocated(&idx, f)) goto done;
         free(f->map.entries);
         depth--;
      }
      if (!depth) {
         ok = append((byte[]){ 0 }, 1);
         break;
      }
   }
done:
   while (depth) free(stack[--depth].map.entries);
   free(stack);
   if (ok && !cs->replay) rank_ties(cs, &idx);
   free(idx.tab);
   return ok;
}

static int canonical(word obj) {
   struct choices cs = {0};
   int ok = encode(obj, &cs);
   if (ok) for (size_t g = 0; g < cs.n; g++) {
      struct tie *t = &cs.ties[g];
      if (t->entries[0].order != t->entries[t->n - 1].order) cs.replay = 1;
   }
   if (cs.replay) {
      byte *best = NULL;
      size_t len = 0;
      do {
         out.len = 0;
         if (!(ok = encode(obj, &cs))) break;
         size_t common = out.len < len ? out.len : len;
         int c = best ? memcmp(out.bytes, best, common) : -1;
         if (c < 0 || (!c && out.len < len)) {
            free(best);
            best = out.bytes; len = out.len;
            out.bytes = NULL; out.cap = 0;
         }
      } while (advance(&cs));
      free(out.bytes);
      out.bytes = best; out.cap = out.len = len;
   }
   for (size_t g = 0; g < cs.n; g++) free(cs.ties[g].entries);
   free(cs.ties); free(cs.maps.tab);
   return ok;
}

word fasl_encode_room(const word *args) {
   clear_output();
   if (!canonical(args[0])) {
      if (!out.error) out.error = "out of memory";
      free(out.bytes);
      out.bytes = NULL;
      return 0;
   }
   /* One header and a three-word pair per chunk; only the final chunk has padding. */
   return (out.len - 1) / W + 1 + 4 * ((out.len - 1) / CHUNK + 1);
}

word fasl_encode(const word *args) {
   word list = INULL;
   if (out.error) {
      word obj = args[0];
      const char *error = out.error;
      for (size_t i = 0; i < out.depth; i++) obj = G(obj, out.path[i]);
      clear_output();
      return ext_fail(error, obj);
   }
   while (out.len) {
      size_t n = (out.len - 1) % CHUNK + 1;
      word bv = ext_raw(TBVEC, n);
      out.len -= n;
      memcpy((word *)bv + 1, out.bytes + out.len, n);
      list = ext_cons(bv, list);
   }
   clear_output();
   return list;
}
