#include <stdlib.h>
#include <string.h>
#include "fasl.h"

#define CHUNK (8u << 20)

struct frame { word obj, field; };
struct entry { word obj, pos; };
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
   *slot(idx, obj) = (struct entry){ obj, idx->count++ };
   return 1;
}

static int allocated(struct index *idx, word obj) {
   word hdr = V(obj), n = rawp(hdr) ? payl_len(hdr) : objsize(hdr) - 1;
   byte head[] = { rawp(hdr) ? 2 : 1, type(hdr) };
   if (!append(head, sizeof head) || !number(n)) return 0;
   if (rawp(hdr)) {
      if (!append((word *)obj + 1, n)) return 0;
   } else for (word i = 1; i <= n; i++) {
      word x = G(obj, i);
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

static int encode(word obj) {
   struct index idx = {0};
   struct frame *stack = NULL;
   size_t depth = 0, cap = 0;
   int ok = 0;
   for (;;) {
      out.error = refusal(obj);
      if (out.error) {
         if (depth) {
            out.path = malloc(depth * sizeof *out.path);
            if (!out.path) {
               out.error = "out of memory";
               break;
            }
            for (size_t i = 0; i < depth; i++) out.path[i] = stack[i].field;
            out.depth = depth;
         }
         break;
      }
      if (immediatep(obj)) {
         if (!depth) {
            ok = immediate(obj);
            break;
         }
      } else if (!idx.cap || !slot(&idx, obj)->obj) {
         if (depth == cap) {
            if (cap > SIZE_MAX / sizeof *stack / 2) break;
            cap = cap ? cap * 2 : 64;
            struct frame *p = realloc(stack, cap * sizeof *p);
            if (!p) break;
            stack = p;
         }
         stack[depth++] = (struct frame){ obj, 0 };
      }
      while (depth) {
         struct frame *f = &stack[depth - 1];
         word hdr = V(f->obj);
         if (!rawp(hdr) && ++f->field < objsize(hdr)) {
            obj = G(f->obj, f->field);
            break;
         }
         if (!allocated(&idx, f->obj)) goto done;
         depth--;
      }
      if (!depth) {
         ok = append((byte[]){ 0 }, 1);
         break;
      }
   }
done:
   free(stack);
   free(idx.tab);
   return ok;
}

word fasl_encode_room(const word *args) {
   clear_output();
   if (!encode(args[0])) {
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
