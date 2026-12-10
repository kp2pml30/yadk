/* Declared C functions. Lisp calls entry i of exts with (ext i a b c); the VM checks the declared
   kinds of the first arity arguments, leaves room for the declared number of words and calls fn.
   fn reads only its arguments, keeps no Lisp word past its return, allocates only with the ext_
   allocators below, each new object pointing only to older ones, and returns a value, or 0 after setting ext_error and ext_culprit. Userdata are
   immediates, so the GC never sees them: their memory belongs to the extension */

#ifndef EXT_H
#define EXT_H

#include "ovm.h"

#define TUSER                14
#define EXT_ARGS             3
#define make_ud(tag, n)      ((word)(n) << 16 | make_immediate(tag, TUSER))
#define udp(x, tag)          (((x) & 0xFFFF) == make_immediate(tag, TUSER))
#define ud_payload(x)        ((word)(x) >> 16)
#define UD_MAX               (((word)1 << 48) - 1)

enum { K_ANY, K_FIX, K_LIST, K_UD }; /* K_UD + tag: userdata of that tag */

struct ext {
   const char *name;
   uint arity;
   byte kinds[EXT_ARGS];
   uint room; /* words fn may allocate */
   word (*fn)(const word *args);
   /* if set, more words fn may allocate, computed from the arguments before a collection may move
      them; it may leave C state for the fn of the same call */
   word (*room_of)(const word *args);
};

extern const struct ext exts[];
extern const uint nexts;
extern const char *const ext_tags[]; /* userdata tag → its name in errors */

extern const char *ext_error;
extern word ext_culprit;
extern word ext_collections; /* collections so far: while it stays, no object has moved */

word prim_less(word a, word b);
word ext_cons(word a, word d);
word ext_string(const char *s);
word ext_raw(uint type, word len);  /* a raw object for len bytes, its padding cleared */
word *ext_alloc(word words);        /* uninitialized words; the caller writes the header */
word ext_describe(const word *args);
word ext_fail(const char *error, word culprit);

#endif
