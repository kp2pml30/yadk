#ifndef OVM_H
#define OVM_H

#include <stdint.h>

typedef unsigned int uint;
typedef uint8_t byte;
typedef uintptr_t word; /* heap cell */
typedef uint32_t hval;  /* immediate value, wrapping at its 24 bits */

/* A word is an immediate when bit 1 is set, else a pointer. An object starts with a header word:
   [size in words, from SPOS][fraction of a raw size | RAWBIT | 3 bits | type at TPOS | 1 0].
   Immediates are [value, from IPOS][type at TPOS | 1 0]. */

#define W                    ((uint)sizeof(word))
#define IPOS                 8  /* offset of the immediate value */
#define TPOS                 2  /* offset of the type */
#define SPOS                 16 /* offset of the size in words in a header */
#define FPOS                 (SPOS - 3) /* offset of the size in bytes in a raw header */
#define RAWBIT               2048 /* raw objects hold bytes, not words */
#define FBITS                24
#define FMAX                 ((1 << FBITS) - 1) /* greatest fixnum */
#define MAXOBJ               FMAX /* max words in an object, header included, so sizes are fixnums */
#define MAXPAYL              FMAX /* max bytes in a raw object */
/* registers: an operand is a byte and a call's 255 arguments start at R3, so no bytecode reaches past them */
#define NR                   259
/* fewer would let compiled code write past the registers; tests catch that only by chance */
_Static_assert(NR >= 3 + 255 + 1, "a register for every byte operand and every argument of a call");

#define V(ob)                (*(word *)(ob))
#define G(ob, n)             (((word *)(ob))[n])
#define make_immediate(v, t) ((hval)(v) << IPOS | (t) << TPOS | 2)
#define make_header(size, t) ((word)(size) << SPOS | (t) << TPOS | 2)
#define immval(x)            ((hval)(x) >> IPOS)
#define objsize(hdr)         ((word)(hdr) >> SPOS)
#define payl_len(hdr)        (((word)(hdr) >> FPOS) - W - (W - 1))
#define immediatep(x)        ((word)(x) & 2)
#define allocp(x)            (!immediatep(x))
#define rawp(hdr)            ((hdr) & RAWBIT)
#define HDRINFO              4095 /* a header without its sizes */
#define is_type(x, t)        (((x) & (63 << TPOS | 2)) == ((t) << TPOS | 2))
#define fixnump(x)           (((x) & 255) == 2) /* nonnegative fixnum */
#define bytep(x)             (((x) & 0xFFFF00FF) == 2)
#define F(v)                 make_immediate(v, TNUM)
#define BOOL(c)              ((c) ? ITRUE : IFALSE)

#define TNUM                 0
#define TPAIR                1
#define TTUPLE               2
#define TSTRING              3
#define TPORT                12
#define TCONST               13
#define TBYTECODE            16
#define TPROC                17
#define TCLOS                18
#define TBVEC                19
#define TSTRINGWIDE          22
#define TINTPOS              40
#define TFFB                 24 /* a black node of an ff, see (owl ff) */
#define TFFR                 25 /* a red one */

#define PAIRHDR              make_header(3, TPAIR)
#define pairp(ob)            (allocp(ob) && V(ob) == PAIRHDR)
#define INULL                make_immediate(0, TCONST)
#define IFALSE               make_immediate(1, TCONST)
#define ITRUE                make_immediate(2, TCONST)
#define IHALT                make_immediate(5, TCONST)

#endif
