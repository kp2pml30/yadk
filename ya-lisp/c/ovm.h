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
#define NR                   98 /* registers, see n-registers in owl/eval/register.scm */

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
#define is_type(x, t)        (((x) & (63 << TPOS | 2)) == ((t) << TPOS | 2))
#define fixnump(x)           (((x) & 255) == 2) /* nonnegative fixnum */
#define fixp(x)              (((x) & 127) == 2) /* fixnum of either sign */
#define bytep(x)             (((x) & 0xFFFF00FF) == 2)
#define F(v)                 make_immediate(v, TNUM)
#define BOOL(c)              ((c) ? ITRUE : IFALSE)

#define TNUM                 0
#define TPAIR                1
#define TTUPLE               2
#define TSTRING              3
#define TPORT                12
#define TCONST               13
#define TBYTECODE            16 /* privileged code */
#define TPROC                17
#define TCLOS                18
#define TBVEC                19
#define TUSERCODE            20 /* code compiled from user programs */
#define TNUMN                32

#define PAIRHDR              make_header(3, TPAIR)
#define pairp(ob)            (allocp(ob) && V(ob) == PAIRHDR)
#define INULL                make_immediate(0, TCONST)
#define IFALSE               make_immediate(1, TCONST)
#define ITRUE                make_immediate(2, TCONST)
#define IEOF                 make_immediate(4, TCONST)
#define IHALT                make_immediate(5, TCONST)

#endif
