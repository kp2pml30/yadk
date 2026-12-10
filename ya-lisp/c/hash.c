/* BLAKE3 (c/blake3, the reference C code, portable only) */

#define BLAKE3_NO_SSE2
#define BLAKE3_NO_SSE41
#define BLAKE3_NO_AVX2
#define BLAKE3_NO_AVX512
#define BLAKE3_USE_NEON 0

#include "blake3/blake3.c"
#include "blake3/blake3_dispatch.c"
#include "blake3/blake3_portable.c"

#include "hash.h"

static char image_hash32[HASH32_CHARS + 1];

static int bvecp(word x) {
   return allocp(x) && (V(x) & (RAWBIT | 63 << TPOS)) == (RAWBIT | TBVEC << TPOS);
}

/* the bits big-endian, 5 per char, the last char's low bits zero */
static void hash32(const byte *hash, char *out) {
   static const char digits[] = "0123456789abcdefghjkmnpqrstvwxyz";
   uint acc = 0, bits = 0;
   for (int i = 0; i < HASH_BYTES; i++) {
      acc = acc << 8 | hash[i];
      for (bits += 8; bits >= 5; bits -= 5)
         *out++ = digits[acc >> (bits - 5) & 31];
   }
   if (bits)
      *out++ = digits[acc << (5 - bits) & 31];
   *out = 0;
}

void image_hash_init(const byte *image, size_t len) {
   blake3_hasher h;
   byte hash[HASH_BYTES];
   blake3_hasher_init(&h);
   blake3_hasher_update(&h, image, len);
   blake3_hasher_finalize(&h, hash, HASH_BYTES);
   hash32(hash, image_hash32);
}

/* bvec | (bvec ...) → the 32-byte BLAKE3 of their bytes in order */
word hash_blake3(const word *args) {
   blake3_hasher h;
   word p, out;
   blake3_hasher_init(&h);
   if (bvecp(args[0]))
      blake3_hasher_update(&h, (byte *)args[0] + W, payl_len(V(args[0])));
   else {
      for (p = args[0]; pairp(p); p = G(p, 2)) {
         if (!bvecp(G(p, 1)))
            return ext_fail("not a bytevector", G(p, 1));
         blake3_hasher_update(&h, (byte *)G(p, 1) + W, payl_len(V(G(p, 1))));
      }
      if (p != INULL)
         return ext_fail("not a bytevector or a list of them", args[0]);
   }
   out = ext_raw(TBVEC, HASH_BYTES);
   blake3_hasher_finalize(&h, (byte *)out + W, HASH_BYTES);
   return out;
}

/* 32-byte bvec → its 52 chars */
word hash_hash32(const word *args) {
   char s[HASH32_CHARS + 1];
   if (!bvecp(args[0]) || payl_len(V(args[0])) != HASH_BYTES)
      return ext_fail("not a 32-byte bytevector", args[0]);
   hash32((byte *)args[0] + W, s);
   return ext_string(s);
}

/* → the hash32 of the boot image's BLAKE3 */
word hash_image(const word *args) {
   (void)args;
   return ext_string(image_hash32);
}
