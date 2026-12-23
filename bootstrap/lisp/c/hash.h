/* BLAKE3 hashes of blobs and of the boot image, as 32 bytes or 52 lowercase Crockford base32 chars */

#ifndef HASH_H
#define HASH_H

#include <stddef.h>

#include "ext.h"

#define HASH_BYTES           32
#define HASH32_CHARS         52 /* ceil(256 / 5) */

/* hash: HASH_BYTES */
void bytes_blake3(const byte *p, size_t len, byte *hash);
/* out: HASH32_CHARS + 1 chars */
void image_hash_init(char *out, const byte *image, size_t len);

word hash_blake3(const word *args);
word hash_hash32(const word *args);
word hash_image(const word *args);

#endif
