#| doc
Hashes

BLAKE3 in C (c/hash.c, the reference code). `hash32` writes a hash as 52
lowercase Crockford base32 chars: its 256 bits big-endian, the last char's 4 low
bits zero, no padding.
|#

(define-library (ya hash)

	(export
		blake3       # bytevector | (bytevector ...) → 32-byte bytevector, of the bytes in order
		hash32       # 32-byte bytevector → string
		image-hash)  # → the hash32 of the boot image, which identifies the build

	(import
		(owl core)
		(owl math)
		(owl string)
		(only (owl syscall) error))

	(begin

		# the index of the declared C function, see c/ext.h
		(define (declared name)
			(let loop ((i 1))
				(let ((d (ext 0 i #f #f)))
					(cond
						((not d) (error "no declared function" name))
						((string=? (car d) name) i)
						(else (loop (+ i 1)))))))

		(define (blake3 data)
			(ext (declared "blake3") data #f #f))

		(define (hash32 hash)
			(ext (declared "hash32") hash #f #f))

		(define (image-hash)
			(ext (declared "image-hash") #f #f #f))))
