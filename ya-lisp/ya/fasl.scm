#| doc
Values To Bytes And Back

The format of (owl fasl), extended with logical key/value entries for finite
functions and implemented in C (c/fasl-encode.c, c/fasl-decode.c).
A blob is a list of bytevectors, as `read-file-chunks` gives
and `write-file` takes. Encoding is a function of the value's graph, not of
where it lies in memory, so equal graphs give equal blobs, but for map entries
equal in content whose keys and values are first written there: these go by
key address. Userdata, ports and procedures are refused.

`fasl-format` is the version of these streams, which a cache key holds.

The `-with` pair, for the runtime's compilation cache and hidden from user
code, takes extern roots: an object of the value reachable from them is written
as its number in a canonical walk of the roots, so it decodes to the very
object of the decoding process's roots. Procedures are encoded, and the blob
ends with a hash of the roots' shape, which must match the decoding roots, and
the BLAKE3 of the rest, which decoding checks. Decoded bytecode is not checked:
a blob must come from a trusted place.
|#

(define-library (ya fasl)

	(export
		fasl-encode   # value → (bytevector ...)
		fasl-decode-or # blob default → value or default
		fasl-decode   # (bytevector ...) → value, an error unless it is a whole encoding
		fasl-format   # → fixnum
		fasl-encode-with  # value (root ...) → (bytevector ...) | #false
		fasl-decode-with) # blob (root ...) default → value | default

	(import
		(owl core)
		(owl list)
		(owl math)
		(owl string)
		(owl symbol)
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

		(define (fasl-encode x)
			(ext (declared "fasl-encode") x #f #f))

		# the blob's symbols are interned first, the decoded value then shares them
		(define (fasl-decode blob)
			(let ((names (ext (declared "fasl-symbols") blob #f #f)))
				(ext (declared "fasl-decode") blob (map string->symbol names) #f)))

		(define (fasl-decode-or blob default)
			(let ((names (ext (declared "fasl-symbols-or-false") blob #f #f)))
				(if names (ext (declared "fasl-decode-or") blob (map string->symbol names) default) default)))

		(define (fasl-format)
			(ext (declared "fasl-format") #f #f #f))

		(define (fasl-encode-with x roots)
			(ext (declared "fasl-encode-with") x roots #f))

		(define (fasl-decode-with blob roots default)
			(let ((names (ext (declared "fasl-symbols-with") blob #f #f)))
				(let ((value (and names (ext (declared "fasl-decode-with") blob (map string->symbol names) roots))))
					(if value (car value) default))))))
