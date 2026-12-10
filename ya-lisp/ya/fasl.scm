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

`fasl-table` and the `-with` pair, for the runtime's compilation cache and
hidden from user code, work with extern tables. A table numbers the objects of a
root in a canonical walk, but those of the tables it is made on, and holds the
walk's shape, or with a pin, a hash of what fixes the root, the hash of the pin
and the count. An object of an encoded value that is in a table is written as
its table and number, so it decodes to the very object of the decoding process's
table. Procedures are encoded, and the blob ends with a hash of the tables'
shapes, which must match the decoding tables, and the BLAKE3 of the rest, which
decoding checks. Decoded bytecode is not checked: a blob must come from a
trusted place.
|#

(define-library (ya fasl)

	(export
		fasl-encode   # value → (bytevector ...)
		fasl-decode-or # blob default → value or default
		fasl-decode   # (bytevector ...) → value, an error unless it is a whole encoding
		fasl-format   # → fixnum
		fasl-table    # root (table ...) 32-byte-pin|#false → table | #false, when the walk is not canonical
		fasl-encode-with  # value (table ...) → (bytevector ...) | #false
		fasl-decode-with) # blob (table ...) default → value | default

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

		(define (fasl-table root tables pin)
			(ext (declared "fasl-table") root tables pin))

		(define (fasl-encode-with x tables)
			(ext (declared "fasl-encode-with") x tables #f))

		(define (fasl-decode-with blob tables default)
			(let ((names (ext (declared "fasl-symbols-with") blob #f #f)))
				(let ((value (and names (ext (declared "fasl-decode-with") blob (map string->symbol names) tables))))
					(if value (car value) default))))))
