#| doc
Values To Bytes And Back

The format of (owl fasl), extended with logical key/value entries for finite
functions and implemented in C (c/fasl-encode.c, c/fasl-decode.c).
A blob is a list of bytevectors, as `read-file-chunks` gives
and `write-file` takes. Encoding is a function of the value's graph, not of
where it lies in memory, so equal graphs give equal blobs. Userdata, ports and
procedures are refused.
|#

(define-library (ya fasl)

	(export
		fasl-encode   # value → (bytevector ...)
		fasl-decode-or # blob default → value or default
		fasl-decode)  # (bytevector ...) → value, an error unless it is a whole encoding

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
				(if names (ext (declared "fasl-decode-or") blob (map string->symbol names) default) default)))))
