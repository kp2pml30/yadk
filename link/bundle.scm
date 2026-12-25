# A lib is 1 file: an MMB whose index has the parts "MM0 ", the statements that the MMB proves, and "YAIR", the program. An entry
# of the index has a tag of 4 octets, the length of the part in 4 and its position in 8. Checkers skip tags that they don't know.
# Files are as read-file-chunks gives them, so they may be longer than a bytevector

(define-library (link bundle)
	(import (owl toplevel))
	(export bundle-pack bundle-part)
	(begin
		(define part-tags (map string->utf8 '("MM0 " "YAIR")))
		(define most-entries 64)
		(define index-out "the index is out of bounds")

		(define (size chunks) (fold (λ (n c) (+ n (bytevector-length c))) 0 chunks))
		(define (align n) (+ n (modulo (- 0 n) 8)))
		(define (zeros n) (make-bytevector n 0))

		# the octets from i up to j, as chunks
		(define (slice chunks i j)
			(let loop ((cs chunks) (at 0) (out '()))
				(if (or (null? cs) (>= at j)) (reverse out)
					(lets ((end (+ at (bytevector-length (car cs)))) (a (max i at)) (b (min j end)))
						(loop (cdr cs) end (if (< a b) (cons (bytevector-copy (car cs) (- a at) (- b at)) out) out))))))
		(define (octets chunks i n) (bytevector-concatenate (slice chunks i (+ i n))))
		(define (le chunks i n)
			(let ((bv (octets chunks i n)))
				(let loop ((k (- n 1)) (v 0))
					(if (< k 0) v (loop (- k 1) (+ (* v 256) (bytevector-u8-ref bv k)))))))

		(define (entry-of es tag) (find (λ (e) (equal? (car e) tag)) es))
		(define (end-of e) (+ (caddr e) (cadr e)))

		# what is wrong with where the parts are, or #false: each is aligned, behind the start of the proofs and before the index
		(define (misplaced es proof index)
			(let ((ps (filter (λ (e) e) (map (λ (tag) (entry-of es tag)) part-tags))))
				(cond
					((any (λ (e) (not (and (> (caddr e) proof) (= (modulo (caddr e) 8) 0) (<= (end-of e) index)))) ps) "a part is out of bounds")
					((and (= (length ps) 2) (> (end-of (car ps)) (caddr (cadr ps))) (> (end-of (cadr ps)) (caddr (car ps)))) "the parts overlap")
					(else #false))))

		# the entries of the index as (TAG FIELD POSITION), or a string that says what is wrong
		(define (entries file)
			(let ((n (size file)))
				(if (not (and (>= n 40) (equal? (octets file 0 5) (bytevector 77 77 48 66 1))))
					"not an MMB of version 1"
					(let ((at (le file 32 8)))
						(cond
							((= at 0) '())
							((not (and (>= at 40) (= (modulo at 8) 0) (<= (+ at 8) n))) index-out)
							((> (le file at 8) (quotient (- n (+ at 8)) 16)) index-out)
							((> (le file at 8) most-entries) "too many entries in the index")
							(else
								(let loop ((k (le file at 8)) (i (+ at 8)) (out '()))
									(if (= k 0)
										(let ((es (reverse out))) (or (misplaced es (le file 24 4) at) es))
										(let ((tag (octets file i 4)))
											(if (entry-of out tag) "a tag is in the index twice"
												(loop (- k 1) (+ i 16) (cons (list tag (le file (+ i 4) 4) (le file (+ i 8) 8)) out))))))))))))

		# the part with the tag, a string of 4 characters, as chunks, or a string that says what is wrong
		(define (bundle-part file tag)
			(let ((es (entries file)))
				(if (string? es) es
					(let ((e (entry-of es (string->utf8 tag))))
						(if e (slice file (caddr e) (end-of e)) (string-append "no part " tag))))))

		(define (entry e)
			(bytevector-append (car e) (bytevector-uint-le (cadr e) 4) (bytevector-uint-le (caddr e) 8)))

		# the MMB with the parts ((TAG . CHUNKS) ...), as chunks, or a string that says what is wrong
		(define (bundle-pack file parts)
			(let ((es (entries file)) (n (size file)))
				(cond
					((string? es) es)
					((any (λ (p) (entry-of es (string->utf8 (car p)))) parts) "it has such a part already")
					((any (λ (p) (>= (size (cdr p)) (<< 1 32))) parts) "a part of 4 GiB or more")
					((> (+ (length es) (length parts)) most-entries) "too many entries in the index")
					(else
						(let loop ((ps parts) (at n) (es (reverse es)) (out '()))
							(let ((next (align at)))
								(if (null? ps)
									(append (slice file 0 32) (list (bytevector-uint-le next 8)) (slice file 40 n) (foldr append '() (reverse out))
										(list (zeros (- next at)) (bytevector-uint-le (length es) 8)) (map entry (reverse es)))
									(let ((len (size (cdar ps))))
										(loop (cdr ps) (+ next len) (cons (list (string->utf8 (caar ps)) len next) es)
											(cons (cons (zeros (- next at)) (cdar ps)) out))))))))))))
