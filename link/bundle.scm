# A lib is 1 file: an MMB whose index has the parts "MM0 ", the statements that the MMB proves, and "YAIR", the program. An entry
# of the index has a tag of 4 octets, the length of the part in 4 and its position in 8. Checkers skip tags that they don't know

(define-library (link bundle)
	(import (owl toplevel))
	(export bundle-pack bundle-part)
	(begin
		(define (le bv i n)
			(let loop ((k (- n 1)) (v 0))
				(if (< k 0) v (loop (- k 1) (+ (* v 256) (bytevector-u8-ref bv (+ i k)))))))
		(define (padding n) (modulo (- 0 n) 8))
		(define (zeros n) (make-bytevector n 0))

		# the entries of the index as (TAG FIELD POSITION), or a string that says what is wrong
		(define (entries bv)
			(let ((n (bytevector-length bv)))
				(if (not (and (>= n 40) (equal? (bytevector-copy bv 0 5) (bytevector 77 77 48 66 1))))
					"not an MMB of version 1"
					(let ((at (le bv 32 8)))
						(cond
							((= at 0) '())
							((not (and (>= at 40) (= (modulo at 8) 0) (<= (+ at 8) n))) "the index is out of bounds")
							((> (le bv at 8) (quotient (- n (+ at 8)) 16)) "the index is out of bounds")
							(else
								(let loop ((k (le bv at 8)) (i (+ at 8)) (tags '()) (out '()))
									(if (= k 0) (reverse out)
										(let ((tag (le bv i 4)))
											(if (memv tag tags) "a tag is in the index twice"
												(loop (- k 1) (+ i 16) (cons tag tags)
													(cons (list (bytevector-copy bv i (+ i 4)) (le bv (+ i 4) 4) (le bv (+ i 8) 8)) out))))))))))))

		(define (entry-of es tag) (find (λ (e) (equal? (car e) tag)) es))

		# the part with the tag, a string of 4 characters, or a string that says what is wrong
		(define (bundle-part bv tag)
			(let ((es (entries bv)))
				(if (string? es) es
					(let ((e (entry-of es (string->utf8 tag))))
						(cond
							((not e) (string-append "no part " tag))
							((not (and (>= (caddr e) 40) (<= (+ (caddr e) (cadr e)) (bytevector-length bv)))) (string-append tag " is out of bounds"))
							(else (bytevector-copy bv (caddr e) (+ (caddr e) (cadr e)))))))))

		(define (entry e)
			(bytevector-append (car e) (bytevector-uint-le (cadr e) 4) (bytevector-uint-le (caddr e) 8)))

		# the MMB bv with the parts ((TAG . BYTEVECTOR) ...), as a list of bytevectors, or a string that says what is wrong
		(define (bundle-pack bv parts)
			(let ((es (entries bv)))
				(cond
					((string? es) es)
					((any (λ (p) (entry-of es (string->utf8 (car p)))) parts) "it has such a part already")
					((any (λ (p) (>= (bytevector-length (cdr p)) (<< 1 32))) parts) "a part of 4 GiB or more")
					(else
						(let loop ((ps parts) (at (bytevector-length bv)) (es (reverse es)) (out '()))
							(let ((k (padding at)))
								(if (null? ps)
									(cons (bytevector-copy bv 0 32)
										(cons (bytevector-uint-le (+ at k) 8)
											(cons (bytevector-copy bv 40 (bytevector-length bv))
												(append (reverse out)
													(cons (zeros k) (cons (bytevector-uint-le (length es) 8) (map entry (reverse es))))))))
									(let ((data (cdar ps)) (at (+ at k)))
										(loop (cdr ps) (+ at (bytevector-length data))
											(cons (list (string->utf8 (caar ps)) (bytevector-length data) at) es)
											(cons data (cons (zeros k) out)))))))))))))
