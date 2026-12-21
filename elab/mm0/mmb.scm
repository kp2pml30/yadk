# The Name table of an .mmb file (mm0-c/mmb.md, Debugging Index): the names of sorts, terms and
# theorems in order, or a string saying what is wrong

(define-library (mm0 mmb)
	(import (owl toplevel))
	(export mmb-names)
	(begin
		(define (u8 bv i) (bytevector-u8-ref bv i))
		(define (le bv i n)
			(let loop ((k (- n 1)) (v 0))
				(if (< k 0) v (loop (- k 1) (+ (* v 256) (u8 bv (+ i k)))))))

		(define (cstr bv i)
			(let loop ((j i) (out '()))
				(if (eq? (u8 bv j) 0)
					(string->symbol (bytes->string (reverse out)))
					(loop (+ j 1) (cons (u8 bv j) out)))))

		(define name-tag #x656D614E)

		# bytevector -> (SORTS TERMS THEOREMS) | string
		(define (mmb-names bv)
			(let ((n (bytevector-length bv)))
				(define (in? i k) (<= (+ i k) n))
				(cond
					((not (and (in? 0 40) (equal? (bytevector->list (bytevector-copy bv 0 4)) '(77 77 48 66))))
						"not an MMB file")
					(else
						(let* ((sorts (u8 bv 5)) (terms (le bv 8 4)) (thms (le bv 12 4)) (index (le bv 32 8)))
							(if (or (= index 0) (not (in? index 8)))
								"no index"
								(let loop ((k 0) (entries (le bv index 8)))
									(cond
										((= k entries) "no Name table")
										((not (in? (+ index 8 (* 16 k)) 16)) "index out of bounds")
										((= (le bv (+ index 8 (* 16 k)) 4) name-tag)
											(let ((table (le bv (+ index 16 (* 16 k)) 8)))
												(define (names start count)
													(map (lambda (i) (cstr bv (le bv (+ table (* 16 (+ start i)) 8) 8)))
														(iota 0 1 count)))
												(if (not (in? table (* 16 (+ sorts terms thms))))
													"Name table out of bounds"
													(list (names 0 sorts) (names sorts terms) (names (+ sorts terms) thms)))))
										(else (loop (+ k 1) entries))))))))))))
