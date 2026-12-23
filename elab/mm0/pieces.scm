# A .mm0 file as pieces that end between statements, so that each tool can lex a file of any size: a bytevector, which the
# lexer wants, holds at most 16 MB

(define-library (mm0 pieces)
	(import (owl toplevel) (only (ya sys) read-file-chunks))
	(export mm0-pieces read-mm0-pieces)
	(begin
		# what the lexer is in after octet c, minus after the first - of a comment
		(define (step state c)
			(case state
				((comment) (if (eq? c 10) 'code state))
				((math) (if (eq? c 36) 'code state))
				((str) (if (eq? c 34) 'code state))
				(else
					(cond
						((eq? c 45) (if (eq? state 'minus) 'comment 'minus))
						((eq? c 36) 'math)
						((eq? c 34) 'str)
						(else 'code)))))

		# chunks, the octets of a file, cut after the first `;` between tokens at or past each size octets: a list of 1 or
		# more bytevectors, together the file; or an error when one would have more than limit
		(define (mm0-pieces chunks size limit)
			(define too-long (string-append "a statement of more than " (number->string (- limit size)) " bytes"))
			# parts: those of the piece so far, the last first, of n octets
			(let next ((chunks chunks) (state 'code) (parts '()) (n 0) (out '()))
				(cond
					((> n limit) too-long)
					((null? chunks)
						(reverse (if (and (= n 0) (pair? out)) out (cons (bytevector-concatenate (reverse parts)) out))))
					(else
						(let* ((bv (car chunks)) (end (bytevector-length bv)))
							(let loop ((i 0) (start 0) (state state) (parts parts) (n n) (out out))
								(if (= i end)
									(next (cdr chunks) state (cons (bytevector-copy bv start end) parts) (+ n (- end start)) out)
									(let ((c (bytevector-u8-ref bv i)) (j (+ i 1)))
										(cond
											((not (and (eq? c 59) (eq? state 'code) (>= (+ n (- j start)) size)))
												(loop j start (step state c) parts n out))
											((> (+ n (- j start)) limit) too-long)
											(else
												(loop j j 'code '() 0
													(cons (bytevector-concatenate (reverse (cons (bytevector-copy bv start j) parts))) out))))))))))))

		# the pieces of the file at path, 4 MB or more each but the last; an error; or #false when it cannot be read
		(define (read-mm0-pieces fs path)
			(let ((chunks (read-file-chunks fs path)) (size 4194304))
				(cond
					((not chunks) #false)
					((<= (fold (λ (n bv) (+ n (bytevector-length bv))) 0 chunks) size) (list (bytevector-concatenate chunks)))
					(else (mm0-pieces chunks size bytevector-max-length)))))))
