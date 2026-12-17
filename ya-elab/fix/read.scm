# What is wrong with a source that does not load: where it cannot be read, and where its parentheses
# and its indentation part, which is mostly nearer to the parenthesis that is missing or too much

(define-library (fix read)
	(import (owl toplevel) (only (core text) msg) (fix cst))
	(export
		read-problem      # path bytevector → text | #false, when it reads
		encoding-problem  # path cst → text | #false, when its forms are UTF-8
		layout-problem)   # path bytevector → text | #false
	(begin
		(define (text-of bv start end) (or (bytes->string (bytevector->list (bytevector-copy bv start end))) "(not UTF-8)"))

		# the start of the form at offset, as far as its line goes
		(define (head bv offset)
			(let ((n (bytevector-length bv)))
				(let loop ((i offset))
					(if (or (= i n) (memq (bytevector-u8-ref bv i) '(10 13)) (and (>= (- i offset) 60) (eq? (bytevector-u8-ref bv i) 32)))
						(text-of bv offset i)
						(loop (+ i 1))))))

		# (START LINE COLUMN) of each token that is no trivia and whether it is the first of its line:
		# ((TOKEN LINE COLUMN FIRST) ...), columns in runes from 1
		(define (placed bv tokens)
			(let loop ((ts tokens) (line 1) (column 1) (first #t) (out '()))
				(if (null? ts)
					(reverse out)
					(lets ((t (car ts))
							(trivia (memq (token-kind t) '(space comment block-comment)))
							(l c
								(let walk ((i (token-start t)) (l line) (c column))
									(if (= i (token-end t))
										(values l c)
										(let ((b (bytevector-u8-ref bv i)))
											(cond
												((eq? b 10) (walk (+ i 1) (+ l 1) 1))
												((eq? (band b #xc0) #x80) (walk (+ i 1) l c))
												(else (walk (+ i 1) l (+ c 1)))))))))
						(loop (cdr ts) l c (and trivia (or first (> l line)))
							(if trivia out (cons (list t line column first) out)))))))

		# A frame is (START LINE COLUMN FIRST LAST) of a form open, LAST the (LINE COLUMN END-LINE) of the
		# last form in it that was the first of its line
		(define (layout-problem path bv)
			(define (at line column) (msg line ":" column))
			(let loop ((ts (placed bv (scan-tokens bv))) (stack (list (list 0 0 0 #f #f))))
				(if (null? ts)
					#f
					(lets ((x (car ts)) (t (car x)) (line (cadr x)) (column (caddr x)) (first (cadddr x)) (top (car stack)))
						(define late (and first (not (eq? (token-kind t) 'close)) (find (λ (f) (and (list-ref f 3) (>= (caddr f) column))) (reverse stack))))
						(define last (and first (not (eq? (token-kind t) 'close)) (list-ref top 4)))
						(cond
							(late
								(msg path ":" (at (cadr late) (caddr late)) ": by the indentation of line " line ", this form lacks a ): " (head bv (car late))))
							((and last (< (cadr last) column))
								(msg path ":" (at line column) ": by its indentation this is in the form that starts in line " (car last)
									", where line " (caddr last) " has a ) too many: " (head bv (token-start t))))
							((memq (token-kind t) '(open vector-open bytevector-open))
								(loop (cdr ts) (cons (list (token-start t) line column first #f) stack)))
							((not (eq? (token-kind t) 'close)) (loop (cdr ts) stack))
							((null? (cdr stack)) #f)
							(else
								(lets ((below (cadr stack)))
									(loop (cdr ts)
										(cons (append (take below 4) (list (if (list-ref top 3) (list (cadr top) (caddr top) line) (list-ref below 4)))) (cddr stack))))))))))

		(define (encoding-problem path c)
			(define (bad? start end) (not (bytes->string (bytevector->list (bytevector-copy (cst-bytes c) start end)))))
			(let ((form (find (λ (x) (bad? (node-start x) (node-end x))) (node-children (cst-root c)))))
				(and form
					(lets ((t (find (λ (t) (and (>= (token-start t) (node-start form)) (bad? (token-start t) (token-end t)))) (cst-tokens c)))
							# the first end that takes in a byte that is wrong, of whole runes
							(start
								(let loop ((i (token-start t)))
									(let ((n (find (λ (n) (and (<= (+ i n) (token-end t)) (not (bad? i (+ i n))))) '(1 2 3 4))))
										(if n (loop (+ i n)) i))))
							(line column (line-column (cst-bytes c) start)))
						(msg path ":" line ":" column ": error[read]: a byte that is not UTF-8, inside a form")))))

		(define (read-problem path bv)
			(let ((c (read-cst bv)))
				(cond
					((and (> (bytevector-length bv) 2) (equal? (bytevector->list (bytevector-copy bv 0 3)) '(#xef #xbb #xbf)))
						(msg path ":1:1: error[read]: a byte order mark, which is no part of a source"))
					((cst-error? c)
						(lets ((text (cst-error-message c)) (tokens (scan-tokens bv)) (end (if (null? tokens) 0 (token-end (last tokens #f))))
								(lexical (< end (bytevector-length bv))) (at (cst-error-offset c))
								(start
									(cond
										(lexical end)
										# the reader is past the ( that it finds open
										((and (equal? text "an unclosed (") (> at 0) (eq? (bytevector-u8-ref bv (- at 1)) 40)) (- at 1))
										(else at)))
								(line column (line-column bv start))
								(layout (layout-problem path bv)))
							(msg path ":" line ":" column ": error[read]: "
								(if (and lexical (member text '("Unterminated" "end of input"))) "an unclosed string or symbol" text) ": " (head bv start)
								(if layout (msg "\n" layout) ""))))
					(else #f))))))
