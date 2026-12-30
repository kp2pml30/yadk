# The ops of M-YAIR on sealed objects, `ref_sealed` and `ref_unseal`, which the reader of YAIR in SX doesn't know. While that checks the types they are
# writes to a slot that no object has, and are what they were again in the data
(define-library (backend baseline tests seal)
	(import (owl toplevel) (bootstrap sx lang sx) (only (frontend sx text read) rd-text) (only (frontend lisp tests runtime) nats)
		(only (frontend lisp expand read) read-datums) (only (frontend myair expand) strip)
		(only (frontend yair text program) yr-program) (only (frontend yair text check) yk-program))
	(export seal-text with-seals read-with-seals)
	(begin
		(define no-slot (- (expt 2 60) 1))
		# the words of the list U, and X with it
		(define (marked u x)
			(list (list 'let 'seal+slot (list 'const 64 no-slot)) (list 'let 'seal+code (list 'addr u)) '(let seal+list (to-any seal+code))
				(list 'any-write-slot x 'seal+slot 'seal+list)))
		# the items XS for that reader
		(define (known xs)
			(define (of x)
				(cond
					((not (pair? x)) (list x))
					((eq? (car x) 'ref_sealed) (append (marked (cadr x) (caddr x)) (list (list 'any-write-slot (caddr x) 'seal+slot (cadddr x)))))
					((eq? (car x) 'ref_unseal) (append (marked (cadr x) (caddr x)) (list (append '(ref_new seal+slot seal+slot) (cdddr x)))))
					(else (list (known x)))))
			(foldr (λ (x r) (append (of x) r)) '() xs))
		# its data with `(oSealed LIST X O)` and `(oUnseal X LIST B ARGS B ARGS)`
		(define (with-seals t)
			(define (slot? t)
				(define (let-of? t op) (and (pair? t) (eq? (car t) 'oLet) (pair? (caddr t)) (eq? (car (caddr t)) op)))
				(and (let-of? t 'oB)
					(let ((c (cadr (caddr t))) (addr (cadddr t)))
						(and (pair? c) (eq? (car c) 'bConst) (= (nat->number (caddr c)) no-slot) (let-of? addr 'oAddr) (let-of? (cadddr addr) 'oToAny)
							(let ((write (cadddr (cadddr addr))))
								(and (pair? write) (eq? (car write) 'oDo) (eq? (car (cadr write)) 'oSet) (equal? (caddr (cadr write)) (cadr t))))))))
			(cond
				((slot? t)
					(lets ((addr (cadddr t)) (u (cadr (caddr addr))) (write (cadddr (cadddr addr))) (x (cadr (cadr write))) (next (caddr write)))
						(if (eq? (car next) 'oNew) (append (list 'oUnseal x u) (cdddr next)) (list 'oDo (list 'oSealed u x (cadddr (cadr next))) (with-seals (caddr next))))))
				((pair? t) (cons (with-seals (car t)) (with-seals (cdr t))))
				(else t)))
		# the TEXT of a program, named NAME, for that reader
		(define (seal-text name text) (bytes->string (foldr (λ (d r) (render d (cons #\newline r))) '() (known (map strip (read-datums name (string->bytes text)))))))
		# the program that TEXT is, named NAME
		(define (read-with-seals name text)
			(let ((d (rd-text (nats (string->bytes (seal-text name text))))))
				(if (eq? d 'None) (error "seal: no text of datums:" name))
				(let ((p (yr-program (cadr d))))
					(if (not (eq? (car p) 'yIs)) (error "seal: no program:" p))
					(let ((c (yk-program (cadr p)))) (if (not (eq? c 'ykOk)) (error "seal: a type:" c)))
					(with-seals (cadr p)))))))
