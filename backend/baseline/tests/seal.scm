# The ops of M-YAIR on sealed objects, `ref_sealed` and `ref_unseal`, and those on small integers, which the reader of YAIR in SX doesn't know. While that
# checks the types they are writes to a slot that no object has, or reads for the integers, and are what they were again in the data
(define-library (backend baseline tests seal)
	(import (owl toplevel) (bootstrap sx lang sx) (only (frontend sx text read) rd-text) (only (frontend lisp tests runtime) nats)
		(only (frontend lisp expand read) read-datums) (only (frontend myair expand) strip)
		(only (frontend yair text program) yr-program) (only (frontend yair text check) yk-program))
	(export seal-text with-seals read-with-seals)
	(begin
		(define no-slot (- (expt 2 60) 1))
		# the same for small integers
		(define no-integer (- (expt 2 60) 2))
		# the words of the list U, and X with it
		(define (marked u x)
			(list (list 'let 'seal+slot (list 'const 64 no-slot)) (list 'let 'seal+code (list 'addr u)) '(let seal+list (to-any seal+code))
				(list 'any-write-slot x 'seal+slot 'seal+list)))
		# the item that sets NAME by an op on small integers
		(define (integer name op x)
			(define (part s) (string->symbol (str name "+" s)))
			(define slot (part "slot"))
			(define word (part "word"))
			(define (read n width) (list (list 'let word (list 'any-read-octets n x slot)) (list 'let name (list 'int_trunc width word))))
			(cons (list 'let slot (list 'const 64 no-integer))
				(case op
					((smallint_wrap) (list (list 'let word (list 'int_zext 64 x)) (list 'let (part "none") '(ref_empty)) (list 'let name (list 'any-read-slot (part "none") slot))))
					((smallint_is) (read 8 1))
					(else (read 64 30)))))
		# the items XS for that reader
		(define (known xs)
			(define (of x)
				(cond
					((not (pair? x)) (list x))
					((equal? x '(dialect smallint)) '())
					((and (eq? (car x) 'let) (pair? (caddr x)) (memq (car (caddr x)) '(smallint_wrap smallint_is smallint_value)))
						(integer (cadr x) (car (caddr x)) (cadr (caddr x))))
					((eq? (car x) 'ref_sealed) (append (marked (cadr x) (caddr x)) (list (list 'any-write-slot (caddr x) 'seal+slot (cadddr x)))))
					((eq? (car x) 'ref_unseal) (append (marked (cadr x) (caddr x)) (list (append '(ref_new seal+slot seal+slot) (cdddr x)))))
					(else (list (known x)))))
			(foldr (λ (x r) (append (of x) r)) '() xs))
		# whether T sets a name to the constant N
		(define (const-of? t n)
			(and (pair? t) (eq? (car t) 'oLet) (pair? (caddr t)) (eq? (car (caddr t)) 'oB)
				(let ((c (cadr (caddr t)))) (and (pair? c) (eq? (car c) 'bConst) (= (nat->number (caddr c)) n)))))
		(define (sets? t op) (and (pair? t) (eq? (car t) 'oLet) (or (eq? (caddr t) op) (and (pair? (caddr t)) (eq? (car (caddr t)) op)))))
		# whether T is what `integer` makes: the constant is where the octets or the slot are read
		(define (integer? t)
			(and (const-of? t no-integer)
				(lets ((slot (cadr t)) (word (cadddr t)))
					(or (and (sets? word 'oLoad) (equal? (cadddr (caddr word)) slot))
						(and (sets? word 'oB) (sets? (cadddr word) 'oEmpty) (sets? (cadddr (cadddr word)) 'oGet)
							(equal? (caddr (caddr (cadddr (cadddr word)))) slot))))))
		# its data with `(oSealed LIST X O)`, `(oUnseal X LIST B ARGS B ARGS)`, `(oWrap X)`, `(oSmall X)` and `(oUnwrap X)`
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
				((integer? t)
					(lets ((word (cadddr t)) (op (caddr word)) (next (cadddr word)))
						(if (eq? (car op) 'oLoad)
							(list 'oLet (cadr next) (list (if (= (nat->number (cadr op)) 1) 'oSmall 'oUnwrap) (caddr op)) (with-seals (cadddr next)))
							# behind the empty object
							(let ((get (cadddr next))) (list 'oLet (cadr get) (list 'oWrap (caddr (cadr op))) (with-seals (cadddr get)))))))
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
