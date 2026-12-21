# SX values in files: 1 datum, numerals (naturals) as `Nat`, checked against a type of a program; and the
# reverse, `Nat`s as numerals, for dumps

(define-library (bootstrap sx-compiler src top value)
	(import (owl toplevel) (owl sexp) (bootstrap sx lang sx))
	(export sx-read-value sx-value-of? sx-show-value)
	(begin
		(define (append-map f l) (foldr (λ (x acc) (append (f x) acc)) '() l))

		(define (nats x)
			(cond
				((and (integer? x) (>= x 0)) (number->nat x))
				((pair? x) (cons (nats (car x)) (nats (cdr x))))
				(else x)))

		# the datum of text S with numerals as `Nat`, or #f unless S holds exactly 1 datum
		(define (sx-read-value s)
			(let ((ds (read-ll s))) (and (pair? ds) (null? (cdr ds)) (nats (car ds)))))

		(define (types-of p) (append-map sx-program-types (append (sx-program-deps p) (list p))))

		(define (subst env t)
			(cond
				((assq t env) => cdr)
				((pair? t) (map (λ (x) (subst env x)) t))
				(else t)))

		# V is a value of type TY of program P (its deps' types included); a `Nat` has no `('B0 'Z)`
		(define (sx-value-of? p ty v)
			(define types (types-of p))
			(let of ((ty ty) (v v))
				(let* ((name (if (pair? ty) (car ty) ty))
						(t (find (λ (t) (eq? (sx-type-name t) name)) types)))
					(and t
						(let* ((env (zip cons (sx-type-params t) (if (pair? ty) (cdr ty) '())))
								(head (if (pair? v) (car v) v))
								(args (if (pair? v) (cdr v) '()))
								(shape (find (λ (s) (eq? (car s) head)) (sx-type-shapes t))))
							(and shape (symbol? head) (list? args) (if (pair? v) (pair? args) (null? (cdr shape)))
								(= (length (cdr shape)) (length args))
								(not (and (eq? name 'Nat) (eq? head 'B0) (eq? (car args) 'Z)))
								(let loop ((as args) (ss (cdr shape)))
									(or (null? as) (and (of (subst env (car ss)) (car as)) (loop (cdr as) (cdr ss)))))))))))

		(define (sx-nat? v) (or (eq? v 'Z) (and (pair? v) (memq (car v) '(B0 B1)) (pair? (cdr v)) (null? (cddr v)))))

		# V as text, its `Nat`s as numerals
		(define (sx-show-value v)
			(let show ((v v))
				(cond
					((sx-nat? v) (nat->number v))
					((pair? v) (map show v))
					(else v))))))
