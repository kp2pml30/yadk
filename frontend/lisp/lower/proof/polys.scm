# Proofs that 2 sums of products of naturals are the same number, by their sorted normal forms.
# A term is an atom, 1 for `ms mz`, (+ A B), (* A B), or (s A) for `ms A`. ATOMS is a list of (NAME . NAT), NAT a proof in the context
(define-library (frontend lisp lower proof polys)
	(import (owl toplevel) (frontend sx baseline proof tac))
	(export poly-nat same-poly)
	(begin
		# #f is the proof of T = T
		(define (tr p q) (cond ((not p) q) ((not q) p) (else `(mEqTrd ,p ,q))))
		(define (cong by p) (if p `(Lsyl ,by ,p) #f))
		(define (both left right p q) (tr (cong left p) (cong right q)))
		(define one '(La1i (ax_mp pZeroNat pSuccNat)))

		(define (poly-nat atoms e)
			(let loop ((e e))
				(cond
					((symbol? e) (let ((a (assq e atoms))) (if a (cdr a) (error "polys: no atom " e))))
					((number? e) one)
					((eq? (car e) 's) `(Lsyl pSuccNat ,(loop (cadr e))))
					(else `(sylc ,(if (eq? (car e) '+) 'pAddNat 'pMulNat) ,(loop (cadr e)) ,(loop (caddr e)))))))
		(define (place atoms name) (let loop ((l atoms) (i 0)) (if (eq? (caar l) name) i (loop (cdr l) (+ i 1)))))

		# a product is a sorted list of the places of its atoms, () is 1; a sum is a list of products, never empty
		(define (nat-at atoms i) (cdr (list-ref atoms i)))
		(define (product-nat as m)
			(cond ((null? m) one) ((null? (cdr m)) (nat-at as (car m))) (else `(sylc pMulNat ,(nat-at as (car m)) ,(product-nat as (cdr m))))))
		(define (sum-nat as s) (if (null? (cdr s)) (product-nat as (car s)) `(sylc pAddNat ,(product-nat as (car s)) ,(sum-nat as (cdr s)))))
		(define (before? a b)
			(cond ((< (length a) (length b)) #t) ((> (length a) (length b)) #f)
				(else (let loop ((a a) (b b)) (cond ((null? a) #t) ((< (car a) (car b)) #t) ((> (car a) (car b)) #f) (else (loop (cdr a) (cdr b))))))))

		# each gives the normal form and the proof that the op on the operands is it
		(define (atom-times as a m)
			(cond
				((null? m) (cons (list a) `(Dmul12 ,(nat-at as a))))
				((<= a (car m)) (cons (cons a m) #f))
				((null? (cdr m)) (cons (list (car m) a) `(Dmulcom ,(nat-at as a) ,(nat-at as (car m)))))
				(else
					(let ((rest (atom-times as a (cdr m))))
						(cons (cons (car m) (car rest))
							(tr `(Dmullass ,(nat-at as a) ,(nat-at as (car m)) ,(product-nat as (cdr m))) (cong 'Tmuleq2 (cdr rest))))))))
		(define (times as m n)
			(cond
				((null? m) (cons n `(Dmul11 ,(product-nat as n))))
				((null? (cdr m)) (atom-times as (car m) n))
				(else
					(let* ((rest (times as (cdr m) n)) (whole (atom-times as (car m) (car rest))))
						(cons (car whole) (tr (tr `(Dmulass ,(nat-at as (car m)) ,(product-nat as (cdr m)) ,(product-nat as n)) (cong 'Tmuleq2 (cdr rest))) (cdr whole)))))))
		(define (product-plus as m s)
			(cond
				((before? m (car s)) (cons (cons m s) #f))
				((null? (cdr s)) (cons (list (car s) m) `(Daddcom ,(product-nat as m) ,(product-nat as (car s)))))
				(else
					(let ((rest (product-plus as m (cdr s))))
						(cons (cons (car s) (car rest))
							(tr `(Daddlass ,(product-nat as m) ,(product-nat as (car s)) ,(sum-nat as (cdr s))) (cong 'Taddeq2 (cdr rest))))))))
		(define (plus as s t)
			(if (null? (cdr s)) (product-plus as (car s) t)
				(let* ((rest (plus as (cdr s) t)) (whole (product-plus as (car s) (car rest))))
					(cons (car whole) (tr (tr `(Daddass ,(product-nat as (car s)) ,(sum-nat as (cdr s)) ,(sum-nat as t)) (cong 'Taddeq2 (cdr rest))) (cdr whole))))))
		(define (product-over as m s)
			(let ((first (times as m (car s))))
				(if (null? (cdr s)) (cons (list (car first)) (cdr first))
					(let* ((rest (product-over as m (cdr s))) (whole (product-plus as (car first) (car rest))))
						(cons (car whole)
							(tr (tr `(Dmuladd ,(product-nat as m) ,(product-nat as (car s)) ,(sum-nat as (cdr s))) (both 'Taddeq1 'Taddeq2 (cdr first) (cdr rest))) (cdr whole)))))))
		(define (over as s t)
			(let ((first (product-over as (car s) t)))
				(if (null? (cdr s)) first
					(let* ((rest (over as (cdr s) t)) (whole (plus as (car first) (car rest))))
						(cons (car whole)
							(tr (tr `(Daddmul ,(product-nat as (car s)) ,(sum-nat as (cdr s)) ,(sum-nat as t)) (both 'Taddeq1 'Taddeq2 (cdr first) (cdr rest))) (cdr whole)))))))
		(define (normal as e)
			(cond
				((symbol? e) (cons (list (list (place as e))) #f))
				((number? e) (cons '(()) #f))
				((eq? (car e) 's)
					(let* ((a (normal as (cadr e))) (whole (plus as (car a) '(()))))
						(cons (car whole) (tr (tr `(opsSym (Dadd12 ,(poly-nat as (cadr e)))) (cong 'Taddeq1 (cdr a))) (cdr whole)))))
				(else
					(let* ((sum (eq? (car e) '+)) (a (normal as (cadr e))) (b (normal as (caddr e))) (whole ((if sum plus over) as (car a) (car b))))
						(cons (car whole) (tr (if sum (both 'Taddeq1 'Taddeq2 (cdr a) (cdr b)) (both 'Tmuleq1 'Tmuleq2 (cdr a) (cdr b))) (cdr whole)))))))

		# A = B
		(define (same-poly atoms a b)
			(let ((x (normal atoms a)) (y (normal atoms b)))
				(if (equal? (car x) (car y)) (or (tr (cdr x) (if (cdr y) `(opsSym ,(cdr y)) #f)) refl)
					(error "polys: not the same " (list a b (car x) (car y))))))
))
