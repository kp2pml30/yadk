# Proof terms about tuples, the states and the syntax of machine.mm0. A tuple is a pair, its leaves numerals, names of sets, and
# `(the NAME SET)` for a class with the proof SET that it is a set
(define-library (frontend sx source tac)
	(import (owl toplevel) (frontend sx text terms))
	(export tset tcong meet clashed at-of the inst all* ialds exps own own*)
	(begin
		(define (the? t) (and (pair? t) (eq? (car t) 'the)))
		(define (the name set) (list 'the name set))
		(define (tset t)
			(cond ((number? t) (num-set t)) ((symbol? t) 'xSetS) ((the? t) (caddr t)) (else `(xSetP ,(tset (car t)) ,(tset (cdr t))))))
		# G -> T = T', from the proofs F of it for the names
		(define (tcong t f)
			(cond ((number? t) refl) ((symbol? t) (f t)) ((the? t) (f (cadr t))) (else `(sylc xPairEq ,(tcong (car t) f) ,(tcong (cdr t) f)))))
		# From E: G -> A = B, the list of (NAME . PROOF): that the name of A is what B has there, for one of B the other way
		# around, and `clash` for a proof of anything where they differ
		(define (meet a b e)
			(define (absurd ne e) (list (cons 'clash `(sylc absurd (La1i ,ne) ,e))))
			(cond
				((symbol? a) (list (cons a e)))
				((symbol? b) (list (cons b (sym e))))
				((the? a) (list (cons (cadr a) e)))
				((the? b) (list (cons (cadr b) (sym e))))
				((and (number? a) (number? b)) (if (= a b) '() (absurd (ne a b) e)))
				((number? a) (absurd `(xPairNe ,(tset (car b))) (sym e)))
				((number? b) (absurd `(xPairNe ,(tset (car a))) e))
				(else
					(let ((i `(xInjD ,(tset (car a)) ,(tset (cdr a)) ,(tset (car b)) ,(tset (cdr b)) ,e)))
						(append (meet (car a) (car b) (fst i)) (meet (cdr a) (cdr b) (snd i)))))))
		(define (at-of l) (λ (x) (cdr (assq x l))))
		(define (clashed l) (let ((c (assq 'clash l))) (and c (cdr c))))
		(define (all* names p) (foldr (λ (x p) `(!! aleqd ,x ,p)) p names))
		(define (ialds names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (exps n p) (if (= n 0) p `(exp ,(exps (- n 1) p))))
		# G -> Q from H: G -> A. NAMES P: BODY of P for sets TS in place of the names, with the equations of the names behind G
		(define (inst names ts h body)
			(let ((d (length names)))
				(foldr (λ (nt b) `(!! opsUse ,(car nt) (La1i ,(if (symbol? (cdr nt)) (list '! 'xSetS (cdr nt)) (tset (cdr nt)))) ,b))
					(body (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) (downs d h) names)) (zip cons names ts))))
		# the names of a case without the mark of its bound names
		(define (own x)
			(let ((l (reverse (string->list (symbol->string x))))) (if (eq? (car l) #\1) (string->symbol (list->string (reverse (cdr l)))) x)))
		(define (own* t) (cond ((symbol? t) (own t)) ((number? t) t) (else (cons (own* (car t)) (own* (cdr t))))))))
