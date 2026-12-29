# `(by poly)` proves `G -> S = T` over the naturals where S and T are the same polynomial: sums and products are multiplied
# out, `ms` and numerals count, any other term is an atom. That an atom is a natural is a fact, `pNat A`, `finiteNat a` or
# `A ∈ nat`, a conjunct of G or a hypothesis. It uses no equality among the facts; `lia` does, for linear goals.
# Both sides become the same sum of `numeral * product of atoms`, equal products merged; the cost is that of these sums
(define-library (logic word polynomial)
	(import (owl toplevel)
		(core file)
		(only (logic algebra tactic) form? facts-of)
		(only (logic word lia) lia-lit lia-nat lia-add lia-mul)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (logic nat algebra) F) logic/nat/algebra:)
		(prefix (only (logic algebra tactic) F) logic/algebra/tactic:))
	(export F)
	(begin
		(define F (unit "logic/word/polynomial"))
		(import-unit F logic/word/lia:F)
		(import-unit F logic/nat/algebra:F)
		(import-unit F logic/algebra/tactic:F)
		(define refl '(La1i mEqId))
		(theorem F po_one () #"pNat (ms mz)" '(ax_mp pZeroNat pSuccNat))
		(theorem F po_add ((G wff) (A B X Y class) (a #"G → A = X") (b #"G → B = Y")) #"G → pAdd A B = pAdd X Y" '(sylc pAddEq a b))
		(theorem F po_mul ((G wff) (A B X Y class) (a #"G → A = X") (b #"G → B = Y")) #"G → pMul A B = pMul X Y" '(sylc pMulEq a b))
		# The sum of 1 product, of an atom and of a numeral
		(theorem F po_mono ((G wff) (M class) (m #"G → pNat M")) #"G → M = pAdd (pMul (Tb1 mz) M) mz"
			'(opsSym (mEqTrd (Dadd02 (sylc pMulNat (La1i (gd1 pZeroNat)) m)) (mEqTrd (Lsyl Tmuleq1 Db10) (Dmul11 m)))))
		(theorem F po_atom ((G wff) (A class) (a #"G → pNat A")) #"G → A = pAdd (pMul (Tb1 mz) (pMul A (ms mz))) mz"
			'(mEqTrd (opsSym (Dmul12 a)) (po_mono (sylc pMulNat a (La1i po_one)))))
		(theorem F po_lit ((G wff) (A C class) (c #"G → pNat C") (e #"G → A = C")) #"G → A = pAdd (pMul C (ms mz)) mz"
			'(mEqTrd e (opsSym (mEqTrd (Dadd02 (sylc pMulNat c (La1i po_one))) (Dmul12 c)))))
		(theorem F po_suc ((G wff) (A X class) (a #"G → pNat A") (e #"G → A = X")) #"G → ms A = pAdd X (pAdd (pMul (Tb1 mz) (ms mz)) mz)"
			'(mEqTrd (opsSym (Dadd12 a)) (po_add e (po_mono (La1i po_one)))))
		# Merging 2 sums, or 2 products of atoms, by the first operands
		(theorem F po_less ((G wff) (A P Q R class) (a #"G → pNat A") (p #"G → pNat P") (q #"G → pNat Q") (e #"G → pAdd P Q = R"))
			#"G → pAdd (pAdd A P) Q = pAdd A R" `(mEqTrd (Daddass a p q) (po_add ,refl e)))
		(theorem F po_more ((G wff) (A P Q R class) (p #"G → pNat P") (a #"G → pNat A") (q #"G → pNat Q") (e #"G → pAdd P Q = R"))
			#"G → pAdd P (pAdd A Q) = pAdd A R" `(mEqTrd (Daddlass p a q) (po_add ,refl e)))
		(theorem F po_same
			((G wff) (C D S M P Q R class) (c #"G → pNat C") (d #"G → pNat D") (m #"G → pNat M") (p #"G → pNat P") (q #"G → pNat Q")
				(s #"G → pAdd C D = S") (e #"G → pAdd P Q = R"))
			#"G → pAdd (pAdd (pMul C M) P) (pAdd (pMul D M) Q) = pAdd (pMul S M) R"
			'(mEqTrd (Dadd4 (sylc pMulNat c m) p (sylc pMulNat d m) q) (po_add (mEqTrd (opsSym (Daddmul c d m)) (Lsyl Tmuleq1 s)) e)))
		(theorem F po_first ((G wff) (A P Q R class) (a #"G → pNat A") (p #"G → pNat P") (q #"G → pNat Q") (e #"G → pMul P Q = R"))
			#"G → pMul (pMul A P) Q = pMul A R" `(mEqTrd (Dmulass a p q) (po_mul ,refl e)))
		(theorem F po_later ((G wff) (A P Q R class) (p #"G → pNat P") (a #"G → pNat A") (q #"G → pNat Q") (e #"G → pMul P Q = R"))
			#"G → pMul P (pMul A Q) = pMul A R" `(mEqTrd (Dmullass p a q) (po_mul ,refl e)))
		# 1 summand times a sum, and a sum times a sum
		(theorem F po_scale
			((G wff) (C M D N Q S O R class) (c #"G → pNat C") (m #"G → pNat M") (d #"G → pNat D") (n #"G → pNat N") (q #"G → pNat Q")
				(s #"G → pMul C D = S") (o #"G → pMul M N = O") (r #"G → pMul (pMul C M) Q = R"))
			#"G → pMul (pMul C M) (pAdd (pMul D N) Q) = pAdd (pMul S O) R"
			'(mEqTrd (Dmuladd (sylc pMulNat c m) (sylc pMulNat d n) q) (po_add
				(mEqTrd (Dmulass c m (sylc pMulNat d n)) (mEqTrd (Lsyl Tmuleq2 (Dmullass m d n))
					(mEqTrd (opsSym (Dmulass c d (sylc pMulNat m n))) (po_mul s o)))) r)))
		(theorem F po_product
			((G wff) (A P Q X Y R class) (a #"G → pNat A") (p #"G → pNat P") (q #"G → pNat Q")
				(x #"G → pMul A Q = X") (y #"G → pMul P Q = Y") (r #"G → pAdd X Y = R"))
			#"G → pMul (pAdd A P) Q = R" '(mEqTrd (Daddmul a p q) (mEqTrd (po_add x y) r)))

		(define one '(ms (mz)))
		# ms of the literal N is the one of N + 1
		(define (suc n)
			(cond
				((= n 0) '(Teqcom Tb10))
				((even? n) `(Tsucb0 ,(lia-nat (quotient n 2))))
				(else `(Teqtr (Tsucb1 ,(lia-nat (quotient n 2))) (Tb0eq ,(suc (quotient n 2)))))))
		# (N . PROOF) that E is the literal N, or #false
		(define (numeral e)
			(define (value e)
				(cond
					((equal? e '(mz)) 0)
					((form? e 'Tb0) (let ((n (value (cadr e)))) (and n (* 2 n))))
					((form? e 'Tb1) (let ((n (value (cadr e)))) (and n (+ 1 (* 2 n)))))
					(else #f)))
			(if (form? e 'ms)
				(let ((r (numeral (cadr e)))) (and r (cons (+ (car r) 1) `(Teqtr (Tsuceq ,(cdr r)) ,(suc (car r))))))
				(let ((n (value e))) (and n (equal? e (lia-lit n)) (cons n 'mEqId)))))
		(define (atoms e)
			(cond
				((numeral e) '())
				((or (form? e 'ms) (form? e 'pAdd) (form? e 'pMul)) (foldr append '() (map atoms (cdr e))))
				(else (list e))))
		(define (unique xs) (foldr (λ (x rest) (if (member x rest) rest (cons x rest))) '() xs))

		# A product is the sorted list of the indices of its atoms; a polynomial the list of its (NUMBER . PRODUCT) by `before?`
		(define (before? a b)
			(cond ((null? a) #f) ((null? b) #t) ((= (car a) (car b)) (before? (cdr a) (cdr b))) (else (< (car a) (car b)))))
		# ATOMS is a list of (ATOM . PROOF) that it is a natural; (POLYNOMIAL . PROOF) that E = its sum
		(define (expand atoms e)
			(define (product m) (if (null? m) one (list 'pMul (car (list-ref atoms (car m))) (product (cdr m)))))
			(define (lit n) `(La1i ,(lia-nat n)))
			(define (nat-atom i) (cdr (list-ref atoms i)))
			(define (nat-product m) (if (null? m) '(La1i po_one) `(sylc pMulNat ,(nat-atom (car m)) ,(nat-product (cdr m)))))
			(define (nat-1 s) `(sylc pMulNat ,(lit (car s)) ,(nat-product (cdr s))))
			(define (nat p) (if (null? p) '(La1i pZeroNat) `(sylc pAddNat ,(nat-1 (car p)) ,(nat (cdr p)))))
			(define (add p q)
				(cond
					((null? p) (cons q `(Dadd01 ,(nat q))))
					((null? q) (cons p `(Dadd02 ,(nat p))))
					((equal? (cdar p) (cdar q))
						(let ((r (add (cdr p) (cdr q))) (c (caar p)) (d (caar q)))
							(cons (cons (cons (+ c d) (cdar p)) (car r))
								`(po_same ,(lit c) ,(lit d) ,(nat-product (cdar p)) ,(nat (cdr p)) ,(nat (cdr q)) (La1i ,(lia-add c d)) ,(cdr r)))))
					((before? (cdar p) (cdar q))
						(let ((r (add (cdr p) q)))
							(cons (cons (car p) (car r)) `(po_less ,(nat-1 (car p)) ,(nat (cdr p)) ,(nat q) ,(cdr r)))))
					(else
						(let ((r (add p (cdr q))))
							(cons (cons (car q) (car r)) `(po_more ,(nat p) ,(nat-1 (car q)) ,(nat (cdr q)) ,(cdr r)))))))
			(define (times m n)
				(cond
					((null? m) (cons n `(Dmul11 ,(nat-product n))))
					((null? n) (cons m `(Dmul12 ,(nat-product m))))
					((<= (car m) (car n))
						(let ((r (times (cdr m) n)))
							(cons (cons (car m) (car r)) `(po_first ,(nat-atom (car m)) ,(nat-product (cdr m)) ,(nat-product n) ,(cdr r)))))
					(else
						(let ((r (times m (cdr n))))
							(cons (cons (car n) (car r)) `(po_later ,(nat-product m) ,(nat-atom (car n)) ,(nat-product (cdr n)) ,(cdr r)))))))
			(define (scale s q)
				(if (null? q) (cons '() `(Dmul02 ,(nat-1 s)))
					(lets ((r (scale s (cdr q))) (o (times (cdr s) (cdar q))) (c (car s)) (d (caar q)))
						(cons (cons (cons (* c d) (car o)) (car r))
							`(po_scale ,(lit c) ,(nat-product (cdr s)) ,(lit d) ,(nat-product (cdar q)) ,(nat (cdr q)) (La1i ,(lia-mul c d)) ,(cdr o) ,(cdr r))))))
			(define (mul p q)
				(if (null? p) (cons '() `(Dmul01 ,(nat q)))
					(lets ((x (scale (car p) q)) (y (mul (cdr p) q)) (r (add (car x) (car y))))
						(cons (car r) `(po_product ,(nat-1 (car p)) ,(nat (cdr p)) ,(nat q) ,(cdr x) ,(cdr y) ,(cdr r))))))
			# that a sum, product or successor of the term is a natural
			(define (nat-of e)
				(cond
					((assoc e atoms) => cdr)
					((equal? e '(mz)) '(La1i pZeroNat))
					((form? e 'ms) `(Lsyl pSuccNat ,(nat-of (cadr e))))
					((form? e 'pAdd) `(sylc pAddNat ,(nat-of (cadr e)) ,(nat-of (caddr e))))
					((form? e 'pMul) `(sylc pMulNat ,(nat-of (cadr e)) ,(nat-of (caddr e))))
					(else (lit (car (numeral e))))))
			(define (index e) (let loop ((xs atoms) (i 0)) (if (equal? (caar xs) e) i (loop (cdr xs) (+ i 1)))))
			(let go ((e e))
				(cond
					((numeral e) =>
						(λ (r)
							(if (= (car r) 0) (cons '() `(La1i ,(cdr r)))
								(cons (list (cons (car r) '())) `(po_lit ,(lit (car r)) (La1i ,(cdr r)))))))
					((form? e 'ms)
						(lets ((a (go (cadr e))) (r (add (car a) '((1)))))
							(cons (car r) `(mEqTrd (po_suc ,(nat-of (cadr e)) ,(cdr a)) ,(cdr r)))))
					((form? e 'pAdd)
						(lets ((a (go (cadr e))) (b (go (caddr e))) (r (add (car a) (car b))))
							(cons (car r) `(mEqTrd (po_add ,(cdr a) ,(cdr b)) ,(cdr r)))))
					((form? e 'pMul)
						(lets ((a (go (cadr e))) (b (go (caddr e))) (r (mul (car a) (car b))))
							(cons (car r) `(mEqTrd (po_mul ,(cdr a) ,(cdr b)) ,(cdr r)))))
					(else (cons (list (list 1 (index e))) `(po_atom ,(nat-of e)))))))

		# a proof that atom E is a natural, or #false
		(define (natural facts e)
			(cond
				((assoc (list 'pNat e) facts) => cdr)
				((assoc (list 'wcel e '(nat)) facts) => (λ (f) `(Lsyl (bi1i in_nat) ,(cdr f))))
				((and (form? e 'cv) (assoc (list 'finiteNat (cadr e)) facts)) => (λ (f) `(Lsyl indNatCv ,(cdr f))))
				(else #f)))
		(define (poly goal ctx)
			(lets ((facts (facts-of (cadr goal) ctx)) (s (cadr (caddr goal))) (t (caddr (caddr goal)))
					(known (map (λ (x) (cons x (natural facts x))) (unique (append (atoms s) (atoms t))))))
				(if (not (all cdr known)) "an atom is not known to be a natural"
					(let ((a (expand known s)) (b (expand known t)))
						(if (equal? (car a) (car b)) (list `(mEqTrd ,(cdr a) (opsSym ,(cdr b)))) "the sides are different polynomials")))))
		(tactic F poly
			(λ (goal ctx args cert)
				(let ((r (if (and (form? goal 'wi) (form? (caddr goal) 'wceq)) (poly goal ctx) "the goal is not G -> S = T")))
					(if (pair? r) (values (car r) #f) (values #f r)))))))
