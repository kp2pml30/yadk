# `(by algebra)` proves `G -> S = T` where S and T are terms of 1 operation F of a monoid that differ only by where the
# parentheses and units are, and by the order of the operands where F is commutative, and `G -> S ∈ C`.
# The monoid is a fact `monoid C F E` or, for F = `f ..`, the theorem `monoid_f`, whose premise must then be given, and so for
# `commutative`. That the operands are in C are facts: conjuncts of G, or hypotheses, for sets as `x ∈_class C` too
(define-library (logic algebra tactic)
	(import (owl toplevel)
		(core file)
		(mm0 env)
		(prefix (only (logic algebra group) F) logic/algebra/group:))
	(export F form? facts-of)
	(begin
		(define F (unit "logic/algebra/tactic"))
		(import-unit F logic/algebra/group:F)
		(theorem F al_in ((G wff) (C F E A B class) (m #"G → monoid C F E") (a #"G → A ∈ C") (b #"G → B ∈ C")) #"G → op F A B ∈ C"
			'(sylc semigroup_closed (Lsyl monoid_semigroup m) (iand a b)))
		(theorem F al_left ((G wff) (C F E A class) (m #"G → monoid C F E") (a #"G → A ∈ C")) #"G → op F E A = A" '(sylc monoid_left m a))
		(theorem F al_right ((G wff) (C F E A class) (m #"G → monoid C F E") (a #"G → A ∈ C")) #"G → op F A E = A" '(sylc monoid_right m a))
		(theorem F al_assoc ((G wff) (C F E A B D class) (m #"G → monoid C F E") (a #"G → A ∈ C") (b #"G → B ∈ C") (d #"G → D ∈ C"))
			#"G → op F (op F A B) D = op F A (op F B D)" '(sylc semigroup_assoc (Lsyl monoid_semigroup m) (iand (iand a b) d)))
		(theorem F al_eq ((G wff) (F A B X Y class) (a #"G → A = X") (b #"G → B = Y")) #"G → op F A B = op F X Y" '(sylc op_eq a b))
		(theorem F al_swap ((G wff) (C F A B class) (c #"G → commutative C F") (a #"G → A ∈ C") (b #"G → B ∈ C"))
			#"G → op F A B = op F B A" '(sylc commutative_at c (iand a b)))
		(theorem F al_skip ((G wff) (C F E A B D class) (m #"G → monoid C F E") (c #"G → commutative C F")
				(a #"G → A ∈ C") (b #"G → B ∈ C") (d #"G → D ∈ C")) #"G → op F A (op F B D) = op F B (op F A D)"
			'(mEqTrd (opsSym (al_assoc m a b d)) (mEqTrd (al_eq (al_swap c a b) (La1i mEqId)) (al_assoc m b a d))))

		(define (form? x head) (and (pair? x) (eq? (car x) head)))
		(define refl '(La1i mEqId))
		# ((STATEMENT . PROOF) ...) of what G gives, each PROOF of G -> STATEMENT
		(define (conjuncts x at)
			(cons (cons x at)
				(if (form? x 'wa)
					(append (conjuncts (cadr x) `(Lsyl anl ,at)) (conjuncts (caddr x) `(Lsyl anr ,at)))
					'())))
		(define (as-class f)
			(let ((x (car f)))
				(if (form? x 'welc) (cons `(wcel (cv ,(cadr x)) ,(caddr x)) `(Lsyl (bi2i set_mem) ,(cdr f))) f)))
		(define (facts-of g ctx)
			(map as-class
				(append (conjuncts g 'Lid)
					(foldr
						(λ (h fs)
							(let ((x (cadr h)))
								(cond
									((and (form? x 'wi) (equal? (cadr x) g)) (append (conjuncts (caddr x) (car h)) fs))
									(else (append (conjuncts x `(La1i ,(car h))) fs)))))
						'() (get ctx 'hyps '())))))
		(define (name-of prefix f) (string->symbol (string-append prefix (symbol->string (car f)))))
		# PATTERN with its variables VARS as in X, as an association list, or #false
		(define (match pattern x vars sub)
			(cond
				((not sub) #f)
				((memq pattern vars)
					(let ((old (assq pattern sub))) (cond ((not old) (cons (cons pattern x) sub)) ((equal? (cdr old) x) sub) (else #f))))
				((and (pair? pattern) (pair? x)) (match (cdr pattern) (cdr x) vars (match (car pattern) (car x) vars sub)))
				((equal? pattern x) sub)
				(else #f)))
		(define (subst x sub)
			(cond ((pair? x) (map (λ (y) (subst y sub)) x)) ((assq x sub) => cdr) (else x)))
		# a proof of G -> X from the facts, or #false
		(define (given x facts)
			(cond
				((assoc x facts) => cdr)
				((form? x 'wa) (let ((a (given (cadr x) facts)) (b (given (caddr x) facts))) (and a b `(iand ,a ,b))))
				(else #f)))
		# (STATEMENT . PROOF) of theorem HEAD_f for F = `f ..`: its statement is `HEAD C F ..`, or that behind a premise that is given
		(define (instance env facts head f)
			(lets ((name (name-of (string-append (symbol->string head) "_") f)) (d (env-thm env name)))
				(and d (null? (list-ref d 3))
					(lets ((s (list-ref d 4)) (if? (form? s 'wi)) (body (if if? (caddr s) s))
							(sub (and (form? body head) (match (caddr body) f (map binder-name (list-ref d 2)) '())))
							(premise (and sub if? (given (subst (cadr s) sub) facts))))
						(and sub (or premise (not if?))
							(cons (subst body sub) (if if? `(Lsyl ,name ,premise) `(La1i ,name))))))))
		# all statements HEAD C F .. that are known, with their proofs
		(define (laws env facts head f)
			(append (filter (λ (x) (and (form? (car x) head) (equal? (caddr (car x)) f))) facts)
				(let ((i (and (pair? f) (instance env facts head f)))) (if i (list i) '()))))
		(define (without x xs) (cond ((null? xs) #f) ((equal? (car xs) x) (cdr xs)) (else (let ((r (without x (cdr xs)))) (and r (cons (car xs) r))))))
		(define (same? xs ys) (if (null? xs) (null? ys) (let ((r (without (car xs) ys))) (and r (same? (cdr xs) r)))))

		# (PROOF) of the goal by the monoid M of the operation F, or why there is none
		(define (by-monoid env facts c f m)
			(lets ((carrier (cadr (car m))) (e (cadddr (car m))) (pm (cdr m))
					(comm (find (λ (x) (equal? (cadr (car x)) carrier)) (laws env facts 'commutative f))))
			(define (op? x) (and (form? x 'op) (equal? (cadr x) f)))
			(define (op a b) (list 'op f a b))
			# a proof of X ∈ C, or #false
			(define (in x)
				(cond
					((equal? x e) `(Lsyl monoid_unit ,pm))
					((assoc (list 'wcel x carrier) facts) => cdr)
					((op? x) (let ((a (in (caddr x))) (b (in (cadddr x)))) (and a b `(al_in ,pm ,a ,b))))
					(else #f)))
			(define (term xs) (cond ((null? xs) e) ((null? (cdr xs)) (car xs)) (else (op (car xs) (term (cdr xs))))))
			# op (term XS) (term YS) = term (XS ++ YS)
			(define (join xs ys)
				(cond
					((null? xs) `(al_left ,pm ,(in (term ys))))
					((null? ys) `(al_right ,pm ,(in (term xs))))
					((null? (cdr xs)) refl)
					(else `(mEqTrd (al_assoc ,pm ,(in (car xs)) ,(in (term (cdr xs))) ,(in (term ys))) (al_eq ,refl ,(join (cdr xs) ys))))))
			# the operands of X, and X = term of them
			(define (flat x)
				(cond
					((equal? x e) (cons '() refl))
					((op? x)
						(let ((a (flat (caddr x))) (b (flat (cadddr x))))
							(cons (append (car a) (car b)) `(mEqTrd (al_eq ,(cdr a) ,(cdr b)) ,(join (car a) (car b))))))
					(else (cons (list x) refl))))
			(define (index x xs) (let loop ((xs xs) (i 0)) (cond ((null? xs) i) ((equal? (car xs) x) i) (else (loop (cdr xs) (+ i 1))))))
			# X :: XS with X at its place in ORDER, and term (X :: XS) = term of that
			(define (insert x xs order)
				(cond
					((or (null? xs) (<= (index x order) (index (car xs) order))) (cons (cons x xs) refl))
					((null? (cdr xs)) (cons (list (car xs) x) `(al_swap ,(cdr comm) ,(in x) ,(in (car xs)))))
					(else
						(let ((r (insert x (cdr xs) order)))
							(cons (cons (car xs) (car r))
								`(mEqTrd (al_skip ,pm ,(cdr comm) ,(in x) ,(in (car xs)) ,(in (term (cdr xs)))) (al_eq ,refl ,(cdr r))))))))
			(define (sort xs order)
				(if (or (null? xs) (null? (cdr xs))) (cons xs refl)
					(lets ((r (sort (cdr xs) order)) (s (insert (car xs) (car r) order)))
						(cons (car s) `(mEqTrd (al_eq ,refl ,(cdr r)) ,(cdr s))))))
			(if (form? c 'wcel)
				(cond
					((not (equal? (caddr c) carrier)) "the class is not the one of the monoid")
					((in (cadr c)) => (λ (p) (list p)))
					(else "an operand is not known to be in the class"))
				(lets ((s (flat (cadr c))) (t (flat (caddr c))) (xs (car s)) (ys (car t)))
					(cond
						((not (all in (append xs ys))) "an operand is not known to be in the class")
						((equal? xs ys) (list `(mEqTrd ,(cdr s) (opsSym ,(cdr t)))))
						((not (same? xs ys)) "the sides have different operands")
						((not comm) "the operands are in another order, and the operation is not known to be commutative")
						(else
							(let ((r (sort xs ys)) (q (sort ys ys)))
								(list `(mEqTrd ,(cdr s) (mEqTrd ,(cdr r) (opsSym (mEqTrd ,(cdr t) ,(cdr q)))))))))))))
		(define (algebra goal ctx)
			(lets ((env (get ctx 'env #f)) (c (caddr goal)) (facts (facts-of (cadr goal) ctx))
					(ops (filter (λ (x) (form? x 'op)) (if (form? c 'wcel) (list (cadr c)) (cdr c))))
					(known (foldr (λ (x rest) (append (map (λ (m) (cons (cadr x) m)) (laws env facts 'monoid (cadr x))) rest)) '() ops)))
				(if (null? ops) "neither side is a term op F A B"
					(let loop ((ms known) (why "no theorem monoid_f, and no fact monoid C F E, for the operation"))
						(if (null? ms) why
							(let ((r (by-monoid env facts c (caar ms) (cdar ms))))
								(if (pair? r) r (loop (cdr ms) (if (eq? ms known) r why)))))))))
		(tactic F algebra
			(λ (goal ctx args cert)
				(let ((r (if (and (form? goal 'wi) (or (form? (caddr goal) 'wceq) (form? (caddr goal) 'wcel)))
								(algebra goal ctx) "the goal is not G -> S = T or G -> S ∈ C")))
					(if (pair? r) (values (car r) #f) (values #f r)))))))
