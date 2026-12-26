# Induction over a rule whose edges say `y = TUPLE`, for what a CLAIM says of the parts of the tuple.
# `(with-class u name cs vs tuple tree claim)` has, for the binders CS and the names VS, whose tuple is TUPLE as a text and TREE for `tset`:
#   nameUse: tuple e. nameAll cs -> claim
# and `(in-class u name cs vs rule at)`, behind a theorem
#   nameStep (bound z): (A. z (z es. i -> z ec. nameAll cs) /\ EDGE i y) /\ y = tuple -> claim
# has nameEach: sx_ind rule tuple -> claim. CLAIM and TUPLE are procedures from the names to a text
(define-library (frontend lisp reader proof rounds)
	(import (owl toplevel)
		(core file)
		(only (core mm1) with-dummies)
		(only (core form) def-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp source once) grows)
		(only (frontend lisp push ops) use-all))
	(export add-def ruled with-class in-class)
	(begin
		(define (add-def u name binders ret value)
			(put u 'decls (cons (list 'def name 'local (def-text name binders ret value) #f) (get u 'decls '()))))
		(define (cat . xs) (string->symbol (foldr (λ (x s) (str x s)) "" xs)))
		(define (spaced xs) (foldr (λ (x s) (str " " x s)) "" xs))
		(define (numbered prefix vs) (map (λ (i) (cat prefix i)) (iota 1 1 (+ 1 (length vs)))))
		(define (conj xs) (if (null? (cdr xs)) (car xs) (str "(" (car xs) " /\\ " (conj (cdr xs)) ")")))

		(define (names-of groups) (foldr (λ (g ns) (append (reverse (cdr (reverse g))) ns)) '() groups))

		# For the definitions EDGE (CS i y) and RULE, which is `relationClass i y` of it: nameAt and nameMono. OPAQUE and SAME are for
		# `decide`: definitions that it leaves as they are, and their congruences
		# DUMMIES are new names for those that a RULE binds which is spelt out
		(define (ruled u name groups edge rule opaque same . dummies)
			(let* ((with (λ more (append groups more))) (cs (names-of groups)) (edge (str edge (spaced cs))) (rule (str rule (spaced cs)))
					(u (add-theorem u (cat name "EdgeC") (with '(i y j x set)) (str "i = j /\\ y = x -> (" edge " i y <-> " edge " j x)") '(:steps (by congr))))
					(u (add-theorem u (cat name "At") (with '(i y set)) (str "iterEdge i y (" rule ") <-> " edge " i y")
							(let ((proof `(!! relationAt i1 y1 @ exp @ Lsyl ,(cat name "EdgeC") (iand ,(eqs 'anl) ,(eqs 'anr)))))
								(if (null? dummies) proof (with-dummies ,dummies proof)))))
					(u (add-theorem u (cat name "Grows") (with '(r s y set) '(bound z set)) (str "A. z (z es. r -> z ec. s) /\\ " edge " r y -> " edge " s y")
							`(:steps (by decide ,@opaque (same . ,same))))))
				(add-theorem u (cat name "Mono") groups (str "sx_mono (" rule ")") (grows (cat name "At") (cat name "Grows")))))

		(define (with-class u name groups vs tuple tree claim)
			(let* ((one (cat name "If")) (of (cat name "Of")) (class (cat name "All")) (as (numbered "A" vs)) (bs (numbered "B" vs)) (ds (numbered "v" vs)) (cs (names-of groups))
					(with (λ more (append groups more))) (sets (append vs '(set))) (app (λ (f y vs) (str f (spaced cs) " " y (spaced vs))))
					(u (add-def u one (with (append '(Y) as '(class))) 'wff (str "Y = " (tuple as) " -> " (claim as))))
					(u (add-def u of (with '(Y class) (cons 'dummy sets)) 'wff (str (foldr (λ (v s) (str "A. " v " " s)) "" vs) (app one 'Y vs))))
					(u (add-def u class (with '(dummy y set)) 'class (str "{y | " (app of 'y '()) "}")))
					(u (add-theorem u (cat name "IfC") (with (append '(Y) as bs '(class)))
							(str (conj (zip (λ (a b) (str a " = " b)) as bs)) " -> (" (app one 'Y as) " <-> " (app one 'Y bs) ")") '(:steps (by congr))))
					(u (add-theorem u (cat name "OfC") (with '(X Y class)) (str "X = Y -> (" (app of 'X '()) " <-> " (app of 'Y '()) ")") '(:steps (by congr))))
					(u (add-theorem u (cat name "At") (with '(y set)) (str "y ec. " class (spaced cs) " <-> " (app of 'y '())) `(!! mBeta y1 (Lsyl ,(cat name "OfC") (bi2i mSetEq)))))
					(u (add-theorem u (cat name "Of1") (with (cons 'y sets)) (str (app of 'y '()) " -> " (app one 'y vs)) (use-all ds vs (cat name "IfC")))))
				(add-theorem u (cat name "Use") (with sets) (str (tuple vs) " e. " class (spaced cs) " -> " (claim vs))
					`(!! opsUse y1 (La1i ,(tset tree)) (Lmpd anr (Lsyl ,(cat name "Of1") (Lsyl (bi1i ,(cat name "At")) (Lsyl sx_elAt (mpbird (Lsyl lnInC (iand anr ,refl)) anl)))))))))

		(define (in-class u name groups vs tuple claim rule at)
			(let* ((ds (numbered "v" vs)) (cs (names-of groups))
					(u (add-theorem u (cat name "Any") (append groups '((X class))) (str "sx_ind (" rule ") X -> X e. " name "All" (spaced cs))
							`(!! sx_indInd2 i y z (exp (Lsyl (bi2i ,(cat name "At")) (Lsyl
								,(foldr (λ (d p) `(!! iald ,d ,p)) `(exp (!! ,(cat name "Step") z)) ds) (anim2 (bi1i ,at)))))))))
				(add-theorem u (cat name "Each") (append groups (list (append vs '(set)))) (str "sx_ind (" rule ") (" (tuple vs) ") -> " (claim vs))
					`(Lsyl ,(cat name "Use") ,(cat name "Any")))))
))
