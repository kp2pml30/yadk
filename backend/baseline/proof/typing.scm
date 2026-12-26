# The bodies with objects in which every name has a type: what the layout needs to know of the blocks, of rank 1 and of rank 2 alike
(define-library (backend baseline proof typing)
	(import (owl toplevel)
		(core file)
		(only (frontend sx text terms) eqs)
		(only (frontend lisp source machine) flat)
		(backend object proof tac)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof terms) str V conj or-of deep for-classes)
		(prefix (only (backend baseline proof terms) F) backend/baseline/proof/terms:)
		(prefix (only (backend baseline proof records) F) backend/baseline/proof/records:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/typing"))
		(import-unit F backend/baseline/proof/terms:F)
		(import-unit F backend/baseline/proof/records:F)

		(def F blq_goes ((G A S J class) (dummy e d p x t set)) wff
			(flat #"E. e E. d (((pNat e /\ paLT e u400) /\ (pNat d /\ pAdd e J = ms d)) /\ (blv_row A J e /\ blv_row S u1 d)) /\
			A. p A. x A. t (pr p x e. A /\ pr p t e. S -> pr x t e. G)"))
		(def F blq_end ((P G K class) (dummy a b c d j k s t x y set)) wff
			(flat #"E. a E. b E. s E. k (K = yb_jump b a /\ (pr b (pr s k) e. P /\ blq_goes G a s u1)) \/
			(E. a E. c E. s (K = yb_jumpInd c a /\ (pr c (yb_code s) e. G /\ blq_goes G a s u1)) \/
			(E. c (K = linux_amd64_exit c /\ pr c (yb_bv u40) e. G) \/
			E. x E. y E. j E. a E. c E. d ((K = yo_new x y j a c d /\ (pr x (yb_bv u40) e. G /\ pr y (yb_bv u40) e. G)) /\
			(E. s E. k (pr j (pr s k) e. P /\ (pr u1 yo_any e. s /\ blq_goes G a s u2)) /\ E. t E. k (pr c (pr t k) e. P /\ blq_goes G d t u1)))))"))

		# A member (G, K): in the body K the names have the types G. A rule is (NAME NAMES PREMISES SIDE MADE SET), as in `bodies`
		(define rules
			(list
				(list "End" '(g k) '() "blq_end P g k" "pr g k" '(xSetP xSetS xSetS))
				(list "Let" '(g x f k r t) '("pr (yb_set g x t) k") "blv_op P blv_up g x f r t" "pr g (yb_let x f k)" (pS V V V V V))
				(list "Do" '(g f k r) '("pr g k") "blv_do blv_up g f r" "pr g (yb_do f k)" (pS V V V V))
				(list "Branch" '(g x k j) '("pr g k" "pr g j") "pr x (yb_bv u1) e. g" "pr g (yb_branch x k j)" (pS V V V V V))))
		(define (rule-row rule) (str (conj (append (map (λ (p) (str p " e. i")) (list-ref rule 2)) (list (list-ref rule 3)))) #" /\ y = " (list-ref rule 4)))
		(define rows (or-of (map (λ (rule) (str (foldr (λ (x r) (str "E. " (symbol->string x) " " r)) "" (cadr rule)) "(" (rule-row rule) ")")) rules)))
		(def F blq_typedRule ((P class) (dummy i y g x f k r t j set)) class (str "relationClass i y (" rows ")"))
		(def F blq_typed ((P G K class)) wff "sx_ind (blq_typedRule P) (pr G K)")
		(def F blq_typedAll ((Q class) (dummy b s k set)) wff "A. b A. s A. k (pr b (pr s k) e. Q -> blq_typed Q s k)")
		(define F (congr-lemmas F '((blq_goes 4 #t) (blq_end 3 #t) (blq_typed 3 #t) (blq_typedAll 1 #t))))
		(def F local blq_typedRow ((P class) (i y set) (dummy g x f k r t j set)) wff rows)
		(theorem F blq_typedRowC ((P class) (i y j z set)) #"i = j /\ y = z -> (blq_typedRow P i y <-> blq_typedRow P j z)" (proof (by congr)))
		(theorem F blq_typedAt ((P class) (i y set)) "iterEdge i y (blq_typedRule P) <-> blq_typedRow P i y"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7) `(!! relationAt i1 y1 @ exp @ Lsyl blq_typedRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))
		(define (add-rule F rule place)
			(define names (cadr rule))
			(define prems (list-ref rule 2))
			(define count (length prems))
			(define row (string->symbol (str "blq_row" (car rule))))
			(define set `(La1i ,(list-ref rule 5)))
			(define (given d i) (part i (+ count 1) (up d)))
			(define (member k d) `(Lsyl blt_mem (iand ,(at d (+ k 1)) ,(at d (+ count 2 k)))))
			(define (row-from p) `(Lsyl (bi2i blq_typedAt) (Lsyl (!! ,row ,@names) ,p)))
			(let ((F (add-theorem F row `((P class) (i y set) (bound ,@names set)) (str (rule-row rule) " -> blq_typedRow P i y") (named (deep place (length rules) (ex names 'Lid))))))
				(for-classes F (string->symbol (str "blq_typed" (car rule))) '(P) names
					(str (conj (append (map (λ (p) (str "sx_ind (blq_typedRule P) (" p ")")) prems) (list (list-ref rule 3)))) " -> sx_ind (blq_typedRule P) (" (list-ref rule 4) ")")
					(case count
						((0) `(Lmpd ,set (!! sx_indI0c y1 (exp (!! iald i1 ,(row-from 'Lid))))))
						((1) `(Lmpd ,set (Lmpd ,(given 0 0) (!! sx_indI1c x1 y1 (exp (exp (!! iald i1 (exp ,(row-from `(iand (iand ,(member 0 3) ,(given 3 1)) ,(at 3 2)))))))))))
						(else `(Lmpd ,set (Lmpd ,(given 0 1) (Lmpd ,(given 0 0) (!! sx_indI2c x1 z1 y1 (exp (exp (exp (!! iald i1 (exp (exp
							,(row-from `(iand (iand ,(member 0 5) (iand ,(member 1 5) ,(given 5 2))) ,(at 5 3))))))))))))))))))
		(define F (fold (λ (F at) (add-rule F (cdr at) (car at))) F (zip cons (iota 0 1 (length rules)) rules)))

		# What an item counts for in the limit of the reader: 1, and 1 for each of its words
		(def F blq_words ((dummy z f e x set)) class "{z | E. f E. e E. x z = pr (blt_with f e x) (ms e)}")
	))
