# The bodies and the blocks that the items of rank 1 are, from what each of them is
(define-library (backend baseline proof bodies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof terms) str V conj or-of deep for-classes)
		(prefix (only (backend baseline proof terms) F) backend/baseline/proof/terms:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/bodies"))
		(import-unit F backend/baseline/proof/terms:F)

		# --The bodies and the blocks: a member with Q = 0 says that from the item list R to Rn there is the body X, with the blocks of the ends of its arms, with
		# Q = 1 that there are the blocks X, and with Q = 2 the blocks and then a body, as the 2nd arm of a branch has it. H is what is known of the names of rank 2
		(def F blz_is ((Q H R X Rn class)) class "pr (pr Q (pr H R)) (pr X Rn)")
		(define (is q h r x j) (str "blz_is " q " " h " " r " " x " " j))
		(define (is-set q r x) `(xSetP (xSetP ,q (xSetP xSetS ,r)) (xSetP ,x xSetS)))
		(define item "(pr (blt_with f e x) r)")
		(define item-set `(xSetP ,(pS V V V) ,V))
		(define zero (num 0))
		(define (node thm k) (fold (λ (p _) `(ax_mp xSetS ,p)) thm (iota 0 1 k)))
		(define (sets . ps) (foldr (λ (p r) (if r `(blz_andSet ,p ,r) p)) #false ps))
		# a rule is (NAME NAMES PREMISES SIDE MADE SET), SET proves that MADE is one
		(define rules
			(list
				(list "End" '(h f e x r t) '() "blz_end f e x t" (is "mz" "h" item "(pr t mz)" "r") (is-set zero item-set `(xSetP ,V ,zero)))
				(list "Let" '(h f e x r t g n o j) (list (is "mz" "h" "r" "(pr t g)" "j")) "blz_let f n o"
					(is "mz" "h" item "(pr (sx_oLet n o t) g)" "j") (is-set zero item-set `(xSetP ,(node 'sx_oLet_set 3) ,V)))
				(list "Do" '(h f e x r t g o j) (list (is "mz" "h" "r" "(pr t g)" "j")) "blz_do f o"
					(is "mz" "h" item "(pr (sx_oDo o t) g)" "j") (is-set zero item-set `(xSetP ,(node 'sx_oDo_set 2) ,V)))
				(list "Branch" '(h f e x r t g n j u q m) (list (is "mz" "h" "r" "(pr t g)" "j") (is "u2" "h" "j" "(pr u q)" "m")) "blz_branch f n"
					(is "mz" "h" item "(pr (sx_oBranch n t u) (blm_and g q))" "m") (is-set zero item-set `(xSetP ,(node 'sx_oBranch_set 3) ,(sets V V))))
				(list "Arm" '(h r j u q m v) (list (is "u1" "h" "r" "q" "j") (is "mz" "h" "j" "(pr u v)" "m")) "T."
					(is "u2" "h" "r" "(pr u (blm_and q v))" "m") (is-set (num 2) V `(xSetP ,V ,(sets V V))))
				(list "Lift" '(h f x r j q k c) (list (is "q" "k" "c" "x" "j")) #"(pr (pr h (pr f r)) (pr k c) e. Rr /\ (q = u1 <-> blt_opens f))"
					(is "q" "h" "(pr f r)" "x" "j") (is-set V (pS V V) V))
				(list "None" '(h r) '() "T." (is "u1" "h" "r" "mz" "r") (is-set (num 1) V zero))
				(list "Block" '(h f e x r t g n o j m v k) (list (is "mz" "v" "r" "(pr t g)" "j") (is "u1" "h" "j" "m" "n")) #"((blz_starts f o /\ blz_kinds k e x) /\ pr (pr h (blt_with f e x)) v e. En)"
					(is "u1" "h" item "(blm_and (blz_block o k t) (blm_and g m))" "n") (is-set (num 1) item-set (sets `(blz_oneSet ,V ,V ,V) V V)))))
		(define (rule-row rule) (str (conj (append (map (λ (p) (str p " e. i")) (list-ref rule 2)) (list (list-ref rule 3)))) #" /\ y = " (list-ref rule 4)))
		(define rows
			(or-of (map (λ (rule) (str (foldr (λ (x r) (str "E. " (symbol->string x) " " r)) "" (cadr rule)) "(" (rule-row rule) ")")) rules)))
		(def F blz_showsRule ((Rr En class) (dummy i y h f e x r t g n o j u q m v k c set)) class (str "relationClass i y (" rows ")"))
		(def F blz_shows ((Rr En X class)) wff "sx_ind (blz_showsRule Rr En) X")
		(define F
			(congr-lemmas F '((blz_is 5 #f) (blz_block 3 #f) (blz_starts 2 #t) (blz_kinds 3 #t) (blz_shows 3 #t))))
		(def F local blz_showsRow((Rr En class) (i y set) (dummy h f e x r t g n o j u q m v k c set)) wff rows)
		(theorem F blz_showsRowC ((Rr En class) (i y j z set)) #"i = j /\ y = z -> (blz_showsRow Rr En i y <-> blz_showsRow Rr En j z)" (proof (by congr)))
		(theorem F blz_showsAt ((Rr En class) (i y set)) "iterEdge i y (blz_showsRule Rr En) <-> blz_showsRow Rr En i y"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16)
				`(!! relationAt i1 y1 @ exp @ Lsyl blz_showsRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))
		(define (add-rule F rule place)
			(define name (car rule))
			(define names (cadr rule))
			(define prems (list-ref rule 2))
			(define count (length prems))
			(define row (string->symbol (str "blz_row" name)))
			(define set `(La1i ,(list-ref rule 5)))
			(define (given d i) (part i (+ count 1) (up d)))
			(define (member k d) `(Lsyl blt_mem (iand ,(at d (+ k 1)) ,(at d (+ count 2 k)))))
			(let ((F (add-theorem F row `((Rr En class) (i y set) (bound ,@names set)) (str (rule-row rule) " -> blz_showsRow Rr En i y")
						(named (deep place (length rules) (ex names 'Lid))))))
				(for-classes F (string->symbol (str "blz_shows" name)) '(Rr En) names
					(str (conj (append (map (λ (p) (str "blz_shows Rr En (" p ")")) prems) (list (list-ref rule 3)))) " -> blz_shows Rr En (" (list-ref rule 4) ")")
					(case count
						((0) `(Lmpd ,set (!! sx_indI0c y1 (exp (!! iald i1 (Lsyl (bi2i blz_showsAt) (!! ,row ,@names)))))))
						((1) `(Lmpd ,set (Lmpd ,(given 0 0) (!! sx_indI1c x1 y1 (exp (exp (!! iald i1 (exp (Lsyl (bi2i blz_showsAt) (Lsyl (!! ,row ,@names)
							(iand (iand ,(member 0 3) ,(given 3 1)) ,(at 3 2))))))))))))
						(else `(Lmpd ,set (Lmpd ,(given 0 1) (Lmpd ,(given 0 0) (!! sx_indI2c x1 z1 y1 (exp (exp (exp (!! iald i1 (exp (exp (Lsyl (bi2i blz_showsAt) (Lsyl (!! ,row ,@names)
							(iand (iand ,(member 0 5) (iand ,(member 1 5) ,(given 5 2))) ,(at 5 3)))))))))))))))))))
		(define F (fold (λ (F at) (add-rule F (cdr at) (car at))) F (zip cons (iota 0 1 (length rules)) rules)))
	))
