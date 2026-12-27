# The bodies and the blocks that the items of rank 1 are, from what each of them is
(define-library (backend baseline proof bodies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text def-text)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof terms) str V conj or-of deep for-classes)
		(prefix (only (backend baseline proof terms) F) backend/baseline/proof/terms:))
	(export F is is-set item item-set zero node sets rules shown-by)
	(begin
		(define F (unit "backend/baseline/proof/bodies"))
		(import-unit F backend/baseline/proof/terms:F)

		# --The bodies and the blocks: a member with Q = 0 says that from the item list R to Rn there is the body X, with the blocks of the ends of its arms, with
		# Q = 1 that there are the blocks X, and with Q = 2 the blocks and then a body, as the 2nd arm of a branch has it. H is what is known of the names of rank 2
		(def F blz_is ((Q H R X Rn class)) class "pr (pr Q (pr H R)) (pr X Rn)")
		# an item that becomes others opens a body just if it is among blocks, and never begins a 2nd arm: the blocks in front of that are lifted by themselves
		(def F blz_lifts ((Q F class)) wff #"(Q = mz /\ ~ blt_opens F) \/ (Q = u1 /\ blt_opens F)")
		(theorem F pub blz_notOpens ((F class)) "~ blt_opens F -> blz_lifts mz F" '(orld (iand (La1i mEqId) Lid)))
		(theorem F pub blz_doesOpen ((F class)) "blt_opens F -> blz_lifts u1 F" '(orrd (iand (La1i mEqId) Lid)))
		(theorem F pub blz_liftOpens ((Q F class)) "blz_lifts Q F -> (Q = u1 <-> blt_opens F)"
			(let ((not-one `(sylc absurd (mpbird (noteqd (Lsyl Teqeq1 (Lsyl anl anl))) (La1i ,(ne 0 1))) anr)))
				`(eori (ibid (exp ,not-one) (exp (sylc absurd (Lsyl anr anl) anr))) (ibid (exp (Lsyl anr anl)) (exp (Lsyl anl anl))))))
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
				(list "Branch" '(h f r t g n j u q m) (list (is "mz" "h" "r" "(pr t g)" "j") (is "u2" "h" "j" "(pr u q)" "m")) "blz_branch f n"
					(is "mz" "h" "(pr (blt_with f mz mz) r)" "(pr (sx_oBranch n t u) (blm_and g q))" "m") (is-set zero `(xSetP ,(pS V zero zero) ,V) `(xSetP ,(node 'sx_oBranch_set 3) ,(sets V V))))
				(list "Arm" '(h r j u q m v) (list (is "u1" "h" "r" "q" "j") (is "mz" "h" "j" "(pr u v)" "m")) "T."
					(is "u2" "h" "r" "(pr u (blm_and q v))" "m") (is-set (num 2) V `(xSetP ,V ,(sets V V))))
				(list "Lift" '(h f x r j q k c) (list (is "q" "k" "c" "x" "j")) #"(pr (pr h (pr f r)) (pr k c) e. Rr /\ blz_lifts q f)"
					(is "q" "h" "(pr f r)" "x" "j") (is-set V (pS V V) V))
				(list "None" '(h r) '() "T." (is "u1" "h" "r" "mz" "r") (is-set (num 1) V zero))
				(list "Block" '(h f e x r t g n o j m v k) (list (is "mz" "v" "r" "(pr t g)" "j") (is "u1" "h" "j" "m" "n")) #"((blz_starts f o /\ blz_kinds k e x) /\ pr (pr h (blt_with f e x)) v e. En)"
					(is "u1" "h" item "(blm_and (blz_block o k t) (blm_and g m))" "n") (is-set (num 1) item-set (sets `(blz_oneSet ,V ,V ,V) V V)))))
		(define (rule-row rule) (str (conj (append (map (λ (p) (str p " e. i")) (list-ref rule 2)) (list (list-ref rule 3)))) #" /\ y = " (list-ref rule 4)))
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))
		# the rule RULE of COUNT-ALL, at PLACE, for the relation of PREFIX
		(define (add-rule F prefix rule place count-all)
			(define (called . ss) (string->symbol (foldr str "" (cons prefix ss))))
			(define shows (str prefix "_shows"))
			(define at-row `(bi2i ,(called "_showsAt")))
			(define name (car rule))
			(define names (cadr rule))
			(define prems (list-ref rule 2))
			(define count (length prems))
			(define row (called "_row" name))
			(define set `(La1i ,(list-ref rule 5)))
			(define (given d i) (part i (+ count 1) (up d)))
			(define (member k d) `(Lsyl blt_mem (iand ,(at d (+ k 1)) ,(at d (+ count 2 k)))))
			(let ((F (add-theorem F row `((Rr En class) (i y set) (bound ,@names set)) (str (rule-row rule) " -> " shows "Row Rr En i y")
						(named (deep place count-all (ex names 'Lid))))))
				(for-classes F (called "_shows" name) '(Rr En) names
					(str (conj (append (map (λ (p) (str shows " Rr En (" p ")")) prems) (list (list-ref rule 3)))) " -> " shows " Rr En (" (list-ref rule 4) ")")
					(case count
						((0) `(Lmpd ,set (!! sx_indI0c y1 (exp (!! iald i1 (Lsyl ,at-row (!! ,row ,@names)))))))
						((1) `(Lmpd ,set (Lmpd ,(given 0 0) (!! sx_indI1c x1 y1 (exp (exp (!! iald i1 (exp (Lsyl ,at-row (Lsyl (!! ,row ,@names)
							(iand (iand ,(member 0 3) ,(given 3 1)) ,(at 3 2))))))))))))
						(else `(Lmpd ,set (Lmpd ,(given 0 1) (Lmpd ,(given 0 0) (!! sx_indI2c x1 z1 y1 (exp (exp (exp (!! iald i1 (exp (exp (Lsyl ,at-row (Lsyl (!! ,row ,@names)
							(iand (iand ,(member 0 5) (iand ,(member 1 5) ,(given 5 2))) ,(at 5 3)))))))))))))))))))
		# The relation PREFIX_shows of a table of rules like this one, and a theorem for each rule
		(define (shown-by F prefix rules)
			(let* ((called (λ (s) (string->symbol (str prefix s)))) (shows (str prefix "_shows")) (add (λ (F d) (put F 'decls (cons d (get F 'decls '())))))
					(define-pub (λ (F name binders ret text) (add F (list 'def name 'pub (def-text name binders ret text) #false))))
					(rows (or-of (map (λ (rule) (str (foldr (λ (x r) (str "E. " (symbol->string x) " " r)) "" (cadr rule)) "(" (rule-row rule) ")")) rules)))
					(F (define-pub F (called "_showsRule") '((Rr En class) (dummy i y h f e x r t g n o j u q m v k c set)) 'class (str "relationClass i y (" rows ")")))
					(F (define-pub F (called "_shows") '((Rr En X class)) 'wff (str "sx_ind (" shows "Rule Rr En) X")))
					(F (congr-lemmas F (list (list (called "_shows") 3 #true)))) (row (called "_showsRow"))
					(F (add F (list 'def row 'local (def-text row '((Rr En class) (i y set) (dummy h f e x r t g n o j u q m v k c set)) 'wff rows) #false)))
					(F (add-theorem F (called "_showsRowC") '((Rr En class) (i y j z set)) (str #"i = j /\ y = z -> (" shows "Row Rr En i y <-> " shows "Row Rr En j z)") '(:steps (by congr))))
					(F (add-theorem F (called "_showsAt") '((Rr En class) (i y set)) (str "iterEdge i y (" shows "Rule Rr En) <-> " shows "Row Rr En i y")
						(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16)
							`(!! relationAt i1 y1 @ exp @ Lsyl ,(called "_showsRowC") (iand ,(eqs 'anl) ,(eqs 'anr)))))))
				(fold (λ (F at) (add-rule F prefix (cdr at) (car at) (length rules))) F (zip cons (iota 0 1 (length rules)) rules))))
		(define F (congr-lemmas F '((blz_is 5 #f) (blz_block 3 #f) (blz_starts 2 #t) (blz_kinds 3 #t) (blz_lifts 2 #t))))
		(define F (shown-by F "blz" rules))
	))
