# The items to come: how one lies in the memory, in a record or on the stack, all of them in their order, and that rows keep them
(define-library (backend baseline proof items)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof simtac) congr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(prefix (only (backend baseline proof constants) F) backend/baseline/proof/constants:)
		(prefix (only (backend baseline proof relate) F) backend/baseline/proof/relate:))
	(export F wits ind-one ind-none)
	(begin
		(define F (unit "backend/baseline/proof/items"))
		(import-unit F backend/baseline/proof/constants:F)
		(import-unit F backend/baseline/proof/relate:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (wits xs body) (foldr (λ (x body) `(!! opsUse ,(car x) (La1i ,(cadr x)) ,body)) body xs))

		(def F blt_put ((I N A B C D V class)) class "pr I (pr N (pr A (pr B (pr C (pr D V)))))")
		(def F blt_with ((F E X class)) class "pr F (pr E X)")
		(def F blt_at ((M T Q K X class)) wff #"mem_raw_loadRel M (pAdd Q K) u8 X /\ (pNat (pAdd Q K) /\ blm_under (pAdd Q K) (pAdd (pAdd Q K) u8) T)")
		(def F blt_word ((M T Q G L S J X class) (dummy k w set)) wff
			(flat #"(paLT J G /\ blt_at M T (pAdd Q blf_work_fronts) (pMul u8 J) X) \/
			E. k E. w ((pNat k /\ pAdd G k = J) /\ (blt_at M T L (pMul u8 k) w /\ X = pAdd w S))"))
		(def F blt_words ((M T Q G L S E X class) (dummy j w set)) wff
			(flat #"A. j ((pNat j /\ paLT j E) -> E. w pr j w e. X) /\
			A. j A. w (pr j w e. X -> (pNat j /\ paLT j E) /\ blt_word M T Q G L S j w)"))
		(def F blt_head ((M T Q F E class) (dummy i n a b c d v set)) wff
			(flat #"blt_at M T Q blf_work_e E /\ E. i E. n E. a E. b E. c E. d E. v (F = blt_put i n a b c d v /\
			(((blt_at M T Q blf_work_op i /\ blt_at M T Q blf_work_n n) /\ (blt_at M T Q blf_work_a a /\ blt_at M T Q blf_work_b b)) /\
				((blt_at M T Q blf_work_c c /\ blt_at M T Q blf_work_d d) /\ blt_at M T Q blf_work_v v)))"))
		(def F blt_isLow ((F class) (dummy i r set)) wff #"E. i E. r (F = pr i r /\ paLT i blc_up)")
		(def F blt_lists ((F class) (dummy i r set)) wff
			(flat #"E. i E. r (F = pr i r /\ (i = blc_any_block \/ (i = blc_any_jump \/ (i = pAdd blc_up blc_op_jump_indirect \/ i = blc_op_new))))"))
		(def F blt_work ((M T Q F E X class) (dummy g l s set)) wff
			(flat #"blt_head M T Q F E /\ (((E = mz /\ X = mz) /\ ~ blt_lists F) \/ E. g E. l E. s (
			((blt_at M T Q blf_work_front g /\ blt_at M T Q blf_work_list l) /\ blt_at M T Q blf_work_shift s) /\ (blt_words M T Q g l s E X /\ ((g = mz /\ paLT s blc_names) \/ blt_isLow F))))"))
		(def F blt_record ((M T Q F E X class)) wff #"blt_head M T Q F E /\ blt_words M T Q mz (pAdd Q blc_size_record) mz E X")

		# --The items in their order
		(define next-pair "pr (pr B (pAdd (pAdd q blc_size_record) (pMul u8 e))) r")
		(define next-made "pr (pr B q) (pr (blt_with f e x) r)")
		(define push-made "pr (pr (pAdd p blc_size_work) q) (pr (blt_with f e x) r)")
		(define next-new #"pr B f e. Dp /\ blt_record M T q f e x")
		(define push-new #"((pNat p /\ ~ paLT p B) /\ pr p f e. Dp) /\ blt_work M T p f e x")
		(define next-row (str "(" next-pair #" e. i /\ (" next-new #")) /\ y = " next-made))
		(define push-row (str #"(pr (pr p q) r e. i /\ (" push-new #")) /\ y = " push-made))
		(define rows (str #"y = pr (pr B Z) mz \/ (E. q E. f E. e E. x E. r (" next-row #") \/ E. p E. q E. f E. e E. x E. r (" push-row "))"))
		(def F blt_comesRule ((M T B Z Dp class) (dummy i y p q f e x r set)) class (str "relationClass i y (" rows ")"))
		(def F blt_comes ((M T B Z Dp P Q R class)) wff "sx_ind (blt_comesRule M T B Z Dp) (pr (pr P Q) R)")
		(def F local blt_comesRow ((M T B Z Dp class) (i y set) (dummy p q f e x r set)) wff rows)
		(theorem F blt_comesRowC ((M T B Z Dp class) (i y j z set)) #"i = j /\ y = z -> (blt_comesRow M T B Z Dp i y <-> blt_comesRow M T B Z Dp j z)" (proof (by congr)))
		(theorem F blt_comesAt ((M T B Z Dp class) (i y set)) #"iterEdge i y (blt_comesRule M T B Z Dp) <-> blt_comesRow M T B Z Dp i y"
			(with-dummies (d1 d2 d3 d4 d5 d6) `(!! relationAt i1 y1 @ exp @ Lsyl blt_comesRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))

		# an element from no premise, by ROW, and from 1, by ROW from that it is in `i`; SET proves that it is one
		(define (ind-none at set row) `(Lmpd (La1i ,set) (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i ,at) (Lsyl ,row anr)))))))
		(define (ind-one at set from row) `(Lmpd (La1i ,set) (Lmpd ,from (!! sx_indI1c x1 y (exp (exp (!! iald i (exp (Lsyl (bi2i ,at) ,row)))))))))
		(theorem F blt_noneRow ((M T B Z Dp class) (i y set)) "y = pr (pr B Z) mz -> blt_comesRow M T B Z Dp i y" (named 'orl))
		(theorem F pub blt_comesNone ((M T B Z Dp class) (hB "xSet B") (hZ "xSet Z")) "blt_comes M T B Z Dp B Z mz"
			`(ax_mp tru ,(ind-none 'blt_comesAt `(xSetP (xSetP hB hZ) ,(num 0)) 'blt_noneRow)))
		(theorem F blt_memC ((X Y class) (i set)) "X = Y -> (X e. i <-> Y e. i)" (proof (by congr)))
		(theorem F blt_mem ((x i set) (T class)) #"x = T /\ x es. i -> T e. i" '(mpbid (Lsyl blt_memC anl) (Lsyl sx_elOf (Lsyl (bi2i mMember) anr))))
		(theorem F blt_nextRow ((M T B Z Dp class) (i y set) (bound q f e x r set)) (str next-row " -> blt_comesRow M T B Z Dp i y")
			(named `(orrd (orld ,(ex '(q f e x r) 'Lid)))))
		(theorem F blt_pushRow ((M T B Z Dp class) (i y set) (bound p q f e x r set)) (str push-row " -> blt_comesRow M T B Z Dp i y")
			(named `(orrd (orrd ,(ex '(p q f e x r) 'Lid)))))
		(define with '(xSetP xSetS (xSetP xSetS xSetS)))
		(define in-i '(Lsyl blt_mem (iand (Lsyl anr (Lsyl anl anl)) anr)))
		(define (ind text) (str "sx_ind (blt_comesRule M T B Z Dp) (" text ")"))
		(theorem F blt_nextS ((M T B Z Dp class) (bound q f e x r set) (hB "xSet B")) (str (ind next-pair) #" /\ (" next-new ") -> " (ind next-made))
			(ind-one 'blt_comesAt `(xSetP (xSetP hB xSetS) (xSetP ,with xSetS)) 'anl
				`(Lsyl (!! blt_nextRow q f e x r) (iand (iand ,in-i ,(on 'anl 'anl 'anl 'anr)) ,(on 'anl 'anr)))))
		(theorem F blt_pushS ((M T B Z Dp class) (bound p q f e x r set)) (str (ind "pr (pr p q) r") #" /\ (" push-new ") -> " (ind push-made))
			(ind-one 'blt_comesAt `(xSetP (xSetP blm_addSet xSetS) (xSetP ,with xSetS)) 'anl
				`(Lsyl (!! blt_pushRow p q f e x r) (iand (iand ,in-i ,(on 'anl 'anl 'anl 'anr)) ,(on 'anl 'anr)))))
		(define comes "blt_comes M T B Z Dp ")
		(define (next q f e x r) (str comes "B (pAdd (pAdd " q " blc_size_record) (pMul u8 " e ")) " r #" /\ (pr B " f #" e. Dp /\ blt_record M T " q " " f " " e " " x
				") -> " comes "B " q " (pr (blt_with " f " " e " " x ") " r ")"))
		(define (push p q f e x r) (str comes p " " q " " r #" /\ (((pNat " p #" /\ ~ paLT " p #" B) /\ pr " p " " f #" e. Dp) /\ blt_work M T " p " " f " " e " " x
				") -> " comes "(pAdd " p " blc_size_work) " q " (pr (blt_with " f " " e " " x ") " r ")"))
		(theorem F blt_nextC ((M T B Z Dp Q F E X R class) (q f e x r set))
			(str #"((q = Q /\ f = F) /\ (e = E /\ x = X)) /\ r = R -> ((" (next "q" "f" "e" "x" "r") ") <-> (" (next "Q" "F" "E" "X" "R") "))") (proof (by congr)))
		(theorem F blt_pushC ((M T B Z Dp P Q F E X R class) (p q f e x r set))
			(str #"((p = P /\ q = Q) /\ (f = F /\ e = E)) /\ (x = X /\ r = R) -> ((" (push "p" "q" "f" "e" "x" "r") ") <-> (" (push "P" "Q" "F" "E" "X" "R") "))") (proof (by congr)))
		(theorem F pub blt_comesNext ((M T B Z Dp Q F E X R class) (hB "xSet B") (hQ "xSet Q") (hF "xSet F") (hE "xSet E") (hX "xSet X") (hR "xSet R")) (next "Q" "F" "E" "X" "R")
			`(ax_mp tru ,(wits '((q hQ) (f hF) (e hE) (x hX) (r hR))
				`(mpbid (Lsyl blt_nextC (iand (iand (iand ,(at 5 1) ,(at 5 2)) (iand ,(at 5 3) ,(at 5 4))) ,(at 5 5))) (La1i (!! blt_nextS q f e x r hB))))))
		(theorem F pub blt_comesPush ((M T B Z Dp P Q F E X R class) (hP "xSet P") (hQ "xSet Q") (hF "xSet F") (hE "xSet E") (hX "xSet X") (hR "xSet R")) (push "P" "Q" "F" "E" "X" "R")
			`(ax_mp tru ,(wits '((p hP) (q hQ) (f hF) (e hE) (x hX) (r hR))
				`(mpbid (Lsyl blt_pushC (iand (iand (iand ,(at 6 1) ,(at 6 2)) (iand ,(at 6 3) ,(at 6 4))) (iand ,(at 6 5) ,(at 6 6)))) (La1i (!! blt_pushS p q f e x r))))))

		# --What keeps them
		(theorem F blt_indLess ((G wff) (R S X class) (bound c x i y set) (h "G -> iterEdge i y R -> iterEdge i y S")) "G -> sx_ind R X -> sx_ind S X"
			(named '(!! eximd c (!! eximd x (anim2d (anim2d (!! alimd i (imim1d (!! alimd y (imim2d (imim1d h)))))))))))
		(theorem F blt_loadStays ((M N S Q X class) (bound x set) (hQ "xSet Q")) #"blm_same S M N /\ (pNat Q /\ blm_clear Q S) -> mem_raw_loadRel M Q u8 X -> mem_raw_loadRel N Q u8 X"
			(let ((load (congr 'congr_mem_raw_loadRel same same same 'anr)))
				`(exp (!! opsUse x (Lsyl abl_natSet ,(fst (snd '(Lsyl blm_loadBits anr)))) (mpbid ,load (Lmpd (mpbird ,load anlr) (Lsyl (blm_sameLoad hQ xSetS) anll)))))))
		(define stays '(La1i Lid))
		(define (under names p) (foldr (λ (x p) `(!! eximd ,x ,p)) p names))
		# the lemmas blt_WHAT_TAG: from KEEPS all that M has in T is in N, in the region U; SAME proves `blm_same S M N /\ blm_far S T` there, LESS that a word under T is under U
		(define (kept F tag vars u keeps same less)
			(define (sym s) (string->symbol (str "blt_" s "_" tag)))
			(define k (sym "at"))
			(define (add F s names binders proof)
				(let ((said (λ (m t) (str "blt_" s " " m " " t " " names))))
					(add-theorem F (sym s) (cons (append vars (append (car binders) '(class))) (cdr binders)) (str keeps " -> " (said "M" "T") " -> " (said "N" u)) (named proof))))
			(fold (λ (F x) (apply add (cons F x))) F
				(list
					(list "at" "Q K X" '((Q K X)) `(exp (iand (Lmpd ,(on 'anr 'anl) (Lsyl (!! blt_loadStays x blm_addSet) (iand (Lsyl anl (Lsyl ,same anl)) (iand ,(on 'anr 'anr 'anl)
						(Lsyl blm_farClear (iand (Lsyl anr (Lsyl ,same anl)) ,(on 'anr 'anr)))))))
						(iand ,(on 'anr 'anr 'anl) ,(less 'anl (on 'anr 'anr 'anr))))))
					(list "word" "Q G L Y J X" '((Q G L Y J X)) `(orimd (anim2d ,k) ,(under '(k w) `(anim2d (anim1d ,k)))))
					(list "words" "Q G L Y E X" '((Q G L Y E X)) `(anim2d (!! alimd j (!! alimd w (imim2d (anim2d ,(sym "word")))))))
					(list "head" "Q F E" '((Q F E)) `(animd ,k ,(under '(i n a b c d v) `(anim2d (animd (animd (animd ,k ,k) (animd ,k ,k)) (animd (animd ,k ,k) ,k))))))
					(list "work" "Q F E X" '((Q F E X)) `(animd ,(sym "head") (orimd ,stays ,(under '(g l s) `(animd (animd (animd ,k ,k) ,k) (anim1d ,(sym "words")))))))
					(list "record" "Q F E X" '((Q F E X)) `(animd ,(sym "head") ,(sym "words")))
					(list "comesRow" "B Z Dp i y" '((B Z Dp) (i y set)) `(orimd ,stays (orimd ,(under '(q f e x r) `(anim1d (anim2d (anim2d ,(sym "record")))))
						,(under '(p q f e x r) `(anim1d (anim2d (anim2d ,(sym "work")))))))))))
		(define (comes-kept tag) `(!! blt_indLess c x i y (exp (Lsyl (bi2i blt_comesAt) (Lmpd (Lsyl (bi1i blt_comesAt) anr) (Lsyl ,(string->symbol (str "blt_comesRow_" tag)) anl))))))
		(define keeps #"blm_same S M N /\ blm_far S T")
		(define moves (str "(" keeps #") /\ blm_less T U"))
		(define F (kept F "keep" '(M N S T) "T" keeps 'Lid (λ (c p) p)))
		(define F (kept F "move" '(M N S T U) "U" moves 'anl (λ (c p) `(Lsyl blm_underLess (iand ,p (Lsyl anr ,c))))))
		(theorem F pub blt_comesKeep ((M N S T B Z Dp P Q R class)) (str keeps " -> blt_comes M T B Z Dp P Q R -> blt_comes N T B Z Dp P Q R") (named (comes-kept "keep")))
		(theorem F pub blt_comesMove ((M N S T U B Z Dp P Q R class)) (str moves " -> blt_comes M T B Z Dp P Q R -> blt_comes N U B Z Dp P Q R") (named (comes-kept "move")))
	))
