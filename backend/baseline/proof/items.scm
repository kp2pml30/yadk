# The items to come: how one lies in the memory, in a record or on the stack, all of them in their order, and that rows keep them
(define-library (backend baseline proof items)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (backend object proof simtac) congr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof common) offset)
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
		(def F blt_at ((M T Q K X class)) wff #"mem_raw_loadRel M (pAdd Q K) u8 X /\ ((pNat (pAdd Q K) /\ blm_under (pAdd Q K) (pAdd (pAdd Q K) u8) T) /\ ~ paLT u800000000000 (pAdd (pAdd Q K) u8))")
		(def F blt_word ((M T Q G L S J X class) (dummy k w set)) wff
			(flat #"(paLT J G /\ blt_at M T (pAdd Q blf_work_fronts) (pMul u8 J) X) \/
			E. k E. w ((pNat k /\ pAdd G k = J) /\ ((blt_at M T L (pMul u8 k) w /\ ~ paLT u800000000000 (pAdd (pAdd L (pMul u8 k)) u8)) /\ X = pAdd w S))"))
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
		(def F blt_held ((M T U Q F E X class) (dummy g l s set)) wff
			(flat #"blt_head M T Q F E /\ (((E = mz /\ X = mz) /\ ~ blt_lists F) \/ E. g E. l E. s (
			((blt_at M T Q blf_work_front g /\ blt_at M T Q blf_work_list l) /\ blt_at M T Q blf_work_shift s) /\ ((blt_words M T Q g l s E X /\ blt_isLow F) \/ (blt_words M U Q g l s E X /\ (g = mz /\ paLT s blc_names)))))"))
		(def F blt_record ((M T Q F E X class)) wff #"blt_head M T Q F E /\ blt_words M T Q mz (pAdd Q blc_size_record) mz E X")

		# --The items in their order. Each of the stack has its words in the spans that T has for its place
		(def F blt_from ((T P class) (dummy s set)) class "{s | pr P s e. T}")
		(theorem F blt_fromC ((T P S V class)) "S = V -> (pr P S e. T <-> pr P V e. T)" (proof (by congr)))
		(theorem F blt_fromOut ((T P S class)) "S e. blt_from T P -> pr P S e. T" (named '(!! sx_abE s v blt_fromC)))
		(theorem F blt_fromIn ((T P S class) (h "xSet S")) "pr P S e. T -> S e. blt_from T P" (named '(sylc (!! sx_abI s v blt_fromC) (La1i h) Lid)))
		(define next-pair "pr (pr B (pAdd (pAdd q blc_size_record) (pMul u8 e))) r")
		(define next-made "pr (pr B q) (pr (blt_with f e x) r)")
		(define push-made "pr (pr (pAdd p blc_size_work) q) (pr (blt_with f e x) r)")
		(define next-new #"pr mz f e. Dp /\ blt_record M U q f e x")
		(define push-new #"((pNat p /\ ~ paLT p B) /\ pr p f e. Dp) /\ blt_held M (blt_from T p) (blt_from T mz) p f e x")
		(define next-row (str "(" next-pair #" e. i /\ (" next-new #")) /\ y = " next-made))
		(define push-row (str #"(pr (pr p q) r e. i /\ (" push-new #")) /\ y = " push-made))
		(define rows (str #"y = pr (pr B Z) mz \/ (E. q E. f E. e E. x E. r (" next-row #") \/ E. p E. q E. f E. e E. x E. r (" push-row "))"))
		(def F blt_comesRule ((M T U B Z Dp class) (dummy i y p q f e x r set)) class (str "relationClass i y (" rows ")"))
		(def F blt_comes ((M T U B Z Dp P Q R class)) wff #"sx_ind (blt_comesRule M T U B Z Dp) (pr (pr P Q) R) /\ (xSet P /\ (xSet Q /\ xSet R))")
		(def F local blt_comesRow ((M T U B Z Dp class) (i y set) (dummy p q f e x r set)) wff rows)
		(theorem F blt_comesRowC ((M T U B Z Dp class) (i y j z set)) #"i = j /\ y = z -> (blt_comesRow M T U B Z Dp i y <-> blt_comesRow M T U B Z Dp j z)" (proof (by congr)))
		(theorem F blt_comesAt ((M T U B Z Dp class) (i y set)) #"iterEdge i y (blt_comesRule M T U B Z Dp) <-> blt_comesRow M T U B Z Dp i y"
			(with-dummies (d1 d2 d3 d4 d5 d6) `(!! relationAt i1 y1 @ exp @ Lsyl blt_comesRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))

		# an element from no premise, by ROW, and from 1, by ROW from that it is in `i`; SET proves that it is one
		(define (ind-none at set row) `(Lmpd (La1i ,set) (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i ,at) (Lsyl ,row anr)))))))
		(define (ind-one at set from row) `(Lmpd (La1i ,set) (Lmpd ,from (!! sx_indI1c x1 y (exp (exp (!! iald i (exp (Lsyl (bi2i ,at) ,row)))))))))
		(theorem F blt_noneRow ((M T U B Z Dp class) (i y set)) "y = pr (pr B Z) mz -> blt_comesRow M T U B Z Dp i y" (named 'orl))
		(theorem F pub blt_comesNone ((M T U B Z Dp class) (hB "xSet B") (hZ "xSet Z")) "blt_comes M T U B Z Dp B Z mz"
			`(iani (ax_mp tru ,(ind-none 'blt_comesAt `(xSetP (xSetP hB hZ) ,(num 0)) 'blt_noneRow)) (iani hB (iani hZ ,(num 0)))))
		(theorem F blt_memC ((X Y class) (i set)) "X = Y -> (X e. i <-> Y e. i)" (proof (by congr)))
		(theorem F blt_mem ((x i set) (T class)) #"x = T /\ x es. i -> T e. i" '(mpbid (Lsyl blt_memC anl) (Lsyl sx_elOf (Lsyl (bi2i mMember) anr))))
		(theorem F blt_nextRow ((M T U B Z Dp class) (i y set) (bound q f e x r set)) (str next-row " -> blt_comesRow M T U B Z Dp i y")
			(named `(orrd (orld ,(ex '(q f e x r) 'Lid)))))
		(theorem F blt_pushRow ((M T U B Z Dp class) (i y set) (bound p q f e x r set)) (str push-row " -> blt_comesRow M T U B Z Dp i y")
			(named `(orrd (orrd ,(ex '(p q f e x r) 'Lid)))))
		(define with '(xSetP xSetS (xSetP xSetS xSetS)))
		(define in-i '(Lsyl blt_mem (iand (Lsyl anr (Lsyl anl anl)) anr)))
		(define (ind text) (str "sx_ind (blt_comesRule M T U B Z Dp) (" text ")"))
		(theorem F blt_nextS ((M T U B Z Dp class) (bound q f e x r set) (hB "xSet B")) (str (ind next-pair) #" /\ (" next-new ") -> " (ind next-made))
			(ind-one 'blt_comesAt `(xSetP (xSetP hB xSetS) (xSetP ,with xSetS)) 'anl
				`(Lsyl (!! blt_nextRow q f e x r) (iand (iand ,in-i ,(on 'anl 'anl 'anl 'anr)) ,(on 'anl 'anr)))))
		(theorem F blt_pushS ((M T U B Z Dp class) (bound p q f e x r set)) (str (ind "pr (pr p q) r") #" /\ (" push-new ") -> " (ind push-made))
			(ind-one 'blt_comesAt `(xSetP (xSetP blm_addSet xSetS) (xSetP ,with xSetS)) 'anl
				`(Lsyl (!! blt_pushRow p q f e x r) (iand (iand ,in-i ,(on 'anl 'anl 'anl 'anr)) ,(on 'anl 'anr)))))
		(define (derived p q r) (ind (str "pr (pr " p " " q ") " r)))
		(define (comes p q r) (str "blt_comes M T U B Z Dp " p " " q " " r))
		(define (next-by of q f e x r) (str (of "B" (str "(pAdd (pAdd " q " blc_size_record) (pMul u8 " e "))") r) #" /\ (pr mz " f #" e. Dp /\ blt_record M U " q " " f " " e " " x
				") -> " (of "B" q (str "(pr (blt_with " f " " e " " x ") " r ")"))))
		(define (push-by of p q f e x r) (str (of p q r) #" /\ (((pNat " p #" /\ ~ paLT " p #" B) /\ pr " p " " f #" e. Dp) /\ blt_held M (blt_from T " p ") (blt_from T mz) " p " " f " " e " " x
				") -> " (of (str "(pAdd " p " blc_size_work)") q (str "(pr (blt_with " f " " e " " x ") " r ")"))))
		(define (next . names) (apply next-by (cons derived names)))
		(define (push . names) (apply push-by (cons derived names)))
		(define made-set '(xSetP (xSetP hF (xSetP hE hX)) hR))
		(theorem F blt_nextC ((M T U B Z Dp Q F E X R class) (q f e x r set))
			(str #"((q = Q /\ f = F) /\ (e = E /\ x = X)) /\ r = R -> ((" (next "q" "f" "e" "x" "r") ") <-> (" (next "Q" "F" "E" "X" "R") "))") (proof (by congr)))
		(theorem F blt_pushC ((M T U B Z Dp P Q F E X R class) (p q f e x r set))
			(str #"((p = P /\ q = Q) /\ (f = F /\ e = E)) /\ (x = X /\ r = R) -> ((" (push "p" "q" "f" "e" "x" "r") ") <-> (" (push "P" "Q" "F" "E" "X" "R") "))") (proof (by congr)))
		(theorem F pub blt_comesNext ((M T U B Z Dp Q F E X R class) (hB "xSet B") (hQ "xSet Q") (hF "xSet F") (hE "xSet E") (hX "xSet X") (hR "xSet R")) (next-by comes "Q" "F" "E" "X" "R")
			`(iand (Lsyl (ax_mp tru ,(wits '((q hQ) (f hF) (e hE) (x hX) (r hR))
				`(mpbid (Lsyl blt_nextC (iand (iand (iand ,(at 5 1) ,(at 5 2)) (iand ,(at 5 3) ,(at 5 4))) ,(at 5 5))) (La1i (!! blt_nextS q f e x r hB)))))
				(iand ,(on 'anl 'anl) anr)) (La1i (iani hB (iani hQ ,made-set)))))
		(theorem F pub blt_comesPush ((M T U B Z Dp P Q F E X R class) (hP "xSet P") (hQ "xSet Q") (hF "xSet F") (hE "xSet E") (hX "xSet X") (hR "xSet R")) (push-by comes "P" "Q" "F" "E" "X" "R")
			`(iand (Lsyl (ax_mp tru ,(wits '((p hP) (q hQ) (f hF) (e hE) (x hX) (r hR))
				`(mpbid (Lsyl blt_pushC (iand (iand (iand ,(at 6 1) ,(at 6 2)) (iand ,(at 6 3) ,(at 6 4))) (iand ,(at 6 5) ,(at 6 6)))) (La1i (!! blt_pushS p q f e x r)))))
				(iand ,(on 'anl 'anl) anr)) (La1i (iani blm_addSet (iani hQ ,made-set)))))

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
					(list "at" "Q K X" '((Q K X)) `(exp (iand (Lmpd ,(on 'anr 'anl) (Lsyl (!! blt_loadStays x blm_addSet) (iand (Lsyl anl (Lsyl ,same anl)) (iand ,(on 'anr 'anr 'anl 'anl)
						(Lsyl blm_farClear (iand (Lsyl anr (Lsyl ,same anl)) ,(on 'anr 'anr 'anl)))))))
						(iand (iand ,(on 'anr 'anr 'anl 'anl) ,(less 'anl (on 'anr 'anr 'anl 'anr))) ,(on 'anr 'anr 'anr)))))
					(list "word" "Q G L Y J X" '((Q G L Y J X)) `(orimd (anim2d ,k) ,(under '(k w) `(anim2d (anim1d (anim1d ,k))))))
					(list "words" "Q G L Y E X" '((Q G L Y E X)) `(anim2d (!! alimd j (!! alimd w (imim2d (anim2d ,(sym "word")))))))
					(list "head" "Q F E" '((Q F E)) `(animd ,k ,(under '(i n a b c d v) `(anim2d (animd (animd (animd ,k ,k) (animd ,k ,k)) (animd (animd ,k ,k) ,k))))))
					(list "work" "Q F E X" '((Q F E X)) `(animd ,(sym "head") (orimd ,stays ,(under '(g l s) `(animd (animd (animd ,k ,k) ,k) (anim1d ,(sym "words")))))))
					(list "record" "Q F E X" '((Q F E X)) `(animd ,(sym "head") ,(sym "words"))))))
		(define keeps #"blm_same S M N /\ blm_far S T")
		(define moves (str "(" keeps #") /\ blm_less T V"))
		(define F (kept F "keep" '(M N S T) "T" keeps 'Lid (λ (c p) p)))
		(define F (kept F "move" '(M N S T V) "V" moves 'anl (λ (c p) `(Lsyl blm_underLess (iand ,p (Lsyl anr ,c))))))
		(define item (number-text (offset "blc_size_work")))
		(define under-top #"(pNat p /\ ~ paLT P (pAdd p blc_size_work))")
		# an item of the stack: its words are in T, but for one of a higher rank in U
		(define (held-kept F tag vars t u keeps for-t for-u)
			(define (sym s) (string->symbol (str "blt_" s "_" tag)))
			(define at `(Lsyl ,(sym "at") ,for-t))
			(add-theorem F (sym "held") `((,@vars Q F E X class)) (str keeps " -> blt_held M T U Q F E X -> blt_held N " t " " u " Q F E X")
				(named `(animd (Lsyl ,(sym "head") ,for-t) (orimd ,stays ,(under '(g l s) `(animd (animd (animd ,at ,at) ,at)
					(orimd (anim1d (Lsyl ,(sym "words") ,for-t)) (anim1d (Lsyl ,(sym "words") ,for-u))))))))))
		(define F (held-kept F "keep" '(M N S T U) "T" "U" #"blm_same S M N /\ (blm_far S T /\ blm_far S U)" `(iand anl ,(on 'anr 'anl)) `(iand anl ,(on 'anr 'anr))))
		(define F (held-kept F "move" '(M N S T U V W) "V" "W" #"(blm_same S M N /\ (blm_far S T /\ blm_far S U)) /\ (blm_less T V /\ blm_less U W)"
			`(iand (iand ,(on 'anl 'anl) ,(on 'anl 'anr 'anl)) ,(on 'anr 'anl)) `(iand (iand ,(on 'anl 'anl) ,(on 'anl 'anr 'anr)) ,(on 'anr 'anr))))
		(theorem F blt_heldBare ((M T U Q F class)) #"blt_head M T Q F mz /\ ~ blt_lists F -> blt_held M T U Q F mz mz" (named '(iand anl (orld (iand (La1i (iani mEqId mEqId)) anr)))))
		(define missing (str #"blm_far S (blt_from T mz) /\ A. p (" under-top " -> blm_far S (blt_from T p))"))
		(def F blt_misses ((S T P class) (dummy p set)) wff missing)
		(theorem F blt_missesAll ((S T P class) (bound p set)) (str "blt_misses S T P -> " missing) 'Lid)
		(theorem F blt_missesAt ((S T P class) (bound p set)) (str "blt_misses S T P /\\ " under-top #" -> blm_far S (blt_from T p) /\ blm_far S (blt_from T mz)")
			(let ((all '(Lsyl (!! blt_missesAll p) anl))) `(iand (Lmpd anr (Lsyl (!! eal p) ,(snd all))) ,(fst all))))
		# the top of the items of Y is not above P
		(def F local blt_below ((P Y class) (dummy a q o set)) wff #"E. a E. q E. o (Y = pr (pr a q) o /\ ~ paLT P a)")
		(theorem F blt_belowOut ((P Y class) (bound a q o set)) #"blt_below P Y -> E. a E. q E. o (Y = pr (pr a q) o /\ ~ paLT P a)" 'Lid)
		(theorem F blt_belowS ((P A Q R class) (bound a q o set)) #"~ paLT P A /\ ((a = A /\ q = Q) /\ o = R) -> blt_below P (pr (pr A Q) R)"
			(ex '(a q o) `(iand (opsSym (sylc xPairEq (sylc xPairEq ,(on 'anr 'anl 'anl) ,(on 'anr 'anl 'anr)) ,(on 'anr 'anr))) (mpbird (noteqd ,(congr 'congr_paLT '(La1i mEqId) (on 'anr 'anl 'anl))) anl))))
		(theorem F blt_belowPut ((P A Q R class)) #"~ paLT P A /\ (xSet A /\ (xSet Q /\ xSet R)) -> blt_below P (pr (pr A Q) R)"
			(named `(!! opsUse a ,(on 'anr 'anl) (!! opsUse q (Lsyl ,(on 'anr 'anr 'anl) anl) (!! opsUse o (Lsyl ,(on 'anr 'anr 'anr) ,(up 2))
				(Lsyl (!! blt_belowS a q o) (iand (Lsyl anl ,(up 3)) (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))))))))
		(theorem F blt_belowAs ((P Y A Q R class) (hA "xSet A") (hQ "xSet Q") (hR "xSet R")) #"Y = pr (pr A Q) R /\ blt_below P Y -> ~ paLT P A"
			(named `(Lmpd (Lsyl (!! blt_belowOut a q o) anr) (!! opsElim a (!! opsElim q (!! opsElim o (exp (mpbird
				(noteqd ,(congr 'congr_paLT '(La1i mEqId) `(Lsyl anl (xInjD hA hQ xSetS xSetS (Lsyl anl (xInjD (xSetP hA hQ) hR (xSetP xSetS xSetS) xSetS (mEqTrd (opsSym ,(on 'anl 'anl)) ,(on 'anr 'anl))))))))
				,(on 'anr 'anr)))))))))
		(theorem F blt_belowLess ((P K class)) (str #"(pNat P /\ pNat K) /\ ~ paLT P (pAdd K " item ") -> ~ paLT P K") (proof (by lia :cert ((0 1)))))
		(define (add-public F name binders text proof)
			(put F 'decls (cons (list 'theorem name 'pub (assert-text "theorem" name binders text) (cons proof binders)) (get F 'decls '()))))
		(theorem F blt_allHad ((P T class) (i set) (bound z set)) #"A. z (z es. i -> z ec. P) /\ T e. i -> T e. P"
			(named `(Lmpd (Lsyl (bi1i (!! df_clel u)) anr) (!! opsElim u (exp (sylc xElL ,(on 'anr 'anl) (Lsyl sx_elOf (sylc (!! sx_hypAt z) ,(on 'anl 'anl) (Lsyl (bi1i mMember) ,(on 'anr 'anr))))))))))
		# what misses the items up to the top P keeps them
		(define keeps-items #"(blm_same S M N /\ blm_far S U) /\ (pNat P /\ blt_misses S T P)")
		(define (item-kept y) (str "((" keeps-items #") /\ blt_below P " y ") -> sx_ind (blt_comesRule N T U B Z Dp) " y))
		(theorem F blt_keptC ((M N S T U B Z Dp P X Y class)) (str "X = Y -> ((" (item-kept "X") ") <-> (" (item-kept "Y") "))") (proof (by congr)))
		(define items-kept (str "{u | " (item-kept "u") "}"))
		(define (made y) (str "sx_ind (blt_comesRule N V U B Z Dp) " y))
		(theorem F blt_firstNone ((N V U B Z Dp class) (y set)) (str "y = pr (pr B Z) mz -> " (made "y"))
			(named `(Lmpd (La1i xSetS) (!! sx_indI0c w (exp (!! iald i (Lsyl (bi2i blt_comesAt) (Lsyl blt_noneRow (mEqTrd anr anl)))))))))
		(theorem F blt_keptStep ((M N S T U B Z Dp P class) (i y set) (bound z u o p q f e x r set) (hB "xSet B"))
			(str "A. z (z es. i -> z ec. " items-kept #") /\ iterEdge i y (blt_comesRule M T U B Z Dp) -> " (item-kept "y"))
			(let* ((given (on 'anl 'anr 'anl)) (same (pth given 'anl)) (top (pth given 'anr)) (below (on 'anl 'anr 'anr)) (made (on 'anr 'anr))
					(had (λ (now) `(Lmpd (iand ,given ,now) (Lsyl (!! sx_abE u o blt_keptC) (Lsyl (!! blt_allHad z) (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anl 'anl)))))))
					(p-nat (on 'anr 'anl 'anr 'anl 'anl 'anl)) (over `(Lsyl (blt_belowAs blm_addSet xSetS (xSetP ,with xSetS)) (iand ,made ,below))))
				`(exp (Lmpd (Lsyl (bi1i blt_comesAt) ,(on 'anl 'anr)) (eord
					(exp (Lsyl blt_firstNone anr))
					(eord
						(!! opsElim q (!! opsElim f (!! opsElim e (!! opsElim x (!! opsElim r (exp (mpbird (Lsyl sx_indCong ,made)
							(Lsyl (!! blt_nextS q f e x r hB) (iand
								,(had `(Lsyl blt_belowPut (iand (Lsyl (blt_belowAs hB xSetS (xSetP ,with xSetS)) (iand ,made ,below)) (La1i (iani hB (iani blm_addSet xSetS))))))
								(iand ,(on 'anr 'anl 'anr 'anl) (Lmpd ,(on 'anr 'anl 'anr 'anr) (Lsyl blt_record_keep ,same))))))))))))
						(!! opsElim p (!! opsElim q (!! opsElim f (!! opsElim e (!! opsElim x (!! opsElim r (exp (mpbird (Lsyl sx_indCong ,made)
							(Lsyl (!! blt_pushS p q f e x r) (iand
								,(had `(Lsyl blt_belowPut (iand (Lsyl blt_belowLess (iand (iand ,(fst top) ,p-nat) ,over)) (La1i (iani xSetS (iani xSetS xSetS))))))
								(iand ,(on 'anr 'anl 'anr 'anl) (Lmpd ,(on 'anr 'anl 'anr 'anr) (Lsyl blt_held_keep (iand ,(fst same)
									(Lsyl (!! blt_missesAt p) (iand ,(snd top) (iand ,p-nat ,over)))))))))))))))))))))))
		(theorem F pub blt_comesKeep ((M N S T U B Z Dp P Q R class) (hB "xSet B"))
			(str keeps-items " -> blt_comes M T U B Z Dp P Q R -> blt_comes N T U B Z Dp P Q R")
			(named `(exp (iand (Lmpd (iand anl (Lsyl blt_belowPut (iand (Lsyl ordIrrefl ,(on 'anl 'anr 'anl)) ,(on 'anr 'anr))))
				(Lsyl (!! sx_abE u o blt_keptC) (Lsyl (!! sx_indInd2 i y z (exp (Lsyl (bi2i (!! mBeta u (Lsyl blt_keptC (bi2i mSetEq)))) (!! blt_keptStep z u o p q f e x r hB)))) ,(on 'anr 'anl))))
				,(on 'anr 'anr)))))

		# --The item at the top is taken off
		(define ind-of (λ (y) (str "sx_ind (blt_comesRule M T U B Z Dp) " y)))
		(def F local blt_comesAll ((M T U B Z Dp class) (dummy x set)) class (str "{x | " (ind-of "x") "}"))
		(theorem F blt_comesAllAt ((M T U B Z Dp Y class)) (str "Y e. blt_comesAll M T U B Z Dp -> " (ind-of "Y")) (named '(!! sx_abE x v sx_indCong)))
		(theorem F blt_comesAllIn ((M T U B Z Dp class) (j set) (bound z set)) (str "A. z (z es. j -> " (ind-of "z") ") -> A. z (z es. j -> z ec. blt_comesAll M T U B Z Dp)")
			(named '(bi2i (!! aleqi z (imeq2i (ax_mp mEqId (!! indBeta x sx_indCong)))))))
		(define (under-names names p) (foldr (λ (x p) `(!! eximd ,x ,p)) p names))
		(theorem F blt_inMore ((T class) (i j set) (bound z set)) "A. z (z es. i -> z es. j) -> T e. i -> T e. j"
			'(exp (Lsyl (!! blt_allHad z) (iand (Lsyl (bi2i (!! aleqi z (imeq2i mMember))) anl) anr))))
		(theorem F blt_comesMono ((M T U B Z Dp class)) "sx_mono (blt_comesRule M T U B Z Dp)"
			(named `(!! ax_gen i (!! ax_gen j (!! iald y (exp (Lsyl (bi2i blt_comesAt) (Lmpd (Lsyl (bi1i blt_comesAt) anr) (Lsyl
				(orimd (La1i Lid) (orimd ,(under-names '(q f e x r) '(anim1d (anim1d (!! blt_inMore z)))) ,(under-names '(p q f e x r) '(anim1d (anim1d (!! blt_inMore z))))))
				anl)))))))))
		(define (off-of q f e x r) (str "(" (derived "p" q r) #" /\ (((pNat p /\ ~ paLT p B) /\ pr p " f #" e. Dp) /\ blt_held M (blt_from T p) (blt_from T mz) p " f " " e " " x "))"))
		(theorem F blt_offC ((M T U B Z Dp Q F E X R V G H Y W class) (p set))
			(str #"((Q = V /\ F = G) /\ (E = H /\ X = Y)) /\ R = W -> (" (off-of "Q" "F" "E" "X" "R") " <-> " (off-of "V" "G" "H" "Y" "W") ")") (proof (by congr)))
		(theorem F blt_comesOff ((M T U B Z Dp P Q F E X R class) (bound p set)
				(hB "xSet B") (hZ "xSet Z") (hP "xSet P") (hQ "xSet Q") (hF "xSet F") (hE "xSet E") (hX "xSet X") (hR "xSet R"))
			(str #"blt_comes M T U B Z Dp P Q (pr (blt_with F E X) R) /\ ~ P = B -> E. p (P = pAdd p blc_size_work /\ " (off-of "Q" "F" "E" "X" "R") ")")
			(let* ((is (λ (st) `(mEqTrd (opsSym ,(on 'anl 'anl 'anr)) ,st))) (here '(xSetP hP hQ)) (rest '(xSetP (xSetP hF (xSetP hE hX)) hR))
					(place (λ (a q made p) `(xInjD hP hQ ,a ,q (Lsyl anl (xInjD ,here ,rest (xSetP ,a ,q) ,made ,p)))))
					(never (λ (a q made p) `(sylc absurd ,(on 'anl 'anl 'anl 'anr) (Lsyl anl ,(place a q made p)))))
					(made `(xSetP ,with xSetS)) (now (is (on 'anr 'anr))) (at-top (place 'blm_addSet 'xSetS made now))
					(back `(Lsyl anr (xInjD ,here ,rest (xSetP blm_addSet xSetS) ,made ,now))) (parts `(xInjD (xSetP hF (xSetP hE hX)) hR ,with xSetS ,back))
					(head `(xInjD hF (xSetP hE hX) xSetS (xSetP xSetS xSetS) (Lsyl anl ,parts))) (words `(xInjD hE hX xSetS xSetS (Lsyl anr ,head))))
				(named `(Lmpd (Lsyl (ax_mp blt_comesMono (!! sx_indInv y i z)) (Lsyl anl anl)) (!! opsElim y (impd (exp (!! opsElim i (exp
					(Lmpd (Lsyl (bi1i blt_comesAt) ,(on 'anr 'anr)) (eord
						(exp ,(never 'hB 'hZ (num 0) (is 'anr)))
						(eord
							(!! opsElim q (!! opsElim f (!! opsElim e (!! opsElim x (!! opsElim r (exp ,(never 'hB 'xSetS made now)))))))
							(!! eximd p (!! opsElim q (!! opsElim f (!! opsElim e (!! opsElim x (!! opsElim r (exp (iand (Lsyl anl ,at-top)
								(mpbird (Lsyl blt_offC (iand (iand (iand (Lsyl anr ,at-top) (Lsyl anl ,head)) ,words) (Lsyl anr ,parts)))
									(iand (Lsyl blt_comesAllAt (Lsyl (!! blt_allHad z) (iand (Lsyl (!! blt_comesAllIn z) ,(on 'anl 'anr 'anl)) ,(on 'anr 'anl 'anl)))) ,(on 'anr 'anl 'anr)))))))))))))))))))))))

		# --With an empty stack only records are to come, so it doesn't matter where the items of the stack may be
		(def F local blt_first ((B Y class) (dummy a o set)) wff "E. a E. o Y = pr (pr B a) o")
		(theorem F blt_firstOut ((B Y class) (bound a o set)) "blt_first B Y -> E. a E. o Y = pr (pr B a) o" 'Lid)
		(theorem F blt_firstC ((B Q R class) (a o set)) #"a = Q /\ o = R -> pr (pr B a) o = pr (pr B Q) R" (proof (by congr)))
		(theorem F blt_firstS ((B Q R class) (bound a o set)) #"a = Q /\ o = R -> blt_first B (pr (pr B Q) R)" (named (ex '(a o) '(opsSym blt_firstC))))
		(theorem F blt_firstOf ((B Q R class) (hQ "xSet Q") (hR "xSet R")) "blt_first B (pr (pr B Q) R)"
			(named `(ax_mp tru ,(wits '((a hQ) (o hR)) `(Lsyl (!! blt_firstS a o) (iand ,(at 2 1) ,(at 2 2)))))))
		(theorem F blt_onePush ((P B class)) (str "pNat P /\\ pAdd P " (number-text (offset "blc_size_work")) " = B -> paLT P B") (proof (by lia :cert ((0 1)))))
		(theorem F blt_firstPush ((B class) (G wff) (p q f e x r y set) (bound a o set) (hB "xSet B")) (str #"(y = " push-made #" /\ blt_first B y) /\ (pNat p /\ ~ paLT p B) -> G")
			(named `(Lmpd (Lsyl (!! blt_firstOut a o) ,(on 'anl 'anr)) (!! opsElim a (!! opsElim o (exp (sylc absurd ,(on 'anl 'anr 'anr) (Lsyl blt_onePush (iand ,(on 'anl 'anr 'anl)
				(Lsyl anl (xInjD blm_addSet xSetS hB xSetS
					(Lsyl anl (xInjD (xSetP blm_addSet xSetS) (xSetP ,with xSetS) (xSetP hB xSetS) xSetS (mEqTrd (opsSym ,(on 'anl 'anl 'anl)) anr))))))))))))))
		(define records-keep #"blm_same S M N /\ blm_far S U")
		(define (first-kept y) (str "((" records-keep #") /\ blt_first B " y ") -> " (made y)))
		(theorem F blt_firstKeptC ((M N S V U B Z Dp X Y class)) (str "X = Y -> ((" (first-kept "X") ") <-> (" (first-kept "Y") "))") (proof (by congr)))
		(define all-kept (str "{u | " (first-kept "u") "}"))
		(theorem F blt_firstStep ((M N S T V U B Z Dp class) (i y set) (bound z u o p q f e x r a set) (hB "xSet B"))
			(str "A. z (z es. i -> z ec. " all-kept #") /\ iterEdge i y (blt_comesRule M T U B Z Dp) -> " (first-kept "y"))
			`(exp (Lmpd (Lsyl (bi1i blt_comesAt) ,(on 'anl 'anr)) (eord
				(exp (Lsyl blt_firstNone anr))
				(eord
					(!! opsElim q (!! opsElim f (!! opsElim e (!! opsElim x (!! opsElim r (exp (mpbird (Lsyl sx_indCong ,(on 'anr 'anr))
						(Lsyl (!! blt_nextS q f e x r hB) (iand
							(Lmpd (iand ,(on 'anl 'anr 'anl) (La1i (blt_firstOf blm_addSet xSetS)))
								(Lsyl (!! sx_abE u o blt_firstKeptC) (Lsyl (!! blt_allHad z) (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anl 'anl)))))
							(iand ,(on 'anr 'anl 'anr 'anl) (Lmpd ,(on 'anr 'anl 'anr 'anr) (Lsyl blt_record_keep ,(on 'anl 'anr 'anl)))))))))))))
					(!! opsElim p (!! opsElim q (!! opsElim f (!! opsElim e (!! opsElim x (!! opsElim r (exp
						(Lsyl (!! blt_firstPush a o hB) (iand (iand ,(on 'anr 'anr) ,(on 'anl 'anr 'anr)) ,(on 'anr 'anl 'anr 'anl 'anl)))))))))))))))
		(theorem F pub blt_comesFirst ((M N S T V U B Z Dp Q R class) (hB "xSet B") (hQ "xSet Q") (hR "xSet R"))
			(str records-keep " -> blt_comes M T U B Z Dp B Q R -> blt_comes N V U B Z Dp B Q R")
			(named `(exp (iand (Lmpd (iand anl (La1i (blt_firstOf hQ hR)))
				(Lsyl (!! sx_abE u o blt_firstKeptC) (Lsyl (!! sx_indInd2 i y z (exp (Lsyl (bi2i (!! mBeta u (Lsyl blt_firstKeptC (bi2i mSetEq)))) (!! blt_firstStep z u o p q f e x r a hB)))) ,(on 'anr 'anl))))
				,(on 'anr 'anr)))))
	))
