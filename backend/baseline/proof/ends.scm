# The code of a body, an arm or a block ends behind its start
(define-library (backend baseline proof ends)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (frontend sx text terms) el-ex leaf)
		(only (frontend lisp push over) over-classes)
		(backend object proof tac)
		(prefix (only (backend baseline proof layout) F) backend/baseline/proof/layout:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/ends"))
		(import-unit F backend/baseline/proof/layout:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (sym p) `(opsSym ,p))
		(define same '(La1i mEqId))

		(def F bly_order ((A B class)) wff #"(pNat A /\ pNat B) /\ ~ paLT B A")
		(theorem F bly_orderC ((A B C D class)) #"A = C /\ B = D -> (bly_order A B <-> bly_order C D)" (proof (by congr)))
		(theorem F bly_orderLia ((A B C class)) #"((pNat A /\ pNat C) /\ ~ paLT C A) /\ ((pNat C /\ pNat B) /\ ~ paLT B C) -> ~ paLT B A" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F pub bly_orderOn ((A C B class)) #"bly_order A C /\ bly_order C B -> bly_order A B"
			`(iand (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anl 'anr)) bly_orderLia))
		(theorem F bly_orderSame ((A class)) "pNat A -> bly_order A A" '(iand (iand Lid Lid) ordIrrefl))
		(theorem F pub bly_textOrder ((V Ls X I J class)) "blt_text V Ls X I J -> bly_order I J"
			(let ((nI (on 'anl 'anl 'anl)))
				`(iand ,(on 'anl 'anl) (Lsyl bly_notLess (iand (iand ,nI (Lsyl natvNat (sylc list_lenTy ,(on 'anr 'anl) (La1i abs_byteSized))))
					,(tr `(sylc pAddEq (opsSym (Dadd02 ,nI)) ,same) (on 'anr 'anr 'anr)))))))
		(theorem F pub bly_forkOrder ((V Ls X J I C N class)) "blt_fork V Ls X J I C N -> bly_order I C"
			(named `,(el-ex '(m u) `(Lsyl bly_orderOn (iand (Lsyl bly_textOrder ,(on 'anl 'anl)) (Lsyl bly_textOrder ,(on 'anl 'anr)))))))

		# --The members of `blt_showsRule` that end behind their start
		(define member #"E. m E. r E. a E. x E. n E. b (y = pr (pr m (pr r a)) (pr x (pr n b)) /\ bly_order a b)")
		(def F local bly_ends ((dummy y m r a x n b set)) class (str "{y | " member "}"))
		(theorem F bly_endsC ((y set) (Z class) (bound m r a x n b set)) (str "y = Z -> ((" member #") <-> E. m E. r E. a E. x E. n E. b (Z = pr (pr m (pr r a)) (pr x (pr n b)) /\ bly_order a b))") (proof (by congr)))
		(define made "pr (pr m (pr r a)) (pr x (pr n b)) e. bly_ends")
		(define made-names '(m r a x n b))
		(define in-made (str "bly_order a b -> " made))
		(define all-set '(xSetP (xSetP xSetS (xSetP xSetS xSetS)) (xSetP xSetS (xSetP xSetS xSetS))))
		(theorem F bly_endsSet ((y set) (bound m r a x n b set)) (str #"y = pr (pr m (pr r a)) (pr x (pr n b)) /\ bly_order a b -> y e. bly_ends")
			(named `(Lsyl (ax_mp xSetS (!! sx_abI z v (!! bly_endsC m r a x n b))) ,(ex made-names 'Lid))))
		(theorem F bly_endIn ((bound m r a x n b set)) in-made
			(named `(!! opsUse y (La1i ,all-set) (sylc xElL anr (Lsyl (!! bly_endsSet m r a x n b) (iand anr anl))))))
		(define F (fold (over-classes '()) F (list (list 'bly_endIn made-names in-made))))
		(theorem F bly_endsAt ((M R I X N J class) (hM "xSet M") (hR "xSet R") (hI "xSet I") (hX "xSet X") (hN "xSet N") (hJ "xSet J"))
			"pr (pr M (pr R I)) (pr X (pr N J)) e. bly_ends -> bly_order I J"
			(let* ((S 'xSetS) (P (λ (a b) `(xSetP ,a ,b))) (inj (λ (a b c d e) `(xInjD ,a ,b ,c ,d ,e)))
					(whole (inj (P 'hM (P 'hR 'hI)) (P 'hX (P 'hN 'hJ)) (P S (P S S)) (P S (P S S)) 'anl))
					(end (λ (a b c half) (snd (inj b c S S (snd (inj a (P b c) S (P S S) half)))))))
				(named `(Lsyl ,(el-ex made-names `(mpbird (Lsyl bly_orderC (iand ,(end 'hM 'hR 'hI (fst whole)) ,(end 'hX 'hN 'hJ (snd whole)))) anr))
					(!! sx_abE z v (!! bly_endsC m r a x n b))))))
		(theorem F bly_endsMem ((T class) (i set) (bound z set)) #"A. z (z es. i -> z ec. bly_ends) /\ T e. i -> T e. bly_ends"
			(named `(!! opsUse t (Lsyl (bi1i (!! df_clel t)) anr)
				(sylc xElL ,(on 'anr 'anl) (Lsyl sx_elOf (sylc (!! sx_hypAt z) ,(on 'anl 'anl) (Lsyl (bi1i mMember) ,(on 'anr 'anr))))))))

		# --Each row, with the others in G
		(define S 'xSetS)
		(define Z0 (num 0))
		(define (syntax lemma . sets) (fold (λ (p s) `(ax_mp ,s ,p)) lemma sets))
		(define (widths w) `(abp_setSet xSetS (xSetP sxd_natvSet ,w)))
		(define (constant k) (syntax 'bl_setSet S S `(ax_mp (ax_mp ,(sxb-isnat k) sx_indSet) sx_pConst_set)))
		(define (state q s d) (pS q s d S))
		(define plain (state Z0 S S))
		(define blocks (state (num 1) S S))
		(define two (pS S S))
		(define (then . ps) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) `(Lsyl bly_orderOn (iand ,(car ps) ,(loop (cdr ps)))))))
		(define (text p) `(Lsyl bly_textOrder ,p))
		(define with-set (pS S S S))
		(define item (pS with-set S))
		(define eq (on 'anr 'anr))
		(define arms-eq (on 'anr 'anr 'anr))
		(define (both a b) `(ax_mp (iani ,a ,b) bly_andSets))
		(define arms-set (both S (both S S)))
		(define branch (syntax 'sx_bBranch_set S S S))
		# the order of a premise MEM, whose state and items have the sets M and X
		(define (part m x mem) `(Lsyl (bly_endsAt ,m xSetS xSetS ,x xSetS xSetS) (Lsyl (!! bly_endsMem o1) (iand anl ,mem))))
		(define (row names m r x is order) (el-ex names (leaf `(sylc sx_elEq ,is (Lsyl (bly_endInAt ,m ,r xSetS ,x xSetS xSetS) ,order)))))
		# a test with its jump, then the 2 arms, whose states are M1 and M2, around the blocks between them
		(define (arms-order m1 m2)
			(then `(Lsyl bly_forkOrder ,(on 'anr 'anr 'anl)) (part m1 two (on 'anr 'anl 'anl 'anl)) (part blocks S (on 'anr 'anl 'anl 'anr 'anl)) (part m2 two (on 'anr 'anl 'anl 'anr 'anr))))
		(define end-row (row '(s d h f e x r a b t p) plain item (pS S Z0) eq (text (on 'anr 'anl 'anr 'anr))))
		(define let-row
			(row '(s d h f e x r a b t g n o w c j) plain item (pS (syntax 'sx_bLet_set S S S) S) eq
				(then (text (on 'anr 'anl 'anr)) (part (state Z0 (syntax 'bl_afterSet S S S) (widths S)) two (on 'anr 'anl 'anl 'anl)))))
		(define do-row
			(row '(s d h f e x r a b t g o c j) plain item (pS (syntax 'sx_bDo_set S S) S) eq
				(then (text (on 'anr 'anl 'anr)) (part plain two (on 'anr 'anl 'anl 'anl)))))
		(define branch-row (row '(s d h f e x r a b t g n c j k l m p q u v) plain item (pS branch arms-set) arms-eq (arms-order plain plain)))
		(define waiting (pS (num 2) (pS S S S) S S))
		(define fused-let (syntax 'sx_bLet_set S S branch))
		(define wait-row (row '(s d h f e x r a b t g n o w j u) plain item (pS fused-let S) eq (part waiting (pS fused-let S) (on 'anr 'anl 'anl))))
		(define fused-row
			(row '(s d h z r a b t g n o c j k l m p q u v) waiting (pS (pS S Z0 Z0) S) (pS fused-let arms-set) arms-eq
				(arms-order (state Z0 (constant 1) (widths (num 1))) (state Z0 (constant 0) (widths (num 1))))))
		(define lift-row (row '(s d h f r a b c j k q x) (state S S S) two S eq (part (state S S S) S (on 'anr 'anl 'anl))))
		(define none-row (row '(s d h r a) blocks S Z0 eq `(Lsyl bly_orderSame ,(on 'anr 'anl))))
		# the blocks of a row are a set only as it starts one
		(theorem F bly_blocksC ((X Y R class) (s d h a n b set)) "X = Y -> blt_is u1 s d h R a X n b = blt_is u1 s d h R a Y n b" (proof (by congr)))
		(theorem F bly_blocksMade ((X R class) (s d h a n b y set) (hR "xSet R")) #"(xSet X /\ y = blt_is u1 s d h R a X n b) /\ bly_order a b -> y ec. bly_ends"
			(named `(!! opsUse x1 ,(on 'anl 'anl) (sylc sx_elEq ,(tr (on 'anl 'anl 'anr) (sym '(Lsyl bly_blocksC anr))) (Lsyl (bly_endInAt ,blocks hR xSetS xSetS xSetS xSetS) ,(on 'anl 'anr))))))
		(define block-row
			(el-ex '(s d h f e x r a b t g n c j k l m v) (leaf
				`(Lsyl (bly_blocksMade ,item) (iand
					(iand (Lsyl bly_andSets (iand (Lsyl (!! eex o (Lsyl bly_blockSet anl)) ,(on 'anr 'anl 'anr 'anl 'anl)) (La1i ,(both S S)))) ,eq)
					,(then (part (pS Z0 (syntax 'bl_enterSet S) S S) two (on 'anr 'anl 'anl 'anl)) (part blocks S (on 'anr 'anl 'anl 'anr))))))))
		(theorem F bly_endsRow ((V Ls Z Rr En class) (i y set) (bound o1 set)) #"blt_showsRow V Ls Z Rr En i y -> A. o1 (o1 es. i -> o1 ec. bly_ends) -> y ec. bly_ends"
			(named (foldr (λ (r rest) (if rest `(eori ,r ,rest) r)) #false (list end-row let-row do-row branch-row wait-row fused-row lift-row none-row block-row))))
		(theorem F bly_endsAll ((V Ls Z Rr En X class)) "blt_shows V Ls Z Rr En X -> X e. bly_ends"
			(named '(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! bly_endsRow o1) (bi1i blt_showsAt))))))
		(theorem F pub bly_showsOrder ((V Ls Z Rr En Q W D Y R I X N J class) (hQ "xSet Q") (hW "xSet W") (hD "xSet D") (hY "xSet Y") (hR "xSet R") (hI "xSet I") (hX "xSet X") (hN "xSet N") (hJ "xSet J"))
			"blt_shows V Ls Z Rr En (blt_is Q W D Y R I X N J) -> bly_order I J"
			`(Lsyl (bly_endsAt ,(pS 'hQ 'hW 'hD 'hY) hR hI hX hN hJ) bly_endsAll))
	))
