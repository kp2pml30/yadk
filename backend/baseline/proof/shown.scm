# All that `blt_shows` has of an ELF lies in it as `abl_lies` says: the induction over the rule, 1 case for each of its rows
(define-library (backend baseline proof shown)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (frontend sx text terms) el-ex leaf)
		(only (frontend lisp push over) over-classes)
		(backend object proof tac)
		(prefix (only (backend baseline proof lain) F) backend/baseline/proof/lain:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/shown"))
		(import-unit F backend/baseline/proof/lain:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (sym p) `(opsSym ,p))
		(define same '(La1i mEqId))
		(define S 'xSetS)
		(define Z0 (num 0))

		# --What a member says, by its mode
		(def F blt_stateOf ((Q S R class) (dummy m set)) wff #"Q = mz /\ S = R \/ Q = u2 /\ E. m S = pr R m")
		(def F blt_member ((V Ls Q S A X B class) (dummy s t g set)) wff
			#"A. s A. t A. g (blt_stateOf Q S s /\ X = pr t g -> blt_bodyLies V Ls s A t g B) /\ (Q = u1 -> blt_blocksLie V Ls X A B)")
		(theorem F blt_bodyC ((V Ls S A T G B R U H class)) #"S = R /\ (T = U /\ G = H) -> (blt_bodyLies V Ls S A T G B <-> blt_bodyLies V Ls R A U H B)" (proof (by congr)))
		(theorem F blt_plainState ((S R class)) "blt_stateOf mz S R -> S = R" (named `(eori anr (sylc absurd (La1i ,(ne 0 2)) anl))))
		(theorem F blt_waitState ((S M class) (r set) (hS "xSet S") (hM "xSet M")) "blt_stateOf u2 (pr S M) r -> S = r"
			(named `(eori (sylc absurd (La1i ,(ne 2 0)) anl) (Lsyl ,(el-ex '(m1) (fst '(xInjD hS hM xSetS xSetS Lid))) anr))))
		(theorem F blt_blockState ((S R class)) "~ blt_stateOf u1 S R" (named `(mt (eori anl (sylc absurd (La1i ,(ne 1 2)) anl)) ,(ne 1 0))))
		# a body, whose state is known by STATE, and the way back, where a proof that the state is a set variable gives MODE
		(define (body-in state)
			(named `(iand (!! iald s1 (!! iald t1 (!! ialda g1 (mpbid (Lsyl blt_bodyC (iand (Lsyl ,state ,(on 'anr 'anl)) (xInjD hT hG xSetS xSetS ,(on 'anr 'anr)))) anl))))
				(La1i (ax_mp ,(if (eq? state 'blt_plainState) (ne 0 1) (ne 2 1)) absurd)))))
		(define (body-out mode)
			(let ((is (λ (i) (sym (at 3 i)))))
				(named `(!! opsUse s1 (La1i hS) (!! opsUse t1 (La1i hT) (!! opsUse g1 (La1i hG) (mpbid (Lsyl blt_bodyC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))
					(Lmpd (iand ,(mode (is 1)) (sylc xPairEq ,(is 2) ,(is 3))) (Lsyl (!! eal g1) (Lsyl (!! eal t1) (Lsyl (!! eal s1) (Lsyl anl ,(up 3)))))))))))))
		(define plain-member "blt_member V Ls mz S A (pr T G) B")
		(define wait-member "blt_member V Ls u2 (pr S M) A (pr T G) B")
		(define lies "blt_bodyLies V Ls S A T G B")
		(theorem F blt_memberBody ((V Ls S A T G B class) (hS "xSet S") (hT "xSet T") (hG "xSet G")) (str lies " -> " plain-member) (body-in 'blt_plainState))
		(theorem F blt_bodyIn ((V Ls S A T G B class) (hS "xSet S") (hT "xSet T") (hG "xSet G")) (str plain-member " -> " lies) (body-out (λ (is) `(orld (iand ,same ,is)))))
		(theorem F blt_memberWait ((V Ls S M A T G B class) (hM "xSet M") (hS "xSet S") (hT "xSet T") (hG "xSet G")) (str lies " -> " wait-member) (body-in '(blt_waitState hS hM)))
		(theorem F blt_waitIn ((V Ls S M A T G B class) (hM "xSet M") (hS "xSet S") (hT "xSet T") (hG "xSet G")) (str wait-member " -> " lies)
			(body-out (λ (is) `(orrd (iand ,same (!! xPut m1 hM (sylc xPairEq (Lsyl ,is anl) ,(sym 'anr))))))))
		(theorem F blt_memberBlocks ((V Ls S A X B class)) "blt_blocksLie V Ls X A B -> blt_member V Ls u1 S A X B"
			(named `(iand (!! iald s1 (!! iald t1 (!! ialda g1 (sylc absurd (La1i blt_blockState) ,(on 'anr 'anl))))) ax_1)))
		(theorem F blt_blocksIn ((V Ls S A X B class)) "blt_member V Ls u1 S A X B -> blt_blocksLie V Ls X A B" (named `(Lmpd ,same anr)))

		# --The set of the members of `blt_showsRule`
		(define tuple "pr (pr (pr q (pr s m)) (pr r a)) (pr x (pr n b))")
		(define (some y) (str "E. q E. s E. m E. r E. a E. x E. n E. b (" y " = " tuple #" /\ blt_member V Ls q s a x b)"))
		(def F blt_members ((V Ls class) (dummy y q s m r a x n b set)) class (str "{y | " (some "y") "}"))
		(define names '(q s m r a x n b))
		(theorem F blt_membersC ((V Ls Z class) (y set) (bound q s m r a x n b set)) (str "y = Z -> (" (some "y") " <-> " (some "Z") ")") (proof (by congr)))
		(define elim `(!! sx_abE z v (!! blt_membersC ,@names)))
		(theorem F blt_membersSet ((V Ls class) (y set) (bound q s m r a x n b set)) (str "y = " tuple #" /\ blt_member V Ls q s a x b -> y e. blt_members V Ls")
			(named `(Lsyl (ax_mp xSetS (!! sx_abI z v (!! blt_membersC ,@names))) ,(ex names 'Lid))))
		(define in-made (str "blt_member V Ls q s a x b -> " tuple " e. blt_members V Ls"))
		(theorem F blt_membersIn ((V Ls class) (bound q s m r a x n b set)) in-made
			(named `(!! opsUse y (La1i ,(pS (pS (pS S S S) S S) S S S)) (sylc xElL anr (Lsyl (!! blt_membersSet ,@names) (iand anr anl))))))
		(define F ((over-classes '(V Ls)) F (list 'blt_membersIn names in-made)))
		(theorem F blt_memberC ((V Ls Q S A X B P R C Y D class)) #"((Q = P /\ S = R) /\ A = C) /\ (X = Y /\ B = D) -> (blt_member V Ls Q S A X B <-> blt_member V Ls P R C Y D)" (proof (by congr)))
		(theorem F blt_membersAt ((V Ls Q W M R I X N J class) (hQ "xSet Q") (hW "xSet W") (hM "xSet M") (hR "xSet R") (hI "xSet I") (hX "xSet X") (hN "xSet N") (hJ "xSet J"))
			"pr (pr (pr Q (pr W M)) (pr R I)) (pr X (pr N J)) e. blt_members V Ls -> blt_member V Ls Q W I X J"
			(let* ((inj (λ (a b c d e) `(xInjD ,a ,b ,c ,d ,e))) (mode '(xSetP hQ (xSetP hW hM))) (item '(xSetP hR hI)) (rest '(xSetP hX (xSetP hN hJ)))
					(whole (inj `(xSetP ,mode ,item) rest (pS (pS S S S) S S) (pS S S S) 'anl))
					(half (inj mode item (pS S S S) (pS S S) (fst whole))) (q (inj 'hQ '(xSetP hW hM) S (pS S S) (fst half))) (end (inj 'hX '(xSetP hN hJ) S (pS S S) (snd whole))))
				(named `(Lsyl ,(el-ex names `(mpbird (Lsyl blt_memberC (iand
						(iand (iand ,(fst q) ,(fst (inj 'hW 'hM S S (snd q)))) ,(snd (inj 'hR 'hI S S (snd half)))) (iand ,(fst end) ,(snd (inj 'hN 'hJ S S (snd end)))))) anr))
					,elim))))
		(theorem F blt_membersMem ((V Ls T class) (i set) (bound z set)) #"A. z (z es. i -> z ec. blt_members V Ls) /\ T e. i -> T e. blt_members V Ls"
			(named `(!! opsUse t (Lsyl (bi1i (!! df_clel t)) anr)
				(sylc xElL ,(on 'anr 'anl) (Lsyl sx_elOf (sylc (!! sx_hypAt z) ,(on 'anl 'anl) (Lsyl (bi1i mMember) ,(on 'anr 'anr))))))))

		# --Each row, with the others in G
		(define (syntax lemma . sets) (fold (λ (p s) `(ax_mp ,s ,p)) lemma sets))
		(define (widths w) `(abp_setSet xSetS (xSetP sxd_natvSet ,w)))
		(define (constant k) (syntax 'bl_setSet S S `(ax_mp (ax_mp ,(sxb-isnat k) sx_indSet) sx_pConst_set)))
		(define after (syntax 'bl_afterSet S S S))
		(define two (pS S S))
		(define item (pS (pS S S S) S))
		(define (both a b) `(ax_mp (iani ,a ,b) bly_andSets))
		(define arms-set (both S (both S S)))
		(define branch (syntax 'sx_bBranch_set S S S))
		(define fused-let (syntax 'sx_bLet_set S S branch))
		(define eq (on 'anr 'anr))
		(define arms-eq (on 'anr 'anr 'anr))
		# the premise MEM with the mode Q, the state W and the rest M of the state, and items X: as a member, a body or blocks
		(define (member q w m x mem) `(Lsyl (blt_membersAt ,q ,w ,m xSetS xSetS ,x xSetS xSetS) (Lsyl (!! blt_membersMem o1) (iand anl ,mem))))
		(define (body w m term mem) `(Lsyl (blt_bodyIn ,w ,term xSetS) ,(member Z0 w m `(xSetP ,term xSetS) mem)))
		(define (blocks mem) `(Lsyl blt_blocksIn ,(member (num 1) S two S mem)))
		(define (row names q w r x is proof) (el-ex names (leaf `(sylc sx_elEq ,is (Lsyl (blt_membersInAt ,q ,w ,two ,r xSetS ,x xSetS xSetS) ,proof)))))
		(define (plain names term gs is lie) (row names Z0 S item `(xSetP ,term ,gs) is `(Lsyl (blt_memberBody xSetS ,term ,gs) ,lie)))
		# the 2 arms, whose states are W1 and W2 with the widths M, and the blocks between them
		(define (arms w1 w2 m) `(iand ,(body w1 m S (on 'anr 'anl 'anl 'anl)) (iand ,(blocks (on 'anr 'anl 'anl 'anr 'anl)) ,(body w2 m S (on 'anr 'anl 'anl 'anr 'anr)))))
		(define fork (on 'anr 'anr 'anl))
		(define end-row (plain '(s d h f e x r a b t p) S Z0 eq `(Lsyl blt_lieEnd ,(on 'anr 'anl))))
		(define let-row
			(plain '(s d h f e x r a b t g n o w c j) (syntax 'sx_bLet_set S S S) S eq
				`(Lsyl blt_lieLet (iand (iand ,(body after (pS (widths S) S) S (on 'anr 'anl 'anl 'anl)) ,(on 'anr 'anl 'anl 'anr 'anr)) ,(on 'anr 'anl 'anr)))))
		(define do-row
			(plain '(s d h f e x r a b t g o c j) (syntax 'sx_bDo_set S S) S eq `(Lsyl blt_lieDo (iand ,(body S two S (on 'anr 'anl 'anl 'anl)) ,(on 'anr 'anl 'anr)))))
		(define branch-row
			(plain '(s d h f e x r a b t g n c j k l m p q u v) branch arms-set arms-eq `(Lsyl blt_lieBranch (iand (iand ,(arms S S two) ,(on 'anr 'anl 'anr)) ,fork))))
		(define wait-row
			(plain '(s d h f e x r a b t g n o w j u) fused-let S eq
				`(Lsyl (blt_waitIn ,two xSetS ,fused-let xSetS) ,(member (num 2) (pS S two) two `(xSetP ,fused-let xSetS) (on 'anr 'anl 'anl)))))
		(define fused-row
			(row '(s d h z r a b t g n o c j k l m p q u v) (num 2) (pS S two) (pS (pS S Z0 Z0) S) `(xSetP ,fused-let ,arms-set) arms-eq
				`(Lsyl (blt_memberWait ,two xSetS ,fused-let ,arms-set) (Lsyl blt_lieFused (iand
					(iand ,(arms (constant 1) (constant 0) (pS (widths (num 1)) S)) ,(on 'anr 'anl 'anr 'anr)) ,fork)))))
		(define lift-row (row '(s d h f r a b c j k q x) S S two S eq (member S S two S (on 'anr 'anl 'anl))))
		(define none-row (row '(s d h r a) (num 1) S S Z0 eq `(Lsyl blt_memberBlocks (Lsyl blt_lieNone ,(on 'anr 'anl)))))
		# the blocks of a row are a set only as it starts one
		(theorem F blt_blocksC ((X Y R class) (s d h a n b set)) "X = Y -> blt_is u1 s d h R a X n b = blt_is u1 s d h R a Y n b" (proof (by congr)))
		(theorem F blt_liesC ((V Ls X Y A B class)) "X = Y -> (blt_blocksLie V Ls X A B <-> blt_blocksLie V Ls Y A B)" (proof (by congr)))
		(theorem F blt_blocksMade ((V Ls X R class) (s d h a n b y set) (hR "xSet R")) #"(xSet X /\ y = blt_is u1 s d h R a X n b) /\ blt_blocksLie V Ls X a b -> y ec. blt_members V Ls"
			(named `(!! opsUse x1 ,(on 'anl 'anl) (sylc sx_elEq ,(tr (on 'anl 'anl 'anr) (sym '(Lsyl blt_blocksC anr)))
				(Lsyl (blt_membersInAt ,(num 1) xSetS ,two hR xSetS xSetS xSetS xSetS) (Lsyl blt_memberBlocks (mpbird (Lsyl blt_liesC anr) ,(on 'anl 'anr))))))))
		(define block-row
			(el-ex '(s d h f e x r a b t g n c j k l m v) (leaf
				`(Lsyl (blt_blocksMade ,item) (iand
					(iand (Lsyl bly_andSets (iand (Lsyl (!! eex o (Lsyl bly_blockSet anl)) ,(on 'anr 'anl 'anr 'anl 'anl)) (La1i ,(both S S)))) ,eq)
					(Lsyl (!! blt_lieSomeBlock k t o) (iand (iand ,(body (syntax 'bl_enterSet S) two S (on 'anr 'anl 'anl 'anl)) ,(blocks (on 'anr 'anl 'anl 'anr))) ,(on 'anr 'anl 'anr 'anl 'anl))))))))
		(theorem F blt_shownRow ((V Ls Rr En class) (i y set) (bound o1 set))
			#"blt_showsRow V Ls u400000 Rr En i y -> A. o1 (o1 es. i -> o1 ec. blt_members V Ls) -> y ec. blt_members V Ls"
			(named (foldr (λ (r rest) (if rest `(eori ,r ,rest) r)) #false (list end-row let-row do-row branch-row wait-row fused-row lift-row none-row block-row))))
		(theorem F blt_shownAll ((V Ls Rr En X class)) "blt_shows V Ls u400000 Rr En X -> X e. blt_members V Ls"
			(named '(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! blt_shownRow o1) (bi1i blt_showsAt))))))
		(theorem F pub blt_shownBlocks ((V Ls Rr En W M R I X N J class) (hW "xSet W") (hM "xSet M") (hR "xSet R") (hI "xSet I") (hX "xSet X") (hN "xSet N") (hJ "xSet J"))
			"blt_shows V Ls u400000 Rr En (pr (pr (pr u1 (pr W M)) (pr R I)) (pr X (pr N J))) -> blt_blocksLie V Ls X I J"
			`(Lsyl blt_blocksIn (Lsyl (blt_membersAt ,(num 1) hW hM hR hI hX hN hJ) blt_shownAll)))
	))
