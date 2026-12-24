# What a frame saves: the environment, the continuation and the names that wait, for which its block has the next free names
(define-library (frontend lisp push conses)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (backend object proof eval) equation)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat sxb-natv)
		(only (frontend sx source tac) the tset)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp push orders) F) frontend/lisp/push/orders:)
		(prefix (only (frontend lisp push frame) F) frontend/lisp/push/frame:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/conses"))
		(import-unit F frontend/lisp/push/orders:F)
		(import-unit F frontend/lisp/push/frame:F)
		(define (mp* lemma . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,lemma) ps))
		(define (chain . l) (let ((r (reverse l))) (fold (λ (q p) (tr p q)) (car r) (cdr r))))
		(define (up1 p) `(Lsyl Tsuceq ,p))
		(define (set-eq m a v) `(Lsyl smSetC (iand (iand ,m ,a) ,v)))

		# -- A map with 1 entry more, moved up by 1, and with an entry at 0
		(theorem F lcsMsInj ((i j set)) #"ms i = ms j -> i = j"
			`(!! opsUse u (La1i successorExists) (!! opsUse v (La1i successorExists) (mpbid (opsInj ,refl ,refl anlr anr) (Lsyl anl anl)))))
		(define not-same `(mtd ,(fst 'anr) (exp (Lsyl lcsMsInj ,(tr (sym (fst (up 2))) 'anr)))))
		(theorem F lcsRaiseIn ((M class) (a w i v set) (bound j set))
			#"E. j (i = ms j /\ pr j v e. yb_set M a w) <-> i = ms a /\ v = w \/ ~ i = ms a /\ pr i v e. sxd_from1 M"
			(let ((in (λ (p) `(Lsyl (lpnSetIn xSetS xSetS) ,p))))
				`(ibii
					(!! eex j ,(cases* '(Lsyl (lpnSetOf xSetS xSetS) anr)
							`(orld (iand ,(tr (fst 'anl) (up1 (fst 'anr))) ,(snd 'anr)))
							`(orrd (iand ,not-same (Lsyl (bi2i (!! sxd_from1At j)) (Lsyl (!! iex j) (iand ,(fst 'anl) ,(snd 'anr))))))))
					(eori
						(!! xPut j xSetS (iand ,(tr (fst 'anl) (sym (up1 'anr))) ,(in `(orld (iand anr ,(snd 'anl))))))
						(Lsyl (imp (!! eximd j (exp (iand ,(fst 'anr)
									,(in `(orrd (iand (mtd anl (exp ,(tr (down (fst 'anr)) (up1 'anr)))) ,(snd 'anr))))))))
							(iand anl (Lsyl (bi1i (!! sxd_from1At j)) anr)))))))
		(theorem F lcsRaise ((M class) (a w set)) #"sxd_from1 (yb_set M a w) = yb_set (sxd_from1 M) (ms a) w"
			'(ax_mp tru (!! mAbsCond p (!! exeqd i1 (!! exeqd v1 (aneq2d (La1i (!! lcsRaiseIn j))))))))
		(theorem F lcsFirstAt ((V M class) (i w set) (bound j set))
			#"i = mz /\ w = V \/ E. j (i = ms j /\ pr j w e. M) <-> i = mz /\ w = V \/ ~ i = mz /\ pr i w e. sxd_from1 M"
			`(ibii
				(eori orl (Lsyl orr (iand
					(!! eex j (Lsyl inot (exp (sylc absurd (La1i smMsNe) ,(tr (sym 'anr) (fst 'anl))))))
					(bi2i (!! sxd_from1At j)))))
				(eori orl (Lsyl orr (Lsyl (bi1i (!! sxd_from1At j)) anr)))))
		(theorem F lcsFirst ((V M class)) #"sxd_cons V M = yb_set (sxd_from1 M) mz V"
			'(ax_mp tru (!! mAbsCond p (!! exeqd i1 (!! exeqd v1 (aneq2d (La1i (!! lcsFirstAt j))))))))
		(theorem F lcsCons ((M class) (v a w set)) #"sxd_cons v (yb_set M a w) = yb_set (sxd_cons v M) (ms a) w"
			`(ax_mp tru ,(tr '(La1i lcsFirst)
				(tr (set-eq '(La1i lcsRaise) refl refl)
					(tr '(La1i (ax_mp (mt Teqcom smMsNe) lpfSwap)) (sym (set-eq '(La1i lcsFirst) refl refl)))))))
		(define F
			(fold (over-classes '(M)) F
				(list (list 'lcsRaise '(a w) "sxd_from1 (yb_set M a w) = yb_set (sxd_from1 M) (ms a) w")
					(list 'lcsCons '(v a w) "sxd_cons v (yb_set M a w) = yb_set (sxd_cons v M) (ms a) w"))))
		(theorem F lcsMsSet ((N class)) #"xSet (ms (natv N))" '(lpqMsSet sxd_natvSet))
		(theorem F lcsMsSet2 ((N class)) #"xSet (ms (ms (natv N)))" '(lpqMsSet lcsMsSet))
		(theorem F lcsFromC ((A B class)) #"A = B -> sxd_from1 A = sxd_from1 B" (proof (by congr)))
		(theorem F lcsUnderC ((V A B class)) #"A = B -> sxd_cons V A = sxd_cons V B" (proof (by congr)))
		# 2 values before a map with 1 entry more, from 1 on
		(theorem F lcsTwo ((M A W E K class) (he #"xSet E") (hk #"xSet K") (hw #"xSet W"))
			#"sxd_from1 (sxd_cons E (sxd_cons K (yb_set M (natv A) W))) = yb_set (sxd_from1 (sxd_cons E (sxd_cons K M))) (ms (ms (ms (natv A)))) W"
			`(ax_mp tru ,(tr '(Lsyl lcsFromC (Lsyl lcsUnderC (La1i (lcsConsAt hk sxd_natvSet hw))))
				(tr '(Lsyl lcsFromC (La1i (lcsConsAt he lcsMsSet hw))) '(La1i (lcsRaiseAt lcsMsSet2 hw))))))
		(theorem F lcsPair ((E K class) (he #"xSet E") (hk #"xSet K")) #"sxd_from1 (sxd_cons E (sxd_cons K mz)) = yb_set (yb_set mz u1 E) u2 K"
			(let ((zero '(xSetN pZeroNat)))
				`(ax_mp tru ,(tr `(Lsyl lcsFromC (Lsyl lcsUnderC ,(tr '(La1i lcsFirst) (set-eq '(La1i sxd_from1Z) refl refl))))
					(tr `(Lsyl lcsFromC (La1i (lcsConsAt he ,zero hk)))
						(tr `(La1i (lcsRaiseAt (lpqMsSet ,zero) hk))
							(set-eq
								(tr `(Lsyl lcsFromC ,(tr '(La1i lcsFirst) (set-eq '(La1i sxd_from1Z) refl refl)))
									(tr `(La1i (lcsRaiseAt ,zero he)) (set-eq '(La1i sxd_from1Z) '(La1i (ax_mp sxb_u1 Teqcom)) refl)))
								'(La1i (mEqTr (ax_mp (ax_mp sxb_u1 Teqcom) Tsuceq) (ax_mp sxb_u2 Teqcom))) refl)))))))

		# -- A list with 1 name more
		(define nat-sized '(ax_mp sxt_NatSized sx_isListSized))
		(define (cons-ty h l) (mp* 'sx_isList_Cons `(Lsyl sx_isNat_el ,h) l))
		(define (one x) (cons-ty x '(La1i sx_isList_Nil)))
		(define (more-ty l x) (mp* 'list_appendTy l (one x) '(La1i sxt_NatSized)))
		(generate F (λ (env mutation)
			(let ((row (λ (name vars hyps f more) (equation env (list name vars hyps (cons f more))))) (typed '((sx_isNat H) (sx_isList (sxt_Nat) L))) (cell '(sx_Cons H L)))
				(list
					(row 'lcsLenNil '() '((sx_sized (sx_Nil))) 'list_len '((sx_Nil)))
					(row 'lcsLenCons '(H L) (cons `(sx_sized ,cell) typed) 'list_len (list cell))
					(row 'lcsSavedNil '(I) '((sx_sized (sx_Nil)) (sx_isNat I)) 'lps_saved '((sx_Nil) I))
					(row 'lcsSavedCons '(H L I) (append (cons `(sx_sized ,cell) typed) '((sx_isNat I))) 'lps_saved (list cell 'I))))))
		(theorem F lcsLenTy ((A class)) #"sx_isList sxt_Nat A -> sx_isNat (list_len A)" (mp* 'list_lenTy 'Lid '(La1i sxt_NatSized)))
		(theorem F lcsLen ((H L class)) #"sx_isNat H /\ sx_isList sxt_Nat L -> natv (list_len (sx_Cons H L)) = ms (natv (list_len L))"
			(tr `(Lsyl natvEq ,(mp* 'lcsLenCons `(Lsyl ,nat-sized ,(cons-ty 'anl 'anr)) 'anl 'anr)) '(Lsyl sxa_incV (Lsyl lcsLenTy anr))))
		(theorem F lcsNatvC ((A B class)) #"A = B -> natv (list_len A) = natv (list_len B)" (proof (by congr)))
		(theorem F lcsNatsC ((A B class)) #"A = B -> sxd_nats A = sxd_nats B" (proof (by congr)))
		(theorem F lcsValuesC ((A B class)) #"A = B -> lpd_values A = lpd_values B" (proof (by congr)))
		(def F local lcsMore ((A X class)) class #"list_append A (sx_Cons X sx_Nil)")
		(def F local lcsGrows ((X A class)) wff
			#"natv (list_len (lcsMore A X)) = ms (natv (list_len A)) /\ (sxd_nats (lcsMore A X) = yb_set (sxd_nats A) (natv (list_len A)) (natv X) /\ lpd_values (lcsMore A X) = yb_set (lpd_values A) (natv (list_len A)) ll_value)")
		(theorem F lcsMoreNil ((X class)) #"sx_isNat X -> lcsMore sx_Nil X = sx_Cons X sx_Nil" `(Lsyl abs_appNilT (Lsyl sx_indSet ,(one 'Lid))))
		(define nil-is `(ax_mp (ax_mp sx_isList_Nil ,nat-sized) lcsLenNil))
		(theorem F lcsLenZero () #"natv (list_len sx_Nil) = mz" (list 'ax_mp 'tru (tr `(Lsyl natvEq (La1i ,nil-is)) '(La1i natv_Z))))
		(define value-set (tset '(3 . 0)))
		(theorem F lcsGrowsNil ((X class)) #"sx_isNat X -> lcsGrows X sx_Nil"
			(let ((first (λ (cong of-cons nil)
					(chain `(Lsyl ,cong lcsMoreNil) of-cons
						'(La1i lcsFirst)
						(set-eq (tr `(Lsyl lcsFromC (La1i ,nil)) (tr '(La1i sxd_from1Z) (sym `(La1i ,nil)))) (sym '(La1i lcsLenZero)) refl)))))
				`(iand
					,(tr '(Lsyl lcsNatvC lcsMoreNil) '(Lsyl lcsLen (iand Lid (La1i sx_isList_Nil))))
					(iand
						,(first 'lcsNatsC (mp* 'sxd_natsCons 'Lid '(La1i sx_isList_Nil)) 'sxd_natsNil)
						,(first 'lcsValuesC (mp* 'lpd_valuesCons 'Lid '(La1i sx_isList_Nil)) 'lpd_valuesNil)))))
		(theorem F lcsGrowsCons ((X H L class)) #"(sx_isNat X /\ (sx_isNat H /\ sx_isList sxt_Nat L)) /\ lcsGrows X L -> lcsGrows X (sx_Cons H L)"
			(let* ((x (fst 'anl)) (h (fst (snd 'anl))) (l (snd (snd 'anl)))
					(app `(Lsyl abs_appCons (iand (Lsyl ,nat-sized ,(cons-ty h l)) (iand (Lsyl sx_indSet ,h) (iand (Lsyl sx_indSet ,l) (Lsyl sx_indSet ,(one x)))))))
					(len-of (λ (l) `(Lsyl lcsLen (iand ,h ,l))))
					(part (λ (cong of-cons ih set)
						(chain `(Lsyl ,cong ,app) (mp* of-cons h (more-ty l x))
							`(Lsyl lcsUnderC ,ih) `(La1i (lcsConsAt ,(if (eq? cong 'lcsNatsC) 'sxd_natvSet set) sxd_natvSet ,set))
							(set-eq (sym (mp* of-cons h l)) (sym (len-of l)) refl)))))
				`(iand
					,(chain `(Lsyl lcsNatvC ,app) (len-of (more-ty l x)) `(Lsyl Tsuceq ,(fst 'anr)) `(Lsyl Tsuceq ,(sym (len-of l))))
					(iand ,(part 'lcsNatsC 'sxd_natsCons (fst (snd 'anr)) 'sxd_natvSet) ,(part 'lcsValuesC 'lpd_valuesCons (snd (snd 'anr)) value-set)))))
		(theorem F lcsGrowsC ((X A B class)) #"A = B -> ((sx_isNat X -> lcsGrows X A) <-> (sx_isNat X -> lcsGrows X B))" (proof (by congr)))
		(theorem F lcsGrowsAll ((X A class)) #"sx_isList sxt_Nat A -> sx_isNat X -> lcsGrows X A"
			`(Lsyl (!! sx_abE u v lcsGrowsC)
				(!! sx_isListInd x l (ax_mp lcsGrowsNil (ax_mp sx_Nil_set (!! sx_abI u v lcsGrowsC)))
					(exp (exp (sylc (!! sx_abI u v lcsGrowsC) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
						(exp (Lsyl lcsGrowsCons (iand (iand anr (iand (Lsyl sx_isNat_elE (Lsyl sx_elOf ,(fst (fst 'anl)))) ,(snd (fst 'anl)))) (Lmpd anr (Lsyl (!! sx_abE u v lcsGrowsC) (Lsyl sx_elOf ,(snd 'anl)))))))))))))

		# -- The next free name behind the frame: after 3 names and those of A
		(define three (sxb-lit 3))
		(define three-ty (sxb-isnat 3))
		(def F local lcsFree ((A class)) class (str "nat_add (" three ") (list_len A)"))
		(theorem F lcsFreeTy ((A class)) #"sx_isList sxt_Nat A -> sx_isNat (lcsFree A)" (mp* 'nat_addTy `(La1i ,three-ty) 'lcsLenTy))
		(theorem F lcsAdd3 ((M N class)) #"M = Tb1 (Tb1 mz) /\ pNat N -> pAdd M N = ms (ms (ms N))" (proof (by lia :cert ((0 1)))))
		(theorem F lcsThreeIs () #"ms (ms (ms mz)) = Tb1 (Tb1 mz)" (proof (by lia)))
		(theorem F lcsPast ((N class)) #"pNat N -> paLT u2 (ms (ms (ms N)))" (proof (by lia)))
		(theorem F lcsFreeV ((A class)) #"sx_isList sxt_Nat A -> natv (lcsFree A) = ms (ms (ms (natv (list_len A))))"
			(tr (mp* 'sxa_addV `(La1i ,three-ty) 'lcsLenTy) `(Lsyl lcsAdd3 (iand ,(sxb-natv 3) (Lsyl natvNat lcsLenTy)))))
		(define more-list (more-ty 'anl 'anr))
		(theorem F lcsGrowsLen ((A X class)) #"sx_isList sxt_Nat A /\ sx_isNat X -> natv (list_len (lcsMore A X)) = ms (natv (list_len A))" (fst '(imp lcsGrowsAll)))
		(theorem F lcsGrowsNats ((A X class)) #"sx_isList sxt_Nat A /\ sx_isNat X -> sxd_nats (lcsMore A X) = yb_set (sxd_nats A) (natv (list_len A)) (natv X)"
			(fst (snd '(imp lcsGrowsAll))))
		(theorem F lcsGrowsValues ((A X class)) #"sx_isList sxt_Nat A /\ sx_isNat X -> lpd_values (lcsMore A X) = yb_set (lpd_values A) (natv (list_len A)) ll_value"
			(snd (snd '(imp lcsGrowsAll))))
		(theorem F lcsFreeMore ((A X class)) #"sx_isList sxt_Nat A /\ sx_isNat X -> natv (lcsFree (lcsMore A X)) = ms (natv (lcsFree A))"
			(chain `(Lsyl lcsFreeV ,more-list) (up1 (up1 (up1 'lcsGrowsLen))) (sym (up1 '(Lsyl lcsFreeV anl)))))
		(theorem F lcsFreeInc ((A X class)) #"sx_isList sxt_Nat A /\ sx_isNat X -> lcsFree (lcsMore A X) = nat_inc (lcsFree A)"
			(let ((ty '(Lsyl lcsFreeTy anl)))
				(mp* 'natvInj `(Lsyl lcsFreeTy ,more-list) `(Lsyl nat_incTy ,ty) (tr 'lcsFreeMore (sym `(Lsyl sxa_incV ,ty))))))
		(theorem F lcsFreeNone () #"natv (lcsFree sx_Nil) = Tb1 (Tb1 mz)"
			`(ax_mp tru ,(chain '(La1i (ax_mp sx_isList_Nil lcsFreeV)) (up1 (up1 (up1 '(La1i lcsLenZero)))) '(La1i lcsThreeIs))))
		(theorem F lcsFreeFirst () (str "lcsFree sx_Nil = " three)
			`(ax_mp tru ,(mp* 'natvInj '(La1i (ax_mp sx_isList_Nil lcsFreeTy)) `(La1i ,three-ty) (tr '(La1i lcsFreeNone) (sym (sxb-natv 3))))))

		# -- The arguments of the frame and the types of its block
		(def F local lcsFrame ((G K A class)) class #"sxd_from1 (sxd_cons (natv G) (sxd_cons (natv K) (sxd_nats A)))")
		(define (three-under p) `(Lsyl lcsUnderC (Lsyl lcsUnderC (Lsyl lcsUnderC ,p))))
		(define frame-set '(ax_mp (ax_mp (ax_mp sxd_spSet (ax_mp sxd_natvSet sxd_consSet)) (ax_mp sxd_natvSet sxd_consSet)) sxd_from1Set))
		(theorem F lcsFrameSet ((G K A class)) #"xSet (lcsFrame G K A)" frame-set)
		(theorem F lcsFrameNone ((G K class)) #"lcsFrame G K sx_Nil = yb_set (yb_set mz u1 (natv G)) u2 (natv K)"
			(list 'ax_mp 'tru (tr '(Lsyl lcsFromC (Lsyl lcsUnderC (Lsyl lcsUnderC (La1i sxd_natsNil)))) '(La1i (lcsPair sxd_natvSet sxd_natvSet)))))
		(theorem F lcsFrameMore ((G K A X class))
			#"sx_isList sxt_Nat A /\ sx_isNat X -> lcsFrame G K (lcsMore A X) = yb_set (lcsFrame G K A) (natv (lcsFree A)) (natv X)"
			(chain '(Lsyl lcsFromC (Lsyl lcsUnderC (Lsyl lcsUnderC lcsGrowsNats))) '(La1i (lcsTwo sxd_natvSet sxd_natvSet sxd_natvSet))
				(set-eq refl (sym '(Lsyl lcsFreeV anl)) refl)))
		(theorem F lcsRestC ((M N class)) #"M = N -> lpg_rest M = lpg_rest N" (proof (by congr)))
		(def F local lcsTyped ((A class)) wff #"lpd_rest A = lpg_rest (natv (lcsFree A))")
		(define env-set (tset '(4 . 0)))
		(define cont-set (tset '(5 . 0)))
		(theorem F lcsTypedNone () #"lcsTyped sx_Nil"
			`(ax_mp tru ,(chain (three-under '(La1i lpd_valuesNil)) '(La1i lcsFirst) (set-eq `(La1i (lcsPair ,env-set ,cont-set)) refl refl)
				'(La1i lpfRest3) `(Lsyl lcsRestC ,(sym '(La1i lcsFreeNone))))))
		(theorem F lcsTypedMore ((A X class)) #"(sx_isList sxt_Nat A /\ sx_isNat X) /\ lcsTyped A -> lcsTyped (lcsMore A X)"
			(let ((free '(Lsyl lcsFreeV (Lsyl anl anl))))
				(chain
					(three-under '(Lsyl lcsGrowsValues anl))
					`(Lsyl lcsUnderC (Lsyl lcsUnderC (La1i (lcsConsAt ,cont-set sxd_natvSet ,value-set))))
					`(Lsyl lcsUnderC (La1i (lcsConsAt ,env-set lcsMsSet ,value-set)))
					`(La1i (lcsConsAt ,value-set lcsMsSet2 ,value-set))
					(set-eq 'anr (sym free) refl)
					(sym `(Lsyl lpsTypes (iand (Lsyl natvNat (Lsyl lcsFreeTy (Lsyl anl anl)))
						(mpbird (Lsyl ordLtCongR ,free) (Lsyl lcsPast (Lsyl natvNat (Lsyl lcsLenTy (Lsyl anl anl))))))))
					`(Lsyl lcsRestC ,(sym '(Lsyl lcsFreeMore anl))))))

		# -- The rules of `lpg_saves`
		(define pair-set '(xSetP xSetS xSetS))
		(define two-set `(smSetSet (smSetSet ,(tset 0) (xSetP ,(tset 1) xSetS)) (xSetP ,(tset 2) xSetS)))
		(theorem F lcsBaseStep ((g k y i set)) #"mz = mz /\ y = pr mz (pr (yb_set (yb_set mz u1 g) u2 k) (pr (Tb1 u1) mz)) -> lpfStep g k i y" (with-dummies (d1 d2 d3 d4 d5) '(orld anr)))
		(define base-goes "lpg_saves g k mz (yb_set (yb_set mz u1 g) u2 k) (Tb1 u1) mz")
		(theorem F lcsBase ((g k set)) base-goes `(ax_mp mEqId ,(close-0 'lpfStepAt 'lcsBaseStep `(0 ,(the 'e two-set) 3 . 0))))
		(theorem F lcsKeepStep ((g k l a n r x u v y i set))
			#"((((mz = mz /\ u = pr l (pr a (pr n r))) /\ v = pr l (pr a (pr n r))) /\ y = pr (pr l x) (pr (yb_set a n x) (pr (ms n) (pr r n)))) /\ u es. i) /\ v es. i -> lpfStep g k i y"
			(proof (by decide lpfStep)))
		(define keep-goes "lpg_saves g k l a n r -> lpg_saves g k (pr l x) (yb_set a n x) (ms n) (pr r n)")
		(theorem F lcsKeep ((g k l a n r x set)) keep-goes
			(close-1 'lpfStepAt 'lcsKeepStep `((l . x) ,(the 'e `(smSetSet xSetS ,pair-set)) ,(the 'm 'smMsSet) r . n) refl 'Lid))
		(define F (fold (over-classes '()) F (list (list 'lcsBase '(g k) base-goes) (list 'lcsKeep '(g k l a n r x) keep-goes))))

		# -- The names L that wait are in the frame as A, and are R in its block, which is C as a list
		(def F local lcsLeft ((A C B class)) wff (str "sx_isList sxt_Nat B -> lps_saved (list_append A B) (" three ") = list_append C (lps_saved B (lcsFree A))"))
		(def F local lcsAfter ((A C class) (dummy b set)) wff #"A. b lcsLeft A C b")
		(theorem F lcsLeftC ((A C B D class)) #"B = D -> (lcsLeft A C B <-> lcsLeft A C D)" (proof (by congr)))
		(theorem F lcsAfterSet ((A C class) (b set)) #"lcsAfter A C -> lcsLeft A C b" (use-all '(b1) '(b) 'lcsLeftC))
		(theorem F lcsAfterAt ((A C B class)) #"lcsAfter A C -> lcsLeft A C B"
			'(exp (Lmpd anr (!! opsUse b1 (Lsyl sx_indSet anr) (mpbid (Lsyl lcsLeftC anr) (Lsyl lcsAfterSet (Lsyl anl anl)))))))
		(theorem F lcsAfterNone () #"lcsAfter sx_Nil sx_Nil"
			`(ax_mp tru (!! iald b (exp ,(tr
				(mp* 'lps_savedEq '(Lsyl abs_appNilT (Lsyl sx_indSet anr)) (sym '(La1i lcsFreeFirst)))
				(sym `(Lsyl abs_appNilT (Lsyl sx_indSet ,(mp* 'lps_savedTy 'anr '(La1i (ax_mp sx_isList_Nil lcsFreeTy)))))))))))
		(theorem F lcsAfterMore ((A C X class))
			#"((sx_isList sxt_Nat A /\ sx_isNat X) /\ sx_isList sxt_Nat C) /\ lcsAfter A C -> lcsAfter (lcsMore A X) (lcsMore C (lcsFree A))"
			(let* ((a (fst (fst (fst 'anl)))) (x (snd (fst (fst 'anl)))) (c (snd (fst 'anl))) (b 'anr) (set '(La1i ws_setSet)) (free `(Lsyl lcsFreeTy ,a))
					(more (cons-ty x b)) (next `(Lsyl lcsFreeInc ,(fst (fst 'anl)))) (rest (mp* 'lps_savedTy b `(Lsyl nat_incTy ,free))))
				`(!! iald b (exp ,(chain
					(mp* 'lps_savedEq `(Lsyl lcgAppOne (iand (iand ,a ,x) ,set)) refl)
					`(Lmpd ,more (Lsyl lcsAfterAt ,(snd 'anl)))
					(mp* 'list_appendEq refl (mp* 'lcsSavedCons `(Lsyl ,nat-sized ,more) x b free))
					(sym `(Lsyl lcgAppOne (iand (iand ,c ,free) (Lsyl sx_indSet ,rest))))
					(mp* 'list_appendEq refl (mp* 'lps_savedEq refl (sym next))))))))
		(def F local lcsSaved ((G K L A R C class)) wff
			#"(sx_isList sxt_Nat A /\ (lpg_saves (natv G) (natv K) L (lcsFrame G K A) (natv (lcsFree A)) R /\ lcsTyped A)) /\ ((lpc_names R C /\ sx_isList sxt_Nat C) /\ lcsAfter A C)")
		(theorem F lcsSavesC ((G K L R A B M N class)) #"A = B /\ M = N -> (lpg_saves G K L A M R <-> lpg_saves G K L B N R)" (proof (by congr)))
		(theorem F lcsSavedNone ((G K class)) #"lcsSaved G K mz sx_Nil mz sx_Nil"
			'(iani
				(iani sx_isList_Nil (iani (mpbir (ax_mp (iani lcsFrameNone lcsFreeNone) lcsSavesC) (lcsBaseAt sxd_natvSet sxd_natvSet)) lcsTypedNone))
				(iani (iani lcgNone sx_isList_Nil) lcsAfterNone)))
		(theorem F lcsFreeSet ((A class)) #"ws_isSet A -> xSet (lcsFree A)" (mp* 'nat_addSet `(La1i (ax_mp ,three-ty sx_indSet)) 'list_lenSet))
		(theorem F lcsSavedMore ((G K X class) (l a r c set))
			#"lcsSaved G K l a r c /\ sx_isNat X -> lcsSaved G K (pr l (natv X)) (lcsMore a X) (pr r (natv (lcsFree a))) (lcsMore c (lcsFree a))"
			(let* ((a (fst (fst 'anl))) (saves (fst (snd (fst 'anl)))) (typed (snd (snd (fst 'anl)))) (names (fst (fst (snd 'anl)))) (c (snd (fst (snd 'anl)))) (both `(iand ,a anr)))
				`(iand
					(iand ,(more-ty a 'anr) (iand
						(mpbird (Lsyl lcsSavesC (iand (Lsyl lcsFrameMore ,both) (Lsyl lcsFreeMore ,both)))
							(Lsyl (lcsKeepAt sxd_natvSet sxd_natvSet xSetS lcsFrameSet sxd_natvSet xSetS sxd_natvSet) ,saves))
						(Lsyl lcsTypedMore (iand ,both ,typed))))
					(iand
						(iand (Lsyl (lcgMoreAt xSetS xSetS (ax_mp ws_setSet lcsFreeSet)) (iand (Lsyl lcsFreeTy ,a) ,names)) ,(more-ty c `(Lsyl lcsFreeTy ,a)))
						(Lsyl lcsAfterMore (iand (iand ,both ,c) ,(snd (snd 'anl))))))))
		(def F local lcsIs ((G K L A class) (dummy r c set)) wff #"E. r E. c lcsSaved G K L A r c")
		(theorem F lcsSavedC ((G K L A R C S D class)) #"R = S /\ C = D -> (lcsSaved G K L A R C <-> lcsSaved G K L A S D)" (proof (by congr)))
		(theorem F lcsIsC ((G K L A M B class)) #"L = M /\ A = B -> (lcsIs G K L A <-> lcsIs G K M B)" (proof (by congr)))
		(theorem F lcsPut ((G K L A R C class) (hr #"xSet R") (hc #"xSet C")) #"lcsSaved G K L A R C -> lcsIs G K L A"
			`(!! xPut r1 hr (!! xPut c1 hc (mpbird (Lsyl lcsSavedC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lcsIsMore ((G K X class) (l a set)) #"lcsIs G K l a /\ sx_isNat X -> lcsIs G K (pr l (natv X)) (lcsMore a X)"
			(let ((free '(ax_mp ws_setSet lcsFreeSet)))
				(el 'anl (el-ex '(r c) (leaf
					`(Lsyl (lcsPut (xSetP xSetS sxd_natvSet) (ax_mp (ax_mp sx_Nil_set (ax_mp ,free sx_Cons_set)) (ax_mp ws_setSet list_appendSet)))
						(Lsyl lcsSavedMore (iand anr ,(snd 'anl)))))))))
		(def F local lcsPairs ((G K class) (dummy l a set)) class #"relationClass l a (lcsIs G K l a)")
		(define pairs-goes "pr l a e. lcsPairs G K <-> lcsIs G K l a")
		(theorem F lcsPair2 ((G K class) (l a set)) pairs-goes
			`(ax_mp (!! relationAt i1 y1 (exp (Lsyl lcsIsC (iand ,(eqs 'anl) ,(eqs 'anr))))) (ax_mp (ax_mp xEdge bicom) bitr)))
		(define F (fold (over-classes '(G K)) F (list (list 'lcsPair2 '(l a) pairs-goes))))
		(theorem F lcsNames ((G K A class) (l set)) #"lpc_names l A /\ sx_isList sxt_Nat A -> lcsIs G K l A"
			`(!! opsUse a1 (Lsyl sx_indSet anr)
				(mpbid (Lsyl lcsIsC (iand ,refl anr))
					(Lsyl (bi1i lcsPair2) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr))
						(Lsyl (!! lcgInduct l2 a2 x2 i2 y2 z2
								(ax_mp (ax_mp lcsSavedNone (lcsPut (xSetN pZeroNat) sx_Nil_set)) (bi2i (lcsPair2At (xSetN pZeroNat) sx_Nil_set)))
								(Lsyl (bi2i (lcsPair2At (xSetP xSetS sxd_natvSet) lcgAppSet)) (Lsyl lcsIsMore (anim1 (bi1i lcsPair2)))))
							,(fst 'anl)))))))
		# the frame as `lps_then` makes it, and the names of the rest of its call
		(def F local lcsKept ((G K L A R class)) wff
			(str "(lpg_saves (natv G) (natv K) L (sxd_from1 (sxd_nats (sx_Cons G (sx_Cons K A)))) (natv (lcsFree A)) R /\\ lcsTyped A) /\\ lpc_names (pr R mz) (lps_saved A (" three "))"))
		(theorem F lcsKeptC ((G K L A R S class)) #"R = S -> (lcsKept G K L A R <-> lcsKept G K L A S)" (proof (by congr)))
		(theorem F lcsNamesC ((L A M B class)) #"L = M /\ A = B -> (lpc_names L A <-> lpc_names M B)" (proof (by congr)))
		(theorem F lcsFrameOf ((G K A class)) #"(sx_isNat G /\ sx_isNat K) /\ sx_isList sxt_Nat A -> sxd_from1 (sxd_nats (sx_Cons G (sx_Cons K A))) = lcsFrame G K A"
			`(Lsyl lcsFromC ,(tr (mp* 'sxd_natsCons (fst 'anl) (cons-ty (snd 'anl) 'anr)) `(Lsyl lcsUnderC ,(mp* 'sxd_natsCons (snd 'anl) 'anr)))))
		(theorem F lcsKeptOf ((G K A class) (l r c set)) #"((sx_isNat G /\ sx_isNat K) /\ lpc_names l A) /\ lcsSaved G K l A r c -> lcsKept G K l A r"
			(let ((names (snd 'anl)) (a (fst (fst 'anr))) (zero '(La1i sx_isNat_Z)) (nil '(La1i sx_isList_Nil)))
				`(iand
					(iand
						(mpbird (Lsyl lcsSavesC (iand (Lsyl lcsFrameOf (iand ,(fst 'anl) ,a)) ,refl)) ,(fst (snd (fst 'anr))))
						,(snd (snd (fst 'anr))))
					(mpbid
						(Lsyl lcsNamesC (iand (sylc xPairEq ,refl (La1i natv_Z))
							,(sym (chain
								(mp* 'lps_savedEq (sym (snd (fst `(Lsyl lcgNames (iand ,names ,a))))) refl)
								`(Lmpd ,nil (Lsyl lcsAfterAt ,(snd (snd 'anr))))
								(mp* 'list_appendEq refl (mp* 'lcsSavedNil `(La1i (ax_mp sx_isList_Nil ,nat-sized)) `(Lsyl lcsFreeTy ,a)))))))
						(Lsyl (lcgMoreAt xSetS xSetS sx_Z_set) (iand ,zero ,(fst (fst (snd 'anr)))))))))
		(theorem F lcsSaves ((G K A class) (l set) (bound r set))
			#"((sx_isNat G /\ sx_isNat K) /\ sx_isList sxt_Nat A) /\ lpc_names l A -> E. r lcsKept G K l A r"
			(el '(Lsyl lcsNames (iand anr (Lsyl anr anl))) (el-ex '(r1 c) (leaf
				`(!! xPut r xSetS (mpbird (Lsyl lcsKeptC anr) (Lsyl lcsKeptOf (iand (iand ,(fst (fst (up 2))) ,(snd (up 2))) ,(at 2 1)))))))))))
