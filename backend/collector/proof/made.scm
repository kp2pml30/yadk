# The program makes the object that its ghost makes, under a name of its own
(define-library (backend collector proof made)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym halves)
		(only (backend collector proof pure) ref-kind)
		(only (backend collector proof objects) parts)
		(prefix (only (backend collector proof objects) F) backend/collector/proof/objects:)
		(prefix (only (backend object proof newstore) F) backend/object/proof/newstore:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/made"))
		(import-unit F backend/collector/proof/objects:F)
		(import-unit F backend/object/proof/newstore:F)
		(define F (congr-lemmas F '((cgf_heap 3 #t))))
		(define str string-append)
		(define obj (pS V V V V V))
		(define (set-at u) `(La1i (obl_setAt ,V ,u)))

		# --The map with 1 name more
		(def F cgf_grown ((A class) (p q set) (M class) (dummy o v set)) wff
			#"A. o A. v (pr o v e. M <-> o = p /\ v = q \/ (~ o = p /\ ~ v = q) /\ pr o v e. A)")
		(theorem F cgf_grownAt ((A M class) (p q set) (bound o v set))
			#"cgf_grown A p q M -> (pr o v e. M <-> o = p /\ v = q \/ (~ o = p /\ ~ v = q) /\ pr o v e. A)" (inst '(o v)))
		(theorem F pub cgf_grownTurn ((A M class) (p q set)) #"cgf_grown A p q M -> cgf_grown (cgf_turn A) q p (cgf_turn M)"
			(all '(v o) `(ibid
				(syl5 (bi1i cgf_turnAt) (syl6 (orim ancom (anim ancom (bi2i cgf_turnAt))) (bi1d (!! cgf_grownAt o v))))
				(syl6 (bi2i cgf_turnAt) (syl5 (orim ancom (anim ancom (bi1i cgf_turnAt))) (bi2d (!! cgf_grownAt o v)))))))
		(theorem F cgf_domIs ((I Q class) (v set) (bound e set)) #"v = Q -> E. e pr v e e. I -> E. e pr Q e e. I" '(!! eximd e (Lsyl xElL (Lsyl xEq1 Lid))))
		# a name of the store is not one that it does not have
		(theorem F cgf_notFresh ((I class) (v q set) (bound e set)) #"~ E. e pr q e e. I -> E. e pr v e e. I -> ~ v = q"
			`(exp (mtd anl (exp ,(mps '(!! cgf_domIs e) 'anr 'anlr)))))
		(theorem F cgf_nullNe ((I class) (q set) (bound e set)) #"~ E. e pr q e e. I -> E. e pr mz e e. I -> ~ mz = q"
			(of-names `((v ,(num 0))) '(imp (not (ex e (wcel (pr q e) I))) (imp (ex e (wcel (pr v e) I)) (not (= v q)))) '(!! cgf_notFresh e)))
		(theorem F cgf_nullIn ((A H I class) (bound e set)) #"cgf_in A H I -> pr mz mz e. A -> E. e pr mz e e. H /\ E. e pr mz e e. I"
			(of-names `((o ,(num 0)) (v ,(num 0)))
				'(imp (cgf_in A H I) (imp (wcel (pr o v) A) (and (ex e (wcel (pr o e) H)) (ex e (wcel (pr v e) I))))) '(!! cgf_inAt o v e)))
		(theorem F cgf_grownSet ((A H I class) (p q set) (bound e set))
			#"(~ E. e pr p e e. H /\ ~ E. e pr q e e. I) /\ cgf_in A H I -> cgf_grown A p q (yb_set A p q)"
			(all '(o v) `(bitrd ,(set-at V) (oreq2d (ibid
				(exp (iand (iand ,(fst 'anr) ,(mps '(!! cgf_notFresh e) '(Lsyl anlr anl) (snd (mps '(!! cgf_inAt o v e) '(Lsyl anr anl) (snd 'anr))))) ,(snd 'anr)))
				(exp (iand ,(pth 'anr 'anl 'anl) ,(snd 'anr))))))))
		(theorem F cgf_grownNull ((A M class) (p q set)) #"cgf_grown A p q M -> (~ mz = p /\ ~ mz = q) /\ pr mz mz e. A -> pr mz mz e. M"
			(of-names `((o ,(num 0)) (v ,(num 0)))
				'(imp (cgf_grown A p q M) (imp (and (and (not (= o p)) (not (= v q))) (wcel (pr o v) A)) (wcel (pr o v) M)))
				'(exp (mpbird (Lsyl (!! cgf_grownAt o v) anl) (orrd anr)))))
		# what GROWN gives for the pair of o and V, which is in the map by AT
		(define (of-grown grown v at) `(mpbid (Lsyl (!! cgf_grownAt o ,v) ,grown) ,at))
		(theorem F cgf_grownFun ((A M class) (p q set) (bound o v w set)) #"cgf_grown A p q M /\ cgf_names A -> pr o v e. M -> pr o w e. M -> v = w"
			(let ((w-case (of-grown (fst (up 3)) 'w (at 3 2))))
				`(exp (exp (Lmpd ,(of-grown (fst (up 2)) 'v 'anlr) (eord
					(exp (Lmpd ,w-case (eord
						(exp (mEqTrd ,(snd 'anlr) ,(sym (snd 'anr))))
						(exp (sylc absurd ,(pth 'anr 'anl 'anl) ,(fst 'anlr))))))
					(exp (Lmpd ,w-case (eord
						(exp (sylc absurd ,(pth 'anlr 'anl 'anl) ,(fst 'anr)))
						(exp ,(mps '(!! cgf_namesFun o v w) (snd (up 4)) (snd 'anlr) (snd 'anr))))))))))))
		(theorem F cgf_grownNames ((A M class) (p q set)) #"(cgf_grown A p q M /\ cgf_names A) /\ (~ mz = p /\ ~ mz = q) -> cgf_names M"
			`(iand ,(mps 'cgf_grownNull 'anll '(iand anr (Lsyl cgf_namesNull anlr))) (iand
				,(all '(o v w) '(Lsyl (!! cgf_grownFun o v w) anl))
				,(all '(o o1 v) `(exp (exp ,(mps '(!! cgf_grownFun v o o1)
					`(iand (Lsyl cgf_grownTurn ,(pth (up 2) 'anl 'anl)) (Lsyl cgf_namesTurn ,(pth (up 2) 'anl 'anr)))
					'(Lsyl (bi2i cgf_turnAt) anlr) '(Lsyl (bi2i cgf_turnAt) anr))))))))
		(theorem F cgf_lessTurn ((A M class)) #"cgf_less A M -> cgf_less (cgf_turn A) (cgf_turn M)"
			(all '(v o) `(syl5 (bi1i cgf_turnAt) (syl6 (bi2i cgf_turnAt) (!! cgf_lessAt o v)))))

		# --The slots of a new object
		(def F local cgf_blank ((S class) (dummy i x set)) wff #"A. i A. x (pr i x e. S -> x = yo_ofObj mz)")
		(theorem F cgf_blankAt ((S class) (bound i x set)) #"cgf_blank S -> pr i x e. S -> x = yo_ofObj mz" (inst '(i x)))
		(theorem F cgf_blankRep ((S N class)) #"S = seq_rep (yo_ofObj mz) N -> cgf_blank S"
			(all '(i x) `(exp ,(snd `(Lsyl (bi1i seq_repAt) (Lsyl (bi2i xEdge) (mpbid ,(congr 'congr_wcel same 'anl) anr)))))))
		(theorem F cgf_slotsBlank ((A S class)) #"cgf_names A /\ cgf_blank S -> cgf_slots A S S"
			# the slot has X, and Y is put for it on the other side
			(let ((half (λ (x y flip) (let ((x-is (mps `(!! cgf_blankAt i ,x) '(Lsyl anr anll) 'anlr)))
						`(!! xPut ,y ,V (iand
							(mpbird ,(apply congr (cons 'congr_cgf_any (cons same (flip (list x-is `(mEqTrd anr ,x-is)))))) (Lsyl cgf_anyNull ,(pth 'anl 'anl 'anl)))
							(sylc xElL (Lsyl xEq2 ,(sym 'anr)) anlr)))))))
				(halves 'i 'x 'y (half 'x 'y (λ (l) l)) (half 'y 'x reverse))))

		# --The stores
		(theorem F cgf_toNew ((A H I M class) (p q k r b s d set))
			#"((cgf_grown A p q M /\ cgf_less A M) /\ cgf_slots M s s) /\ cgf_to A H I -> cgf_to M (yb_set H p (yo_object k r b s d)) (yb_set I q (yo_object k r b s d))"
			(let* ((in (λ (p) `(mpbird ,(set-at obj) ,p))) (grown (λ (d . path) (apply pth (cons (up d) (cons 'anl path)))))
					(eqs (parts (snd (at 5 3)))) (v-case (of-grown (grown 3 'anl 'anl) 'v (at 3 1))))
				(all '(o v k1 r1 b1 s1 d1) `(exp (exp (Lmpd (mpbid ,(set-at obj) anr) (eord
					(exp (Lmpd ,v-case (eord
						(exp (!! xPut t ,V (iand
							(mpbird ,(congr 'congr_cgf_slots same (list-ref eqs 3) 'anr) ,(grown 5 'anr))
							,(in `(orld (iand ,(snd 'anlr) ,(congr 'congr_yo_object (list-ref eqs 0) (list-ref eqs 1) (list-ref eqs 2) 'anr (list-ref eqs 4))))))))
						(exp (sylc absurd ,(pth 'anr 'anl 'anl) ,(fst 'anlr))))))
					(exp (Lmpd ,v-case (eord
						(exp (sylc absurd ,(fst 'anlr) ,(fst 'anr)))
						(exp (Lmpd ,(mps '(!! cgf_toAt o v k1 r1 b1 s1 d1 t) (snd (up 4)) (snd 'anr) (snd 'anlr)) (!! eximd t (animd
							(Lsyl cgf_slotsLess ,(grown 4 'anl 'anr))
							(exp ,(in `(orrd (iand ,(pth 'anlr 'anl 'anr) anr))))))))))))))))))
		(theorem F cgf_inNew ((A H I M U W class) (p q set) (hU #"xSet U") (hW #"xSet W"))
			#"cgf_grown A p q M /\ cgf_in A H I -> cgf_in M (yb_set H p U) (yb_set I q W)"
			(named (all '(o v) `(exp (Lmpd ,(of-grown 'anll 'v 'anr) (eord
				(La1i (iand (Lsyl (!! cgf_domPut e hU) anl) (Lsyl (!! cgf_domPut e hW) anr)))
				(exp (Lmpd ,(mps '(!! cgf_inAt o v e) (pth 'anl 'anl 'anr) (snd 'anr))
					(La1i (iand (Lsyl (!! cgf_domSet e hU) anl) (Lsyl (!! cgf_domSet e hW) anr)))))))))))
		(theorem F cgf_onlyNew ((A I M U class) (p q set))
			#"(cgf_grown A p q M /\ cgf_less A M) /\ cgf_only A I -> cgf_only M (yb_set I q U)"
			(all '(v e) `(exp (Lmpd (mpbid ,(set-at V) anr) (eord
				(exp (!! xPut o ,V (mpbird (Lsyl (!! cgf_grownAt o v) ,(pth (up 3) 'anl 'anl)) (orld (iand anr ,(fst 'anlr))))))
				(exp (Lmpd ,(mps '(!! cgf_onlyAt o v e) (snd (up 2)) (snd 'anr)) (!! eximd o (Lsyl (!! cgf_lessAt o v) ,(pth (up 2) 'anl 'anr))))))))))
		(theorem F cgf_heapNew ((A H I class) (p q k r b s d set) (bound e set))
			#"(cgf_heap A H I /\ (~ E. e pr p e e. H /\ ~ E. e pr q e e. I)) /\ cgf_blank s -> cgf_heap (yb_set A p q) (yb_set H p (yo_object k r b s d)) (yb_set I q (yo_object k r b s d))"
			(let* ((old 'anll) (sim `(Lsyl cgf_simOf ,old)) (names `(Lsyl cgf_heapNames ,old)) (in (pth sim 'anl 'anr)) (fresh 'anlr)
					(grown `(Lsyl (!! cgf_grownSet e) (iand ,fresh ,in))) (null (mps '(!! cgf_nullIn e) in `(Lsyl cgf_namesNull ,names)))
					(less `(Lsyl (!! cgf_heapLess e) (iand ,old ,(fst fresh))))
					(new-names `(Lsyl cgf_grownNames (iand (iand ,grown ,names)
						(iand ,(mps '(!! cgf_nullNe e) (fst fresh) (fst null)) ,(mps '(!! cgf_nullNe e) (snd fresh) (snd null))))))
					(slots `(Lsyl cgf_slotsBlank (iand ,new-names anr))))
				`(Lsyl cgf_heapI (iand
					(iand (iand ,new-names (Lsyl (cgf_inNew ,obj ,obj) (iand ,grown ,in))) (iand
						(Lsyl cgf_toNew (iand (iand (iand ,grown ,less) ,slots) ,(pth sim 'anr 'anl)))
						(Lsyl cgf_toNew (iand (iand (iand (Lsyl cgf_grownTurn ,grown) (Lsyl cgf_lessTurn ,less)) (Lsyl (bi1i cgf_slotsTurn) ,slots)) ,(pth sim 'anr 'anr)))))
					(Lsyl cgf_onlyNew (iand (iand ,grown ,less) (Lsyl cgf_onlyOf ,old)))))))

		# --A name for the new object
		(def F cgf_below ((H P class) (dummy o e set)) wff #"A. o A. e (pr o e e. H -> paLT o P)")
		(def F cgf_bounded ((H class) (dummy p set)) wff #"E. p (pNat p /\ cgf_below H p)")
		(define F (congr-lemmas F '((cgf_below 2 #t) (cgf_bounded 1 #t))))
		(theorem F cgf_belowAt ((H P class) (bound o e set)) #"cgf_below H P -> E. e pr o e e. H -> paLT o P" `(Lcom12 (!! eex e (Lcom12 ,(inst '(o e))))))
		(def F cgf_domIn ((I H class) (dummy o e set)) wff #"A. o (E. e pr o e e. I -> E. e pr o e e. H)")
		(theorem F cgf_domAt ((I H class) (bound o e set)) #"cgf_domIn I H -> E. e pr o e e. I -> E. e pr o e e. H" (inst '(o)))
		(theorem F cgf_belowDom ((H I P class)) #"cgf_domIn I H -> cgf_below H P -> cgf_below I P"
			(named `(exp ,(all '(o e) `(exp ,(mps '(!! cgf_belowAt o e) 'anlr (mps '(!! cgf_domAt o e) 'anll (ex '(e) 'anr))))))))
		(theorem F pub cgf_boundedDom ((H I class)) #"cgf_domIn I H -> cgf_bounded H -> cgf_bounded I" (named '(!! eximd p (anim2d cgf_belowDom))))
		(theorem F cgf_ltSelf ((P class)) #"pNat P -> ~ paLT P P" (proof (by lia)))
		(theorem F cgf_ltMore ((P X class)) #"pNat P /\ pNat X -> paLT X P -> paLT X (ms P)" (proof (by lia :cert ((0 1)))))
		(theorem F cgf_ltNext ((P class) (bound x set)) #"pNat P -> paLT x P -> paLT x (ms P)"
			'(exp (sylc cgf_ltMore (iand anl (Lsyl indNatCv (sylc bkS_fltFin anr anl))) anr)))
		(theorem F cgf_ltThis ((P X class)) #"pNat P -> X = P -> paLT X (ms P)" (proof (by lia :cert ((0 1)))))
		(theorem F cgf_belowOf ((H P class) (q set) (bound e set)) #"cgf_below H P -> E. e pr q e e. H -> paLT q P"
			(of-names `((o ,V)) '(imp (cgf_below H P) (imp (ex e (wcel (pr o e) H)) (paLT o P))) '(!! cgf_belowAt o e)))
		(theorem F cgf_belowFresh ((H class) (p set) (bound e set)) #"pNat p /\ cgf_below H p -> ~ E. e pr p e e. H"
			`(mtd (Lsyl cgf_ltSelf anl) (Lsyl (!! cgf_belowOf e) anr)))
		(theorem F cgf_belowSet ((H U class) (p set)) #"pNat p /\ cgf_below H p -> cgf_below (yb_set H p U) (ms p)"
			(all '(o e) `(exp (Lmpd (mpbid ,(set-at V) anr) (eord
				(exp ,(mps 'cgf_ltThis (pth 'anl 'anl 'anl) (fst 'anr)))
				(exp ,(mps '(!! cgf_ltNext o) (pth 'anl 'anl 'anl) (mps '(!! cgf_belowAt o e) (pth 'anl 'anl 'anr) (ex '(e) (snd 'anr))))))))))
		(theorem F cgf_boundedSet ((H U class) (p set)) #"pNat p /\ cgf_below H p -> cgf_bounded (yb_set H p U)"
			(named `(!! xPut p1 obl_msSet (iand (mpbird (Lsyl obl_natC anr) (Lsyl pSuccNat anll)) (mpbird ,(congr 'congr_cgf_below same 'anr) (Lsyl cgf_belowSet anl))))))

		# --What the ghost made, and the same in the program
		(theorem F cgf_makesE ((I R B V J class) (bound e set))
			#"yo_makes I R B V J /\ ~ (R = mz /\ B = mz) -> (pNat V /\ ~ E. e pr V e e. I) /\ J = yb_set I V (yo_object yo_refKind R B (seq_rep (yo_ofObj mz) R) (seq_rep mz B))"
			`(Lmpd anl (eord (exp (sylc absurd anlr ,(fst 'anr))) (exp ,(snd 'anr)))))
		(theorem F cgf_newSets ((A I V J class) (h r b set) (bound o i set))
			#"(cgf_heap A h I /\ cgf_bounded h) /\ (pNat r /\ pNat b) -> yo_makes I r b V J /\ ~ (r = mz /\ b = mz) -> E. o E. i (yo_makes h r b o i /\ (cgf_heap (yb_set A o V) i J /\ cgf_bounded i))"
			# in the context: 1 what the ghost did, 2 that by parts, 3 V as q, 4 the kind k, 5 the slots s, 6 the octets d, 7 the name p, 8 o, 9 i
			(let* ((is (λ (i) (at 9 i))) (nat-p (fst (is 7))) (fresh `(Lsyl (!! cgf_belowFresh e) ,(is 7))) (q-is (snd (is 3)))
					(fresh-q `(mtd ,(pth (is 2) 'anl 'anr) (Lsyl (!! cgf_domIs e) ,q-is)))
					(made `(mEqTrd ,(snd (is 2)) ,(congr 'congr_yb_set same (sym q-is) (congr 'congr_yo_object (sym (is 4)) same same (sym (is 5)) (sym (is 6)))))))
				(named `(exp (Lmpd (Lsyl (!! cgf_makesE e) anr) (exp (!! opsUseNat q ,(pth 'anr 'anl 'anl) (!! opsUse k (La1i ,ref-kind)
					(Lmpd (Lsyl (!! obl_repSet s ,(pS (num 1) (num 0))) ,(pth (up 4) 'anr 'anl)) ,(elim '(s) `(Lmpd
						(Lsyl (!! obl_repSet d ,(num 0)) ,(pth (up 5) 'anr 'anr)) ,(elim '(d) `(Lmpd ,(pth (up 6) 'anl 'anr) ,(elim '(p)
							`(!! xPut o ,V (!! xPut i (abp_setSet ,V ,(pS V obj)) (iand
								(mpbird ,(congr 'congr_yo_makes same same same 'anlr `(mEqTrd anr ,(congr 'congr_yb_set same same same)))
									(Lsyl (!! obl_newMap e) (iand (iand ,(snd (is 1)) (iand ,nat-p ,fresh)) (iand ,(is 4) (iand ,(is 5) ,(is 6))))))
								(iand
									(mpbird ,(congr 'congr_cgf_heap (congr 'congr_yb_set same 'anlr (sym q-is)) 'anr made)
										(Lsyl (!! cgf_heapNew e) (iand (iand ,(pth (up 9) 'anl 'anl) (iand ,fresh ,fresh-q)) (Lsyl cgf_blankRep ,(is 5)))))
									(mpbird (Lsyl congr_cgf_bounded anr) (Lsyl cgf_boundedSet ,(is 7)))))))))))))))))))))
		(theorem F pub cgf_new ((A I R B V J class) (h set) (bound o i set))
			#"(cgf_heap A h I /\ cgf_bounded h) /\ (pNat R /\ pNat B) -> yo_makes I R B V J /\ ~ (R = mz /\ B = mz) -> E. o E. i (yo_makes h R B o i /\ (cgf_heap (yb_set A o V) i J /\ cgf_bounded i))"
			(let* ((r-is (snd 'anlr)) (b-is (snd 'anr)) (makes (congr 'congr_yo_makes same r-is b-is same same)))
				(named `(exp (!! opsUseNat r ,(pth 'anl 'anr 'anl) (!! opsUseNat b ,(pth 'anl 'anl 'anr 'anr) (Lmpd
					,(mps '(!! cgf_newSets o i) `(iand ,(fst (up 3)) (iand (Lsyl indNatCv ,(fst 'anlr)) (Lsyl indNatCv ,(fst 'anr))))
						`(mpbird (aneqd ,makes (noteqd (aneqd (Lsyl Teqeq1 ,r-is) (Lsyl Teqeq1 ,b-is)))) ,(at 3 1)))
					(!! eximd o (!! eximd i (anim1d (bi1d ,makes)))))))))))))
