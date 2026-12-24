# The parallel move
(define-library (backend amd64-baseline proof moveall)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(prefix (only (backend amd64-baseline proof movelen) F) backend/amd64-baseline/proof/movelen:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/moveall"))
		(import-unit F backend/amd64-baseline/proof/movelen:F)
		(define same '(La1i mEqId))
		(define isZ `(La1i ,(sxb-isnat 0)))
		(define natZ `(Lsyl natvNat ,isZ))

		(def F abl_butRax ((Z S class) (dummy i set)) wff #"A. i (~ i = mz -> x_reg S i = x_reg Z i) /\ (pNat (x_reg Z x_rax) -> pNat (x_reg S x_rax))")
		(theorem F abl_butSame ((G wff) (Z S class) (bound i set) (h #"G -> x_reg S i = x_reg Z i")) #"G -> abl_butRax Z S"
			`(iand (!! iald i (a1d h)) (exp (mpbird (Lsyl bNatCong (!! opsUse i (La1i (xSetN pZeroNat))
				,(tr '(Lsyl abl_regOf (opsSym anr)) `(Lsyl h ,(up 2)) '(Lsyl abl_regOf anr)))) anr))))
		(def F abl_end ((N X V E L T J Z P class) (dummy s m set)) wff #"A. s A. m (abl_butRax Z s /\ m e. P -> abl_does N X V E L T J s m)")
		(theorem F abl_endCg ((N X V E L T J Z P R S M H class))
			#"R = S /\ M = H -> ((abl_butRax Z R /\ M e. P -> abl_does N X V E L T J R M) <-> (abl_butRax Z S /\ H e. P -> abl_does N X V E L T J S H))"
			'(:steps (by congr)))
		(theorem F pub abl_endAt ((N X V E L T J Z P class) (s m set))
			#"abl_end N X V E L T J Z P -> abl_butRax Z s /\ m e. P -> abl_does N X V E L T J s m"
			`(Lsyl (!! get q (bi1d (Lsyl abl_endCg (iand ,same (bi2i mSetEq))))) (!! get t (bi1d (!! aleqd q (Lsyl abl_endCg (iand (bi2i mSetEq) ,same)))))))

		(theorem F abl_noToCg ((I J M class)) #"I = J -> (sx_isList (abl_noTo I) M <-> sx_isList (abl_noTo J) M)" '(:steps (by congr)))
		(theorem F abl_butAt ((Z W S I class)) #"abl_except Z W S /\ (pNat I /\ sx_isList (abl_noTo I) W) -> x_reg S I = x_reg Z I"
			`(!! opsUse i (Lsyl abl_natSet (Lsyl anl anr)) ,(tr '(Lsyl abl_regOf (opsSym anr))
				'(Lmpd (mpbird (Lsyl abl_noToCg anr) (Lsyl (Lsyl anr anr) anl)) (Lsyl (!! eal i) (Lsyl anl anl))) '(Lsyl abl_regOf anr))))
		(theorem F abl_oneTo ((X I class)) #"ws_isSet X /\ ~ natv (sx_arg1 X) = I -> sx_isList (abl_noTo I) (sx_Cons X sx_Nil)"
			'(sylc sx_isList_Cons (sylc abl_noToI anl anr) (La1i sx_isList_Nil)))

		# r after the move of V to rax is s, and so is z then u
		(define eff-s (pth 'anr 'anl))
		(define eff-u (pth 'anr 'anr))
		(theorem F abl_zeroMover ((r z s u V class) (x set))
			#"(x_movEffect r s (natv sx_Z) V /\ x_movEffect z u (natv sx_Z) V) /\ (x e. abl_mover r z /\ x e. abl_mover r z) -> x e. abl_mover s u"
			(let* ((m '(Lsyl abl_moverIs (Lsyl anl anr))) (nums `(Lsyl ,(pth 'anl 'anr 'anl) ,m)) (nes `(Lsyl ,(pth 'anl 'anr 'anr) ,m))
					(ne (λ (p) `(mtbird (Lsyl Teqeq2 (La1i natv_Z)) ,p)))
					(keep (λ (eff side) `(Lsyl abl_movKeep (iand (Lsyl ,eff anl) (iand (Lsyl natvNat (Lsyl anl (Lsyl ,side ,nums))) ,(ne `(Lsyl ,side ,nes))))))))
				`(sylc abl_moverI (Lsyl sx_elSet (Lsyl anl anr)) (iand ,(fst m) (iand ,(tr (keep 'anr 'anl) `(Lsyl ,(pth 'anr 'anl) ,m) (sym (keep 'anl 'anr)))
					(mpbird (Lsyl abl_wordAt ,(keep 'anl 'anr)) (Lsyl ,(pth 'anr 'anr) ,m)))))))
		(theorem F abl_zeroPar ((r z s u V X M class))
			#"abl_par r z (sx_Cons X M) /\ (x_movEffect r s (natv sx_Z) V /\ x_movEffect z u (natv sx_Z) V) -> abl_par2 s u M (sx_Cons X sx_Nil)"
			(let* ((all `(Lmpd (iand (Lsyl abl_parList anl) (Lsyl abl_parList anl)) (Lsyl (!! abl_listBoth x abl_zeroMover) anr))) (parts `(Lsyl abl_listCons ,all))
					(ne '(mtd anr (exp (opsSym anr)))))
				`(iand (iand ,(snd parts) (sylc sx_isList_Cons ,(fst parts) (La1i sx_isList_Nil)))
					(!! ialda i (casesd
						(exp ,(tr '(Lsyl abl_regOf (opsSym anr)) `(Lsyl (Lsyl abl_movHas ,eff-u) ,(up 2)) (sym `(Lsyl (Lsyl abl_movHas ,eff-s) ,(up 2))) '(Lsyl abl_regOf anr)))
						(exp ,(tr `(Lmpd ,ne (Lsyl (!! eal i) (Lsyl anr (Lsyl ,eff-u ,(up 2)))))
							`(Lmpd (sylc sx_isList_Cons (Lsyl anl (Lsyl abl_listCons (Lsyl anr (Lsyl anr anl)))) (Lsyl anl (Lsyl anr anl))) (Lsyl (!! eal i) (Lsyl anr (Lsyl anl ,(up 2)))))
							(sym `(Lmpd ,ne (Lsyl (!! eal i) (Lsyl anr (Lsyl ,eff-s ,(up 2)))))))))))))
		# the source that waited in rax, to its target
		(theorem F abl_zeroFetch ((N X0 V E L T J P X I K class) (r z u set))
			#"((abl_moveOk r z X /\ ws_isSet X) /\ x_movEffect z u (natv sx_Z) (x_reg r (natv (sx_arg2 X)))) /\ abl_end N X0 V E L T J z P -> abl_done N X0 V E L T (bl_fetch (sx_arg1 X) sx_Z J) u (sx_Cons X sx_Nil) P I K"
			(let* ((ok (pth 'anl 'anl 'anl)) (nums `(Lsyl ,(pth 'anl 'anr 'anl) ,ok)) (eff (pth 'anl 'anr)) (neD `(mtbird (Lsyl Teqeq2 (La1i natv_Z)) (Lsyl ,(pth 'anl 'anr 'anr 'anl) ,ok)))
					# in the context /\ the state before /\ the move, then /\ i is not rax /\ whether it is the target
					(rax `(Lsyl abl_butAt (iand (Lsyl anl anr) (iand ,natZ (Lsyl abl_oneTo (Lsyl (iand ,(pth 'anl 'anl 'anr) ,neD) anl)))))))
				`(!! iald s (!! ialda m (mpbird (Lsyl abl_doesOf (La1i abl_fetchZ))
					(!! abl_doMov t (Lsyl (iand (Lsyl anl ,nums) (La1i (ax_mp abl_numLit anl))) anl)
						(Lmpd (iand
								(iand (!! ialda i (casesd
									(exp ,(tr '(Lsyl abl_regOf anr) `(Lsyl (Lsyl abl_movHas anr) ,(up 2)) `(Lsyl ,rax ,(up 3)) `(Lsyl (Lsyl abl_movHas ,eff) ,(up 4))
										(sym `(Lsyl (Lsyl ,(pth 'anr 'anl) ,ok) ,(up 4))) '(Lsyl abl_regOf (opsSym anr))))
									(exp ,(tr `(Lmpd anr (Lsyl (!! eal i) (Lsyl anr (Lsyl anr ,(up 2)))))
										`(Lmpd (Lsyl abl_oneTo (iand (Lsyl ,(pth 'anl 'anl 'anr) ,(up 4)) (mtd anr (exp (opsSym anr))))) (Lsyl (!! eal i) (Lsyl (Lsyl anl anr) ,(up 3))))
										`(Lmpd (mtbird (Lsyl Teqeq2 (La1i natv_Z)) (Lsyl anr anl)) (Lsyl (!! eal i) (Lsyl anr (Lsyl ,eff ,(up 4)))))))))
									# rax still has the source
									(a1d (mpbird (Lsyl bNatCong ,(tr '(La1i (ax_mp (ax_mp natv_Z Teqcom) abl_regOf))
											`(Lsyl abl_movKeep (iand anr (iand ,natZ (mtd (Lsyl ,neD ,(up 2)) (exp (opsSym anr)))))) `(Lsyl ,rax anl) `(Lsyl (Lsyl abl_movHas ,eff) ,(up 2))))
										(Lsyl ,(pth ok 'anr 'anr 'anl) ,(up 2)))))
								(Lsyl ,(pth 'anr 'anr 'anl) anl))
							(Lsyl abl_endAt (Lsyl anr ,(up 2))))))))))

		(define mem (pth 'anr 'anl 'anr))
		(define par (pth 'anr 'anl 'anl))
		(define end (pth 'anr 'anr))
		(define first `(Lsyl anl (Lsyl abl_listCons (Lsyl abl_parList ,par))))
		(define ok `(Lsyl abl_moverIs ,first))
		(define nums `(Lsyl ,(pth 'anl 'anr 'anl) ,ok))
		(define full `(Lsyl abl_moverTy (Lsyl abl_parList ,par)))
		(theorem F abl_zeroNone ((N X V E L T J P class) (r z k set))
			#"((abl_bank P /\ ws_isSet J) /\ paLT (natv (list_len sx_Nil)) abl_seats) /\ ((abl_par r z sx_Nil /\ k e. P) /\ abl_end N X V E L T J z P) -> abl_does N X V E L T (bl_via sx_Nil sx_Z J) r k"
			`(mpbird (Lsyl abl_doesOf ,(mp* 'abl_viaNil '(La1i sx_isList_Nil) '(La1i sx_Z_set) (pth 'anl 'anl 'anr)))
				(Lmpd (iand (!! abl_butSame i (opsSym (Lmpd (La1i sx_isList_Nil) (Lsyl (!! eal i) (Lsyl anr ,par))))) ,mem) (Lsyl abl_endAt ,end))))
		(theorem F abl_zeroOne ((N X V E L T J P class) (x l r z k set))
			#"l = sx_Nil /\ (((abl_bank P /\ ws_isSet J) /\ paLT (natv (list_len (sx_Cons x l))) abl_seats) /\ ((abl_par r z (sx_Cons x l) /\ k e. P) /\ abl_end N X V E L T J z P)) -> abl_does N X V E L T (bl_via (sx_Cons x l) sx_Z J) r k"
			(let ((one `(sylc sx_Cons_eq ,same anl)) (in (λ (p) `(Lsyl ,p anr))))
				`(mpbird (Lsyl abl_doesOf ,(tr (mp* 'bl_viaEq one same same) (mp* 'abl_viaOne `(mpbid (Lsyl sx_indCong ,one) ,(in full)) '(La1i sx_Z_set) (in (pth 'anl 'anl 'anr)))))
					(!! abl_doMov s ,(in nums) (Lmpd (iand
							(!! abl_butSame i (opsSym (Lmpd (iand (mpbird (Lsyl sx_indCong (Lsyl anl anl)) (La1i sx_isList_Nil)) (La1i sx_isList_Nil))
								(Lsyl (!! eal i) (Lsyl (!! abl_parStep i) (iand (Lsyl (Lsyl abl_parOne ,(in par)) anl) anr))))))
							(Lsyl ,(in mem) anl))
						(Lsyl abl_endAt (Lsyl ,(in end) anl)))))))
		(theorem F abl_zeroMany ((N X V E L T J P class) (x l r z k set))
			#"~ sx_head l = sym_Nil /\ (((abl_bank P /\ ws_isSet J) /\ paLT (natv (list_len (sx_Cons x l))) abl_seats) /\ ((abl_par r z (sx_Cons x l) /\ k e. P) /\ abl_end N X V E L T J z P)) -> abl_does N X V E L T (bl_via (sx_Cons x l) sx_Z J) r k"
			(let* ((in (λ (p) `(Lsyl ,p anr))) (deep (λ (p) `(Lsyl (Lsyl ,p anr) ,(up 2)))) (setJ (pth 'anl 'anl 'anr)) (inc '(La1i (ax_mp sx_isNat_Z nat_incTy)))
					(len `(Lsyl natvNat (sylc list_lenTy ,full (La1i sxt_MoveSized))))
					(fits `(mpbid (Lsyl word_ltCongL ,(tr (sym (tr `(sylc pAddEq (La1i natv_Z) ,same) `(Dadd01 ,len))) `(Lsyl anr (Lsyl abl_fitsNext (iand ,isZ ,full)))))
						,(pth 'anl 'anr))))
				`(mpbird (Lsyl abl_doesOf ,(tr (mp* 'abl_viaCons (in full) '(La1i sx_Z_set) (in setJ) 'anl) '(La1i abl_keepZ)))
					(!! abl_doMov s (iand (La1i (ax_mp abl_numLit anl)) (Lsyl anr ,(in nums)))
						(!! opsUse u (La1i (!! abp_movSet u xSetS (ax_mp (ax_mp ,(sxb-isnat 0) natvNat) abl_natSet) abl_regSet))
							(Lmpd (iand
									(iand (iand (La1i (ax_mp (ax_mp sx_isNat_Z nat_incTy) sx_indSet)) (La1i (ax_mp sx_Nil_set (ax_mp xSetS sx_Cons_set))))
										,(mp* 'bl_fetchSet `(Lsyl sx_indSet (Lsyl ,(pth 'anl 'anl) ,(deep nums))) '(La1i sx_Z_set) (deep setJ)))
									(iand
										(iand (iand (iand ,inc (La1i (ax_mp sx_isNat_Z abl_incHead))) ,(deep fits))
											(iand (Lsyl abl_zeroPar (iand ,(deep par) (iand (Lsyl anr anl) anr))) ,(deep mem)))
										(Lsyl abl_zeroFetch (iand (iand (iand ,(deep ok) (La1i xSetS)) anr) ,(deep end)))))
								(Lmpd (Lsyl anr (Lsyl abl_listCons ,(deep full))) (Lsyl abl_viaDoes ,(deep (pth 'anl 'anl 'anl))))))))))

		(def F local abl_zero ((N X V E L T J P M R Z K class)) wff
			#"((abl_bank P /\ ws_isSet J) /\ paLT (natv (list_len M)) abl_seats) /\ ((abl_par R Z M /\ K e. P) /\ abl_end N X V E L T J Z P) -> abl_does N X V E L T (bl_via M sx_Z J) R K")
		(theorem F abl_zeroEq ((N X V E L T J P M Q R Z K class)) #"M = Q -> (abl_zero N X V E L T J P M R Z K <-> abl_zero N X V E L T J P Q R Z K)" '(:steps (by congr)))
		(theorem F abl_zeroIs ((N X V E L T J P M class) (r z k set)) #"T. -> sx_isList sxt_Move M -> abl_zero N X V E L T J P M r z k"
			(by-list 'abl_zeroEq '(La1i abl_zeroNone)
				`(exp (Lmpd (Lsyl sx_isListInv ,(at 4 2)) (eord
					(exp (Lsyl abl_zeroOne (iand anr ,(at 5 4))))
					(exp (Lsyl abl_zeroMany (iand (mtbird (Teqeq1d (Lsyl anl anr)) (La1i ,(sx-sym-ne 'Cons 'Nil))) ,(at 5 4)))))))))

		(theorem F pub abl_allDoes ((N X V E L T J P M class) (r z k set))
			#"((abl_bank P /\ ws_isSet J) /\ paLT (natv (list_len M)) abl_seats) /\ ((abl_par r z M /\ k e. P) /\ abl_end N X V E L T J z P) -> abl_does N X V E L T (bl_all M J) r k"
			(let* ((setJ (pth 'anl 'anl 'anr)) (mT `(Lsyl abl_moverTy (Lsyl abl_parList ,par))) (noT '(La1i sx_isList_Nil))
					(sorted (λ (t) `(Lsyl anr (Lsyl sx_isSortedInv (sylc bl_sortTy ,t ,noT))))) (s1 (sorted mT)) (s2 (sorted (snd s1)))
					(len0 `(Lsyl natvNat (sylc list_lenTy ,noT (La1i sxt_MoveSized))))
					(none (tr '(Lsyl natvEq (La1i (ax_mp sx_isList_Nil abl_lenNil))) '(La1i natv_Z)))
					(fewer (λ (t lt) `(Lmpd (mpbird (Lsyl word_ltCongL ,(tr `(sylc pAddEq ,same ,none) `(Dadd02 (Lsyl natvNat (sylc list_lenTy ,t (La1i sxt_MoveSized)))))) ,lt)
						(Lsyl abl_sortLen (iand ,t ,noT)))))
					(few (fewer (snd s1) (fewer mT (pth 'anl 'anr))))
					(viaSet (mp* 'bl_viaSet `(Lsyl sx_indSet ,(snd s2)) '(La1i sx_Z_set) setJ))
					(seqSet `(sylc bl_seqSet (Lsyl sx_indSet ,(fst s2)) ,viaSet)))
				`(mpbird (Lsyl abl_doesOf (La1i abl_allIs)) (Lsyl abl_sortDoes (iand (iand ,seqSet ,par)
					(!! ialda s (Lsyl abl_sortDoes (iand (iand (Lsyl ,viaSet anl) anr)
						(!! ialda t (Lmpd (iand (iand (Lsyl ,(pth 'anl 'anl) ,(up 2)) (Lsyl ,few ,(up 2))) (iand (iand anr (Lsyl ,mem ,(up 2))) (Lsyl ,end ,(up 2))))
							(Lmpd (Lsyl ,(snd s2) ,(up 2)) (La1i (ax_mp tru abl_zeroIs)))))))))))))
))
