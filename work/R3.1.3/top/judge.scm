(define-library (R3.1.3 top judge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top typing) F) R3.1.3/top/typing:)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkA bkE))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/judge"))
		(import-unit F R3.1.3/top/typing:F)
		# The index `X` has the type `Y` in the list `G`, the newest result first
		(def F local tm_idx ((G X Y class) (dummy n set)) wff #"E. n (pNat n /\ (X = bk_num n /\ bk_nth G n Y))")
		(def F local tm_at ((G X Y class)) wff #"(ir_isSet X /\ ir_isSet G) /\ tm_idx G X Y")
		(theorem F tm_atX ((G X Y class)) #"tm_at G X Y -> ir_isSet X" 'anll)
		(theorem F tm_atG ((G X Y class)) #"tm_at G X Y -> ir_isSet G" 'anlr)
		(theorem F tm_atZ ((G Y class) (hG #"ir_isSet G") (hY #"ir_isSet Y")) #"tm_at (ir_pair Y G) cz Y"
			'(iani (iani ir_czIsSet (ir_pairIsSet hY hG))
				(ax_mp (! mEqId mz) @ !! opsUseNat n (La1i pZeroNat) @ Lsyl (!! iex n) @ iand (mpbird (Lsyl bNatCong anrr) (La1i pZeroNat))
					(iand (mEqTrd (La1i (Teqcom xi_numZero)) (Lsyl bkS_NnumCong (Lsyl Teqcom anrr)))
						(mpbird (Lsyl bkS_LnthCongJ anrr) (La1i (r34t_nthHead hY hG)))))))
		(theorem F tm_atS ((G X Y Z class) (hZ #"ir_isSet Z") (h #"tm_at G X Y")) #"tm_at (ir_pair Z G) (ir_s X) Y"
			'(iani (iani (ir_pairIsSet ir_czIsSet (tm_atX h)) (ir_pairIsSet hZ (tm_atG h)))
				(ax_mp (anr h) @ !! eex k @ !! opsUseNat n (Lsyl pSuccNat anl) @ Lsyl (!! iex n) @
					iand (mpbird (Lsyl bNatCong anrr) (Lsyl pSuccNat anll))
					(iand (mEqTrd (Lsyl (ir_pairEq mEqId) (Lsyl anrl anl)) (mEqTrd (opsSym (Lsyl xi_numSucc anll)) (Lsyl bkS_NnumCong (Lsyl Teqcom anrr))))
						(mpbird (Lsyl bkS_LnthCongJ anrr) (Lsyl (r34t_nthCons hZ (tm_atG h)) (Lsyl anrr anl)))))))
		# The results of the nodes before `(M, T)` have the types `G`
		(def F local tm_env ((L D J M T G class) (dummy n y set)) wff
			#"A. n A. y (pNat n -> bk_nth G n y -> tm_ty L D J M T n y)")
		(theorem F tm_nthSet ((L J X class)) #"bk_nth L J X -> ir_isSet X"
			'(!! eex l @ !! eex r @ !! eximi x anlr))
		(theorem F tm_tyCong ((G wff) (L D J M T N Y M2 T2 N2 Y2 class) (hM #"G -> M = M2") (hT #"G -> T = T2") (hN #"G -> N = N2") (hY #"G -> Y = Y2"))
			#"G -> (tm_ty L D J M T N Y <-> tm_ty L D J M2 T2 N2 Y2)" (proof (by cong)))
		(theorem F tm_envAt ((L D J M T G N Y class))
			#"tm_env L D J M T G -> pNat N -> bk_nth G N Y -> tm_ty L D J M T N Y"
			'(exp @ exp @ !! opsUseNat n anlr @ !! opsUse y (Lsyl tm_nthSet anlr) @
				mpbid (tm_tyCong (La1i mEqId) (La1i mEqId) (Lsyl anrr anl) anr)
					(Lmpd (mpbird (bitrd (Lsyl bkS_LnthCongJ (Lsyl anrr anl)) (Lsyl bkS_LnthCongX anr)) (Lsyl anr anll)) @
						Lmpd (mpbird (Lsyl bNatCong (Lsyl anrr anl)) (Lsyl anlr anll)) @ Lsyl (!! eal y) @ Lsyl (!! eal n) (Lsyl anll anll))))
		(theorem F tm_atArg ((L D J M T G X Y class)) #"tm_env L D J M T G -> tm_at G X Y -> p4c_arg L J M T X Y"
			'(exp @ Lmpd (Lsyl anr anr) @ !! sem_eexd n @ exp @ mpbird (Lsyl p4cS_fargCong (Lsyl anrl anr)) @
				sylc tm_tyArg (Lsyl anl anr) (bkS_Tsyl3 tm_envAt anll (Lsyl anl anr) (Lsyl anrr anr))))
		(theorem F tm_dirCong ((L D J M T X X2 class) (r set)) #"X = X2 -> (p4c_direct L D J M T X r <-> p4c_direct L D J M T X2 r)"
			(proof (by cong)))
		(theorem F tm_atDirect ((L D J M T G X class) (bound r set))
			#"tm_env L D J M T G -> tm_at G X (ir_tMem ir_w64) -> E. r p4c_direct L D J M T X r"
			'(exp @ Lmpd (Lsyl anr anr) @ !! sem_eexd n @ exp @ mpbird (!! exeqd r (Lsyl tm_dirCong (Lsyl anrl anr))) @
				sylc (!! tm_tyDirect r) (Lsyl anl anr) (bkS_Tsyl3 tm_envAt anll (Lsyl anl anr) (Lsyl anrr anr))))
		# The environment after an operation, which adds its result, and after any other node
		(define nat-n '(Lsyl indNatCv (Lsyl anl anr)))
		(define up '(Lsyl anll anl))
		(define (env-op n res step)
			(bkE (- n 1)
				`(exp @ !! iald n @ !! iald y @ exp @ exp @ Lmpd (Lsyl (!! r34t_nthPair k hY hG) anr) @ eord
					(exp @ mpbird (tm_tyCong (La1i mEqId) (La1i mEqId) (Lsyl anl anr) (Lsyl anr anr)) (Lsyl ,res ,up))
					(!! sem_eexd k @ exp @ mpbird (tm_tyCong (La1i mEqId) (La1i mEqId) (Lsyl anrl anr) (La1i mEqId)) ,step))))
		(define (env-keep n step) (bkE (- n 1) `(exp @ !! iald n @ !! iald y @ exp @ exp ,step)))
		(define (at-old k) `(Lsyl ,k ,up))
		(define (old-ty env) `(bkS_Tsyl3 tm_envAt ,(at-old env) ,nat-n (Lsyl anrr anr)))
		(define op-node '(Lsyl p4cS_nresOp anlr))
		(theorem F tm_envOpS ((L D J M G Y class) (hG #"ir_isSet G") (hY #"ir_isSet Y"))
			#"pNat M -> tm_env L D J M mz G -> p4c_resTy (bk_node L J M mz) Y -> (Y = ir_tMem ir_w64 -> tm_mem D (bk_node L J M mz)) -> tm_env L D J (ms M) mz (ir_pair Y G)"
			(env-op 4 '(bkS_Tsyl3 tm_tyResS an3l anlr anr)
				`(Lmpd ,(old-ty 'anllr) (bkS_Tsyl3 tm_tyOpS ,(at-old 'an3l) ,(at-old op-node) ,nat-n))))
		(theorem F tm_envOpT ((L D J M T G Y class) (hG #"ir_isSet G") (hY #"ir_isSet Y"))
			#"pNat M -> pNat T -> tm_env L D J M T G -> p4c_resTy (bk_node L J M T) Y -> (Y = ir_tMem ir_w64 -> tm_mem D (bk_node L J M T)) -> tm_env L D J M (ms T) (ir_pair Y G)"
			(env-op 5 '(Lmpd anr (bkS_Tsyl3 tm_tyResT an4l an3lr anlr))
				`(Lmpd ,(old-ty 'anllr) (Lmpd ,nat-n (bkS_Tsyl3 tm_tyOpT ,(at-old 'an4l) ,(at-old 'an3lr) ,(at-old op-node))))))
		(define keep-ty `(bkS_Tsyl3 tm_envAt (Lsyl anr anll) anlr anr))
		(theorem F tm_envKeepS ((L D J M G class))
			#"pNat M -> ~ bk_isOp (bk_node L J M mz) -> tm_env L D J M mz G -> tm_env L D J (ms M) mz G"
			(env-keep 3 `(Lmpd ,keep-ty (bkS_Tsyl3 tm_tyKeepS (Lsyl anll anll) (Lsyl anlr anll) anlr))))
		(theorem F tm_envKeepT ((L D J M T G class))
			#"pNat M -> pNat T -> ~ bk_isOp (bk_node L J M T) -> tm_env L D J M T G -> tm_env L D J M (ms T) G"
			(env-keep 4 `(Lmpd ,keep-ty (Lmpd anlr (bkS_Tsyl3 tm_tyKeepT (Lsyl an3l anll) (Lsyl anllr anll) (Lsyl anlr anll))))))
		# The nodes after an operation, an effect and a branch, of any set parts
		(theorem F tm_headCong ((G wff) (F A K F2 A2 K2 C N class) (hf #"G -> F2 = F") (ha #"G -> A2 = A") (hk #"G -> K2 = K") (h #"G -> N = ir_pair C (ir_pair F (ir_pair A K))"))
			#"G -> N = ir_pair C (ir_pair F2 (ir_pair A2 K2))"
			'(mEqTrd h @ opsSym @ Lsyl (ir_pairEq mEqId) @ sylc ir_pairEq hf @ sylc ir_pairEq ha hk))
		(define (next-node n part use)
			(let ((c '(Lsyl anl anll)))
				(bkE (- n 1)
					`(exp @ !! opsUse f (Lsyl anll (Lsyl ,(bkA n 1) Lid)) @ !! opsUse a (Lsyl anlr (Lsyl ,(bkA n 1) anl)) @ !! opsUse k (Lsyl anr (Lsyl ,(bkA n 1) anll)) @
						mEqTrd ,(use `(tm_headCong anllr anlr anr (Lsyl ,(bkA n n) ,c)) (lambda (i) `(Lsyl ,(bkA n i) ,c))) ,part))))
		(define (next-s lem side) (lambda (nd at) `(Lmpd ,(side nd) (Lsyl ,lem ,(at 2)))))
		(define (next-t lem side) (lambda (nd at) `(Lmpd ,(side nd) (sylc ,lem ,(at 2) ,(at 3)))))
		(define (op nd) `(Lsyl orl ,nd))
		(define (eff nd) `(Lsyl orr ,nd))
		(theorem F tm_nextOpS ((L J M F A K class))
			#"(ir_isSet F /\ ir_isSet A) /\ ir_isSet K -> pNat M -> bk_node L J M mz = ir_op F A K -> bk_node L J (ms M) mz = K"
			(next-node 3 'anr (next-s 'bkS_nodeNextS op)))
		(theorem F tm_nextOpT ((L J M T F A K class))
			#"(ir_isSet F /\ ir_isSet A) /\ ir_isSet K -> pNat M -> pNat T -> bk_node L J M T = ir_op F A K -> bk_node L J M (ms T) = K"
			(next-node 4 'anr (next-t 'bkS_nodeNextT op)))
		(theorem F tm_nextEffS ((L J M F A K class))
			#"(ir_isSet F /\ ir_isSet A) /\ ir_isSet K -> pNat M -> bk_node L J M mz = ir_eff F A K -> bk_node L J (ms M) mz = K"
			(next-node 3 'anr (next-s 'bkS_nodeNextS eff)))
		(theorem F tm_nextEffT ((L J M T F A K class))
			#"(ir_isSet F /\ ir_isSet A) /\ ir_isSet K -> pNat M -> pNat T -> bk_node L J M T = ir_eff F A K -> bk_node L J M (ms T) = K"
			(next-node 4 'anr (next-t 'bkS_nodeNextT eff)))
		(theorem F tm_nextThen ((L J M X B C class))
			#"(ir_isSet X /\ ir_isSet B) /\ ir_isSet C -> pNat M -> bk_node L J M mz = ir_br X B C -> bk_node L J M u1 = B"
			(next-node 3 'anlr (next-s 'bkS_nodeThen self)))
		(theorem F tm_nextElse ((L J M X B C class))
			#"(ir_isSet X /\ ir_isSet B) /\ ir_isSet C -> pNat M -> bk_node L J M mz = ir_br X B C -> bk_node L J (ms M) mz = C"
			(next-node 3 'anr (next-s 'bkS_nodeElse self)))
		# Every node from `(M, mz)` on is supported, and the end is at most `W` nodes away
		(def F local tm_gl ((L J M class) (dummy g set)) wff #"E. g (bk_glen L J M g /\ paLT g bk_fs)")
		(def F local tm_gok ((L D J M class)) wff #"p4c_grpOk L D J M /\ tm_gl L J M")
		(def F local tm_all ((L D J M N class) (dummy i set)) wff #"A. i (word_below N i -> ~ paLT i M -> tm_gok L D J i)")
		(def F local tm_tail ((L D J M W class) (dummy n set)) wff
			#"E. n (((pNat n /\ paLT n (pAdd M W)) /\ p4c_endOk L J n mz) /\ tm_all L D J M n)")
		# The same for the nodes of a group from `(M, T)` to its end
		(def F local tm_armAll ((L D J M T G class) (dummy s set)) wff
			#"A. s (word_below G s -> ~ paLT s T -> (ms s = G /\ p4c_endOk L J M s) \/ (paLT (ms s) G /\ p4c_midOk L D J M s))")
		(def F local tm_armEnd ((L J M G class) (dummy s set)) wff #"E. s ((pNat s /\ ms s = G) /\ p4c_endOk L J M s)")
		(def F local tm_armAt ((L D J M T G class)) wff #"(paLT T G /\ tm_armEnd L J M G) /\ tm_armAll L D J M T G")
		(def F local tm_arm ((L D J M T W class) (dummy g set)) wff
			#"E. g ((pNat g /\ paLT g (pAdd (ms T) W)) /\ tm_armAt L D J M T g)")
		(theorem F tm_from ((I M class)) #"pNat I -> pNat M -> ~ paLT I M -> ~ I = M -> ~ paLT I (ms M)"
			'(exp @ exp @ exp @ Lmpd (Lsyl (bi2i notor) (iand anr anlr)) (Lsyl con3 (sylc bkS_LltSucc an3l anllr))))
		(theorem F tm_gokCong ((L D J M M2 class)) #"M = M2 -> (tm_gok L D J M <-> tm_gok L D J M2)" (proof (by cong)))
		(theorem F tm_midCong ((L D J M T T2 class)) #"T = T2 -> (p4c_midOk L D J M T <-> p4c_midOk L D J M T2)" (proof (by cong)))
		(theorem F tm_endCong ((G wff) (L J M T M2 T2 class) (hM #"G -> M = M2") (hT #"G -> T = T2")) #"G -> (p4c_endOk L J M T <-> p4c_endOk L J M2 T2)"
			(proof (by cong)))
		(theorem F tm_shift ((M W class)) #"pNat M -> pNat W -> pAdd (ms M) W = pAdd M (ms W)"
			'(exp @ mEqTrd (DaddS1 anl anr) (opsSym (DaddS2 anl anr))))
		# One node more in front of a tail, and the tail of an end
		(theorem F tm_tailS ((L D J M W class))
			#"pNat M -> pNat W -> tm_gok L D J M -> tm_tail L D J (ms M) W -> tm_tail L D J M (ms W)"
			'(exp @ exp @ !! eximd n @ exp @ iand
				(iand (iand (Lsyl anll (Lsyl anl anr)) (mpbid (Lsyl ordLtCongR (Lsyl (imp tm_shift) (Lsyl anl anl))) (Lsyl anlr (Lsyl anl anr)))) (Lsyl anr (Lsyl anl anr)))
				(!! iald i @ exp @ exp @ casesda
					(mpbird (Lsyl tm_gokCong anr) (Lsyl (Lsyl anlr anl) anll))
					(Lmpd (Lmpd anr (bkS_Tsyl3 tm_from (word_belowNat (Lsyl anlr anl)) (Lsyl (Lsyl anll (Lsyl anll anl)) anl) anlr))
						(Lmpd (Lsyl anlr anl) (Lsyl (!! eal i) (Lsyl (Lsyl anr anr) (Lsyl anll anl))))))))
		(theorem F tm_tailZ ((L D J M class)) #"pNat M -> p4c_endOk L J M mz -> tm_tail L D J M (ms mz)"
			'(exp @ !! opsUseNat n anl @ Lsyl (!! iex n) @ iand
				(iand (iand (Lsyl indNatCv anrl) (mpbird (bitrd (Lsyl word_ltCongL anrr) (Lsyl ordLtCongR (mEqTrd (DaddS2 anll (La1i pZeroNat)) (Tsuceqd (Dadd02 anll))))) (Lsyl ordLtSuccSelf anll)))
					(mpbird (tm_endCong anrr (La1i mEqId)) anlr))
				(!! iald i @ exp @ exp @ sylc absurd anr (mpbid (Lsyl ordLtCongR (Lsyl anrr anll)) (Lsyl anr anlr)))))
		(theorem F tm_armAtS ((L D J M T G class))
			#"pNat T -> p4c_midOk L D J M T -> tm_armAt L D J M (ms T) G -> tm_armAt L D J M T G"
			'(exp @ exp @ iand (iand (bkS_Tsyl3 ordTrans anll (Lsyl ordLtSuccSelf anll) (Lsyl anll anr)) (Lsyl anlr anr))
				(!! iald s @ exp @ exp @ casesda
					(Lsyl orr (iand (mpbird (Lsyl word_ltCongL (Tsuceqd anr)) (Lsyl (Lsyl anll anr) (Lsyl anll anl))) (mpbird (Lsyl tm_midCong anr) (Lsyl anlr (Lsyl anll anl)))))
					(Lmpd (Lmpd anr (bkS_Tsyl3 tm_from (word_belowNat anllr) (Lsyl anll (Lsyl anll anl)) anlr))
						(Lmpd anllr (Lsyl (!! eal s) (Lsyl (Lsyl anr anr) (Lsyl anll anl))))))))
		(theorem F tm_armS ((L D J M T W class))
			#"pNat T -> pNat W -> p4c_midOk L D J M T -> tm_arm L D J M (ms T) W -> tm_arm L D J M T (ms W)"
			'(exp @ exp @ !! eximd g @ exp @ iand
				(iand (Lsyl anll anr) (mpbid (Lsyl ordLtCongR (Lsyl (imp tm_shift) (Lsyl (anim1 pSuccNat) (Lsyl anl anl)))) (Lsyl anlr anr)))
				(bkS_Tsyl3 tm_armAtS (Lsyl anll anl) (Lsyl anr anl) (Lsyl anr anr))))
		(theorem F tm_armAtZ ((L D J M T class)) #"pNat T -> p4c_endOk L J M T -> tm_armAt L D J M T (ms T)"
			'(exp @ iand
				(iand (Lsyl ordLtSuccSelf anl)
					(!! opsUseNat s anl @ Lsyl (!! iex s) @ iand (iand (Lsyl indNatCv anrl) (Tsuceqd anrr)) (mpbird (tm_endCong (La1i mEqId) anrr) anlr)))
				(!! iald s @ exp @ exp @ Lmpd (Lsyl (bkS_Tsyl3 bkS_LltSucc (word_belowNat anl) (Lsyl anl anr) (Lsyl anr anl)) (iand anlr anll)) @ eord
					(exp @ Lsyl orl (iand (Tsuceqd anr) (mpbird (tm_endCong (La1i mEqId) anr) (Lsyl anr (Lsyl anll anl)))))
					(exp @ sylc absurd anlr anr))))
		(theorem F tm_armAtCong ((L D J M T G G2 class)) #"G = G2 -> (tm_armAt L D J M T G <-> tm_armAt L D J M T G2)" (proof (by cong)))
		(theorem F tm_armZ ((L D J M T class)) #"pNat T -> p4c_endOk L J M T -> tm_arm L D J M T (ms mz)"
			'(exp @ !! opsUse g (Lsyl pSuccNat anl) @ Lsyl (!! iex g) @ iand
				(iand (Lsyl indNatCv anrl) (mpbird (bitrd (Lsyl word_ltCongL anrr) (Lsyl ordLtCongR (mEqTrd (DaddS2 (Lsyl pSuccNat anll) (La1i pZeroNat)) (Tsuceqd (Dadd02 (Lsyl pSuccNat anll))))))
					(Lsyl ordLtSuccSelf (Lsyl pSuccNat anll))))
				(mpbird (Lsyl tm_armAtCong anrr) (Lsyl (imp tm_armAtZ) anl))))
))
