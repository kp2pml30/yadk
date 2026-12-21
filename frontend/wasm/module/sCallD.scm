# Transpiled once from R3.1.3/fg/sCallD.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCallD)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sCallC) F) frontend/wasm/module/sCallC:)
		(rename (only (model wasm core cong) ws-cw) (ws-cw unfold-cw))
		(rename (only (frontend wasm tactic rules) call-cw) (call-cw ws-cw))
		(only (model yair irTyping) irt-app irt-pj))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/sCallD"))
		(import-unit F frontend/wasm/module/sCallC:F)
		# Windows and worlds of the zero-fill and copy helpers
		(theorem F fgk_below0 ((X wff) (j set)) #"word_below mz j -> X"
			'(sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anl)) anr))
		(theorem F fgk_readOS ((bound x set) (w set) (P B I class))
			#"fe_world word_V P B w -> ws_w64 I -> E. x (fe_cl w fe_hOS I x /\ ws_w64 x)"
			'(exp @ !! ir_use n (Lsyl fgc_w64Set anr) @ !! fek_use2 h t
				(Lsyl (Lsyl an6l (Lsyl anl anl)) (Lsyl anl (Lsyl anl anl))) @ Lmpd
				(Lmpd (sylc fek_w64At (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl))
					(Lsyl (!! fek_cellsInst aux1 aux2) (Lsyl anr anr))) @ eximd @ exp @ iand
				(Lmpd (Lsyl anl anr) @ Lmpd (Lsyl anr (Lsyl anl anl)) @ Lsyl fer_clMk
					(Lsyl anll (Lsyl anr anl)))
				(Lsyl (bi1i (ax_mp mEqId fer_w64W))
					(mpbid (Lsyl ir_valW64 (Lsyl anlr (Lsyl anr anl))) (Lsyl anr anr)))))
		(theorem F fgk_winMono ((T Y class) (i set)) #"pNat Y -> seq_win T Y i -> seq_win T (ms Y) i"
			'(!! eximd aux1 @ exp @ iand
				(iand (Lsyl anll anr)
					(Lmpd (Lsyl ordLtSuccSelf anl)
						(Lmpd (Lsyl anlr anr) (Lsyl ordTrans (Lsyl indNatCv (Lsyl anll anr))))))
				(Lsyl anr anr)))
		(theorem F fgk_winTop ((T Y class) (i set)) #"pNat Y -> i = pAdd T Y -> seq_win T (ms Y) i"
			'(exp @ Lmpd (Lsyl ws_natSet anl) @ !! sem_eexd aux1 @ exp @ Lsyl iex @ iand
				(mpbird (Lsyl fer_belowEq anr) (iand (Lsyl anl anl) (Lsyl ordLtSuccSelf (Lsyl anl anl))))
				(mEqTrd (Taddeq2d anr) (Lsyl Teqcom (Lsyl anr anl)))))
		(theorem F fgk_sameEq ((w e set) (T N class)) #"w =s e -> fg_same w e T N"
			'(iand (!! iald aux1 @ !! iald aux2 @ !! iald aux3 @ a1d fgk_tcW) (!! iald aux4 @ !! iald aux5 @ bicomd state_memCongS)))
		(theorem F fgk_msTr ((w e d set)) #"fem_msame w e -> fem_msame e d -> fem_msame w d"
			'(exp @ !! iald j @ !! iald x @ bitrd (Lsyl (!! eal x) @ Lsyl (!! eal j) anr)
				(Lsyl (!! eal x) @ Lsyl (!! eal j) anl)))
		(theorem F fgk_sameStep ((w e e2 set) (T Y X class))
			#"fg_same w e T Y -> fe_up e fe_hOS (pAdd T Y) X e2 -> pNat Y -> fg_same w e2 T (ms Y)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(exp @ exp @ iand
					(iald @ iald @ iald @ exp @ bitrd
						(Lmpd
							(mtd anr @ exp @ iand (Lsyl anl anr)
								(sylc fgk_winMono (Lsyl anr (Lsyl anl anl)) (Lsyl anr anr)))
							(Lsyl eal @ Lsyl eal @ Lsyl eal @ Lsyl anl @ Lsyl anll anl))
						(sylc fgl_nUpCell (Lsyl anlr anl)
							(mtd anr @ exp @ iand (Lsyl anl anr)
								(sylc fgk_winTop (Lsyl anr (Lsyl anl anl)) (Lsyl anr anr)))))
					(sylc fgk_msTr (Lsyl anr anll) (Lsyl fem_upMs anlr)))))
		(theorem F fgk_idxS ((G wff) (P J class) (nP #"G -> pNat P") (nJ #"G -> pNat J"))
			#"G -> pAdd (pAdd P (ms mz)) J = pAdd P (ms J)"
			'(mEqTrd (Daddass nP (La1i (pSuccNat pZeroNat)) nJ)
				(Taddeq2d (mEqTrd (DaddS1 (La1i pZeroNat) nJ) (Tsuceqd (Dadd01 nJ))))))
		(theorem F fgk_winZero ((P N class) (i set)) #"pNat P -> pNat N -> i = P -> seq_win P (ms N) i"
			'(exp @ exp @ Lmpd (La1i (ws_natSet pZeroNat)) @ !! sem_eexd aux1 @ exp @ Lsyl iex @ iand
				(mpbird (Lsyl fer_belowEq anr) (iand (La1i pZeroNat) (fgc_le0 (Lsyl anlr anl))))
				(mEqTrd (Taddeq2d anr) (mEqTrd (Dadd02 (Lsyl anll anl)) (Lsyl Teqcom (Lsyl anr anl))))))
		(theorem F fgk_winShift ((P N class) (i set))
			#"pNat P -> pNat N -> seq_win (pAdd P (ms mz)) N i -> seq_win P (ms N) i"
			(mm1-proof
				(let* ((nj '(Lsyl indNatCv (Lsyl anll anr))))
					(refine
						(list 'exp
							(list '!! 'sem_eexd 'aux2
								(list 'exp (list 'Lmpd (list 'Lsyl 'ws_natSet (list 'Lsyl 'pSuccNat nj)) (list '!! 'sem_eexd 'aux1 (list 'exp (list 'Lsyl 'iex (list 'iand (list 'mpbird '(Lsyl fer_belowEq anr) (list 'iand (list 'Lsyl 'pSuccNat (list 'anwl nj)) (list 'mpbird (list 'sylc 'ordSucc (list 'anwl nj) '(Lsyl anr (Lsyl anl anl))) '(Lsyl anlr (Lsyl anr anl))))) (list 'mEqTrd '(Taddeq2d anr) (list 'mEqTrd (list 'opsSym (list 'fgk_idxS '(Lsyl anll anl) (list 'anwl nj))) '(Lsyl anr (Lsyl anr anl))))))))))))))))
		(theorem F fgk_sameShift ((w d e set) (P N X class))
			#"fe_up w fe_hOS P X d -> fg_same d e (pAdd P (ms mz)) N -> pNat P -> pNat N -> fg_same w e P (ms N)"
			(mm1-proof
				(let* ((Q (lambda (i) (list 'Lsyl (irt-pj 4 i) 'anl))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
						`(exp
							(exp
								(exp (iand (iald (iald (iald (exp (bitrd (sylc fgl_nUpCell ,(Q 1) (mtd anr (exp (iand (Lsyl anl anr) ,(irt-app 'fgk_winZero (list 'anwl (Q 3)) (list 'anwl (Q 4)) '(Lsyl anr anr)))))) (Lmpd (mtd anr (exp (iand (Lsyl anl anr) ,(irt-app 'fgk_winShift (list 'anwl (Q 3)) (list 'anwl (Q 4)) '(Lsyl anr anr))))) (Lsyl eal (Lsyl eal (Lsyl eal (Lsyl anl ,(Q 2))))))))))) (sylc fgk_msTr (Lsyl fem_upMs ,(irt-pj 4 1)) (Lsyl anr ,(irt-pj 4 2)))))))))))
		(theorem F fgk_cellShift ((w d e set) (P N X class))
			#"fe_up w fe_hOS P X d -> fg_same d e (pAdd P (ms mz)) N -> pNat P -> pNat N -> fe_cl e fe_hOS P X"
			(mm1-proof
				(let*
					((Q (lambda (i) (irt-pj 4 i)))
						(n1 (list 'sylc 'pAddNat (irt-pj 4 3) '(La1i (pSuccNat pZeroNat)))))
					(refine
						(list 'exp
							(list 'exp
								(list 'exp (irt-app 'fgl_nClAgrS (irt-app '(! fg_agrSame d e (pAdd P (ms mz)) N P (pAdd P (ms mz)) mz mz) (Q 2) n1 (Q 4) (Q 3) n1 (list 'Lsyl 'orl (list 'fgl_leId n1))) (list 'fgl_leId (Q 3)) (list 'mpbird (list 'Lsyl 'fgc_ltCongR (list 'Lsyl 'fgd_succ1 (Q 3))) (list 'Lsyl 'ordLtSuccSelf (Q 3))) (list 'mpbird (list 'Lsyl 'fe_upSame (Q 1)) '(La1i mEqId))))))))))
		# The code of a related configuration has a block
		(theorem F fgk_hasC ((P C C2 S class)) #"C = C2 -> (fe_has P C S <-> fe_has P C2 S)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (unfold-cw '(fe_has P C S) 'C))))
		(theorem F fgk_relCode ((bound e set) (M B D S K Sp Fp Cp U class))
			#"ws_isSet K -> fe_regs Sp Fp Cp U -> fg_rel M B D S (fe_cfg K Sp Fp Cp U e) -> fe_has (fe_prog M) K fe_S0"
			(mm1-proof
				(let*
					((b (lambda (i) (list 'Lsyl (irt-pj 5 i) 'anr)))
						(pc '(La1i (ir_pairIsSet ir_setIsSet ir_czIsSet))))
					(refine
						(list 'exp
							(list '!! 'sem_eexd 'aux11
								(list '!! 'sem_eexd 'aux1 (list '!! 'sem_eexd 'aux2 (list '!! 'sem_eexd 'aux3 (list '!! 'sem_eexd 'aux4 (list '!! 'sem_eexd 'aux5 (list '!! 'sem_eexd 'aux6 (list '!! 'sem_eexd 'aux7 (list '!! 'sem_eexd 'aux8 (list '!! 'sem_eexd 'aux9 (list '!! 'sem_eexd 'aux10 (list 'exp (list 'mpbird (list 'Lsyl 'fgk_hasC (list 'Lsyl 'anl (irt-app 'ir_pairInjC '(Lsyl anl anl) (list 'sylc 'fgc_regsSet '(Lsyl anr anl) pc) '(La1i ws_setSet) (list 'sylc 'fgc_regsSet (b 4) pc) (b 2)))) (list 'Lmpd (b 5) (list 'eord (list 'exp (list 'Lmpd (list 'Lsyl (irt-pj 8 7) 'anr) (list 'eord '(exp (mpbird (Lsyl fgk_hasC (Lsyl anl anr)) (La1i (ax_mp fg_subInvoke fg_hasSub)))) '(exp (mpbird (Lsyl fgk_hasC (Lsyl anl anr)) (La1i (ax_mp fg_subEnd fg_hasSub))))))) '(impd (exp (!! sem_eexd aux12 (!! sem_eexd aux13 (!! sem_eexd aux14 (!! sem_eexd aux15 (!! sem_eexd aux16 (!! sem_eexd aux17 (!! sem_eexd aux18 (exp (Lsyl fg_hasSub (Lsyl anr anr))))))))))))))))))))))))))))))))))
