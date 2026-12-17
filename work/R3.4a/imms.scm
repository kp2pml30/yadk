# Transpiled once from R3.4a/imms.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a imms)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a tmpl) F) R3.4a/tmpl:)
		(prefix (only (R3.4a deep) F) R3.4a/deep:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.2 fg ty) fgt-ccw fgt-ne fgt-sdis)
		(only (R3.2.2 stage R2.3.2b yair irTyping) irt-app irt-expn irt-iands irt-pj)
		(only (R3.4a coverC) r34c-imm r34c-op))
	(export F r34i-tag)
	(begin
		(define F (unit "R3.4a/imms"))
		(import-unit F R3.4a/tmpl:F)
		(import-unit F R3.4a/deep:F)
		(theorem F r34i_setLit ((X class)) #"ws_w64 X -> tm_lit (fe_set X)"
			'(mpbird (Lsyl fgc_w64Cong (Lsyl fg_setId (Lsyl ws_natSet anl))) Lid))
		(theorem F r34i_sigLit ((X class)) #"ws_sig X -> tm_lit (fe_set (ws_len X))"
			'(Lsyl r34i_setLit (fgk_w64Le (La1i fgl_nLenNat) fg_sigLen (La1i fgk_w64one))))
		# The frame cost bounds the concatenated locals, even for functions that are never called
		(theorem F r34i_frame
			((G wff) (M B H F class) (v #"G -> ws_valid M") (rm #"G -> fg_room M B H")
				(hfn #"G -> fg_fnOf M F"))
			#"G -> tm_fnLit F /\ (fg_isSeq (fg_lt F) /\ ws_w64 (ws_len (fg_lt F)))"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (mm1-have 'vf '(sylc fg_validFn v hfn)) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-have 'ps '(Lsyl an3lr vf)) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (mm1-have 'vs '(Lsyl anlr vf)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'sp '(Lsyl fg_tysIsSeq (Lsyl fg_tysSig ps))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'sv '(Lsyl fg_tysIsSeq vs)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'rc (irt-app 'fg_roomCost 'rm 'hfn '(La1i pZeroNat) '(fgc_le0 (Lsyl fgl_nRoomB rm)))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'npk '(Lsyl anr vf)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'np '(La1i fgl_nLenNat)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nl '(La1i fgl_nLenNat)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'npl '(sylc pAddNat np nl)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'nx '(sylc pAddNat npl npk)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"G -> ws_le (pAdd (pAdd (ws_len (ws_params F)) (ws_len (ws_locals F))) (ws_peak F)) (ws_cost F)") (lambda (%v1) (mm1-have 'lx %v1 '(fgl_leAdd nx (La1i fgl_nTwoNat))))) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'lpl '(fgl_leTr npl nx (fgl_leAdd npl npk) lx)) mm1-refine-value) (lambda (%_) (tac-bind (tac-bind (mm1-have 'cm '(Lsyl anl rc)) mm1-refine-value) (lambda (%_) (tac-bind (mm1-refine '(iand (iand (iand (iand (Lsyl r34i_sigLit ps) (Lsyl r34i_setLit (fgk_w64Le nl (fgl_leTr nl npl (fgl_nLeAddL np nl) lpl) cm))) (Lsyl r34i_sigLit (Lsyl anllr vf))) (Lsyl r34i_setLit cm)) (iand (Lsyl fg_tysIsSeq (sylc fg_tysApp (Lsyl fg_tysSig ps) vs)) (mpbird (Lsyl fgc_w64Cong (sylc fgl_nLenApp sp sv)) (fgk_w64Le npl lpl cm))))) mm1-refine-value))))))))))))))))))))))))))))))))
		# A nonmissing function lookup has word-sized template literals, for any index
		(def F local r34i_call ((M I class)) wff #"~ fe_fn M I = mz -> tm_fnLit (fe_fn M I)")
		(theorem F r34i_callSet ((M B H X class)) #"ws_valid M -> fg_room M B H -> r34i_call M (fe_set X)"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ !! opsUse i (La1i fev_setS) @ casesd
					(!! opsElim f @ exp @ a1d @ Lsyl anl
						(r34i_frame an3l anllr
							(Lsyl (!! iex i) @ Lsyl (!! iex f) @ iand anr
								(opsSym (Lmpd anlr @ sylc ws_atVal (Lsyl fgt_isSeqLen (Lsyl anlr an3l)) anr)))))
					(exp @ exp @ sylc absurd anr
						(mEqTrd (sylc ws_atEq (La1i mEqId) (opsSym (Lsyl anlr anl))) (Lsyl r34c_atNone anlr))))))
		# The six operands depending on instruction typing (call and pages are module-wide)
		(def F local r34i_args ((O V class)) wff
			#"(((((O = ws_tC32 -> ws_w32 V) /\ (O = ws_tC64 -> ws_w64 V)) /\ (O = ws_tGet -> ws_w64 V)) /\ (O = ws_tSet -> ws_w64 V)) /\ (O = ws_tBlock -> ws_sig (ws_fst V))) /\ (O = ws_tLoop -> ws_sig (ws_fst V))")
		(theorem F r34i_argsCong ((O O2 V V2 class))
			#"O = O2 -> V = V2 -> (r34i_args O V <-> r34i_args O2 V2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (fgt-ccw '(r34i_args O V) '(O V) '(O2 V2) 2))))
		(theorem F r34i_codeCong ((C C2 class))
			#"C = C2 -> (r34i_args (fe_op C) (fe_imm C) <-> r34i_args (fe_op C2) (fe_imm C2))"
			'(sylc r34i_argsCong (Lsyl ws_fstEq ws_fstEq) (Lsyl ws_sndEq ws_fstEq)))
		(define (r34i-tag k eq fact)
			(mm1-apply-variadic irt-iands
				(map
					(lambda (j)
						(if (= k j) (list 'a1d fact)
							(list 'Lsyl 'absurd (list 'sylc 'fgt_neqTr (list 'La1i (fgt-ne k j)) eq))))
					'(0 1 10 11 12 13))))
		(theorem F r34i_zero () #"r34i_args (fe_op mz) (fe_imm mz)"
			(list 'ax_mp 'tru
				(r34i-tag 0 '(La1i r34c_op0)
					'(mpbird (Lsyl fgt_w32Cong (La1i (mEqTr (ws_sndEq r34c_fst0) r34c_snd0)))
						(La1i fg_w32Zero)))))
		(theorem F r34i_cons ((O V R class)) #"fe_op (ws_cons (ws_inst O V) R) = O"
			'(mEqTr (ws_fstEq ws_fstPr) ws_fstPr))
		(theorem F r34i_invoke () #"r34i_args (fe_op fe_cInvoke) (fe_imm fe_cInvoke)"
			(list 'ax_mp 'tru (r34i-tag 16 '(La1i r34i_cons) mm1-undef)))
		(theorem F r34i_ret () #"r34i_args (fe_op fe_cRet) (fe_imm fe_cRet)"
			(list 'ax_mp 'tru (r34i-tag 17 '(La1i r34i_cons) mm1-undef)))
		(theorem F r34i_br ((V R class)) #"r34i_args (fe_op (fe_brCode V R)) (fe_imm (fe_brCode V R))"
			(list 'ax_mp 'tru (r34i-tag 14 '(La1i r34i_cons) mm1-undef)))
		(theorem F r34i_local ((L I T class)) #"fg_isSeq L /\ ws_w64 (ws_len L) -> ws_nth L I T -> ws_w64 I"
			(let* ((nn '(sylc fg_nthNat anll anr)))
				`(exp
					(iand (Lsyl anll ,nn)
						(Lmpd (Lsyl anr anlr) (sylc ordTrans (Lsyl anll ,nn) (Lsyl anlr ,nn)))))))
		(theorem F r34i_simple ((F L G O V K A U Fl class))
			#"fg_isSeq L /\ ws_w64 (ws_len L) -> ws_simple F L G O V K A U Fl -> r34i_args O V"
			(let*
				((branch
						(lambda (d)
							(let ((%m2 d))
								(cond ((and (mm1-pair? %m2) (mm1-pair? (cdr %m2)) (mm1-null? (cdr (cdr %m2)))) (let* ((k (car %m2)) (eq (car (cdr %m2)))) (list 'exp (r34i-tag k (list 'Lsyl eq 'anr) (if (or (= k 10) (= k 11)) '(sylc r34i_local anl (Lsyl anllr anr)) '(Lsyl anllr anr)))))) (else (error "match: no arm matches" %m2)))))))
				(foldl (cdr fgt-sdis) (branch (car fgt-sdis)) (lambda (acc d) (list 'eord acc (branch d))))))
		(theorem F r34i_rule ((F L R S I G C A Z P O V Bc K U Q H Fl class))
			#"fg_isSeq L /\ ws_w64 (ws_len L) -> ws_rule F L R S I G C A Z P O V Bc K U Q H Fl -> r34i_args (fe_op C) (fe_imm C)"
			(let*
				((lift (lambda (ce p) (list 'mpbird (list 'sylc 'r34i_argsCong (r34c-op ce) (r34c-imm ce)) p)))
					(c5 '(Lsyl an5l anr)) (sg '(Lsyl anr (Lsyl an3l anr))))
				`(exp
					(Lmpd (Lsyl anr anr)
						(eord
							(eord
								(eord (eord (eord (exp (mpbird (Lsyl r34i_codeCong (Lsyl anll anr)) (La1i r34i_zero))) (exp ,(lift c5 (r34i-tag 17 sg mm1-undef)))) (exp ,(lift c5 (r34i-tag 14 sg mm1-undef)))) (exp ,(lift '(Lsyl an3l anr) '(sylc r34i_simple anll (Lsyl anllr anr)))))
								(exp ,(lift c5 (r34i-tag 12 '(Lsyl anr (Lsyl an4l anr)) sg))))
							(exp ,(lift c5 (r34i-tag 13 '(Lsyl anr (Lsyl an4l anr)) sg))))))))
		# Instantiate the row rule in the certificate selected for this function
		(theorem F r34i_row ((M B H J T class) (bound i r set))
			#"ws_valid M -> fg_room M B H -> r34_fam M J T -> word_below (ws_len (ws_funcs M)) i -> word_below (ws_len (ws_at T i)) r -> r34i_args (fe_op (r34c_code (r34c_row T i r))) (fe_imm (r34c_code (r34c_row T i r)))"
			(mm1-proof
				(let* ((good '(Lmpd anr (Lsyl eal (Lsyl eal (Lsyl an3lr Lid))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
						`(exp
							(exp
								(exp (exp (!! opsUse f (sylc seq_total (Lsyl fgt_isSeqLen (Lsyl anlr an4l)) anlr) (!! opsUse y (sylc seq_total (Lsyl fgt_isSeqLen (Lsyl anl (Lsyl anll ,good))) (Lsyl anr anl)) (mpbird (Lsyl r34i_codeCong (Lsyl r34c_codeCong (Lmpd (La1i mEqId) (sylc ws_atVal (Lsyl fgt_isSeqLen (Lsyl anl (Lsyl anll (Lsyl ,good anl)))) anr)))) (sylc r34i_rule (Lsyl anr (r34i_frame (Lsyl an4l anll) (Lsyl an3lr anll) (Lsyl fgs_fnOfI anlr))) (sylc r34c_certRow (Lsyl anll (Lsyl ,good anl)) anr)))))))))))))
		# The finite syntactic cover includes invocation, return, and both forms of synthetic branch
		(theorem F r34i_pos ((M B H J T X class))
			#"ws_valid M -> fg_room M B H -> r34_fam M J T -> r34c_pos M J T X -> r34i_args (fe_op X) (fe_imm X)"
			(mm1-proof
				(let*
					((at (lambda (p) (list 'exp (list 'mpbird '(Lsyl r34i_codeCong anr) (list 'La1i p)))))
						(row (irt-app 'r34i_row 'an3l 'anllr 'anlr '(Lsyl anll anr) '(Lsyl anlr anr))))
					(refine
						`(exp
							(exp
								(eord (eord (eord (eord ,(at 'r34i_invoke) ,(at 'r34i_zero)) ,(at 'r34i_ret)) (!! opsElim k (exp (mpbird (Lsyl r34i_codeCong (Lsyl anr anr)) (La1i r34i_br))))) (!! opsElim i (!! opsElim r (exp (Lmpd (Lsyl anr anr) (eord (exp (mpbird (Lsyl r34i_codeCong anr) (anwl ,row))) ,(at 'r34i_br)))))))))))))
		(theorem F r34i_finish ((M B H C class))
			#"ws_valid M -> fg_room M B H -> r34i_args (fe_op C) (fe_imm C) -> r34_cimm M C"
			(let* ((case% (lambda (k th) (list 'syl6 th (list 'Lsyl (irt-pj 6 k) 'anr)))))
				(irt-expn 3
					(irt-iands (case% 1 'fgd_l32W) (case% 2 'r34i_setLit) (case% 3 'r34i_setLit)
						(case% 4 'r34i_setLit) (case% 5 'r34i_sigLit) (case% 6 'r34i_sigLit)
						'(a1d (sylc r34i_callSet anll anlr)) '(a1d (Lsyl fgd_l32W (Lsyl fg_validPages anll)))))))
		# Validation and per-function frame room bound every literal in the syntactic code closure
		(theorem F pub r34_immsValid ((M B H class)) #"ws_valid M -> fg_room M B H -> r34_imms M"
			'(exp @ !! opsUse t (sylc r34_famEx anl (Lsyl anr (Lsyl r34_deep anl))) @ !! iald c @ exp @
				a1d @ Lmpd
				(Lmpd (Lsyl r34c_covPos (Lmpd anr @ sylc r34c_subCov an3l anlr)) @ Lmpd anlr @ sylc
					r34i_pos an3l anllr) @ sylc r34i_finish an3l anllr))))
