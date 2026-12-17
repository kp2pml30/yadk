# Transpiled once from R3.4a/coverC.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a coverC)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a coverD) F) R3.4a/coverD:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc ws-cw)
		(only (R3.1.2 fg ty) fgt-ne fgt-up))
	(export F r34c-op r34c-imm r34c-rest r34c-not r34c-not0 r34c-c5 r34c-c3)
	(begin
		(define F (unit "R3.4a/coverC"))
		(import-unit F R3.4a/coverD:F)
		# Code `X` is the code of a row of `S` with a label context sequence
		(def F local r34c_er ((S X class) (dummy j y set)) wff
			#"E. j E. y ((bytes_at S j y /\ fg_isSeq (ws_fst (ws_fst y))) /\ X = r34c_code y)")
		(theorem F r34c_fst0 () #"ws_fst mz = mz"
			'(ax_mp tru @ Lsyl (bi2i df_cleq) @ !! iald x @ ibid
				(La1i @ Lsyl (!! eex t @ !! eex p @ Lsyl (absurd mNoBits) anr) (bi1i ws_fstAt))
				(La1i @ absurd mNoBits)))
		(theorem F r34c_snd0 () #"ws_snd mz = mz"
			'(ax_mp tru @ Lsyl (bi2i df_cleq) @ !! iald x @ ibid
				(La1i @ Lsyl (!! eex t @ !! eex p @ Lsyl (absurd mNoBits) anr) (bi1i ws_sndAt))
				(La1i @ absurd mNoBits)))
		(theorem F r34c_op0 () #"fe_op mz = mz"
			'(mEqTr (ws_fstEq r34c_fst0) r34c_fst0))
		(theorem F r34c_setOr ((X class)) #"fe_set X = X \/ fe_set X = mz"
			'(ax_mp tru @ casesd (La1i @ Lsyl orl ws_ifT) (La1i @ Lsyl orr ws_ifF)))
		(theorem F r34c_prSurj ((C X Y class)) #"C = ws_pr X Y -> C = ws_pr (ws_fst C) (ws_snd C)"
			'(mEqTrd Lid @ sylc ws_prEq (Lsyl Teqcom (mEqTrd (Lsyl ws_fstEq Lid) (La1i ws_fstPr)))
				(Lsyl Teqcom (mEqTrd (Lsyl ws_sndEq Lid) (La1i ws_sndPr)))))
		# `fe_op C = O` with `O` neither `X` nor `Y`
		(theorem F r34c_no2 ((C O X Y class))
			#"fe_op C = O -> ~ O = X -> ~ O = Y -> ~ (fe_op C = X \/ fe_op C = Y)"
			'(exp @ exp @ mpbird (La1i notor) (iand (sylc fgt_neqTr anlr anll) (sylc fgt_neqTr anr anll))))
		(theorem F r34c_isSeqCong ((X Y class)) #"X = Y -> (fg_isSeq X <-> fg_isSeq Y)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cw '(fg_isSeq X) 'X))))
		(theorem F r34c_erCong ((S X Y class)) #"X = Y -> (r34c_er S X <-> r34c_er S Y)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(r34c_er S X) 'X))))
		(theorem F r34c_codeCong ((X Y class)) #"X = Y -> r34c_code X = r34c_code Y"
			(mm1-proof (ws-cc '(r34c_code X) 'X)))
		(theorem F r34c_consSeq ((Y G class)) #"fg_isSeq G -> ws_isSet Y -> fg_isSeq (seq_cons Y G)"
			'(exp @ Lsyl fgt_isSeqI @ sylc ws_consSeq (Lsyl ws_univ anr) (Lsyl fgt_isSeqLen anl)))
		(theorem F r34c_certRow ((F L R S class) (bound i r set))
			#"ws_cert F L R S -> bytes_at S i r -> ws_rowOk F L R S i r"
			(with-dummies (aux1) '(Lsyl eal (Lsyl eal anr))))
		# A row deriving `ws_jdg G X A Z P` with `G` a sequence
		(theorem F r34c_rowEr ((S G X A Z P class) (bound j y set))
			#"bytes_at S j y -> ws_fst y = ws_jdg G X A Z P -> fg_isSeq G -> r34c_er S X"
			'(exp @ exp @ Lsyl (!! iex j) @ Lsyl (!! iex y) @ iand
				(iand anll (mpbird (Lsyl r34c_isSeqCong (mEqTrd (Lsyl ws_fstEq anlr) (La1i ws_fstPr))) anr))
				(opsSym (mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq anlr)) (La1i ws_fst1)))))
		(theorem F r34c_befEr ((S I G X A Z P class))
			#"fg_isSeq G -> ws_before S I (ws_jdg G X A Z P) -> r34c_er S X"
			'(exp @ Lmpd anr @ !! opsElim j @ !! opsElim r @ exp @ Lmpd anll @ Lmpd (Lsyl anr anr) @ Lsyl
				r34c_rowEr (Lsyl anlr anr)))
		(theorem F r34c_befErC ((S I G Y X A Z P class))
			#"fg_isSeq G -> ws_isSet Y -> ws_before S I (ws_jdg (seq_cons Y G) X A Z P) -> r34c_er S X"
			'(exp @ Lsyl r34c_befEr (sylc r34c_consSeq anl anr)))
		(define (r34c-op c)
			`(mEqTrd (Lsyl ws_fstEq (mEqTrd (Lsyl ws_fstEq ,c) (La1i ws_fstPr))) (La1i ws_fstPr)))
		(define (r34c-imm c)
			`(mEqTrd (Lsyl ws_sndEq (mEqTrd (Lsyl ws_fstEq ,c) (La1i ws_fstPr))) (La1i ws_sndPr)))
		(define (r34c-rest c) `(mEqTrd (Lsyl ws_sndEq ,c) (La1i ws_sndPr)))
		(define (r34c-not c o k x y)
			`(Lmpd (sylc fgt_neqTr (La1i ,(fgt-ne k y)) ,o)
				(Lmpd (sylc fgt_neqTr (La1i ,(fgt-ne k x)) ,o) (Lsyl r34c_no2 ,(r34c-op c)))))
		(define (r34c-not0 z x y)
			`(Lmpd (La1i ,(fgt-ne 0 y))
				(Lmpd (La1i ,(fgt-ne 0 x))
					(Lsyl r34c_no2 (mEqTrd (Lsyl ws_fstEq (Lsyl ws_fstEq ,z)) (La1i r34c_op0))))))
		(define r34c-c5 '(Lsyl an5l anr))
		(define r34c-c3 '(Lsyl an3l anr))
		# Premises of a rule with a label context sequence: the rest, and the body of `block` / `loop`
		(theorem F r34c_ruleA ((F L R S I G C A Z P O V Bc K U Q H Fl class))
			#"fg_isSeq G -> ws_rule F L R S I G C A Z P O V Bc K U Q H Fl -> (fe_rest C = mz \/ r34c_er S (fe_rest C)) /\ (fe_op C = ws_tBlock \/ fe_op C = ws_tLoop -> r34c_er S (ws_snd (fe_imm C)))"
			(let*
				((bm '(Lsyl anr (Lsyl an4l anr))) (o3 '(Lsyl anr (Lsyl an3l anr)))
					(o4 '(Lsyl anr (Lsyl an4l anr))) (sn '(Lsyl fgt_simpleNot (Lsyl anllr anr))))
				`(exp
					(Lmpd (Lsyl anr anr)
						(eord
							(eord
								(eord (eord (eord (exp (iand (orld (mEqTrd (Lsyl ws_sndEq (Lsyl anll anr)) (La1i r34c_snd0))) (Lsyl absurd ,(r34c-not0 '(Lsyl anll anr) 12 13)))) (exp (iand (orld (mEqTrd ,(r34c-rest r34c-c5) ,bm)) (Lsyl absurd ,(r34c-not r34c-c5 o3 17 12 13))))) (exp (iand (orld (mEqTrd ,(r34c-rest r34c-c5) ,bm)) (Lsyl absurd ,(r34c-not r34c-c5 o3 14 12 13))))) (exp (iand (orrd (mpbird (Lsyl r34c_erCong ,(r34c-rest r34c-c3)) (sylc r34c_befEr anll (Lsyl anlr anr)))) (Lsyl absurd (Lmpd (Lsyl anr ,sn) (Lmpd (Lsyl anlr ,sn) (Lsyl r34c_no2 ,(r34c-op r34c-c3))))))))
								(exp (iand (orrd (mpbird (Lsyl r34c_erCong ,(r34c-rest r34c-c5)) (sylc r34c_befEr anll (Lsyl anlr anr)))) (a1d (mpbird (Lsyl r34c_erCong (Lsyl ws_sndEq ,(r34c-imm r34c-c5))) (Lmpd (Lsyl anr (Lsyl anll anr)) (sylc r34c_befErC anll (Lsyl fg_tysSet (Lsyl fg_tysSig (Lsyl anr (Lsyl an3l anr)))))))))))
							(exp
								(iand (orrd (mpbird (Lsyl r34c_erCong ,(r34c-rest r34c-c5)) (sylc r34c_befEr anll (Lsyl anlr anr)))) (a1d (mpbird (Lsyl r34c_erCong (Lsyl ws_sndEq ,(r34c-imm r34c-c5))) (Lmpd (Lsyl anr (Lsyl anll anr)) (sylc r34c_befErC anll (La1i (fg_tysSet fg_tysEmpty)))))))))))))
		# A `br` / `br_if` depth below the label count, at most `D + 1`
		(theorem F r34c_brFin ((G V Fl D C class))
			#"fg_isSeq G -> ws_le (ws_len G) (ms D) -> ws_nth G V Fl -> fe_imm C = V -> pNat (fe_imm C) /\ paLT (fe_imm C) (ms (ms D))"
			(let* ((nn '(sylc fgt_nthNat an3l anlr)))
				`(exp
					(exp
						(exp
							(iand (mpbird (Lsyl bNatCong anr) (Lsyl anll ,nn))
								(mpbird (Lsyl word_ltCongL anr) (Lmpd anllr (sylc ordTrans (Lsyl anll ,nn) (Lsyl anlr ,nn))))))))))
		(theorem F r34c_ruleBr ((F L R S I G C A Z P O V Bc K U Q H Fl D class))
			#"fg_isSeq G -> ws_le (ws_len G) (ms D) -> ws_rule F L R S I G C A Z P O V Bc K U Q H Fl -> fe_op C = ws_tBr \/ fe_op C = ws_tBrIf -> pNat (fe_imm C) /\ paLT (fe_imm C) (ms (ms D))"
			(let*
				((o3 '(Lsyl anr (Lsyl an3l anr))) (o4 '(Lsyl anr (Lsyl an4l anr)))
					(sn '(Lsyl fgt_simpleNot (Lsyl anllr anlr)))
					(oq (list 'sylc 'Teqtr3 (r34c-op '(Lsyl an3l anlr)) 'anr)))
				`(exp
					(exp
						(Lmpd (Lsyl anr anr)
							(eord
								(eord (eord (eord (eord (exp (Lsyl absurd ,(r34c-not0 '(Lsyl anll anr) 14 15))) (exp (Lsyl absurd ,(r34c-not r34c-c5 o3 17 14 15)))) (exp (a1d (Lmpd ,(r34c-imm r34c-c5) (Lmpd (Lsyl anr (Lsyl anll anr)) (Lmpd anllr (Lsyl r34c_brFin an3l))))))) (exp (eord (exp (sylc absurd (Lsyl anllr ,sn) ,oq)) (exp (Lmpd ,(r34c-imm '(Lsyl an3l anlr)) (Lmpd (Lsyl anllr (Lsyl fgt_simpBrIf (mpbid (sylc fgt_simpleCong ,oq (La1i mEqId)) (Lsyl anllr anlr)))) (Lmpd (Lsyl anllr anl) (Lsyl r34c_brFin (Lsyl an3l anl))))))))) (exp (Lsyl absurd ,(r34c-not r34c-c5 o4 12 14 15))))
								(exp (Lsyl absurd ,(r34c-not r34c-c5 o4 13 14 15)))))))))
		(theorem F r34c_ruleShape ((F L R S I G C A Z P O V Bc K U Q H Fl class))
			#"ws_rule F L R S I G C A Z P O V Bc K U Q H Fl -> C = mz \/ C = ws_pr (ws_fst C) (ws_snd C)"
			'(Lsyl (eori orl (Lsyl orr (Lsyl r34c_prSurj anl))) fgt_ruleShape))
		# Facts on the code of row `y` of certificate `S` with a label context sequence
		(theorem F r34c_rowFacts ((F L R D S class) (bound j y set))
			#"ws_cert F L R S -> fg_capped D S -> bytes_at S j y -> fg_isSeq (ws_fst (ws_fst y)) -> (((r34c_code y = mz \/ r34c_code y = ws_pr (ws_fst (r34c_code y)) (ws_snd (r34c_code y))) /\ (fe_rest (r34c_code y) = mz \/ r34c_er S (fe_rest (r34c_code y)))) /\ (fe_op (r34c_code y) = ws_tBlock \/ fe_op (r34c_code y) = ws_tLoop -> r34c_er S (ws_snd (fe_imm (r34c_code y))))) /\ (fe_op (r34c_code y) = ws_tBr \/ fe_op (r34c_code y) = ws_tBrIf -> pNat (fe_imm (r34c_code y)) /\ paLT (fe_imm (r34c_code y)) (ms (ms D)))"
			(let*
				((rule '(sylc r34c_certRow an3l anlr))
					(ra '(sylc r34c_ruleA anr (sylc r34c_certRow an3l anlr))))
				`(exp
					(exp
						(exp
							(iand (iand (iand (Lsyl r34c_ruleShape ,rule) (Lsyl anl ,ra)) (Lsyl anr ,ra))
								(Lmpd ,rule (Lmpd (Lmpd anlr (Lsyl eal (Lsyl eal anllr))) (Lsyl r34c_ruleBr anr)))))))))
		# Successor obligations of code `C` in the cover
		(def F local r34c_pk ((M D T C class) (dummy d set)) wff
			#"((((C = mz \/ C = ws_pr (ws_fst C) (ws_snd C)) /\ r34c_cov M D T (fe_rest C)) /\ (fe_op C = ws_tBlock \/ fe_op C = ws_tLoop -> r34c_cov M D T (ws_snd (fe_imm C)))) /\ (fe_op C = ws_tBrIf -> A. d (d = fe_set (r34c_bc C) -> r34c_cov M D T d))) /\ (fe_op C = ws_tBr -> ~ fe_imm C = mz -> r34c_cov M D T (fe_brCode (ws_pred (fe_imm C)) mz))")
		(theorem F r34c_covCong ((M D T X Y class)) #"X = Y -> (r34c_cov M D T X <-> r34c_cov M D T Y)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(r34c_cov M D T X) 'X))))
		(theorem F r34c_pkCong ((M D T X Y class)) #"X = Y -> (r34c_pk M D T X <-> r34c_pk M D T Y)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (ws-cw '(r34c_pk M D T X) 'X))))
		(theorem F r34c_brCong ((A B R class)) #"A = B -> fe_brCode A R = fe_brCode B R"
			(mm1-proof (ws-cc '(fe_brCode A R) 'A)))
		(theorem F r34c_covMz ((M D T class)) #"r34c_cov M D T mz"
			(with-dummies (aux1 aux2 aux3) '(ax_mp mEqId (Lsyl orl (Lsyl orl (Lsyl orl orr))))))
		(theorem F r34c_pred ((V class)) #"pNat V -> ~ V = mz -> V = ms (ws_pred V) /\ pNat (ws_pred V)"
			(mm1-proof
				(let* ((nd '(Lsyl indNatCv (Lsyl anl anr))))
					(let* ((e1 (list 'mEqTrd '(opsSym (Lsyl anr anr)) (list 'Dadd11 nd))))
						(let* ((ep (list 'mEqTrd (list 'Lsyl 'ws_predEq e1) (list 'Lsyl 'ws_predS nd))))
							(refine
								(list 'exp (list 'Lmpd '(sylc ordNonzero anl anr) (list '!! 'opsElim 'd (list 'exp (list 'iand (list 'mEqTrd e1 (list 'Tsuceqd (list 'opsSym ep))) (list 'mpbird (list 'Lsyl 'bNatCong ep) nd))))))))))))
		(theorem F r34c_covK ((M D T V class))
			#"pNat V -> paLT V (ms (ms D)) -> r34c_cov M D T (fe_brCode V mz)"
			(with-dummies (aux1 aux2)
				'(exp @ !! opsUseNat k anl @ Lsyl (Lsyl orl orr) @ Lsyl (!! iex k) @ iand
					(iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (Lsyl anr anl)))
					(opsSym (Lsyl r34c_brCong (Lsyl anr anr))))))
		(theorem F r34c_covBr ((M D T V class))
			#"pNat V -> paLT V (ms (ms D)) -> ~ V = mz -> r34c_cov M D T (fe_brCode (ws_pred V) mz)"
			(let* ((pr '(sylc r34c_pred anll anr)))
				`(exp
					(exp
						(sylc r34c_covK (Lsyl anr ,pr)
							(Lmpd anlr
								(sylc ordTrans (Lsyl anr ,pr) (mpbird (Lsyl ordLtCongR (Lsyl anl ,pr)) (Lsyl ordLtSuccSelf (Lsyl anr ,pr))))))))))
		(theorem F r34c_covSet ((M D T X Y class)) #"r34c_cov M D T X -> Y = fe_set X -> r34c_cov M D T Y"
			'(exp @ Lmpd (La1i r34c_setOr) @ eord (exp @ mpbird (Lsyl r34c_covCong (mEqTrd anlr anr)) anll)
				(exp @ mpbird (Lsyl r34c_covCong (mEqTrd anlr anr)) (La1i r34c_covMz))))
		(theorem F r34c_succCov ((M D T class) (bound c d set))
			#"r34c_pk M D T c -> fe_succ c d -> r34c_cov M D T d"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ Lmpd anr @ eord
					(eord
						(eord (exp @ sylc r34c_covSet (Lsyl an3lr anll) anr)
							(exp @ sylc r34c_covSet (Lmpd (Lsyl anl anr) (Lsyl anllr anll)) (Lsyl anr anr)))
						(exp @ Lmpd (Lsyl anr anr) @ Lsyl eal (Lmpd (Lsyl anl anr) (Lsyl anlr anll))))
					(exp @ sylc r34c_covSet (Lmpd (Lsyl anlr anr) (Lmpd (Lsyl anll anr) (Lsyl anr anll)))
						(Lsyl anr anr)))))
		# Codes `O V :: R` with `O` none of `block`, `loop`, `br_if`, `br`
		(theorem F r34c_pkNon ((M D T C O V R class))
			#"C = ws_cons (ws_inst O V) R -> r34c_cov M D T R -> ~ O = ws_tBlock -> ~ O = ws_tLoop -> ~ O = ws_tBrIf -> ~ O = ws_tBr -> r34c_pk M D T C"
			(mm1-proof
				(let* ((o1 (r34c-op '(Lsyl an5l anl))))
					(with-dummies (aux1)
						`(exp
							(exp
								(exp (exp (exp (iand (iand (iand (iand (Lsyl orr (Lsyl r34c_prSurj an5l)) (mpbird (Lsyl r34c_covCong ,(r34c-rest 'an5l)) an4lr)) (Lsyl absurd (Lmpd anllr (Lmpd an3lr (Lsyl r34c_no2 ,(r34c-op 'an5l)))))) (exp (sylc absurd (Lsyl anlr anl) (sylc Teqtr3 ,o1 anr)))) (exp (sylc absurd (Lsyl anr anl) (sylc Teqtr3 ,o1 anr)))))))))))))
		# Codes `br V :: R` with `V <= D + 1`
		(theorem F r34c_pkBrC ((M D T C V R class))
			#"C = ws_cons (ws_inst ws_tBr V) R -> r34c_cov M D T R -> pNat V -> paLT V (ms (ms D)) -> r34c_pk M D T C"
			(mm1-proof
				(let* ((imm (r34c-imm '(Lsyl an3l anll))))
					(with-dummies (aux1)
						`(exp
							(exp
								(exp (iand (iand (iand (iand (Lsyl orr (Lsyl r34c_prSurj an3l)) (mpbird (Lsyl r34c_covCong ,(r34c-rest 'an3l)) anllr)) (Lsyl absurd (Lmpd (La1i ,(fgt-ne 14 13)) (Lmpd (La1i ,(fgt-ne 14 12)) (Lsyl r34c_no2 ,(r34c-op 'an3l)))))) (exp (sylc absurd (La1i ,(fgt-ne 14 15)) (sylc Teqtr3 ,(r34c-op '(Lsyl an3l anl)) anr)))) (exp (exp (mpbird (Lsyl r34c_covCong (Lsyl r34c_brCong (Lsyl ws_predEq ,imm))) (Lmpd (mtd anr (exp (mEqTrd ,(r34c-imm '(Lsyl an3l (Lsyl anll anl))) anr))) (sylc r34c_covBr (Lsyl anlr anll) (Lsyl anr anll))))))))))))))
		(theorem F r34c_pkMz ((M D T class)) #"r34c_pk M D T mz"
			(mm1-proof
				(let* ((o0 '(ax_mp r34c_op0 Teqtr3)))
					(with-dummies (aux1)
						`(iani
							(iani
								(iani (iani (orl mEqId) (mpbir (r34c_covCong r34c_snd0) r34c_covMz)) (absurd (ax_mp ,(fgt-ne 0 13) (ax_mp ,(fgt-ne 0 12) (ax_mp r34c_op0 r34c_no2)))))
								(Lsyl (absurd ,(fgt-ne 0 15)) ,o0)) (Lsyl (absurd ,(fgt-ne 0 14)) ,o0))))))
		(theorem F r34c_pkInv ((M D T class)) #"r34c_pk M D T fe_cInvoke"
			`(ax_mp ,(fgt-ne 16 14) @ ax_mp ,(fgt-ne 16 15) @ ax_mp ,(fgt-ne 16 13) @ ax_mp ,(fgt-ne 16 12) @
				ax_mp r34c_covMz @ ax_mp mEqId r34c_pkNon))
		(theorem F r34c_pkRet ((M D T class)) #"r34c_pk M D T fe_cRet"
			`(ax_mp ,(fgt-ne 17 14) @ ax_mp ,(fgt-ne 17 15) @ ax_mp ,(fgt-ne 17 13) @ ax_mp ,(fgt-ne 17 12) @
				ax_mp r34c_covMz @ ax_mp mEqId r34c_pkNon))
		# Rows of certificate `i` enter the cover
		(theorem F r34c_erSet ((S X class)) #"r34c_er S X -> ws_isSet X"
			'(!! eex j @ !! eex y @ sylc fgt_setEq (Lsyl Teqcom anr)
				(La1i (ax_mp (ax_mp (ax_mp (! ws_setSet y) fgt_fstSet) fgt_sndSet) fgt_fstSet))))
		(theorem F r34c_erCovS ((M D T class) (bound i set) (x set))
			#"word_below (ws_len (ws_funcs M)) i -> fg_isSeq (ws_at T i) -> r34c_er (ws_at T i) x -> r34c_cov M D T x"
			(mm1-proof
				(let* ((stl '(Lsyl fgt_isSeqLen (Lsyl anlr anl))) (at '(Lsyl anll anr)))
					(let* ((yeq (list 'Lmpd '(La1i mEqId) (list 'sylc 'ws_atVal stl at))))
						(with-dummies (aux1)
							`(exp
								(exp (Lmpd anr (!! opsElim j (!! opsElim y (exp (Lsyl orr (Lsyl (!! iex i) (Lsyl (!! iex j) (iand (iand (iand (Lsyl anll anl) (Lsyl anl (sylc seq_bound ,stl ,at))) (mpbird (Lsyl r34c_isSeqCong (Lsyl ws_fstEq (Lsyl ws_fstEq ,yeq))) (Lsyl anlr anr))) (orld (mEqTrd (Lsyl anr anr) (Lsyl r34c_codeCong (opsSym ,yeq)))))))))))))))))))
		(theorem F r34c_erCov ((M D T class) (bound i set) (X (class i)))
			#"word_below (ws_len (ws_funcs M)) i -> fg_isSeq (ws_at T i) -> r34c_er (ws_at T i) X -> r34c_cov M D T X"
			'(exp @ exp @ Lmpd (Lsyl r34c_erSet anr) @ !! opsElim x @ exp @ mpbid (Lsyl r34c_covCong anr)
				@ Lmpd (mpbird (Lsyl r34c_erCong anr) (Lsyl anr anl)) @ sylc r34c_erCovS (Lsyl anll anl)
				(Lsyl anlr anl)))
		(theorem F r34c_covR ((M D T X class) (bound i r set))
			#"word_below (ws_len (ws_funcs M)) i -> word_below (ws_len (ws_at T i)) r -> fg_isSeq (ws_fst (ws_fst (r34c_row T i r))) -> (X = r34c_code (r34c_row T i r) \/ (fe_op (r34c_code (r34c_row T i r)) = ws_tBrIf /\ X = r34c_bc (r34c_code (r34c_row T i r)))) -> r34c_cov M D T X"
			(with-dummies (aux1)
				'(exp @ exp @ exp @ Lsyl orr @ Lsyl (!! iex i) @ Lsyl (!! iex r) @ iand
					(iand (iand an3l anllr) anlr) anr)))
		(theorem F r34c_covRS ((M D T class) (bound i r d set))
			#"word_below (ws_len (ws_funcs M)) i -> word_below (ws_len (ws_at T i)) r -> fg_isSeq (ws_fst (ws_fst (r34c_row T i r))) -> fe_op (r34c_code (r34c_row T i r)) = ws_tBrIf -> d = fe_set (r34c_bc (r34c_code (r34c_row T i r))) -> r34c_cov M D T d"
			'(exp @ exp @ exp @ exp @ Lmpd (La1i r34c_setOr) @ eord
				(exp @ Lmpd (orrd (iand (Lsyl anlr anl) (mEqTrd (Lsyl anr anl) anr))) @ Lmpd (Lsyl anllr anl)
					@ Lmpd (Lsyl an3lr anl) @ Lsyl r34c_covR (Lsyl an4l anl))
				(exp @ mpbird (Lsyl r34c_covCong (mEqTrd (Lsyl anr anl) anr)) (La1i r34c_covMz))))
		(def F local r34c_fx ((D S C class)) wff
			#"(((C = mz \/ C = ws_pr (ws_fst C) (ws_snd C)) /\ (fe_rest C = mz \/ r34c_er S (fe_rest C))) /\ (fe_op C = ws_tBlock \/ fe_op C = ws_tLoop -> r34c_er S (ws_snd (fe_imm C)))) /\ (fe_op C = ws_tBr \/ fe_op C = ws_tBrIf -> pNat (fe_imm C) /\ paLT (fe_imm C) (ms (ms D)))")
		(theorem F r34c_fxCong ((D S X Y class)) #"X = Y -> (r34c_fx D S X <-> r34c_fx D S Y)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (ws-cw '(r34c_fx D S X) 'X))))
		(theorem F r34c_fxPk ((M D T class) (bound i d set) (C (class i)))
			#"word_below (ws_len (ws_funcs M)) i -> fg_isSeq (ws_at T i) -> (fe_op C = ws_tBrIf -> A. d (d = fe_set (r34c_bc C) -> r34c_cov M D T d)) -> r34c_fx D (ws_at T i) C -> r34c_pk M D T C"
			(let*
				((ec '(sylc r34c_erCov (Lsyl an3l anl) (Lsyl anllr anl)))
					(nn '(Lmpd (Lsyl orl anlr) (Lsyl anr (Lsyl anr anll)))))
				`(exp
					(exp
						(exp
							(iand
								(iand (iand (iand (Lsyl an3l anr) (Lmpd (Lsyl anllr anr) (eord (exp (mpbird (Lsyl r34c_covCong anr) (La1i r34c_covMz))) (exp (Lmpd anr ,ec))))) (exp (Lmpd (Lmpd anr (Lsyl anlr (Lsyl anr anl))) ,ec))) anlr)
								(exp (exp (Lmpd anr (sylc r34c_covBr (Lsyl anl ,nn) (Lsyl anr ,nn)))))))))))
		# Obligations of a cover row code, and its `br_if` depth
		(theorem F r34c_rowPk ((M D T class) (bound i r set))
			#"ws_valid M -> r34_fam M D T -> word_below (ws_len (ws_funcs M)) i -> word_below (ws_len (ws_at T i)) r -> fg_isSeq (ws_fst (ws_fst (r34c_row T i r))) -> r34c_pk M D T (r34c_code (r34c_row T i r)) /\ (fe_op (r34c_code (r34c_row T i r)) = ws_tBrIf -> pNat (fe_imm (r34c_code (r34c_row T i r))) /\ paLT (fe_imm (r34c_code (r34c_row T i r))) (ms (ms D)))"
			(mm1-proof
				(let* ((u fgt-up))
					(let* ((good '(Lmpd anr (Lsyl eal (Lsyl eal (Lsyl an3lr anl))))))
						(let* ((cert (list 'Lsyl 'anll good)) (cap (list 'Lsyl 'anlr good)))
							(let* ((st (list 'Lsyl 'anl cert)))
								(let* ((stl (list 'Lsyl 'fgt_isSeqLen st))) (tac-bind (tac-bind (tac-bind (mm1-call u 1 stl) (lambda (%v8) (tac-return (list 'sylc 'ws_atVal %v8 'anr)))) (lambda (%v9) (tac-return (list 'Lmpd '(La1i mEqId) %v9)))) (lambda (yeq) (tac-bind (tac-bind (mm1-call u 2 'anr) (lambda (%v10) (tac-return (list 'mpbid (list 'Lsyl 'r34c_isSeqCong (list 'Lsyl 'ws_fstEq (list 'Lsyl 'ws_fstEq yeq))) %v10)))) (lambda (sgy) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call u 1 cap) (lambda (%v12) (tac-bind (tac-bind (mm1-call u 1 cert) (lambda (%v11) (tac-return (list 'Lsyl 'r34c_rowFacts %v11)))) (lambda (%v13) (tac-return (list 'Lmpd %v12 %v13)))))) (lambda (%v14) (tac-return (list 'Lmpd 'anr %v14)))) (lambda (%v15) (tac-return (list 'Lmpd sgy %v15)))) (lambda (facts) (let* ((fx (list 'mpbid (list 'Lsyl 'r34c_fxCong (list 'Lsyl 'r34c_codeCong (list 'opsSym yeq))) facts))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call u 4 'anr) (lambda (%v19) (tac-bind (tac-bind (mm1-call u 4 'anlr) (lambda (%v17) (tac-bind (tac-bind (mm1-call u 4 'anllr) (lambda (%v16) (tac-return (list 'Lsyl 'r34c_covRS %v16)))) (lambda (%v18) (tac-return (list 'Lmpd %v17 %v18)))))) (lambda (%v20) (tac-return (list 'Lmpd %v19 %v20)))))) (lambda (%v21) (tac-return (list 'Lmpd '(Lsyl anr anl) %v21)))) (lambda (%v22) (tac-return (list 'Lmpd 'anr %v22)))) (lambda (%v23) (tac-return (list 'exp %v23)))) (lambda (%v24) (tac-return (list '!! 'iald 'd %v24)))) (lambda (%v25) (tac-return (list 'exp %v25)))) (lambda (bch) (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call u 1 st) (lambda (%v27) (tac-bind (tac-bind (mm1-call u 2 'anllr) (lambda (%v26) (tac-return (list 'Lsyl 'r34c_fxPk %v26)))) (lambda (%v28) (tac-return (list 'Lmpd %v27 %v28)))))) (lambda (%v29) (tac-return (list 'Lmpd bch %v29)))) (lambda (%v30) (tac-return (list 'Lmpd fx %v30)))) (lambda (%v34) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call u 1 fx) (lambda (%v31) (tac-return (list 'Lsyl 'anr %v31)))) (lambda (%v32) (tac-return (list 'Lmpd '(Lsyl orr anr) %v32)))) (lambda (%v33) (tac-return (list 'exp %v33)))) (lambda (%v35) (tac-return (list 'iand %v34 %v35)))))) (lambda (%v36) (tac-return (list '!! 'opsUse 'y (list 'sylc 'seq_total stl '(Lsyl anlr anl)) %v36)))) (lambda (%v37) (tac-return (list '!! 'opsUse 'f (list 'sylc 'seq_total '(Lsyl fgt_isSeqLen (Lsyl anlr an4l)) 'anllr) %v37)))) (lambda (%v38) (tac-return (list 'exp %v38)))) (lambda (%v39) (tac-return (list 'exp %v39)))) (lambda (%v40) (tac-return (list 'exp %v40)))) (lambda (%v41) (tac-return (list 'exp %v41)))))))))))))))))))))
		(theorem F r34c_covPk ((M D T X class))
			#"ws_valid M -> r34_fam M D T -> r34c_cov M D T X -> r34c_pk M D T X"
			(mm1-proof
				(let*
					((rp
							'(Lmpd (Lsyl anlr anr)
								(Lmpd (Lsyl anllr anr) (Lmpd (Lsyl an3l anr) (Lmpd (Lsyl anlr anl) (Lsyl r34c_rowPk (Lsyl anll anl))))))))
					(let* ((rp1 (list 'Lsyl rp 'anl)))
						(with-dummies (aux1)
							(list 'exp
								(list 'exp (list 'Lmpd 'anr (list 'eord (list 'eord '(eord (eord (exp (mpbird (Lsyl r34c_pkCong anr) (La1i r34c_pkInv))) (exp (mpbird (Lsyl r34c_pkCong anr) (La1i r34c_pkMz)))) (exp (mpbird (Lsyl r34c_pkCong anr) (La1i r34c_pkRet)))) '(!! opsElim k (exp (Lmpd (Lsyl anr (Lsyl anl anr)) (Lmpd (Lsyl indNatCv (Lsyl anl (Lsyl anl anr))) (Lmpd (La1i r34c_covMz) (Lsyl r34c_pkBrC (Lsyl anr anr)))))))) (list '!! 'opsElim 'i (list '!! 'opsElim 'r (list 'exp (list 'Lmpd '(Lsyl anr anr) (list 'eord (list 'exp (list 'mpbird '(Lsyl r34c_pkCong anr) (list 'Lsyl 'anl rp1))) (list 'exp (list 'mpbird '(Lsyl r34c_pkCong (Lsyl anr anr)) (list 'Lmpd (list 'Lsyl 'anr (list 'Lmpd '(Lsyl anl anr) (list 'Lsyl 'anr rp1))) (list 'Lmpd (list 'Lsyl 'anl (list 'Lmpd '(Lsyl anl anr) (list 'Lsyl 'anr rp1))) (list 'Lmpd (list 'Lsyl 'an3lr (list 'Lsyl 'anl rp1)) '(Lsyl r34c_pkBrC (La1i mEqId)))))))))))))))))))))
		(theorem F r34c_covSucc ((M D T class) (bound c d set))
			#"ws_valid M -> r34_fam M D T -> r34c_cov M D T c -> fe_succ c d -> r34c_cov M D T d"
			'(exp @ exp @ exp @ sylc r34c_succCov (Lmpd anlr @ Lmpd anllr @ Lsyl r34c_covPk an3l) anr))
		# Roots: the constants and the function bodies
		(theorem F r34c_atNone ((S class) (i set) (bound f set)) #"~ E. f bytes_at S i f -> ws_at S i = mz"
			'(Lsyl (bi2i df_cleq) @ !! iald x @ ibid
				(exp @ sylc absurd anl
					(Lsyl
						(!! eex j @ !! eex c @ Lsyl (! put f c _ _ (bi2d edgeR))
							(mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) anll)) anlr))
						(Lsyl (bi1i (!! ws_atAt j c)) anr))) (exp @ Lsyl (absurd mNoBits) anr)))
		(theorem F r34c_bodyCong ((X Y class)) #"X = Y -> fe_set (ws_body X) = fe_set (ws_body Y)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cc '(fe_set (ws_body X)) 'X))))
		(theorem F r34c_covRoot ((M D T class) (bound d set))
			#"ws_valid M -> r34_fam M D T -> fe_root M d -> r34c_cov M D T d"
			(mm1-proof
				(let*
					((seqf '(Lsyl fgt_isSeqLen (Lsyl anlr (Lsyl an3l anl))))
						(good '(Lmpd anr (Lsyl eal (Lsyl eal (Lsyl anllr anl))))))
					(let*
						((seqg
								'(ax_mp (ax_mp (ax_mp (! ws_setSet f) fgt_sndSet) fgt_fstSet) (ax_mp (ax_mp (! seq_emptySeq seq_univ) fgt_isSeqI) r34c_consSeq)))
							(bmz
								'(mEqTr (ws_fstEq (mEqTr (ws_sndEq (mEqTr (ws_sndEq r34c_snd0) r34c_snd0)) r34c_snd0)) r34c_fst0)))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
							`(exp
								(exp (Lmpd anr (eord (exp (Lsyl (Lsyl orl orl) anr)) (!! opsElim i (exp (casesd (!! opsElim f (exp (sylc r34c_covSet (Lmpd (Lmpd (Lsyl anr ,good) (!! opsElim j (!! opsElim y (exp (Lmpd (La1i ,seqg) (Lmpd (Lsyl anr anr) (Lsyl r34c_rowEr (Lsyl anl anr)))))))) (sylc r34c_erCov (Lsyl anl (sylc seq_bound ,seqf anr)) (Lsyl anl (Lsyl anll ,good)))) (mEqTrd anlr (Lsyl r34c_bodyCong (Lmpd (La1i mEqId) (sylc ws_atVal ,seqf anr))))))) (exp (sylc r34c_covSet (La1i (mpbir (r34c_covCong ,bmz) r34c_covMz)) (mEqTrd anlr (Lsyl r34c_bodyCong (Lsyl r34c_atNone anr)))))))))))))))))
		# Every reachable code list is in the cover
		(theorem F r34c_rootIn ((bound d set) (M class) (x set)) #"fe_closed M x -> fe_root M d -> d es. x"
			(with-dummies (aux1) '(Lsyl (!! eal d) anl)))
		(theorem F r34c_succIn ((bound c d set) (M class) (x set))
			#"fe_closed M x -> c es. x -> fe_succ c d -> d es. x"
			'(Lsyl (!! eal d) (Lsyl (!! eal c) anr)))
		(theorem F r34c_closedCong ((M class) (x y set)) #"x =s y -> (fe_closed M x <-> fe_closed M y)"
			'(aneqd (!! aleqd d (imeq2d elemEq2))
				(!! aleqd c (!! aleqd d (imeqd elemEq2 (imeq2d elemEq2))))))
		(theorem F r34c_inst ((M class) (s t set) (bound x set))
			#"A. x (fe_closed M x -> t es. x) -> fe_closed M s -> t es. s"
			'(!! get x (bi1d (imeqd r34c_closedCong elemEq2))))
		(theorem F r34c_subAt ((M class) (c set) (bound x set))
			#"c ec. fe_sub M <-> A. x (fe_closed M x -> c es. x)"
			'(!! clabE aux1 @ !! aleqd x @ imeq2d elemEq))
		(theorem F r34c_subCov ((M D T class) (c set))
			#"ws_valid M -> r34_fam M D T -> c ec. fe_sub M -> r34c_cov M D T c"
			(mm1-proof
				(let*
					((sp
							(lambda (v)
								(list '! 'get 'w v '_ '_ '(bi1d (bieqd elemEq (aneqd elemEq (Lsyl r34c_covCong (bi2i mSetEq))))))))
						(sep '(Lsyl anr anll)) (esy (list 'mpbid (list 'Lsyl (sp 'e) '(Lsyl anr anll)) 'anlr)))
					(refine
						`(exp
							(exp
								(Lmpd (Lsyl fg_bndAll anll) (!! opsElim y (exp (Lmpd (La1i (! separate y s w (r34c_cov M D T w))) (!! opsElim s (exp (Lsyl anr (mpbid (Lsyl ,(sp 'c) anr) (Lmpd (iand (!! iald d (exp (mpbird (Lsyl ,(sp 'd) (Lsyl anr anl)) (iand (sylc r34c_rootIn (Lsyl anlr anl) anr) (Lmpd anr (Lmpd (Lsyl anlr (Lsyl anll anl)) (Lsyl r34c_covRoot (Lsyl anll (Lsyl anll anl))))))))) (!! iald e (!! iald d (exp (exp (mpbird (Lsyl ,(sp 'd) ,sep) (iand (Lmpd anr (Lmpd (Lsyl anl ,esy) (Lsyl r34c_succIn (Lsyl anlr anll)))) (Lmpd anr (Lmpd (Lsyl anr ,esy) (Lmpd (Lsyl anlr (Lsyl anll anll)) (Lsyl r34c_covSucc (Lsyl anll (Lsyl anll anll))))))))))))) (Lsyl (!! r34c_inst aux1) (Lsyl (bi1i r34c_subAt) (Lsyl anr anll))))))))))))))))))
		(theorem F r34c_subCovC ((M D T C class))
			#"ws_valid M -> r34_fam M D T -> C e. fe_sub M -> r34c_cov M D T C"
			'(exp @ exp @ Lmpd anr @ !! opsElim c @ exp @ mpbid (Lsyl r34c_covCong (Lsyl anl anr)) @ Lmpd
				(Lsyl anr anr) @ Lmpd (Lsyl anlr anl) @ Lsyl r34c_subCov (Lsyl anll anl)))
		(theorem F r34c_covPos ((M D T X class)) #"r34c_cov M D T X -> r34c_pos M D T X"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(eori orl
					(Lsyl orr
						(!! eximi i @ !! eximi r @ iand (Lsyl anl anl) (Lsyl (eori orl (Lsyl orr anr)) anr))))))
		(theorem F r34c_subPos ((M D T C class))
			#"ws_valid M -> r34_fam M D T -> C e. fe_sub M -> r34c_pos M D T C"
			'(exp @ exp @ Lsyl r34c_covPos (Lmpd anr @ Lmpd anlr @ Lsyl r34c_subCovC anll)))
		(theorem F r34c_subShape ((M D T C class))
			#"ws_valid M -> r34_fam M D T -> C e. fe_sub M -> C = mz \/ C = ws_pr (ws_fst C) (ws_snd C)"
			(with-dummies (aux1)
				'(exp @ exp @ Lsyl an4l
					(Lmpd (Lmpd anr @ Lmpd anlr @ Lsyl r34c_subCovC anll) @ Lmpd anlr @ Lsyl r34c_covPk anll))))
		# Helper code values are not reachable
		(theorem F r34c_prNeIr ((A B C D class)) #"ir_isSet C -> ~ ws_pr A B = ir_pair C D"
			'(!! eex c @ mpi emptySet @ Lcom12 @ !! eex e @ exp @ mtd (Lsyl (!! eal c) anl) @ exp @ Lmpd
				(Lsyl (bi1i (!! ir_pairMemC c)) @ mpbid (Lsyl bCEval anr)
					(Lsyl (bi2i (!! ws_prAt aux1 aux2)) (Lsyl orl anll))) @ eord
				(exp @ mpbird (Lsyl (!! eal c) anr) (Lsyl anlr anl))
				(exp @ mpbird (Lsyl (!! eal c) anr) (Lsyl orl (Lsyl anlr anl)))))
		(theorem F r34c_notPair ((C D class))
			#"C = mz \/ C = ws_pr (ws_fst C) (ws_snd C) -> ~ C = ir_pair cz D"
			'(Lmpd Lid @ eord
				(exp @ mtd (La1i (ir_pairNeCz ir_czIsSet)) @ exp @ sylc Teqtr3 anr (Lsyl anr anl))
				(exp @ mtd (La1i (r34c_prNeIr ir_czIsSet)) @ exp @ sylc Teqtr3 (Lsyl anr anl) anr)))
		(theorem F r34c_out ((M D T X Y class) (h #"X = ir_pair cz Y"))
			#"ws_valid M /\ r34_fam M D T -> ~ X e. fe_sub M"
			'(mtd (La1i (notnot1 h)) (syl6 r34c_notPair (sylc r34c_subShape anl anr))))
		(theorem F r34c_helperOut ((M D T class))
			#"ws_valid M /\ r34_fam M D T -> ~ fe_aEntry e. fe_sub M /\ ~ fe_aZf e. fe_sub M /\ ~ fe_aCp e. fe_sub M /\ ~ fe_aRet e. fe_sub M"
			'(iand (iand (iand (r34c_out mEqId) (r34c_out mEqId)) (r34c_out mEqId)) (r34c_out mEqId)))))
