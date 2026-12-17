# Transpiled once from R3.4a/coverF.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a coverF)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a coverD) F) R3.4a/coverD:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cw))
	(export F)
	(begin
		(define F (unit "R3.4a/coverF"))
		(import-unit F R3.4a/coverD:F)
		(theorem F r34c_fGoodFn ((F D Fn Fn2 T class))
			#"Fn = Fn2 -> (r34c_good F D Fn T <-> r34c_good F D Fn2 T)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (ws-cw '(r34c_good F D Fn T) 'Fn))))
		(theorem F r34c_fGoodT ((F D Fn T T2 class)) #"T = T2 -> (r34c_good F D Fn T <-> r34c_good F D Fn T2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17) (ws-cw '(r34c_good F D Fn T) 'T))))
		(theorem F r34c_fDerA ((F D Fn class) (bound t j r set))
			#"fg_der F (fg_lt Fn) (ws_results Fn) D (ws_jdg (seq_cons (ws_results Fn) bytes_empty) (ws_body Fn) bytes_empty (ws_results Fn) (ws_peak Fn)) -> E. t ((ws_cert F (fg_lt Fn) (ws_results Fn) t /\ fg_capped D t) /\ E. j E. r (bytes_at t j r /\ ws_fst r = ws_jdg (seq_cons (ws_results Fn) bytes_empty) (ws_body Fn) bytes_empty (ws_results Fn) (ws_peak Fn)))"
			'Lid)
		(theorem F r34c_fDerB ((F D Fn class) (t set) (bound j r set))
			#"(ws_cert F (fg_lt Fn) (ws_results Fn) t /\ fg_capped D t) /\ E. j E. r (bytes_at t j r /\ ws_fst r = ws_jdg (seq_cons (ws_results Fn) bytes_empty) (ws_body Fn) bytes_empty (ws_results Fn) (ws_peak Fn)) -> r34c_good F D Fn t"
			'Lid)
		(theorem F r34c_fDer ((F D Fn class) (bound t set))
			#"fg_der F (fg_lt Fn) (ws_results Fn) D (ws_jdg (seq_cons (ws_results Fn) bytes_empty) (ws_body Fn) bytes_empty (ws_results Fn) (ws_peak Fn)) -> E. t r34c_good F D Fn t"
			'(Lsyl (!! eximi t (!! r34c_fDerB j r)) (!! r34c_fDerA t j r)))
		# One certificate serves every function at index `y`
		(theorem F r34c_fOne ((M D N class) (bound y t u set))
			#"seq_of (ws_funcs M) N seq_univ -> fg_deep M D -> E. t A. u (bytes_at (ws_funcs M) y u -> r34c_good (ws_funcs M) D u t)"
			'(exp @ casesd
				(!! opsElim g @ exp @ Lmpd
					(Lsyl r34c_fDer @ Lmpd anr (Lsyl (!! eal g) (Lsyl (!! eal y) (Lsyl anr anl)))) @ !!
					eximd t @ exp @ !! iald u @ exp @ mpbird
					(Lsyl r34c_fGoodFn (Lsyl (bi2i mSetEq) (Lmpd anllr (sylc seq_unique an4l anr)))) anlr)
				(exp @ ! put t y _ _
					(exp @ !! iald u @ exp @ sylc absurd (Lsyl anr anlr)
						(Lsyl (! put g u _ _ (exp @ mpbird (Lsyl edgeR anl) anr)) anr)))))
		# Appending `x` at index `N` keeps the entries below `N` and puts `x` at `N`
		(theorem F r34c_fAtL ((S N class) (x i set))
			#"seq_of S N seq_univ -> word_below N i -> ws_at (bytes_cat S N (bytes_one x)) i = ws_at S i"
			'(exp @ !! opsUse b (sylc seq_total anl anr) @ mEqTrd
				(Lmpd (La1i mEqId)
					(sylc ws_atVal (sylc seq_catSeq anll (La1i (seq_oneSeq seq_univAt)))
						(mpbird (sylc seq_catLeftAt (La1i (seq_oneSeq seq_univAt)) anlr) anr)))
				(opsSym (Lmpd (La1i mEqId) (sylc ws_atVal anll anr)))))
		(theorem F r34c_fAtR ((S N class) (x i set))
			#"seq_of S N seq_univ -> i = N -> ws_at (bytes_cat S N (bytes_one x)) i = x"
			'(exp @ !! opsUseZero e @ Lmpd (La1i mEqId) @ sylc ws_atVal
				(sylc seq_catSeq anll (La1i (seq_oneSeq seq_univAt)))
				(mpbird
					(Lmpd
						(mEqTrd (Lsyl Taddeq2 (Lsyl mZeroBridge anr))
							(mEqTrd (Dadd02 (Lsyl seq_nat anll)) (opsSym anlr)))
						(Lmpd (Lsyl finiteZero anr)
							(sylc seq_catRightAt anll (La1i (seq_oneSeq seq_univAt)))))
					(mpbird (La1i bytes_oneAt) (iand (Lsyl mZeroBridge anr) (La1i mEqId))))))
		# A sequence of certificates for the functions below `N`
		(def F local r34c_fP ((F D N class) (dummy f i s set)) wff
			#"E. s (seq_of s N seq_univ /\ A. i A. f ((bytes_at F i f /\ paLT i N) -> r34c_good F D f (ws_at s i)))")
		(theorem F r34c_fPCong ((F D N N2 class)) #"N = N2 -> (r34c_fP F D N <-> r34c_fP F D N2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (ws-cw '(r34c_fP F D N) 'N))))
		(theorem F r34c_fP0 ((M D N class))
			#"seq_of (ws_funcs M) N seq_univ /\ fg_deep M D -> r34c_fP (ws_funcs M) D mz"
			'(!! opsUse s (La1i (seq_materialize (! seq_emptySeq seq_univ))) @ Lsyl (!! iex s) @ iand
				(mpbird (Lsyl seq_ofCong anr) (La1i (! seq_emptySeq seq_univ)))
				(!! iald i @ !! iald f @ exp @ sylc absurd
					(Lsyl ordZeroLeast (word_belowNat (Lsyl anl (sylc seq_bound an3l (Lsyl anl anr)))))
					(Lsyl anr anr))))
		# Step: append the certificate of index `y`
		(theorem F r34c_fPS ((M D N class) (bound y set))
			#"(seq_of (ws_funcs M) N seq_univ /\ fg_deep M D) /\ pNat y -> r34c_fP (ws_funcs M) D y -> r34c_fP (ws_funcs M) D (ms y)"
			(mm1-proof
				(let*
					((sf6 '(Lsyl anl (Lsyl anl (Lsyl an6l anl)))) (ch6 '(Lsyl anr (Lsyl an4l anl)))
						(ss6 '(Lsyl anr (Lsyl an3l anl))) (po6 '(Lsyl anlr anl))
						(e6 '(Lsyl anr (Lsyl anll anl))) (bf6 '(Lsyl anl (Lsyl anr anl))))
					(let* ((eqc6 (list 'sylc 'ws_atEq e6 '(La1i mEqId))))
						(refine
							`(exp
								(Lmpd (sylc (! r34c_fOne M D N y t u) (Lsyl anl anll) (Lsyl anr anll)) (!! opsElim t (exp (Lmpd (Lsyl anr anl) (!! opsElim s (exp (Lmpd (Lsyl anr anr) (Lmpd (iand anl (Lsyl anl anr)) (La1i (!! opsUse s2 (Lsyl seq_materialize (sylc seq_catSeq anr (La1i (seq_oneSeq seq_univAt)))) (syl6 (!! iex s2) (exp (iand (Lsyl (mpbird (Lsyl seq_ofCong anr) (mpbid (Lsyl seq_lenCong (Dadd12 (Lsyl anr an4l))) (sylc seq_catSeq (Lsyl anr anl) (La1i (seq_oneSeq seq_univAt))))) anl) (Lmpd anr (Lmpd anl (La1i (!! alimd i (!! alimd f (exp (exp (Lmpd (mpbid (sylc bkS_TltSucc (word_belowNat (Lsyl anl (sylc seq_bound (Lsyl anl (Lsyl anl an6l)) (Lsyl anl anr)))) (Lsyl anr an6l)) (Lsyl anr anr)) (eord (exp (mpbird (Lsyl r34c_fGoodT (mEqTrd ,eqc6 (sylc r34c_fAtL ,ss6 (iand (Lsyl anl (Lsyl anl (sylc seq_bound ,sf6 ,bf6))) anr)))) (Lmpd (iand ,bf6 anr) ,po6))) (exp (mpbird (Lsyl r34c_fGoodT (mEqTrd ,eqc6 (sylc r34c_fAtR ,ss6 anr))) (Lmpd (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) anr)) ,bf6) (Lsyl (! get u f _ _ (bi1d (imeqd edgeR (Lsyl r34c_fGoodFn (bi2i mSetEq))))) ,ch6))))))))))))))))))))))))))))))))
		(theorem F r34c_fFin ((M D N class) (bound t set))
			#"seq_of (ws_funcs M) N seq_univ -> r34c_fP (ws_funcs M) D N -> E. t r34_fam M D t"
			'(!! eximd t @ exp @ Lmpd (Lsyl anr anr) @ Lmpd anl @ La1i @ !! alimd i @ !! alimd f @ exp @
				exp @ Lmpd (iand anr (Lsyl anr (Lsyl anl (sylc seq_bound anll anr)))) anlr))
		(theorem F r34c_famEx ((M D class) (bound t set)) #"ws_valid M -> fg_deep M D -> E. t r34_fam M D t"
			(with-dummies (aux1 aux2)
				'(exp @ Lmpd (Lsyl anlr anl) @ !! opsElim n @ exp @ Lmpd
					(Lmpd (Lsyl seq_nat anr)
						(Lsyl
							(!! interpIndD x y r34c_fPCong r34c_fPCong r34c_fPCong r34c_fPCong r34c_fP0
								r34c_fPS) (iand anr (Lsyl anr anl)))) (Lsyl r34c_fFin anr))))))
