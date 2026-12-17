# Transpiled once from R3.4a/deepA.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a deepA)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.2 fg ty) F) R3.1.2/fg/ty:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cw))
	(export F r34d-g1 r34d-up r34d-pd r34d-row r34d-b1 r34d-ih r34d-b2 r34d-h1 r34d-h2 r34d-hd r34d-he r34d-hm r34d-mono r34d-f1 r34d-f2)
	(begin
		(define F (unit "R3.4a/deepA"))
		(import-unit F R3.1.2/fg/ty:F)
		# A certificate capped at depth `D` is capped at every larger depth
		(theorem F r34d_capMono ((D E T class))
			#"pNat D -> pNat E -> ws_le D E -> fg_capped D T -> fg_capped E T"
			'(exp @ exp @ exp @ !! iald i @ !! iald r @ exp @ Lmpd
				(mpbird (sylc ordSucc an4l (Lsyl pSuccNat an3lr)) anllr) @ Lmpd
				(Lmpd anr @ Lsyl (!! eal r) @ Lsyl (!! eal i) anlr) @ sylc fgt_leTr (La1i fgt_lenNat)
				(Lsyl pSuccNat an4l)))
		# A certificate row of label depth at most `D` is one of every larger depth
		(theorem F pub r34d_derMono ((F L R D E J class))
			#"pNat D -> pNat E -> ws_le D E -> fg_der F L R D J -> fg_der F L R E J"
			(with-dummies (aux1 aux2)
				'(exp @ exp @ !! eximd t @ exp @ iand
					(iand (Lsyl anll anr) @ Lmpd (Lsyl anlr anr) @ Lmpd anlr @ sylc r34d_capMono an3l anllr)
					(Lsyl anr anr))))
		# Validation at depth `D` gives validation at every larger depth
		(theorem F pub r34d_deepMono ((M D E class))
			#"pNat D -> pNat E -> ws_le D E -> fg_deep M D -> fg_deep M E"
			'(exp @ exp @ exp @ !! iald i @ !! iald f @ exp @ Lmpd
				(Lmpd anr @ Lsyl (!! eal f) @ Lsyl (!! eal i) anlr) @ Lmpd anllr @ sylc r34d_derMono an4l
				an3lr))
		# The rows of `T` below index `N` have label contexts of at most `d` entries, for some natural `d`
		(def F local r34d_cb ((T N class) (dummy d p q set)) wff
			#"E. d (finiteNat d /\ A. p A. q (word_below N p -> bytes_at T p q -> ws_le (ws_len (ws_fst (ws_fst q))) d))")
		(theorem F r34d_cbCong ((T N N2 class)) #"N = N2 -> (r34d_cb T N <-> r34d_cb T N2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cw '(r34d_cb T N) 'N))))
		(theorem F r34d_cb0 ((T N V class)) #"seq_of T N V -> r34d_cb T mz"
			'(La1i @ !! eximi d
				(iand finiteZero @ La1i @ !! ax_gen p @ !! ax_gen q @ ax_mp bytes_noZeroIndex absurd)
				emptySet))
		(theorem F r34d_cbAt ((T N D class) (p q set) (bound i r set))
			#"A. i A. r (word_below N i -> bytes_at T i r -> ws_le (ws_len (ws_fst (ws_fst r))) D) -> word_below N p -> bytes_at T p q -> ws_le (ws_len (ws_fst (ws_fst q))) D"
			'(Lsyl
				(! get r q _ _
					(bi1d @ imeq2d @ imeqd edgeR @ sylc ws_leCong
						(Lsyl ws_lenEq @ Lsyl ws_fstEq @ Lsyl ws_fstEq (bi2i mSetEq)) (La1i mEqId)))
				(! get i p _ _ (bi1d @ !! aleqd r @ imeqd seq_belowCong @ imeq1d edgeL))))
		(define r34d-g1 '(Lsyl anl anll))
		(define (r34d-up x) `(Lsyl ,x anl))
		(define r34d-pd (r34d-up `(Lsyl indNatCv (Lsyl anl (Lsyl anr ,r34d-g1)))))
		(define r34d-row `(Lmpd anr (sylc ws_atVal (Lsyl an3l ,(r34d-up r34d-g1)) (Lsyl anr anl))))
		(define r34d-b1
			`(mpbird
				(sylc ws_leCong (Lsyl ws_lenEq (Lsyl ws_fstEq (Lsyl ws_fstEq (opsSym ,r34d-row))))
					(La1i mEqId)) (sylc fgt_leMaxR ,r34d-pd (La1i fgt_lenNat))))
		(define r34d-ih
			`(Lmpd (Lsyl anr anl) (Lmpd anr (Lsyl r34d_cbAt (Lsyl anr (Lsyl anr ,(r34d-up r34d-g1)))))))
		(define r34d-b2
			`(Lmpd (sylc fgt_leMaxL ,r34d-pd (La1i fgt_lenNat))
				(Lmpd ,r34d-ih (sylc fgt_leTr (La1i fgt_lenNat) ,r34d-pd))))
		# Step: the row at index `y` raises the bound to the maximum
		(theorem F r34d_cbS ((T N V class) (y set))
			#"seq_of T N V /\ pNat y -> r34d_cb T y -> r34d_cb T (ms y)"
			(with-dummies (aux1 aux2)
				`(exp @ Lmpd anr @ !! opsElim d @ exp @ !! opsUse n
					(sylc fgt_maxNat (Lsyl indNatCv (Lsyl anl anr)) (La1i fgt_lenNat)) @ Lsyl (!! iex n) @
					iand (Lsyl anl anr) @ !! iald p @ !! iald q @ exp @ exp @ mpbird
					(sylc ws_leCong (La1i mEqId) (Lsyl anr (Lsyl anr anll))) @ Lmpd
					(sylc ws_belowSucc (Lsyl anllr ,r34d-g1) anlr) @ eord (exp ,r34d-b1) (exp ,r34d-b2))))
		# Every finite sequence of rows has a depth cap
		(theorem F r34d_seqCap ((T N V class) (bound d set))
			#"seq_of T N V -> E. d (finiteNat d /\ fg_capped d T)"
			'(Lmpd
				(sylc
					(!! interpIndD x y r34d_cbCong r34d_cbCong r34d_cbCong r34d_cbCong r34d_cb0 r34d_cbS)
					Lid seq_nat) @ !! eximd d @ exp @ iand (Lsyl anl anr) @ !! iald i @ !! iald r @ exp @
				Lmpd (Lsyl ordLtSuccSelf (Lsyl pSuccNat (Lsyl indNatCv (Lsyl anl (Lsyl anr anl))))) @ sylc
				ordTrans (La1i fgt_lenNat) @ Lmpd anr @ Lmpd
				(Lsyl anl (sylc seq_bound (Lsyl anl anl) anr)) @ Lsyl (!! r34d_cbAt aux1 aux2) @ Lsyl anr @ Lsyl anr anl))
		# Function `Fn` over functions `F` has a certificate of label depth at most `D` for its body
		(def F local r34d_fd ((F D Fn class)) wff
			#"fg_der F (fg_lt Fn) (ws_results Fn) D (ws_jdg (seq_cons (ws_results Fn) bytes_empty) (ws_body Fn) bytes_empty (ws_results Fn) (ws_peak Fn))")
		(theorem F r34d_fdCong ((F D Fn Fn2 class)) #"Fn = Fn2 -> (r34d_fd F D Fn <-> r34d_fd F D Fn2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (ws-cw '(r34d_fd F D Fn) 'Fn))))
		(theorem F r34d_fdDCong ((F D D2 Fn class)) #"D = D2 -> (r34d_fd F D Fn <-> r34d_fd F D2 Fn)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (ws-cw '(r34d_fd F D Fn) 'D))))
		(theorem F r34d_funcOkCong ((F Fn Fn2 class)) #"Fn = Fn2 -> (ws_funcOk F Fn <-> ws_funcOk F Fn2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (ws-cw '(ws_funcOk F Fn) 'Fn))))
		(theorem F r34d_validAt ((M class) (p q set))
			#"ws_valid M -> bytes_at (ws_funcs M) p q -> ws_funcOk (ws_funcs M) q"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ Lmpd anr @ Lsyl
					(! get _ q _ _ (bi1d @ imeqd edgeR @ Lsyl r34d_funcOkCong (bi2i mSetEq))) @ Lsyl
					(! get _ p _ _ (bi1d @ aleqd @ imeq1d edgeL)) @ Lsyl anr anl)))
		# A typed function has a certificate of some finite label depth
		(theorem F r34d_funDer ((F Fn class) (bound d set))
			#"ws_funcOk F Fn -> E. d (finiteNat d /\ r34d_fd F d Fn)"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(Lmpd (Lsyl anr anr) @ !! opsElim t @ exp @ Lmpd (Lsyl anl (Lsyl anl anr)) @ !! opsElim n @
					exp @ Lmpd (Lsyl r34d_seqCap anr) @ !! eximd d @ exp @ iand (Lsyl anl anr) @ Lsyl
					(!! iex t) @ iand (iand (Lsyl anl (Lsyl anr anll)) (Lsyl anr anr))
					(Lsyl anr (Lsyl anr anll)))))
		(theorem F r34d_atAt ((F E class) (y g set) (bound f set))
			#"A. f (bytes_at F y f -> r34d_fd F E f) -> bytes_at F y g -> r34d_fd F E g"
			'(! get f g _ _ (bi1d @ imeqd edgeR @ Lsyl r34d_fdCong (bi2i mSetEq))))
		# Every function at index `y` has a certificate of one common finite label depth
		(theorem F r34d_atDer ((M class) (y set) (bound e f set))
			#"ws_valid M -> E. e (finiteNat e /\ A. f (bytes_at (ws_funcs M) y f -> r34d_fd (ws_funcs M) e f))"
			(with-dummies (aux1 aux2)
				'(casesd
					(!! opsElim g @ exp @ Lmpd (Lsyl r34d_funDer (sylc r34d_validAt anl anr)) @ !! eximd e @
						exp @ iand (Lsyl anl anr) @ !! iald f @ exp @ Lmpd (Lsyl anlr (Lsyl anl anll)) @ !!
						opsElim n @ exp @ mpbird
						(Lsyl r34d_fdCong @ Lsyl (bi2i mSetEq) @ Lmpd (Lsyl anr (Lsyl anl anll))
							(sylc seq_unique anr anlr)) (Lsyl anr (Lsyl anr anll)))
					(exp @ Lmpd (La1i emptySet) @ !! eximd e @ exp @ iand (Lsyl finiteZero anr) @ !! iald f @
						exp @ sylc absurd (Lsyl anr anll)
						(Lsyl (! put g f _ _ (exp @ mpbird (Lsyl edgeR anl) anr)) anr)))))
		# The functions of `M` below index `N` have certificates of one common finite label depth
		(def F local r34d_fb ((M N class) (dummy d f i set)) wff
			#"E. d (finiteNat d /\ A. i A. f (word_below N i -> bytes_at (ws_funcs M) i f -> r34d_fd (ws_funcs M) d f))")
		(theorem F r34d_fbCong ((M N N2 class)) #"N = N2 -> (r34d_fb M N <-> r34d_fb M N2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (ws-cw '(r34d_fb M N) 'N))))
		(theorem F r34d_fb0 ((M class)) #"ws_valid M -> r34d_fb M mz"
			'(La1i @ !! eximi d
				(iand finiteZero @ La1i @ !! ax_gen p @ !! ax_gen q @ ax_mp bytes_noZeroIndex absurd)
				emptySet))
		(theorem F r34d_fbAt ((F N D class) (p q set) (bound a b set))
			#"A. a A. b (word_below N a -> bytes_at F a b -> r34d_fd F D b) -> word_below N p -> bytes_at F p q -> r34d_fd F D q"
			'(Lsyl (! get b q _ _ (bi1d @ imeq2d @ imeqd edgeR @ Lsyl r34d_fdCong (bi2i mSetEq)))
				(! get a p _ _ (bi1d @ !! aleqd b @ imeqd seq_belowCong @ imeq1d edgeL))))
		(define r34d-h1 '(Lsyl (Lsyl anll anll) anl))
		(define r34d-h2 '(Lsyl (Lsyl anl anll) anl))
		(define r34d-hd `(Lsyl indNatCv (Lsyl anl (Lsyl anr ,r34d-h1))))
		(define r34d-he `(Lsyl indNatCv (Lsyl anl (Lsyl anr ,r34d-h2))))
		(define r34d-hm `(sylc fgt_maxNat ,r34d-hd ,r34d-he))
		(define (r34d-mono pa le fd) `(Lmpd ,fd (Lmpd ,le (sylc r34d_derMono ,pa ,r34d-hm))))
		(define r34d-f1
			(r34d-mono r34d-he `(sylc fgt_leMaxR ,r34d-hd ,r34d-he)
				`(sylc r34d_atAt (Lsyl anr (Lsyl anr ,r34d-h2))
					(mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) anr)) (Lsyl anr anl)))))
		(define r34d-f2
			(r34d-mono r34d-hd `(sylc fgt_leMaxL ,r34d-hd ,r34d-he)
				`(Lmpd (Lsyl anr anl) (sylc r34d_fbAt (Lsyl anr (Lsyl anr ,r34d-h1)) anr))))
		# Step: the functions at index `y` raise the depth to the maximum
		(theorem F r34d_fbS ((M class) (y set)) #"ws_valid M /\ pNat y -> r34d_fb M y -> r34d_fb M (ms y)"
			(with-dummies (aux1 aux2 aux3)
				`(exp @ Lmpd anr @ !! opsElim d @ exp @ Lmpd (Lsyl r34d_atDer an3l) @ !! opsElim e @ exp @ !!
					opsUse n
					(sylc fgt_maxNat (Lsyl indNatCv (Lsyl anl (Lsyl anr anl))) (Lsyl indNatCv (Lsyl anl anr)))
					@ Lsyl (!! iex n) @ iand (Lsyl anl anr) @ !! iald p @ !! iald q @ exp @ exp @ mpbird
					(Lsyl r34d_fdDCong (Lsyl anr (Lsyl anr anll))) @ Lmpd
					(sylc ws_belowSucc (Lsyl anllr (Lsyl anll anll)) anlr) @ eord (exp ,r34d-f1)
					(exp ,r34d-f2))))
		# Every valid module validates at some finite label depth
		(theorem F pub r34d_deepEx ((M class) (bound d set))
			#"ws_valid M -> E. d (finiteNat d /\ fg_deep M d)"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(Lmpd anlr @ !! opsElim n @ exp @ Lmpd
					(sylc
						(!! interpIndD x y r34d_fbCong r34d_fbCong r34d_fbCong r34d_fbCong r34d_fb0 r34d_fbS)
						anl (Lsyl seq_nat anr)) @ !! eximd d @ exp @ iand (Lsyl anl anr) @ !! iald i @ !! iald
					f @ exp @ Lmpd anr @ Lmpd (Lsyl anl (sylc seq_bound (Lsyl anr anll) anr)) @ Lsyl r34d_fbAt
					(Lsyl anr (Lsyl anr anl)))))))
