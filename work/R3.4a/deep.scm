# Transpiled once from R3.4a/deep.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a deep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a deepA) F) R3.4a/deepA:)
		(prefix (only (R3.1.2 fg arith) F) R3.1.2/fg/arith:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cw))
	(export F r34d-pn r34d-fn r34d-dp r34d-xa r34d-xb r34d-lm r34d-fnn r34d-pnn r34d-pm r34d-nlt r34d-rm r34d-va r34d-pb r34d-pD r34d-lt r34d-pe r34d-pse)
	(begin
		(define F (unit "R3.4a/deep"))
		(import-unit F R3.4a/deepA:F)
		(import-unit F R3.1.2/fg/arith:F)
		# `Mm` is the least label depth at which `M` validates
		(def F r34_dLeast ((M Mm class) (dummy k set)) wff
			#"(pNat Mm /\ fg_deep M Mm) /\ A. k (finiteNat k -> fg_deep M k -> ~ paLT k Mm)")
		# The least label depth of `M` (it exists for a valid `M`)
		(def F r34_depth ((M class) (dummy m x set)) class #"{x | E. m (r34_dLeast M m /\ x es. m)}")
		(theorem F r34d_deepCong ((M D D2 class)) #"D = D2 -> (fg_deep M D <-> fg_deep M D2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (ws-cw '(fg_deep M D) 'D))))
		(theorem F r34d_leastCong ((M A B class)) #"A = B -> (r34_dLeast M A <-> r34_dLeast M B)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (ws-cw '(r34_dLeast M A) 'A))))
		(theorem F r34d_leastAt ((M X class) (p set))
			#"r34_dLeast M X -> finiteNat p -> fg_deep M p -> ~ paLT p X"
			'(Lsyl
				(! get aux1 p _ _
					(bi1d @ imeqd bFin @ imeqd (Lsyl r34d_deepCong (bi2i mSetEq)) @ noteqd @ Lsyl
						word_ltCongL (bi2i mSetEq))) anr))
		# Some depth below `N` validating `M` gives a least one
		(def F local r34d_ls ((M N class) (dummy k m set)) wff
			#"A. k (word_below N k -> fg_deep M k -> E. m r34_dLeast M m)")
		(theorem F r34d_lsCong ((M N N2 class)) #"N = N2 -> (r34d_ls M N <-> r34d_ls M N2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (ws-cw '(r34d_ls M N) 'N))))
		(theorem F r34d_ls0 ((M class)) #"ws_valid M -> r34d_ls M mz"
			(with-dummies (aux1) '(La1i @ !! ax_gen k @ ax_mp bytes_noZeroIndex absurd)))
		(theorem F r34d_lsAt ((M N class) (p set) (bound m set))
			#"r34d_ls M N -> word_below N p -> fg_deep M p -> E. m r34_dLeast M m"
			'(! get aux1 p _ _ (bi1d @ imeqd seq_belowCong @ imeq1d @ Lsyl r34d_deepCong (bi2i mSetEq))))
		# Step: a depth `y` validating `M` with no smaller one is the least
		(theorem F r34d_lsS ((M class) (y set)) #"ws_valid M /\ pNat y -> r34d_ls M y -> r34d_ls M (ms y)"
			'(exp @ !! iald k @ exp @ exp @ Lmpd (sylc ws_belowSucc (Lsyl anr an3l) anlr) @ eord
				(exp @ casesd
					(!! opsElim j @ exp @ Lmpd (Lsyl anr anr)
						(sylc r34d_lsAt (Lsyl anllr anll) (Lsyl anl anr)))
					(exp @ Lsyl
						(! put m k _ _ (exp @ mpbird (Lsyl r34d_leastCong (Lsyl (bi2i mSetEq) anl)) anr))
						@ iand (iand (word_belowNat (Lsyl anlr anll)) (Lsyl anr anll)) @ !! iald i @ exp @
						exp @ mtd (Lsyl anr anll) @ exp @ Lsyl
						(! put j i _ _
							(exp @ mpbird (aneqd (Lsyl seq_belowCong anl) (Lsyl r34d_deepCong (Lsyl (bi2i mSetEq) anl))) anr))
						@ iand (iand anllr (mpbid (Lsyl ordLtCongR (Lsyl anr (Lsyl anl an3l))) anr)) anlr))
				(exp @ Lmpd (Lsyl anr anl) (sylc r34d_lsAt (Lsyl anllr anl) anr))))
		(theorem F r34d_leastEx ((M class) (bound m set)) #"ws_valid M -> E. m r34_dLeast M m"
			'(Lmpd r34d_deepEx @ !! opsElim d @ exp @ Lmpd (Lsyl anr anr) @ Lmpd
				(iand (Lsyl anl anr) (Lsyl ordLtSuccSelf (Lsyl indNatCv (Lsyl anl anr)))) @ Lsyl r34d_lsAt
				@ sylc
				(!! interpIndD x y r34d_lsCong r34d_lsCong r34d_lsCong r34d_lsCong r34d_ls0 r34d_lsS) anl
				(Lsyl pSuccNat (Lsyl indNatCv (Lsyl anl anr)))))
		(define (r34d-pn l) `(Lsyl anll ,l))
		(define (r34d-fn l) `(Lsyl fgt_natFin ,(r34d-pn l)))
		(define (r34d-dp l) `(Lsyl anlr ,l))
		(define r34d-xa '(Lsyl anl (Lsyl anll anl)))
		(define r34d-xb '(Lsyl anr (Lsyl anll anl)))
		(theorem F r34d_leastUniq ((M class) (a b set)) #"r34_dLeast M a -> r34_dLeast M b -> a = b"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
				`(exp @ Lmpd (sylc word_compare (Lsyl anll anl) (Lsyl anll anr)) @ eord
					(exp @ Lmpd anr @ !! opsElim k @ exp @ Lmpd
						(sylc ws_belowSucc ,(r34d-pn '(Lsyl anl anll))
							(iand ,(r34d-fn '(Lsyl anr anll))
								(sylc fgt_ltI (Lsyl indNatCv anrl) (mEqTrd (DaddS1 ,(r34d-pn '(Lsyl anr anll)) (Lsyl indNatCv anrl)) (Lsyl Tsuceq anrr)))))
						@ eord (exp @ opsSym anr)
						(exp @ sylc absurd
							(Lmpd ,(r34d-dp r34d-xb) (sylc r34d_leastAt ,r34d-xa ,(r34d-fn r34d-xb)))
							(Lsyl anr anr)))
					(exp @ sylc absurd
						(Lmpd ,(r34d-dp '(Lsyl anl anl))
							(sylc r34d_leastAt (Lsyl anr anl) ,(r34d-fn '(Lsyl anl anl)))) anr))))
		(theorem F r34d_depthEq ((M class) (a set)) #"r34_dLeast M a -> r34_depth M = a"
			'(!! iald x @ bitrd (La1i (! mBeta x aux1 _ _ (exeqd @ aneq2d elemEq))) @ bitrd
				(ibid
					(!! opsElim m @ exp @ mpbid
						(Lsyl elemEq2 (Lsyl (bi1i mSetEq) (sylc r34d_leastUniq (Lsyl anl anr) anl)))
						(Lsyl anr anr))
					(exp @ Lsyl
						(! put m a _ _
							(exp @ mpbird (aneqd (Lsyl r34d_leastCong (Lsyl (bi2i mSetEq) anl)) (Lsyl elemEq2 anl)) anr))
						@ iand anl anr)) (bicomd (La1i mMember))))
		# Every valid module validates at its least label depth `r34_depth M`, a natural
		(theorem F pub r34_deep ((M class)) #"ws_valid M -> pNat (r34_depth M) /\ fg_deep M (r34_depth M)"
			(with-dummies (aux1 aux2)
				'(Lmpd r34d_leastEx @ !! opsElim m @ exp @ iand
					(mpbird (Lsyl bNatCong (Lsyl r34d_depthEq anr)) (Lsyl anll anr))
					(mpbird (Lsyl r34d_deepCong (Lsyl r34d_depthEq anr)) (Lsyl anlr anr)))))
		(define (r34d-lm p) `(Lsyl anr (Lsyl anl ,p)))
		(define (r34d-fnn p) `(Lsyl anl (Lsyl anr ,p)))
		(define (r34d-pnn p) `(Lsyl indNatCv ,(r34d-fnn p)))
		(define (r34d-pm p) `(Lsyl anll ,(r34d-lm p)))
		(define (r34d-nlt p)
			`(Lmpd (mpbird (Lsyl r34d_deepCong (Lsyl anr (Lsyl anr ,p))) (Lsyl anr (Lsyl anl (Lsyl anl ,p))))
				(sylc r34d_leastAt ,(r34d-lm p) ,(r34d-fnn p))))
		# `r34_depth M` is at most every depth at which `M` validates
		(theorem F pub r34_depthLe ((M D class))
			#"ws_valid M -> pNat D -> fg_deep M D -> r34_depth M = D \/ paLT (r34_depth M) D"
			(with-dummies (aux1 aux2)
				`(exp @ exp @ Lmpd (Lsyl r34d_leastEx anll) @ !! opsElim m @ exp @ Lmpd (Lsyl anlr anl) @ !!
					opsElim n @ exp @ mpbird
					(oreqd (Teqeqd (Lsyl r34d_depthEq ,(r34d-lm 'Lid)) (opsSym (Lsyl anr anr)))
						(bitrd (Lsyl word_ltCongL (Lsyl r34d_depthEq ,(r34d-lm 'Lid)))
							(Lsyl ordLtCongR (opsSym (Lsyl anr anr))))) @ Lmpd
					(sylc word_compare ,(r34d-pm 'Lid) ,(r34d-pnn 'Lid)) @ eord
					(exp @ Lmpd anr @ !! opsElim k @ exp @ Lmpd
						(sylc ws_belowSucc ,(r34d-pm 'anll)
							(iand ,(r34d-fnn 'anll)
								(sylc fgt_ltI (Lsyl indNatCv anrl) (mEqTrd (DaddS1 ,(r34d-pnn 'anll) (Lsyl indNatCv anrl)) (Lsyl Tsuceq anrr)))))
						@ eord (exp @ orld (opsSym anr))
						(exp @ sylc absurd ,(r34d-nlt '(Lsyl anll anl)) (Lsyl anr anr))) (exp @ orrd anr))))
		(define (r34d-rm p) `(Lsyl anr ,p))
		(define (r34d-va p) `(Lsyl anll ,p))
		(define (r34d-pb p) `(Lsyl an3l ,(r34d-rm p)))
		(define (r34d-pD p) `(Lsyl anllr ,(r34d-rm p)))
		(define (r34d-lt p) `(Lsyl anlr ,(r34d-rm p)))
		(define (r34d-pe p) `(Lsyl anl (Lsyl r34_deep ,(r34d-va p))))
		(define (r34d-pse p) `(Lsyl pSuccNat ,(r34d-pe p)))
		# The resource premise at any validating depth `D` holds at `r34_depth M`
		(theorem F pub r34_room ((M B D class))
			#"ws_valid M -> fg_deep M D -> fg_room M B D -> fg_room M B (r34_depth M)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22)
				`(exp @ exp @ iand
					(iand (iand ,(r34d-pb 'Lid) ,(r34d-pe 'Lid))
						(Lmpd (Lmpd anlr (sylc r34_depthLe ,(r34d-va 'Lid) ,(r34d-pD 'Lid))) @ eord
							(exp @ mpbird (Lsyl word_ltCongL (Lsyl Tmuleq1 (Lsyl Tsuceq anr))) ,(r34d-lt 'anl))
							(exp @ casesd
								(exp @ mpbird (Lsyl word_ltCongL (mEqTrd (Lsyl Tmuleq2 anr) (mEqTrd (Lsyl pMul0 ,(r34d-pse 'anll)) (opsSym (mEqTrd (Lsyl Tmuleq2 anr) (Lsyl pMul0 (Lsyl pSuccNat ,(r34d-pD 'anll)))))))) ,(r34d-lt 'anll))
								(exp @ Lmpd ,(r34d-lt 'anll) @ Lmpd (fga_ltMul ,(r34d-pse 'anll) ,(r34d-pb 'anll) (mpbird (sylc ordSucc ,(r34d-pe 'anll) ,(r34d-pD 'anll)) (Lsyl anr anl)) (sylc ordNonzero ,(r34d-pb 'anll) anr)) @ Lsyl ordTrans (sylc pMulNat ,(r34d-pse 'anll) ,(r34d-pb 'anll))))))
					(Lsyl anr ,(r34d-rm 'Lid)))))))
