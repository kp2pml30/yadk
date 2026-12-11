# Transpiled once from R3.1.1/stage/R2.2-zf.1b/core/list.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1b core list)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1b core pair) F) R3.1.1/stage/R2.2-zf.1b/core/pair:))
	(export F)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1b/core/list"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/core/pair:F)
		# Value at index `I` of sequence `S` (R2.2-zf.1a `seq_of`); the empty class if there is none
		(def F ws_at ((S I class) (dummy b i x set)) class
			#"{x | E. i E. b (i = I /\ bytes_at S i b /\ x es. b)}")
		# Length of a sequence over any elements; `mz` if `S` is not a sequence
		(def F ws_len ((S class) (dummy n x set)) class #"{x | E. n (seq_of S n seq_univ /\ x es. n)}")
		(def F ws_pop ((S class)) class #"seq_drop S (ms mz)")
		(def F ws_app ((A B class)) class #"bytes_cat A (ws_len A) B")
		(def F ws_rev ((S class)) class #"seq_rev S (ws_len S)")
		(theorem F ws_catEq ((A N B C M D class))
			#"A = C -> N = M -> B = D -> bytes_cat A N B = bytes_cat C M D"
			(fresh
				'(exp @ exp @ mAbsCond @ !! exeqd p @ !! exeqd q @ aneq2d @ oreqd (Lsyl seq_edgeCong anll)
					(!! exeqd j @ aneqd (Lsyl seq_edgeCong anr) (Teqeq1d (Lsyl Taddeq1 anlr))))))
		(theorem F ws_revEqN ((S T N M class)) #"S = T -> N = M -> seq_rev S N = seq_rev T M"
			(fresh
				'(exp @ mAbsCond @ !! exeqd p @ !! exeqd q @ aneq2d @ aneqd (aneq2d (Lsyl ordLtCongR anr))
					(!! exeqd j @ aneqd (aneq2d (Lsyl Teqeq2 anr)) (Lsyl seq_edgeCong anl)))))
		(theorem F ws_atAt ((S I class) (x set) (bound i b set))
			#"x ec. ws_at S I <-> E. i E. b (i = I /\ bytes_at S i b /\ x es. b)"
			(fresh '(mBeta @ !! exeqd i @ !! exeqd b @ aneq2d elemEq)))
		(theorem F ws_atPt ((S I class) (i x set) (bound c set))
			#"i = I -> (x ec. ws_at S I <-> E. c (bytes_at S i c /\ x es. c))"
			(fresh
				'(syl5bb (!! ws_atAt j b) @ ibid
					(Lcom12 @ !! eex j @ !! eex b @ Lcom12 @ exp @ !! put c @ exp @ iand
						(mpbid (Lsyl edgeL (sylc labelUnique (Lsyl anll anrr) anrl))
							(mpbird (Lsyl edgeR anl) (Lsyl anlr anrr)))
						(mpbird (Lsyl memREq anl) (Lsyl anr anrr)))
					(Lcom12 @ !! eex c @ Lcom12 @ exp @ !! put j @ exp @ !! put b @ exp @ iand
						(iand (mpbird (Lsyl bEqSet1 anrl) (Lsyl anl anrr))
							(mpbird (Lsyl edgeL anrl) (mpbird (Lsyl edgeR anl) (Lsyl anl (Lsyl anr anrr)))))
						(mpbird (Lsyl memREq anl) (Lsyl anr (Lsyl anr anrr)))))))
		(theorem F ws_atU
			((G wff) (S I class) (i b set) (bound c set) (e #"G -> i = I")
				(u #"G -> bytes_at S i c -> c =s b") (f #"G -> c =s b -> bytes_at S i c"))
			#"G -> ws_at S I = b"
			(fresh '(!! iald x @ bitrd (Lsyl ws_atPt e) @ bitr4d (seq_onePt u f (La1i memREq)) (La1i mMember))))
		(theorem F ws_consTail ((X S N V class) (i j b set))
			#"seq_of S N V -> finiteNat j -> i = ms j -> (bytes_at (seq_cons X S) i b <-> bytes_at S j b)"
			(fresh
				'(exp @ exp @ ibid
					(exp @ !! bytes_catCases k anr
						(sylc absurd (Lsyl pPeano1 (Lsyl indNatCv (Lsyl anlr anll)))
							(mEqTrd (opsSym (Lsyl anr anll)) (Lsyl anl (Lsyl (bi1i bytes_oneAt) anr))))
						(mpbid
							(Lsyl edgeL @ Lsyl (bi1i mSetEq) @ Lmpd
								(mEqTrd anrr (opsSym (mEqTrd (Dadd11 (Lsyl indNatCv (Lsyl anlr anll))) (opsSym (Lsyl anr anll)))))
								@ Lmpd (La1i (pSuccNat pZeroNat)) @ sylc word_cancel
								(word_belowNat (Lsyl anl (sylc seq_bound (Lsyl anll anll) anrl)))
								(Lsyl indNatCv (Lsyl anlr anll))) anrl))
					(exp @ sylc bytes_catAtR anr (mEqTrd (Dadd11 (Lsyl indNatCv anllr)) (opsSym anlr))))))
		(theorem F ws_atCons0S ((S N V class) (a set)) #"seq_of S N V -> ws_at (seq_cons a S) mz = a"
			(fresh
				'(!! opsUse e (La1i emptySet) @ ws_atU (Lsyl mZeroBridge anr)
					(exp @ Lsyl (bi1i mSetEq) @ mpbid (sylc seq_consHead anll (Lsyl mZeroBridge anlr)) anr)
					(exp @ mpbird (sylc seq_consHead anll (Lsyl mZeroBridge anlr)) (Lsyl (bi2i mSetEq) anr)))))
		(theorem F ws_writeOneAt ((S X A class) (a e x c set))
			#"pNat A -> a = A -> zEmpty e -> x = X -> (bytes_at (seq_write S A (bytes_one X) (ms mz)) a c <-> c =s x)"
			'(exp @ exp @ exp @ bitrd
				(Lmpd (mEqTrd (Taddeq2d (Lsyl mZeroBridge anlr)) (mEqTrd (Dadd02 an3l) (opsSym anllr))) @ sylc
					seq_writeIn an3l
					(lit_belowRep (La1i pZeroNat) (La1i (ordLtSuccSelf pZeroNat)) (Lsyl mZeroBridge anlr))) @
				bitrd (La1i bytes_oneAt) @ bitrd (Lsyl bian1 (Lsyl mZeroBridge anlr)) @ bitrd
				(Lsyl Teqeq2 (opsSym anr)) (La1i mSetEq)))
		(theorem F ws_lenAt ((S class) (x set) (bound n set))
			#"x ec. ws_len S <-> E. n (seq_of S n seq_univ /\ x es. n)"
			(fresh '(mBeta @ !! exeqd n @ aneq2d elemEq)))
		(theorem F ws_univSeq ((S N V class)) #"seq_of S N V -> seq_of S N seq_univ"
			(fresh '(Lmpd (La1i (!! ax_gen x (La1i seq_univAt))) seq_widen)))
		(theorem F ws_extR
			((G wff) (A N V B class) (bound t i b set) (h #"G -> seq_of A N V")
				(sh #"G -> t ec. B -> E. i E. b zOp i b t") (ag #"G -> bsAgrees A B"))
			#"G -> A = B"
			(fresh
				'(!! iald t @ ibid (exp @ seq_incl (anwl h) (anwl ag) anr)
					(exp @ Lmpd (imp sh) @ Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ sylc bsAtMember anr
						(mpbird (Lsyl bsAgreesAt (anwll ag)) (Lsyl bsEdge (iand anr anlr)))))))
		(theorem F ws_relZero ((bound i b set) (Q (wff i b)))
			#"relationClass i b (word_below mz i /\ Q) = bytes_empty"
			(fresh
				'(!! ax_gen t @ ibii
					(Lsyl (!! eex i @ !! eex b @ Lsyl (absurd bytes_noZeroIndex) anrl) (bi1i relationBit))
					(absurd mNoBits))))
		(theorem F pub ws_atEq ((S T I J class)) #"S = T -> I = J -> ws_at S I = ws_at T J"
			(fresh
				'(exp @ mAbsCond @ !! exeqd i @ !! exeqd b @ aneq1d @ aneqd (Lsyl Teqeq2 anr)
					(Lsyl seq_edgeCong anl))))
		(theorem F pub ws_lenEq ((S T class)) #"S = T -> ws_len S = ws_len T"
			(fresh '(mAbsCond @ !! exeqd n @ aneq1d seq_ofCong)))
		(theorem F pub ws_appEq ((A B C D class)) #"A = C -> B = D -> ws_app A B = ws_app C D"
			'(exp @ Lmpd anr @ sylc ws_catEq anl (Lsyl ws_lenEq anl)))
		(theorem F pub ws_popEq ((S T class)) #"S = T -> ws_pop S = ws_pop T"
			(fresh '(mAbsCond @ !! exeqd p @ !! exeqd q @ aneq2d @ aneq2d @ !! exeqd j @ aneq2d seq_edgeCong)))
		(theorem F pub ws_revEq ((S T class)) #"S = T -> ws_rev S = ws_rev T"
			'(sylc ws_revEqN Lid ws_lenEq))
		(theorem F pub ws_atVal ((S N V I class) (i b set))
			#"seq_of S N V -> bytes_at S i b -> i = I -> ws_at S I = b"
			(fresh
				'(exp @ exp @ ws_atU anr (exp @ Lmpd anllr (sylc seq_unique an3l anr))
					(exp @ mpbird (Lsyl edgeR anr) anllr))))
		(theorem F pub ws_atCons0 ((S N V X class))
			#"ws_isSet X -> seq_of S N V -> ws_at (seq_cons X S) mz = X"
			(fresh
				'(exp @ !! opsUse a anl @ mEqTrd (sylc ws_atEq (Lsyl seq_consCongX (opsSym anr)) (La1i mEqId))
					(mEqTrd (Lsyl ws_atCons0S anlr) anr))))
		(theorem F pub ws_atConsS ((S N V X I class))
			#"pNat I -> seq_of S N V -> ws_at (seq_cons X S) (ms I) = ws_at S I"
			(fresh
				'(exp @ !! opsUseNat n anl @ !! opsUse m (La1i successorExists) @ !! iald x @ bitrd
					(Lsyl ws_atPt (mEqTrd (Lsyl mSuccBridge anr) (Tsuceqd (Lsyl anrr anl)))) @ bitr4d
					(!! exeqd c @ aneq1d @ Lmpd (Lsyl mSuccBridge anr) @ sylc ws_consTail (Lsyl anr anll)
						(Lsyl anrl anl)) (Lsyl ws_atPt (Lsyl anrr anl)))))
		(theorem F pub ws_atWrite ((S X A class))
			#"ws_isSet X -> pNat A -> ws_at (seq_write S A (bytes_one X) (ms mz)) A = X"
			(fresh
				'(exp @ !! opsUse x anl @ !! opsUseNat a anlr @ !! opsUse e (La1i emptySet) @ mEqTrd
					(ws_atU (Lsyl anr anlr)
						(Lsyl Lbi1 @ Lmpd (Lsyl anr anll) @ Lmpd anr @ Lmpd (Lsyl anr anlr) @ Lsyl
							ws_writeOneAt (Lsyl anlr anll))
						(Lsyl Lbi2 @ Lmpd (Lsyl anr anll) @ Lmpd anr @ Lmpd (Lsyl anr anlr) @ Lsyl
							ws_writeOneAt (Lsyl anlr anll))) (Lsyl anr anll))))
		(theorem F pub ws_lenOf ((S N V class)) #"seq_of S N V -> ws_len S = N"
			(fresh
				'(!! opsUseNat m seq_nat @ mEqTrd
					(!! iald x @ bitr4d
						(bitrd (La1i (!! ws_lenAt n)) @ seq_onePt
							(exp @ sylc labelUnique (sylc seq_lengthUnique anr (Lsyl anl anl)) (Lsyl anrr anl))
							(exp @ mpbird (Lsyl seq_lenCong (Lsyl (bi2i mSetEq) anr))
								(mpbird (Lsyl seq_lenCong (Lsyl anrr anl)) (Lsyl ws_univSeq (Lsyl anl anl))))
							(La1i memREq)) (La1i mMember)) anrr)))
		(theorem F pub ws_lenEmpty () #"ws_len bytes_empty = mz"
			'(ws_lenOf (! seq_emptySeq seq_univ)))
		(theorem F pub ws_univ ((X class)) #"ws_isSet X -> X e. seq_univ"
			(fresh '(!! eximi a @ iand Lid (La1i seq_univAt))))
		(theorem F pub ws_consSeq ((S N V X class))
			#"X e. V -> seq_of S N V -> seq_of (seq_cons X S) (ms N) V"
			(fresh
				'(exp @ !! opsUse x anl @ mpbid (Lsyl seq_ofCong (Lsyl seq_consCongX anrl))
					(sylc seq_consSeq anlr anrr))))
		(theorem F pub ws_consNe ((X S class)) #"ws_isSet X -> ~ seq_cons X S = bytes_empty"
			(fresh
				'(!! opsUse x Lid @ !! opsUse e (La1i emptySet) @ mtd (La1i bytes_emptyAt) @ exp @ mpbid
					(Lsyl seq_edgeCong anr) @ anwl @ Lsyl bytes_catL @ Lsyl (bi2i bytes_oneAt) @ iand
					(Lsyl mZeroBridge anr) anlr)))
		(theorem F pub ws_seqSet ((S N V class)) #"seq_of S N V -> ws_isSet S"
			(fresh 'seq_materialize))
		(theorem F pub ws_popCons ((S N V X class)) #"seq_of S N V -> ws_pop (seq_cons X S) = S"
			(fresh
				'(opsSym @ ws_extR Lid (La1i bytes_cleanRel) @ !! iald i @ !! iald b @ seq_guardIff
					(exp @ Lsyl anl @ Lsyl anl @ sylc seq_bound anl anr) (La1i @ Lsyl anl (bi1i seq_dropAt))
					(exp @ !! opsUse m (La1i successorExists) @ bicomd @ bitrd
						(sylc seq_dropIndex anlr
							(mEqTrd (Dadd11 (Lsyl indNatCv anlr)) (opsSym (Lsyl mSuccBridge anr))))
						(Lmpd (Lsyl mSuccBridge anr) @ sylc ws_consTail anll anlr)))))
		(theorem F pub ws_takeAll ((S N V class)) #"seq_of S N V -> seq_take S N = S"
			(fresh
				'(Lmpd
					(!! iald i @ !! iald b @ syl5bb seq_takeAt @ ibid (La1i anr)
						(exp @ iand (Lsyl anl (sylc seq_bound anl anr)) anr)) @ Lmpd Lid @ Lsyl seq_ext @ Lmpd
					(Dadd02 seq_nat) @ Lmpd (La1i pZeroNat) @ Lmpd seq_nat @ Lsyl seq_takeSeq Lid)))
		(theorem F pub ws_dropAll ((S N V class)) #"seq_of S N V -> seq_drop S N = bytes_empty"
			(fresh
				'(Lmpd
					(!! iald i @ !! iald b @ ibid
						(exp @ sylc absurd (La1i bytes_noZeroIndex)
							(Lsyl anl
								(sylc seq_bound (Lsyl (Lmpd (Dadd02 seq_nat) @ Lmpd (La1i pZeroNat) @ Lmpd seq_nat @ Lsyl seq_dropSeq Lid) anl) anr)))
						(La1i (absurd bytes_emptyAt))) @ Lmpd (La1i (! seq_emptySeq seq_univ)) @ Lsyl seq_ext
					@ Lmpd (Dadd02 seq_nat) @ Lmpd (La1i pZeroNat) @ Lmpd seq_nat @ Lsyl seq_dropSeq Lid)))
		(theorem F pub ws_takeZero ((S class)) #"seq_take S mz = bytes_empty"
			(fresh 'ws_relZero))
		(theorem F pub ws_repZero ((X class)) #"seq_rep X mz = bytes_empty"
			(fresh 'ws_relZero))
		(theorem F pub ws_appEmptyR ((A N V class)) #"seq_of A N V -> ws_app A bytes_empty = A"
			(fresh
				'(opsSym @ ws_extR Lid (La1i bytes_cleanRel) @ !! iald i @ !! iald b @ ibid (La1i bytes_catL)
					(exp @ !! bytes_catCases j anr anr (sylc absurd (La1i bytes_emptyAt) anrl)))))
		(theorem F pub ws_appEmptyL ((B M V class)) #"seq_of B M V -> ws_app bytes_empty B = B"
			(fresh
				'(mEqTrd (La1i (ws_catEq mEqId ws_lenEmpty mEqId)) @ opsSym @ ws_extR Lid
					(La1i bytes_cleanRel) @ !! iald i @ !! iald b @ ibid
					(exp @ sylc bytes_catAtR anr (Dadd01 (word_belowNat (Lsyl anl (sylc seq_bound anl anr)))))
					(exp @ !! bytes_catCases j anr (sylc absurd (La1i bytes_emptyAt) anr)
						(mpbid
							(Lsyl edgeL @ Lsyl (bi1i mSetEq) @ mEqTrd
								(opsSym (Dadd01 (word_belowNat (Lsyl anl (sylc seq_bound anll anrl))))) anrr)
							anrl)))))
		(theorem F pub ws_appSeq ((A N B M V class))
			#"seq_of A N V -> seq_of B M V -> seq_of (ws_app A B) (pAdd N M) V"
			(fresh
				'(exp @ mpbird
					(Lsyl seq_ofCong @ Lmpd (La1i mEqId) @ sylc ws_catEq (La1i mEqId) (Lsyl ws_lenOf anl))
					(sylc seq_catSeq anl anr))))
		(theorem F ws_revOneAt ((x i b set))
			#"bytes_at (seq_rev (seq_cons x bytes_empty) (ms mz)) i b <-> bytes_at (seq_cons x bytes_empty) i b"
			(fresh
				'(ibii
					(mpbid
						(Lsyl
							(Lmpd
								(mEqTrd (Taddeqd (Tsuceqd lit_zeroIndex) lit_zeroIndex) (Dadd02 (La1i (pSuccNat pZeroNat))))
								(sylc seq_revIndex anl anl)) (Lsyl anl (bi1i seq_revAt))) Lid)
					(mpbird
						(Lsyl
							(Lmpd
								(mEqTrd (Taddeqd (Tsuceqd lit_zeroIndex) lit_zeroIndex) (Dadd02 (La1i (pSuccNat pZeroNat))))
								(sylc seq_revIndex anl anl))
							(Lsyl anl (seq_bound (seq_consSeq (! seq_emptySeq seq_univ) seq_univAt)))) Lid))))
		(theorem F ws_revOneS ((x set)) #"ws_rev (seq_cons x bytes_empty) = seq_cons x bytes_empty"
			(fresh
				'(mEqTr (ws_revEqN mEqId (ws_lenOf (seq_consSeq (! seq_emptySeq seq_univ) seq_univAt)))
					(seq_ext (seq_revSeq (seq_consSeq (! seq_emptySeq seq_univ) seq_univAt))
						(seq_consSeq (! seq_emptySeq seq_univ) seq_univAt)
						(!! ax_gen i @ !! ax_gen b ws_revOneAt)))))
		(theorem F pub ws_revOne ((X class))
			#"ws_isSet X -> ws_rev (seq_cons X bytes_empty) = seq_cons X bytes_empty"
			(fresh
				'(!! opsUse x Lid @ mEqTrd (Lsyl ws_revEq (Lsyl seq_consCongX (opsSym anr)))
					(mEqTrd (La1i ws_revOneS) (Lsyl seq_consCongX anr)))))))
