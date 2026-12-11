# Transpiled once from R2.2-zf.1a/seq/basic.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.1a seq basic)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.1a seq core) F) R2.2-zf.1a/seq/core:))
	(export F)
	(begin
		(define F (unit "R2.2-zf.1a/seq/basic"))
		(import-unit F R2.2-zf.1a/seq/core:F)
		(theorem F seq_endAbsurd
			((bound i set) (G H (wff i)) (B N M V W class) (s #"G -> seq_of B N V") (t #"G -> seq_of B M W")
				(n #"G -> i = N") (f #"G -> finiteNat i") (lt #"G -> paLT N M"))
			#"G -> H"
			(fresh
				'(!! opsUse b (sylc seq_total t (iand f (mpbird (Lsyl word_ltCongL n) lt))) @ sylc absurd
					(Lsyl ordIrrefl (anwl (Lsyl seq_nat s)))
					(mpbid (Lsyl word_ltCongL (anwl n)) (Lsyl anlr (sylc seq_bound (anwl s) anr))))))
		(theorem F seq_notShort
			((G H wff) (B N M V W class) (s #"G -> seq_of B N V") (t #"G -> seq_of B M W")
				(lt #"G -> paLT N M"))
			#"G -> H"
			(fresh
				'(!! opsUseNat i (Lsyl seq_nat s) @ !! seq_endAbsurd i (anwl s) (anwl t) anrr anrl (anwl lt))))
		(theorem F pub seq_lengthUnique ((S N M V W class)) #"seq_of S N V -> seq_of S M W -> N = M"
			'(exp @ Lmpd (sylc word_compare (Lsyl seq_nat anl) (Lsyl seq_nat anr)) @ eord
				(exp @ Lmpd (bytes_leCases (Lsyl seq_nat anlr) anr) @ eord (La1i gSym)
					(exp @ seq_notShort anllr an3l anr)) (exp @ seq_notShort anll anlr anr)))
		(theorem F seq_incl
			((bound t set) (G (wff t)) (A N V B class) (h #"G -> seq_of A N V") (ag #"G -> bsAgrees A B")
				(hm #"G -> t ec. A"))
			#"G -> t ec. B"
			(fresh
				'(Lmpd (sylc (!! seq_shape t i b) h hm) @ Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ sylc
					bsAtMember anr
					(mpbid (Lsyl bsAgreesAt (Lsyl ag anl)) (Lsyl bsEdge (iand anr (Lsyl hm anl)))))))
		(theorem F pub seq_ext ((A N V B M W class) (bound i b set))
			#"seq_of A N V -> seq_of B M W -> (A. i A. b (bytes_at A i b <-> bytes_at B i b)) -> A = B"
			(fresh
				'(exp @ exp @ !! iald t @ ibid (exp @ seq_incl an3l anlr anr)
					(exp @ seq_incl anllr (Lsyl bsAgreesCom anlr) anr))))
		(theorem F pub seq_emptySeq ((V class)) #"seq_of bytes_empty mz V"
			(fresh
				'(iani
					(iani
						(iani (iani pZeroNat (!! ax_gen t @ absurd mNoBits))
							(!! ax_gen i @ absurd bytes_noZeroIndex))
						(!! ax_gen i @ !! ax_gen b @ absurd bytes_emptyAt))
					(!! ax_gen i @ !! ax_gen b @ !! ax_gen c @ absurd bytes_emptyAt))))
		(theorem F seq_oneBound ((V class) (x i b set))
			#"x ec. V -> bytes_at (bytes_one x) i b -> word_below (ms mz) i /\ b ec. V"
			'(exp @ iand
				(lit_belowRep (La1i pZeroNat) (La1i (ordLtSuccSelf pZeroNat))
					(Lsyl anl (Lsyl (bi1i bytes_oneAt) anr)))
				(sylc ax_8b (Lsyl eqcom @ Lsyl (bi1i mSetEq) @ Lsyl anr (Lsyl (bi1i bytes_oneAt) anr)) anl)))
		(theorem F seq_oneTotal ((x i set) (bound b set))
			#"word_below (ms mz) i -> E. b bytes_at (bytes_one x) i b"
			'(!! put b @ exp @ Lsyl (bi2i bytes_oneAt) @ iand (Lsyl lit_zeroIndex anr)
				(Lsyl (bi2i mSetEq) anl)))
		(theorem F pub seq_oneSeq ((V class) (x set)) #"x ec. V -> seq_of (bytes_one x) (ms mz) V"
			(fresh
				'(iand
					(iand
						(iand (iand (La1i (pSuccNat pZeroNat)) (!! iald t @ La1i @ !! lit_relPairs i b))
							(!! iald i @ La1i @ !! seq_oneTotal b)) (!! iald i @ !! iald b @ seq_oneBound))
					(!! iald i @ !! iald b @ !! iald c @ La1i lit_oneUnique))))
		(theorem F seq_catBR
			((G wff) (N M V class) (i j b set) (nn #"G -> pNat N") (v #"G -> word_below M j /\ b ec. V")
				(eq #"G -> pAdd N j = i"))
			#"G -> word_below (pAdd N M) i /\ b ec. V"
			'(iand
				(iand (bytes_catFin (sylc pAddNat nn (word_belowNat (Lsyl anl v))) eq)
					(mpbid (Lsyl word_ltCongL eq)
						(bytes_shiftLt nn (word_belowNat (Lsyl anl v)) (Lsyl anr (Lsyl anl v))))) (Lsyl anr v)))
		(theorem F seq_catBA
			((G wff) (N M V class) (i b set) (nm #"G -> pNat M") (v #"G -> word_below N i /\ b ec. V"))
			#"G -> word_below (pAdd N M) i /\ b ec. V"
			'(iand
				(iand (Lsyl anl (Lsyl anl v))
					(bytes_catBoundA nm (word_belowNat (Lsyl anl v)) (Lsyl anr (Lsyl anl v)))) (Lsyl anr v)))
		(theorem F seq_catBound
			((i b set) (G wff) (A N B M V class) (a #"G -> seq_of A N V") (s #"G -> seq_of B M V")
				(at #"G -> bytes_at (bytes_cat A N B) i b"))
			#"G -> word_below (pAdd N M) i /\ b ec. V"
			(fresh
				'(!! bytes_catCases j at (seq_catBA (anwl (Lsyl seq_nat s)) (sylc seq_bound (anwl a) anr))
					(seq_catBR (anwl (Lsyl seq_nat a)) (sylc seq_bound (anwl s) anrl) anrr))))
		(theorem F seq_catLeftOnly
			((i b set) (G wff) (A N B M V class) (s #"G -> seq_of B M V") (bi #"G -> word_below N i")
				(at #"G -> bytes_at (bytes_cat A N B) i b"))
			#"G -> bytes_at A i b"
			(fresh
				'(!! bytes_catCases j at anr
					(word_noUp (anwl (word_belowNat bi))
						(word_belowNat (Lsyl anl (sylc seq_bound (anwl s) anrl))) (anwl (Lsyl anr bi)) anrr))))
		(theorem F seq_catRightOnly
			((i b j set) (G wff) (A N B M V W class) (a #"G -> seq_of A N V") (s #"G -> seq_of B M W")
				(nj #"G -> pNat j") (eq #"G -> pAdd N j = i") (at #"G -> bytes_at (bytes_cat A N B) i b"))
			#"G -> bytes_at B j b"
			(fresh
				'(!! bytes_catCases k at
					(word_noUp (word_belowNat (Lsyl anl (sylc seq_bound (anwl a) anr))) (anwl nj)
						(Lsyl anr (Lsyl anl (sylc seq_bound (anwl a) anr))) (anwl eq))
					(mpbid
						(Lsyl edgeL @ Lsyl (bi1i mSetEq) @ Lmpd (mEqTrd anrr (opsSym (anwl eq))) @ Lmpd
							(anwl (Lsyl seq_nat a)) @ sylc word_cancel
							(word_belowNat (Lsyl anl (sylc seq_bound (anwl s) anrl))) (anwl nj)) anrl))))
		(theorem F seq_catTotal
			((bound i b set) (G (wff i)) (A N B M V W class) (a #"G -> seq_of A N V") (s #"G -> seq_of B M W")
				(bi #"G -> word_below (pAdd N M) i"))
			#"G -> E. b bytes_at (bytes_cat A N B) i b"
			(fresh
				'(Lmpd (sylc word_compare (word_belowNat bi) (Lsyl seq_nat a)) @ eord
					(!! opsElim j @ exp @ Lmpd
						(sylc (!! seq_total b) (anwl s)
							(iand anrl
								(bytes_catUnshift (anwl (Lsyl seq_nat a)) (Lsyl indNatCv anrl) (anwl (Lsyl seq_nat s)) anrr (anwl (Lsyl anr bi)))))
						@ !! eximd b @ exp @ sylc (!! bytes_catR j) anr (anwl anrr))
					(exp @ Lsyl (!! eximi b bytes_catL) @ sylc (!! seq_total b) (anwl a)
						(iand (anwl (Lsyl anl bi)) anr)))))
		(theorem F seq_catUnique
			((i b c set) (G wff) (A N B M V W class) (a #"G -> seq_of A N V") (s #"G -> seq_of B M W")
				(at #"G -> bytes_at (bytes_cat A N B) i b") (au #"G -> bytes_at (bytes_cat A N B) i c"))
			#"G -> b =s c"
			(fresh
				'(!! bytes_catCases j at
					(Lmpd (seq_catLeftOnly (anwl s) (Lsyl anl (sylc seq_bound (anwl a) anr)) (anwl au)) @ sylc
						seq_unique (anwl a) anr)
					(Lmpd
						(seq_catRightOnly (anwl a) (anwl s)
							(word_belowNat (Lsyl anl (sylc seq_bound (anwl s) anrl))) anrr (anwl au)) @ sylc
						seq_unique (anwl s) anrl))))
		(theorem F pub seq_catSeq ((A N B M V class))
			#"seq_of A N V -> seq_of B M V -> seq_of (bytes_cat A N B) (pAdd N M) V"
			(fresh
				'(exp @ iand
					(iand
						(iand
							(iand (sylc pAddNat (Lsyl seq_nat anl) (Lsyl seq_nat anr))
								(La1i (!! ax_gen t bytes_cleanRel)))
							(!! iald i @ exp @ !! seq_catTotal i b anll anlr anr))
						(!! iald i @ !! iald b @ exp @ seq_catBound anll anlr anr))
					(!! iald i @ !! iald b @ !! iald c @ exp @ exp @ seq_catUnique an3l anllr anlr anr))))
		(theorem F pub seq_catLeftAt ((A N B M V class) (i b set))
			#"seq_of B M V -> word_below N i -> (bytes_at (bytes_cat A N B) i b <-> bytes_at A i b)"
			'(exp @ ibid (exp @ seq_catLeftOnly anll anlr anr) (La1i bytes_catL)))
		(theorem F pub seq_catRightAt ((A N B M V W class) (i j b set))
			#"seq_of A N V -> seq_of B M W -> finiteNat j -> pAdd N j = i -> (bytes_at (bytes_cat A N B) i b <-> bytes_at B j b)"
			'(exp @ exp @ exp @ ibid
				(exp @ seq_catRightOnly (anwl an3l) (anwl anllr) (anwl (Lsyl indNatCv anlr)) anlr anr)
				(exp @ sylc bytes_catAtR anr anlr)))
		(theorem F seq_sliceTotal
			((G wff) (A N S K V class) (i set) (bound b set) (seq #"G -> seq_of A N V") (s #"G -> pNat S")
				(lim #"G -> (pAdd S K = N \/ paLT (pAdd S K) N)") (bi #"G -> word_below K i"))
			#"G -> E. b bytes_at (bytes_slice A S K) i b"
			(fresh
				'(!! opsUseNat j (sylc pAddNat s (word_belowNat bi)) @ Lmpd
					(sylc (!! seq_totalB j b) (anwl seq)
						(bytes_sliceBelow (anwl s) (anwl bi) anrr anrl (anwl lim))) @ !! eximd b @ exp @
					mpbird (Lsyl bytes_sliceIndex (opsSym (anwl anrr))) (iand (anwll bi) anr))))
		(theorem F seq_sliceBound
			((bound b set) (G (wff b)) (A N S K V class) (i set) (seq #"G -> seq_of A N V")
				(at #"G -> bytes_at (bytes_slice A S K) i b"))
			#"G -> word_below K i /\ b ec. V"
			(fresh
				'(!! opsUse j (Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt j)) at)) @ iand
					(anwl (Lsyl anl (Lsyl (bi1i (!! bytes_sliceAt j)) at)))
					(Lsyl anr (sylc (!! seq_boundB j b) (anwl seq) anrr)))))
		(theorem F seq_sliceUniq
			((bound b c set) (G (wff b c)) (A N S K V class) (i set) (seq #"G -> seq_of A N V")
				(at #"G -> bytes_at (bytes_slice A S K) i b") (au #"G -> bytes_at (bytes_slice A S K) i c"))
			#"G -> b =s c"
			(fresh
				'(!! opsUse j (Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt j)) at)) @ Lmpd
					(Lsyl anr (mpbid (Lsyl bytes_sliceIndex anrl) (anwl au))) @ sylc (!! seq_uniqueB j b c)
					(anwl seq) anrr)))
		(theorem F pub seq_sliceSeq ((A N S K V class))
			#"seq_of A N V -> pNat S -> pNat K -> (pAdd S K = N \/ paLT (pAdd S K) N) -> seq_of (bytes_slice A S K) K V"
			(fresh
				'(exp @ exp @ exp @ iand
					(iand
						(iand (iand anlr (La1i (!! ax_gen t bytes_cleanRel)))
							(!! iald i @ exp @ !! seq_sliceTotal b (anwl an3l) (anwl anllr) (anwl anr) anr))
						(!! iald i @ !! iald b @ exp @ seq_sliceBound (anwl an3l) anr))
					(!! iald i @ !! iald b @ !! iald c @ exp @ exp @ seq_sliceUniq (anwll an3l) anlr anr))))
		(theorem F seq_repOne ((bound z b y c p set) (S N V class))
			#"seq_of S N V -> bytes_at S y c -> zOp y c p -> A. z (E. b (bytes_at S y b /\ zOp y b z) -> z =s p)"
			'(exp @ exp @ !! iald z @ Lcom12 @ !! eex b @ Lcom12 @ exp @ sylc opUnique
				(mpbid (Lsyl fOpR @ Lmpd anllr @ sylc seq_unique an3l anrl) anrr) anlr))
		(theorem F seq_rename ((bound b c set) (S class) (y set))
			#"E. b bytes_at S y b -> E. c bytes_at S y c"
			'(!! eex b @ !! put c @ bi2d edgeR))
		(theorem F seq_repFun ((S N V class) (bound x y z b set))
			#"seq_of S N V -> A. y E. x A. z (E. b (bytes_at S y b /\ zOp y b z) -> z =s x)"
			'(!! iald y @ casesd
				(Lcom12 @ !! eex c @ Lcom12 @ exp @ Lmpd (La1i (!! orderedPairExists x)) @ !! eximd x @ exp @
					Lmpd anr (sylc seq_repOne anll anlr))
				(exp @ Lsyl iex @ !! iald z @ exp @ sylc absurd anlr
					(Lsyl seq_rename @ Lsyl (!! eximi b anl) anr))))
		(theorem F seq_idxFin ((bound b y set) (S N V class))
			#"seq_of S N V -> E. b bytes_at S y b -> finiteNat y"
			'(Lcom12 @ !! eex b @ Lcom12 @ exp @ Lsyl anl @ Lsyl anl @ sylc seq_bound anl anr))
		(theorem F seq_shapeAt ((bound b y z set) (S class))
			#"z ec. S -> E. b zOp y b z -> E. b (bytes_at S y b /\ zOp y b z)"
			'(!! eximd b @ exp @ iand (Lsyl bsEdge @ iand anr anl) anr))
		(theorem F seq_repBack ((bound z y b set) (S N V class) (O set))
			#"zOmega O -> seq_of S N V -> z ec. S -> E. y (y es. O /\ E. b (bytes_at S y b /\ zOp y b z))"
			'(exp @ exp @ Lmpd (sylc (!! seq_shape z y b) anlr anr) @ !! eximd y @ exp @ iand
				(mpbird (Lsyl omegaFinite an3l) @ sylc seq_idxFin anllr
					(Lsyl (!! eximi b anl) @ sylc seq_shapeAt anlr anr)) (sylc seq_shapeAt anlr anr)))
		(theorem F seq_repFwd ((bound y b set) (S class) (O z set))
			#"E. y (y es. O /\ E. b (bytes_at S y b /\ zOp y b z)) -> z ec. S"
			'(!! eex y @ Lsyl (!! eex b @ sylc bsAtMember anr anl) anr))
		(theorem F seq_eqOf ((bound w set) (s set) (S class)) #"A. w (w es. s <-> w ec. S) -> s = S"
			'(!! alimi w @ bitr mMember))
		(theorem F seq_repClose ((bound s w set) (S class) (P (wff w)))
			#"A. w (P <-> w ec. S) -> E. s A. w (w es. s <-> P) -> E. s s = S"
			'(!! eximd s @ exp @ Lsyl seq_eqOf @ sylc (al2imi bitr) anr anl))
		(theorem F pub seq_materialize ((S N V class) (bound s set)) #"seq_of S N V -> E. s s = S"
			(fresh
				'(!! eex O
					(exp @ sylc seq_repClose
						(!! iald w @ ibid (La1i seq_repFwd) (sylc (!! seq_repBack w y b) anl anr))
						(Lsyl (! ax_rep s y w O _) (Lsyl (!! seq_repFun s y w b) anr))) (!! omegaExists O))))))
