# Transpiled once from R2.2-zf.1a/seq/all2.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.1a seq all2)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.1a seq ops) F) R2.2-zf.1a/seq/ops:))
	(export F)
	(begin
		(define F (unit "R2.2-zf.1a/seq/all2"))
		(import-unit F R2.2-zf.1a/seq/ops:F)
		# `A` and `B` have length `N` and are pointwise related by `R` (Peano `all2`)
		(def F seq_all2 ((R A B N class) (dummy a b i set)) wff
			#"seq_of A N seq_univ /\ seq_of B N seq_univ /\ A. i A. a A. b (bytes_at A i a -> bytes_at B i b -> iterEdge a b R)")
		(theorem F pub seq_all2At ((R A B N class) (i a b set))
			#"seq_all2 R A B N -> bytes_at A i a -> bytes_at B i b -> iterEdge a b R"
			'(Lsyl (!! get aux3 @ bi1d @ imeq2d @ imeqd edgeR edgeR) @ Lsyl
				(!! get aux2 @ bi1d @ aleqd @ imeqd edgeR @ imeq2d edgeL) @ Lsyl
				(!! get aux1 @ bi1d @ aleqd @ aleqd @ imeqd edgeL @ imeq1d edgeL) anr))
		(theorem F pub seq_all2Nil ((R class)) #"seq_all2 R bytes_empty bytes_empty mz"
			'(iani (iani seq_emptySeq seq_emptySeq)
				(!! ax_gen i @ !! ax_gen a @ !! ax_gen b @ absurd bytes_emptyAt)))
		(theorem F seq_all2ConsAt
			((G wff) (R A B N class) (a b i c d set) (h #"G -> seq_all2 R A B N") (e #"G -> iterEdge a b R")
				(ac #"G -> bytes_at (seq_cons a A) i c") (bd #"G -> bytes_at (seq_cons b B) i d"))
			#"G -> iterEdge c d R"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
				'(Lmpd
					(Lsyl word_splitNat @ Lsyl indNatCv @ Lsyl anl @ Lsyl anl @ sylc seq_bound
						(sylc seq_consSeq (Lsyl anll h) (La1i seq_univAt)) ac) @ eord
					(exp @ mpbird
						(bitrd
							(Lsyl edgeL @ Lsyl (bi1i mSetEq) @ mpbid
								(sylc seq_consHead (anwl @ Lsyl anll h) anr) (anwl ac))
							(Lsyl edgeR @ Lsyl (bi1i mSetEq) @ mpbid
								(sylc seq_consHead (anwl @ Lsyl anlr h) anr) (anwl bd))) (anwl e))
					(!! opsElim k @ exp @ Lmpd
						(mpbid (Lmpd anrr @ sylc seq_consTail (anwl @ Lsyl anlr h) anrl) (anwl bd)) @ Lmpd
						(mpbid (Lmpd anrr @ sylc seq_consTail (anwl @ Lsyl anll h) anrl) (anwl ac)) @ Lsyl
						seq_all2At (anwl h)))))
		(theorem F pub seq_all2Cons ((R A B N class) (a b set))
			#"seq_all2 R A B N -> iterEdge a b R -> seq_all2 R (seq_cons a A) (seq_cons b B) (ms N)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				'(exp @ iand
					(iand (sylc seq_consSeq (Lsyl anll anl) (La1i seq_univAt))
						(sylc seq_consSeq (Lsyl anlr anl) (La1i seq_univAt)))
					(!! iald i @ !! iald c @ !! iald d @ exp @ exp @ seq_all2ConsAt an3l anllr anlr anr))))
		(theorem F seq_all2CatAt
			((G wff) (R A B N C D M class) (i c d set) (h1 #"G -> seq_all2 R A B N")
				(h2 #"G -> seq_all2 R C D M") (ac #"G -> bytes_at (bytes_cat A N C) i c")
				(bd #"G -> bytes_at (bytes_cat B N D) i d"))
			#"G -> iterEdge c d R"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39)
				'(Lmpd
					(sylc word_compare
						(word_belowNat @ Lsyl anl @ sylc seq_bound
							(sylc seq_catSeq (Lsyl anll h1) (Lsyl anll h2)) ac) (Lsyl seq_nat @ Lsyl anll h1))
					@ eord
					(!! opsElim j @ exp @ Lmpd
						(mpbid
							(Lmpd anrr @ Lmpd anrl @ sylc seq_catRightAt (anwl @ Lsyl anlr h1)
								(anwl @ Lsyl anlr h2)) (anwl bd)) @ Lmpd
						(mpbid
							(Lmpd anrr @ Lmpd anrl @ sylc seq_catRightAt (anwl @ Lsyl anll h1)
								(anwl @ Lsyl anll h2)) (anwl ac)) @ Lsyl seq_all2At (anwl h2))
					(exp @ Lmpd
						(mpbid
							(sylc seq_catLeftAt (anwl @ Lsyl anlr h2)
								(iand (anwl @ Lsyl anl @ Lsyl anl @ sylc seq_bound (sylc seq_catSeq (Lsyl anll h1) (Lsyl anll h2)) ac) anr))
							(anwl bd)) @ Lmpd
						(mpbid
							(sylc seq_catLeftAt (anwl @ Lsyl anll h2)
								(iand (anwl @ Lsyl anl @ Lsyl anl @ sylc seq_bound (sylc seq_catSeq (Lsyl anll h1) (Lsyl anll h2)) ac) anr))
							(anwl ac)) @ Lsyl seq_all2At (anwl h1)))))
		(theorem F pub seq_all2Cat ((R A B N C D M class))
			#"seq_all2 R A B N -> seq_all2 R C D M -> seq_all2 R (bytes_cat A N C) (bytes_cat B N D) (pAdd N M)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				'(exp @ iand
					(iand (sylc seq_catSeq (Lsyl anll anl) (Lsyl anll anr))
						(sylc seq_catSeq (Lsyl anlr anl) (Lsyl anlr anr)))
					(!! iald i @ !! iald c @ !! iald d @ exp @ exp @ seq_all2CatAt an3l anllr anlr anr))))
		# `L` is a cons-cell list of the items of `S`: R2.5.1's `quote_cons` / `quote_nil` on sets are `zOp` / `mz`.
		# `T[i]` is the tail at `i`; `T[0] = L`, `T[N] = mz`, `T[i] = (S[i], T[i + 1])`
		(def F seq_cellsA ((T L class) (dummy i t set)) wff #"A. i A. t (i = mz -> bytes_at T i t -> t = L)")
		(def F seq_cellsB ((T N class) (dummy i t set)) wff #"A. i A. t (i = N -> bytes_at T i t -> t = mz)")
		(def F seq_cellsC ((T S N class) (dummy i j t u x set)) wff
			#"A. i A. j A. t A. u A. x (word_below N i -> j = ms i -> bytes_at T i t -> bytes_at T j u -> bytes_at S i x -> zOp x u t)")
		(def F seq_cells ((L S N class) (dummy T set)) wff
			#"seq_of S N seq_univ /\ E. T (seq_of T (ms N) seq_univ /\ seq_cellsA T L /\ seq_cellsB T N /\ seq_cellsC T S N)")
		(theorem F seq_cellsHd ((T L class) (i t set)) #"seq_cellsA T L -> i = mz -> bytes_at T i t -> t = L"
			'(Lsyl (!! get aux2 @ bi1d @ imeq2d @ imeqd edgeR bEqSet1) @ !! get aux1 @ bi1d @ aleqd @ imeqd bEqSet1 @
				imeq1d edgeL))
		(theorem F seq_cellsEnd ((T N class) (i t set)) #"seq_cellsB T N -> i = N -> bytes_at T i t -> t = mz"
			'(Lsyl (!! get aux2 @ bi1d @ imeq2d @ imeqd edgeR bEqSet1) @ !! get aux1 @ bi1d @ aleqd @ imeqd bEqSet1 @
				imeq1d edgeL))
		(theorem F seq_cellsLink ((T S N class) (i j t u x set))
			#"seq_cellsC T S N -> word_below N i -> j = ms i -> bytes_at T i t -> bytes_at T j u -> bytes_at S i x -> zOp x u t"
			'(Lsyl (!! get aux5 @ bi1d @ imeq2d @ imeq2d @ imeq2d @ imeq2d @ imeqd edgeR fOpL) @ Lsyl
				(!! get aux2 @ bi1d @ aleqd @ imeq2d @ imeq2d @ imeq2d @ imeqd edgeR @ imeq2d fOpR) @ Lsyl
				(!! get aux3 @ bi1d @ aleqd @ aleqd @ imeq2d @ imeq2d @ imeqd edgeR @ imeq2d @ imeq2d opOut) @
				Lsyl (!! get aux1 @ bi1d @ aleqd @ aleqd @ aleqd @ imeq2d @ imeqd bEqSet1 @ imeq2d @ imeq1d edgeL)
				@ !! get aux4 @ bi1d @ aleqd @ aleqd @ aleqd @ aleqd @ imeqd seq_belowCong @ imeqd
				(Lsyl Teqeq2 @ Lsyl Tsuceq @ bi2i mSetEq) @ imeqd edgeL @ imeq2d @ imeq1d edgeL))
		(theorem F seq_cellsNilHd ((T class) (e i t set))
			#"zEmpty e -> T = bytes_one e -> i = mz -> bytes_at T i t -> t = mz"
			'(exp @ exp @ exp @ mEqTrd
				(Lsyl anr @ Lsyl (bi1i bytes_oneAt) @ mpbid (Lsyl seq_edgeCong anllr) anr)
				(Lsyl mZeroBridge an3l)))
		(theorem F pub seq_cellsNil () #"seq_cells mz bytes_empty mz"
			'(iani (! seq_emptySeq seq_univ) @ !! opsUseZero aux1
				(Lmpd (La1i @ !! seq_materialize T @ seq_oneSeq seq_univAt) @ !! eximd T @ exp @ iand
					(iand
						(iand (mpbird (Lsyl seq_ofCong anr) (La1i @ seq_oneSeq seq_univAt))
							(!! iald aux2 @ !! iald aux3 @ sylc seq_cellsNilHd (Lsyl anr anl) anr))
						(!! iald aux4 @ !! iald aux5 @ sylc seq_cellsNilHd (Lsyl anr anl) anr))
					(!! iald aux10 @ !! iald aux6 @ !! iald aux7 @ !! iald aux8 @ !! iald aux9 @ La1i @ absurd bytes_noZeroIndex)) tru))
		(theorem F seq_cellsHdCons
			((G wff) (N T T2 class) (i t m set) (sT #"G -> seq_of T (ms N) seq_univ")
				(te #"G -> T2 = seq_cons m T") (iz #"G -> i = mz") (ati #"G -> bytes_at T2 i t"))
			#"G -> t = m"
			'(mpbid (sylc seq_consHead sT iz) (mpbid (Lsyl seq_edgeCong te) ati)))
		(theorem F seq_cellsEndCons
			((G wff) (N T T2 class) (i t m set) (sT #"G -> seq_of T (ms N) seq_univ") (nn #"G -> pNat N")
				(hB #"G -> seq_cellsB T N") (te #"G -> T2 = seq_cons m T") (ie #"G -> i = ms N")
				(ati #"G -> bytes_at T2 i t"))
			#"G -> t = mz"
			'(!! opsUseNat k nn @ Lmpd
				(mpbid
					(Lmpd (mEqTrd (anwl ie) (Tsuceqd (opsSym anrr))) @ sylc seq_consTail (anwl sT) anrl)
					(mpbid (Lsyl seq_edgeCong (anwl te)) (anwl ati))) @ Lmpd anrr @ Lsyl seq_cellsEnd
				(anwl hB)))
		(theorem F seq_cellsLinkCons
			((G wff) (S N T T2 class) (l x m i j t u y set) (sS #"G -> seq_of S N seq_univ")
				(sT #"G -> seq_of T (ms N) seq_univ") (hA #"G -> seq_cellsA T l")
				(hC #"G -> seq_cellsC T S N") (zop #"G -> zOp x l m") (te #"G -> T2 = seq_cons m T")
				(bi #"G -> word_below (ms N) i") (je #"G -> j = ms i") (ati #"G -> bytes_at T2 i t")
				(atj #"G -> bytes_at T2 j u") (aty #"G -> bytes_at (seq_cons x S) i y"))
			#"G -> zOp y u t"
			'(Lmpd (Lsyl word_splitNat @ Lsyl indNatCv @ Lsyl anl bi) @ eord
				(exp @ mpbird
					(bitrd
						(Lsyl fOpL @ Lsyl (bi1i mSetEq) @ mpbid (sylc seq_consHead (anwl sS) anr)
							(anwl aty))
						(bitrd
							(Lsyl fOpR @ Lsyl (bi1i mSetEq) @ Lmpd (mpbid (Lmpd (anwl je) @ sylc seq_consTail (anwl sT) (Lsyl anl @ anwl bi)) (mpbid (Lsyl seq_edgeCong (anwl te)) (anwl atj))) @ Lmpd anr @ Lsyl seq_cellsHd (anwl hA))
							(Lsyl opOut @ Lsyl (bi1i mSetEq) @ seq_cellsHdCons (anwl sT) (anwl te) anr (anwl ati))))
					(anwl zop))
				(!! opsElim k @ exp @ Lmpd
					(mpbid (Lmpd anrr @ sylc seq_consTail (anwl sS) anrl) (anwl aty)) @ Lmpd
					(mpbid (Lmpd (anwl je) @ sylc seq_consTail (anwl sT) (Lsyl anl @ anwl bi))
						(mpbid (Lsyl seq_edgeCong (anwl te)) (anwl atj))) @ Lmpd
					(mpbid (Lmpd anrr @ sylc seq_consTail (anwl sT) anrl)
						(mpbid (Lsyl seq_edgeCong (anwl te)) (anwl ati))) @ Lmpd anrr @ Lmpd
					(iand anrl
						(mpbid (sylc ordSucc (Lsyl indNatCv anrl) (Lsyl seq_nat (anwl sS)))
							(mpbid (Lsyl word_ltCongL anrr) (Lsyl anr (anwl bi))))) @ Lsyl seq_cellsLink
					(anwl hC))))
		(theorem F pub seq_cellsCons ((S N class) (l x m set))
			#"seq_cells l S N -> zOp x l m -> seq_cells m (seq_cons x S) (ms N)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				'(exp @ iand (sylc seq_consSeq (Lsyl anl anl) (La1i seq_univAt)) @ !! opsUse T (Lsyl anr anl)
					@ Lmpd (Lsyl seq_materialize @ sylc seq_consSeq (Lsyl an3l anr) (La1i seq_univAt)) @ !!
					eximd T2 @ exp @ iand
					(iand
						(iand
							(mpbird (Lsyl seq_ofCong anr)
								(anwl @ sylc seq_consSeq (Lsyl an3l anr) (La1i seq_univAt)))
							(iald @ iald @ exp @ exp @ seq_cellsHdCons (anwll @ Lsyl an3l anlr) (anwll anr)
								anlr anr))
						(iald @ iald @ exp @ exp @ seq_cellsEndCons (anwll @ Lsyl an3l anlr)
							(anwll @ Lsyl seq_nat @ Lsyl anl @ Lsyl anl anll) (anwll @ Lsyl anlr anlr)
							(anwll anr) anlr anr))
					(iald @ iald @ iald @ iald @ iald @ exp @ exp @ exp @ exp @ exp @ seq_cellsLinkCons
						(anw5l @ Lsyl anl @ Lsyl anl anll) (anw5l @ Lsyl an3l anlr) (anw5l @ Lsyl anllr anlr)
						(anw5l @ Lsyl anr anlr) (anw5l @ Lsyl anr anll) (anw5l anr) an4lr an3lr anllr anlr anr))))))
