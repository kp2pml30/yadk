# Transpiled once from R2.2-zf.1a/seq/ops.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.1a seq ops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.1a seq basic) F) R2.2-zf.1a/seq/basic:))
	(export F)
	(begin
		(define F (unit "R2.2-zf.1a/seq/ops"))
		(import-unit F R2.2-zf.1a/seq/basic:F)
		(theorem F seq_onePt
			((G wff) (bound j set) (F P (wff j)) (Q wff) (i set) (u #"G -> F -> j =s i")
				(f #"G -> j =s i -> F") (h #"G -> j =s i -> (P <-> Q)"))
			#"G -> (E. j (F /\ P) <-> Q)"
			'(ibid (Lcom12 @ !! eex j @ Lcom12 @ exp @ mpbid (Lmpd (Lmpd anrl (anwl u)) (anwl h)) anrr)
				(exp @ !! put j @ exp @ iand (Lmpd anl (Lsyl f anrl)) (mpbird (Lmpd anl (Lsyl h anrl)) anrr))))
		(theorem F seq_eqPt
			((G wff) (bound j set) (A class) (P (wff j)) (Q wff) (i set) (e #"G -> A = i")
				(h #"G -> j =s i -> (P <-> Q)"))
			#"G -> (E. j (A = j /\ P) <-> Q)"
			'(seq_onePt (exp @ Lsyl (bi1i mSetEq) @ mEqTrd (opsSym anr) (anwl e))
				(exp @ mEqTrd (anwl e) (opsSym @ Lsyl (bi2i mSetEq) anr)) h))
		(theorem F seq_guardIff
			((G P Q R wff) (hp #"G -> P -> R") (hq #"G -> Q -> R") (h #"G -> R -> (P <-> Q)"))
			#"G -> (P <-> Q)"
			'(ibid (exp @ mpbid (Lmpd (Lmpd anr (anwl hp)) (anwl h)) anr)
				(exp @ mpbird (Lmpd (Lmpd anr (anwl hq)) (anwl h)) anr)))
		(theorem F seq_lenCong ((S N M V class)) #"N = M -> (seq_of S N V <-> seq_of S M V)"
			(fresh
				'(aneq1d @ aneqd (aneqd (aneq1d bNatCong) (aleqd @ imeq1d @ aneq2d ordLtCongR))
					(aleqd @ aleqd @ imeq2d @ aneq1d @ aneq2d ordLtCongR))))
		(theorem F seq_edgeCong ((R T class) (a b set)) #"R = T -> (iterEdge a b R <-> iterEdge a b T)"
			'(!! exeqd p @ aneq2d tagElt))
		(theorem F seq_ofCong ((S T N V class)) #"S = T -> (seq_of S N V <-> seq_of T N V)"
			(fresh
				'(aneqd
					(aneqd (aneqd (aneq2d @ aleqd @ imeq1d tagElt) (aleqd @ imeq2d @ exeqd seq_edgeCong))
						(aleqd @ aleqd @ imeq1d seq_edgeCong))
					(aleqd @ aleqd @ aleqd @ imeqd seq_edgeCong @ imeq1d seq_edgeCong))))
		(theorem F seq_catCongB ((A N B C class)) #"B = C -> bytes_cat A N B = bytes_cat A N C"
			(fresh '(mAbsCond @ exeqd @ exeqd @ aneq2d @ oreq2d @ exeqd @ aneq1d seq_edgeCong)))
		(theorem F pub seq_consCong ((X S T class)) #"S = T -> seq_cons X S = seq_cons X T"
			'seq_catCongB)
		(theorem F pub seq_consSeq ((S N V class) (x set))
			#"seq_of S N V -> x ec. V -> seq_of (seq_cons x S) (ms N) V"
			'(exp @ mpbid (Lsyl seq_lenCong (Dadd11 (Lsyl seq_nat anl)))
				(sylc seq_catSeq (Lsyl seq_oneSeq anr) anl)))
		(theorem F pub seq_consHead ((X S N V class) (i b set))
			#"seq_of S N V -> i = mz -> (bytes_at (seq_cons X S) i b <-> b = X)"
			'(exp @ bitrd
				(sylc seq_catLeftAt anl (lit_belowRep (La1i pZeroNat) (La1i (ordLtSuccSelf pZeroNat)) anr))
				(bitrd (La1i bytes_oneAt) (Lsyl bian1 anr))))
		(theorem F pub seq_consTail ((S N V class) (x i j b set))
			#"seq_of S N V -> finiteNat j -> i = ms j -> (bytes_at (seq_cons x S) i b <-> bytes_at S j b)"
			'(exp @ exp @ Lmpd (mEqTrd (Dadd11 (Lsyl indNatCv anlr)) (opsSym anr)) @ Lmpd anlr @ sylc
				seq_catRightAt (La1i (seq_oneSeq seq_univAt)) anll))
		(theorem F pub seq_takeAt ((S K class) (i b set))
			#"bytes_at (seq_take S K) i b <-> word_below K i /\ bytes_at S i b"
			(fresh '(bitr bytes_sliceAt @ aneq2a @ seq_eqPt (Dadd01 (word_belowNat Lid)) (La1i edgeL))))
		(theorem F pub seq_takeSeq ((S N K M V class))
			#"seq_of S N V -> pNat K -> pNat M -> pAdd K M = N -> seq_of (seq_take S K) K V"
			'(exp @ exp @ exp @ Lmpd
				(mpbird (oreqd (Teqeq1d (Dadd01 anllr)) (Lsyl word_ltCongL (Dadd01 anllr)))
					(bytes_gapCases anllr anlr anr)) @ Lmpd anllr @ Lmpd (La1i pZeroNat) @ Lsyl seq_sliceSeq
				an3l))
		(theorem F pub seq_dropIndex ((S K class) (i j b set))
			#"finiteNat i -> pAdd K i = j -> (bytes_at (seq_drop S K) i b <-> bytes_at S j b)"
			(fresh '(exp @ bitrd (La1i seq_dropAt) @ bitrd (Lsyl bian1 anl) (seq_eqPt anr (La1i edgeL)))))
		(theorem F seq_dropTotal
			((G wff) (S N K M V class) (i set) (bound b set) (s #"G -> seq_of S N V") (nk #"G -> pNat K")
				(e #"G -> pAdd K M = N") (bi #"G -> word_below M i"))
			#"G -> E. b bytes_at (seq_drop S K) i b"
			(fresh
				'(!! opsUseNat j (sylc pAddNat nk (word_belowNat bi)) @ Lmpd
					(sylc (!! seq_total b) (anwl s)
						(iand anrl
							(mpbird (Lsyl word_ltCongL anrr) @ mpbid (Lsyl ordLtCongR (anwl e)) @
								bytes_shiftLt (anwl nk) (word_belowNat (anwl bi)) (Lsyl anr (anwl bi))))) @ !!
					eximd b @ exp @ mpbird (sylc seq_dropIndex (anwll (Lsyl anl bi)) (opsSym (anwl anrr))) anr)))
		(theorem F seq_dropBound
			((G wff) (S N K M V class) (i b set) (s #"G -> seq_of S N V") (nk #"G -> pNat K")
				(nm #"G -> pNat M") (e #"G -> pAdd K M = N") (at #"G -> bytes_at (seq_drop S K) i b"))
			#"G -> word_below M i /\ b ec. V"
			(fresh
				'(!! opsUse j (Lsyl anr (Lsyl (bi1i seq_dropAt) at)) @ iand
					(iand (Lsyl anl (Lsyl (bi1i seq_dropAt) (anwl at)))
						(bytes_catUnshift (anwl nk)
							(Lsyl indNatCv @ Lsyl anl (Lsyl (bi1i seq_dropAt) (anwl at))) (anwl nm) anrl
							(mpbird (Lsyl ordLtCongR (anwl e))
								(Lsyl anr @ Lsyl anl @ sylc seq_bound (anwl s) anrr))))
					(Lsyl anr @ sylc seq_bound (anwl s) anrr))))
		(theorem F seq_dropUniq
			((G wff) (S N K V class) (i b c set) (s #"G -> seq_of S N V")
				(at #"G -> bytes_at (seq_drop S K) i b") (au #"G -> bytes_at (seq_drop S K) i c"))
			#"G -> b =s c"
			(fresh
				'(!! opsUse j (Lsyl anr (Lsyl (bi1i seq_dropAt) at)) @ Lmpd
					(mpbid (sylc seq_dropIndex (Lsyl anl (Lsyl (bi1i seq_dropAt) (anwl at))) anrl) (anwl au))
					@ sylc seq_unique (anwl s) anrr)))
		(theorem F pub seq_dropSeq ((S N K M V class))
			#"seq_of S N V -> pNat K -> pNat M -> pAdd K M = N -> seq_of (seq_drop S K) M V"
			(fresh
				'(exp @ exp @ exp @ iand
					(iand
						(iand (iand anlr (La1i (!! ax_gen t bytes_cleanRel)))
							(!! iald i @ exp @ seq_dropTotal (anwl an3l) (anwl anllr) (anwl anr) anr))
						(!! iald i @ !! iald b @ exp @ seq_dropBound (anwl an3l) (anwl anllr) (anwl anlr)
							(anwl anr) anr))
					(!! iald i @ !! iald b @ !! iald c @ exp @ exp @ seq_dropUniq (anwll an3l) anlr anr))))
		(theorem F seq_takeDropAt ((S N V K class) (i b set))
			#"seq_of S N V -> pNat K -> (bytes_at (bytes_cat (seq_take S K) K (seq_drop S K)) i b <-> bytes_at S i b)"
			(fresh
				'(exp @ ibid
					(exp @ !! bytes_catCases j anr (Lsyl anr @ Lsyl (bi1i seq_takeAt) anr)
						(mpbid (sylc seq_dropIndex (Lsyl anl (Lsyl (bi1i seq_dropAt) anrl)) anrr) anrl))
					(exp @ Lmpd (sylc word_compare (word_belowNat (Lsyl anl (sylc seq_bound anll anr))) anlr)
						@ eord
						(!! opsElim k @ exp @ sylc bytes_catAtR (mpbird (sylc seq_dropIndex anrl anrr) anlr)
							anrr)
						(exp @ Lsyl bytes_catL @ Lsyl (bi2i seq_takeAt) @ iand
							(iand (anwl @ Lsyl anl @ Lsyl anl @ sylc seq_bound anll anr) anr) anlr)))))
		(theorem F pub seq_takeDrop ((S N K M V class))
			#"seq_of S N V -> pNat K -> pNat M -> pAdd K M = N -> bytes_cat (seq_take S K) K (seq_drop S K) = S"
			(fresh
				'(exp @ exp @ exp @ Lmpd (!! iald i @ !! iald b @ sylc seq_takeDropAt an3l anllr) @ Lmpd an3l
					@ Lsyl seq_ext @ sylc seq_catSeq
					(Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl seq_takeSeq an3l)
					(Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lsyl seq_dropSeq an3l))))
		(theorem F seq_tailSeq ((G wff) (S N V class) (n #"G -> pNat N") (s #"G -> seq_of S (ms N) V"))
			#"G -> seq_of (seq_drop S (ms mz)) N V"
			'(Lmpd (Dadd11 n) @ Lmpd n @ Lmpd (La1i (pSuccNat pZeroNat)) @ Lsyl seq_dropSeq s))
		(theorem F seq_atIff
			((G wff) (S N V class) (z x b set) (s #"G -> seq_of S N V") (ax #"G -> bytes_at S z x"))
			#"G -> (bytes_at S z b <-> b = x)"
			'(ibid (exp @ Lsyl (bi2i mSetEq) @ Lmpd (anwl ax) (sylc seq_unique (anwl s) anr))
				(exp @ mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)) (anwl ax))))
		(theorem F seq_splitAt
			((G wff) (S N V class) (z x i b set) (n #"G -> pNat N") (s #"G -> seq_of S (ms N) V")
				(ez #"G -> z = mz") (ax #"G -> bytes_at S z x"))
			#"G -> (bytes_at S i b <-> bytes_at (seq_cons x (seq_drop S (ms mz))) i b)"
			(fresh
				'(seq_guardIff (exp @ Lsyl anl @ Lsyl anl @ sylc seq_bound (anwl s) anr)
					(exp @ Lsyl anl @ Lsyl anl @ sylc seq_bound
						(anwl @ sylc seq_consSeq (seq_tailSeq n s) (Lsyl anr (sylc seq_bound s ax))) anr)
					(exp @ Lmpd (Lsyl word_splitNat (Lsyl indNatCv anr)) @ eord
						(exp @ bitr4d
							(bitrd (Lsyl edgeL @ Lsyl (bi1i mSetEq) @ mEqTrd anr (opsSym (anwll ez)))
								(seq_atIff (anwll s) (anwll ax)))
							(sylc seq_consHead (anwll @ seq_tailSeq n s) anr))
						(!! opsElim k @ exp @ bicomd @ bitrd
							(Lmpd anrr @ sylc seq_consTail (anwll @ seq_tailSeq n s) anrl)
							(sylc seq_dropIndex anrl (mEqTrd (Dadd11 (Lsyl indNatCv anrl)) (opsSym anrr))))))))
		(theorem F pub seq_split ((S N V class) (z x set))
			#"pNat N -> seq_of S (ms N) V -> z = mz -> bytes_at S z x -> S = seq_cons x (seq_drop S (ms mz))"
			(fresh
				'(exp @ exp @ exp @ Lmpd (!! iald i @ !! iald b @ seq_splitAt an3l anllr anlr anr) @ Lmpd
					(sylc seq_consSeq (seq_tailSeq an3l anllr) (Lsyl anr (sylc seq_bound anllr anr))) @ Lsyl
					seq_ext anllr)))
		(theorem F seq_addSwap ((G wff) (I J class) (ni #"G -> pNat I") (nj #"G -> pNat J"))
			#"G -> pAdd (ms I) J = pAdd (ms J) I"
			'(mEqTrd (DaddS1 ni nj) @ mEqTrd (Tsuceqd (Daddcom ni nj)) (opsSym (DaddS1 nj ni))))
		(theorem F pub seq_revIndex ((S N class) (i j b set))
			#"finiteNat i -> finiteNat j -> pAdd (ms i) j = N -> (bytes_at (seq_rev S N) i b <-> bytes_at S j b)"
			(fresh
				'(exp @ exp @ bitrd (La1i seq_revAt) @ bitrd
					(Lsyl bian1 @ iand anll (word_ltI (Lsyl indNatCv anlr) anr)) @ seq_onePt
					(exp @ Lsyl (bi1i mSetEq) @ Lmpd (mEqTrd anrr (opsSym (anwl anr))) @ Lmpd
						(anwl @ Lsyl pSuccNat @ Lsyl indNatCv anll) @ sylc word_cancel (Lsyl indNatCv anrl)
						(anwl @ Lsyl indNatCv anlr))
					(exp @ iand (mpbird (Lsyl bFin anr) (anwl anlr))
						(mEqTrd (Lsyl Taddeq2 (Lsyl (bi2i mSetEq) anr)) (anwl anr))) (La1i edgeL))))
		(theorem F seq_revTotal
			((G wff) (S N V class) (i set) (bound b set) (s #"G -> seq_of S N V") (bi #"G -> word_below N i"))
			#"G -> E. b bytes_at (seq_rev S N) i b"
			(fresh
				'(!! opsUse d (Lsyl anr bi) @ Lmpd
					(sylc (!! seq_total b) (anwl s)
						(iand anrl
							(word_ltI (anwl @ word_belowNat bi)
								(mEqTrd (seq_addSwap (Lsyl indNatCv anrl) (anwl @ word_belowNat bi)) anrr))))
					@ !! eximd b @ exp @ mpbird
					(Lmpd (anwl anrr) @ sylc seq_revIndex (anwll @ Lsyl anl bi) (anwl anrl)) anr)))
		(theorem F seq_revBound
			((G wff) (S N V class) (i b set) (s #"G -> seq_of S N V") (at #"G -> bytes_at (seq_rev S N) i b"))
			#"G -> word_below N i /\ b ec. V"
			(fresh
				'(iand (Lsyl anl @ Lsyl (bi1i seq_revAt) at)
					(!! opsUse j (Lsyl anr @ Lsyl (bi1i seq_revAt) at) @ Lsyl anr @ sylc seq_bound (anwl s)
						anrr))))
		(theorem F seq_revUniq
			((G wff) (S N V class) (i b c set) (s #"G -> seq_of S N V")
				(at #"G -> bytes_at (seq_rev S N) i b") (au #"G -> bytes_at (seq_rev S N) i c"))
			#"G -> b =s c"
			(fresh
				'(!! opsUse j (Lsyl anr @ Lsyl (bi1i seq_revAt) at) @ Lmpd
					(mpbid
						(Lmpd (Lsyl anr anrl) @ sylc seq_revIndex
							(Lsyl anl @ Lsyl anl @ Lsyl (bi1i seq_revAt) (anwl at)) (Lsyl anl anrl)) (anwl au))
					@ sylc seq_unique (anwl s) anrr)))
		(theorem F pub seq_revSeq ((S N V class)) #"seq_of S N V -> seq_of (seq_rev S N) N V"
			(fresh
				'(iand
					(iand
						(iand (iand seq_nat (La1i (!! ax_gen t bytes_cleanRel)))
							(!! iald i @ exp @ seq_revTotal anl anr))
						(!! iald i @ !! iald b @ exp @ seq_revBound anl anr))
					(!! iald i @ !! iald b @ !! iald c @ exp @ exp @ seq_revUniq anll anlr anr))))
		(theorem F seq_revRevAt ((G wff) (S N V class) (i b set) (s #"G -> seq_of S N V"))
			#"G -> (bytes_at (seq_rev (seq_rev S N) N) i b <-> bytes_at S i b)"
			(fresh
				'(seq_guardIff (La1i @ Lsyl anl (bi1i seq_revAt))
					(exp @ Lsyl anl @ sylc seq_bound (anwl s) anr)
					(exp @ !! opsUse d (Lsyl anr anr) @ bitrd
						(Lmpd anrr @ sylc seq_revIndex (Lsyl anl anlr) anrl)
						(Lmpd (mEqTrd (seq_addSwap (Lsyl indNatCv anrl) (Lsyl indNatCv @ Lsyl anl anlr)) anrr)
							@ sylc seq_revIndex anrl (Lsyl anl anlr))))))
		(theorem F pub seq_revRev ((S N V class)) #"seq_of S N V -> seq_rev (seq_rev S N) N = S"
			(fresh
				'(Lmpd (!! iald i @ !! iald b @ seq_revRevAt Lid) @ Lmpd Lid @ Lsyl seq_ext
					(Lsyl seq_revSeq seq_revSeq))))
		(theorem F pub seq_repSeq ((N V class) (x set)) #"pNat N -> x ec. V -> seq_of (seq_rep x N) N V"
			(fresh
				'(exp @ iand
					(iand
						(iand (iand anl (La1i (!! ax_gen t bytes_cleanRel)))
							(!! iald i @ exp @ !! put b @ exp @ Lsyl (bi2i seq_repAt) @ iand anrr
								(Lsyl (bi2i mSetEq) anl)))
						(!! iald i @ !! iald b @ exp @ iand (Lsyl anl @ Lsyl (bi1i seq_repAt) anr)
							(sylc ax_8b
								(Lsyl eqcom @ Lsyl (bi1i mSetEq) @ Lsyl anr @ Lsyl (bi1i seq_repAt) anr)
								(anwl anr))))
					(!! iald i @ !! iald b @ !! iald c @ exp @ exp @ Lsyl (bi1i mSetEq) @ mEqTrd
						(Lsyl anr @ Lsyl (bi1i seq_repAt) anlr)
						(opsSym @ Lsyl anr @ Lsyl (bi1i seq_repAt) anr)))))
		(theorem F pub seq_writeIn ((S A W K class) (i j b set))
			#"pNat A -> word_below K j -> pAdd A j = i -> (bytes_at (seq_write S A W K) i b <-> bytes_at W j b)"
			(fresh
				'(exp @ exp @ bitrd (La1i seq_writeAt) @ bitrd
					(Lsyl bior2 @ mpbird (La1i notan2) @ Lsyl absurdr @ put @ exp @ iand
						(mpbird (Lsyl seq_belowCong anl) (Lsyl anlr anr))
						(mEqTrd (Lsyl Taddeq2 (Lsyl (bi2i mSetEq) anl)) (Lsyl anr anr))) @ seq_onePt
					(exp @ Lsyl (bi1i mSetEq) @ Lmpd (mEqTrd (Lsyl anr anr) (opsSym (anwl anr))) @ Lmpd
						(anwl anll) @ sylc word_cancel (word_belowNat (Lsyl anl anr))
						(anwl (word_belowNat anlr)))
					(exp @ iand (mpbird (Lsyl seq_belowCong anr) (anwl anlr))
						(mEqTrd (Lsyl Taddeq2 (Lsyl (bi2i mSetEq) anr)) (anwl anr))) (La1i edgeL))))
		(theorem F pub seq_writeOut ((S A W K class) (i b set))
			#"~ seq_win A K i -> (bytes_at (seq_write S A W K) i b <-> bytes_at S i b)"
			(fresh '(bitrd (La1i seq_writeAt) @ bitrd (Lsyl bior1 @ con3 @ eximi anl) bian1)))
		(theorem F seq_winBelow
			((G wff) (A K M N class) (i j set) (na #"G -> pNat A") (nk #"G -> pNat K") (nm #"G -> pNat M")
				(e #"G -> pAdd (pAdd A K) M = N") (bj #"G -> word_below K j") (eq #"G -> pAdd A j = i"))
			#"G -> word_below N i"
			'(iand (bytes_catFin (sylc pAddNat na (word_belowNat bj)) eq) @ mpbid (Lsyl word_ltCongL eq) @
				Lmpd (bytes_gapCases (sylc pAddNat na nk) nm e) @ eord
				(exp @ mpbid (Lsyl ordLtCongR anr) (anwl @ bytes_shiftLt na (word_belowNat bj) (Lsyl anr bj)))
				(exp @ Lmpd anr @ sylc ordTrans (anwl @ sylc pAddNat na (word_belowNat bj))
					(anwl @ bytes_shiftLt na (word_belowNat bj) (Lsyl anr bj)))))
		(theorem F seq_writeTotal
			((G wff) (S N W K A V class) (i set) (bound b set) (s #"G -> seq_of S N V")
				(w #"G -> seq_of W K V") (na #"G -> pNat A") (bi #"G -> word_below N i"))
			#"G -> E. b bytes_at (seq_write S A W K) i b"
			(fresh
				'(casesd
					(!! opsElim j @ exp @ Lmpd (sylc (!! seq_total b) (anwl w) anrl) @ !! eximd b @ exp @
						mpbird (Lmpd (anwl anrr) @ sylc seq_writeIn (anwll na) (anwl anrl)) anr)
					(exp @ Lmpd (sylc (!! seq_total b) (anwl s) (anwl bi)) @ !! eximd b @ exp @ mpbird
						(Lsyl seq_writeOut anlr) anr))))
		(theorem F seq_writeBound
			((G wff) (S N W K A M V class) (i b set) (s #"G -> seq_of S N V") (w #"G -> seq_of W K V")
				(na #"G -> pNat A") (nm #"G -> pNat M") (e #"G -> pAdd (pAdd A K) M = N")
				(at #"G -> bytes_at (seq_write S A W K) i b"))
			#"G -> word_below N i /\ b ec. V"
			(fresh
				'(casesd
					(!! opsElim j @ exp @ iand
						(seq_winBelow (anwl na) (anwl @ Lsyl seq_nat w) (anwl nm) (anwl e) anrl anrr)
						(Lsyl anr @ sylc seq_bound (anwl w) @ mpbid
							(Lmpd anrr @ sylc seq_writeIn (anwl na) anrl) (anwl at)))
					(exp @ sylc seq_bound (anwl s) @ mpbid (Lsyl seq_writeOut anr) (anwl at)))))
		(theorem F seq_writeUniq
			((G wff) (S N W K A V class) (i b c set) (s #"G -> seq_of S N V") (w #"G -> seq_of W K V")
				(na #"G -> pNat A") (at #"G -> bytes_at (seq_write S A W K) i b")
				(au #"G -> bytes_at (seq_write S A W K) i c"))
			#"G -> b =s c"
			(fresh
				'(casesd
					(!! opsElim j @ exp @ Lmpd (mpbid (Lmpd anrr @ sylc seq_writeIn (anwl na) anrl) (anwl au))
						@ sylc seq_unique (anwl w)
						(mpbid (Lmpd anrr @ sylc seq_writeIn (anwl na) anrl) (anwl at)))
					(exp @ Lmpd (mpbid (Lsyl seq_writeOut anr) (anwl au)) @ sylc seq_unique (anwl s)
						(mpbid (Lsyl seq_writeOut anr) (anwl at))))))
		(theorem F pub seq_writeSeq ((S N W K A M V class))
			#"seq_of S N V -> seq_of W K V -> pNat A -> pNat M -> pAdd (pAdd A K) M = N -> seq_of (seq_write S A W K) N V"
			(fresh
				'(exp @ exp @ exp @ exp @ iand
					(iand
						(iand (iand (Lsyl seq_nat an4l) (La1i (!! ax_gen t bytes_cleanRel)))
							(!! iald i @ exp @ seq_writeTotal (anwl an4l) (anwl an3lr) (anwl anllr) anr))
						(!! iald i @ !! iald b @ exp @ seq_writeBound (anwl an4l) (anwl an3lr) (anwl anllr)
							(anwl anlr) (anwl anr) anr))
					(!! iald i @ !! iald b @ !! iald c @ exp @ exp @ seq_writeUniq (anwll an4l) (anwll an3lr)
						(anwll anllr) anlr anr))))
		(theorem F seq_writeSliceAt
			((G wff) (S W K A V class) (i b set) (w #"G -> seq_of W K V") (na #"G -> pNat A"))
			#"G -> (bytes_at (bytes_slice (seq_write S A W K) A K) i b <-> bytes_at W i b)"
			(fresh
				'(seq_guardIff (La1i @ Lsyl anl (bi1i bytes_sliceAt))
					(exp @ Lsyl anl @ sylc seq_bound (anwl w) anr)
					(exp @ bitrd (La1i bytes_sliceAt) @ bitrd (Lsyl bian1 anr) @ !! opsUseNat k
						(sylc pAddNat (anwl na) (word_belowNat anr)) @ seq_eqPt (opsSym anrr)
						(exp @ bitrd (Lsyl edgeL anr)
							(anwl @ Lmpd (opsSym anrr) @ sylc seq_writeIn (anwll na) anlr))))))
		(theorem F pub seq_writeSlice ((S N W K A M V class))
			#"seq_of S N V -> seq_of W K V -> pNat A -> pNat M -> pAdd (pAdd A K) M = N -> bytes_slice (seq_write S A W K) A K = W"
			(fresh
				'(exp @ exp @ exp @ exp @ Lmpd (!! iald i @ !! iald b @ seq_writeSliceAt an3lr anllr) @ Lmpd
					an3lr @ Lsyl seq_ext @ Lmpd
					(bytes_gapCases (sylc pAddNat anllr (Lsyl seq_nat an3lr)) anlr anr) @ Lmpd
					(Lsyl seq_nat an3lr) @ Lmpd anllr @ Lsyl seq_sliceSeq @ Lmpd anr @ Lmpd anlr @ Lmpd anllr
					@ sylc seq_writeSeq an4l an3lr)))
		(theorem F seq_writeSelfAt ((G wff) (S K A class) (i b set) (na #"G -> pNat A"))
			#"G -> (bytes_at (seq_write S A (bytes_slice S A K) K) i b <-> bytes_at S i b)"
			(fresh
				'(casesd
					(!! opsElim j @ exp @ bitrd (Lmpd anrr @ sylc seq_writeIn (anwl na) anrl) @ bitrd
						(La1i bytes_sliceAt) @ bitrd (Lsyl bian1 anrl) @ seq_eqPt anrr (La1i edgeL))
					(exp @ Lsyl seq_writeOut anr))))
		(theorem F pub seq_writeSelf ((S N K A M V class))
			#"seq_of S N V -> pNat A -> pNat K -> pNat M -> pAdd (pAdd A K) M = N -> seq_write S A (bytes_slice S A K) K = S"
			(fresh
				'(exp @ exp @ exp @ exp @ Lmpd (!! iald i @ !! iald b @ seq_writeSelfAt an3lr) @ Lmpd an4l @
					Lsyl seq_ext @ Lmpd anr @ Lmpd anlr @ Lmpd an3lr @ sylc seq_writeSeq an4l @ Lmpd
					(bytes_gapCases (sylc pAddNat an3lr anllr) anlr anr) @ Lmpd anllr @ Lmpd an3lr @ Lsyl
					seq_sliceSeq an4l)))
		(def F local seq_indQ ((bound s set) (V class) (P (wff s)) (dummy n set)) class
			#"{n | finiteNat n /\ A. s (seq_of s n V -> P)}")
		(theorem F seq_indAt ((bound s set) (V class) (P (wff s)) (m set))
			#"m ec. seq_indQ s V P <-> finiteNat m /\ A. s (seq_of s m V -> P)"
			(fresh '(mBeta @ aneqd bFin @ aleqd @ imeq1d @ Lsyl seq_lenCong (bi2i mSetEq))))
		(theorem F seq_indBase
			((bound s set) (V class) (P (wff s)) (p0 wff) (z set) (h0 #"s = bytes_empty -> (P <-> p0)")
				(b #"p0"))
			#"zEmpty z -> A. s (seq_of s z V -> P)"
			(fresh
				'(!! iald s @ exp @ mpbird
					(Lsyl h0 @ Lmpd
						(!! iald i @ !! iald b @ ibid
							(exp @ sylc absurd (La1i bytes_noZeroIndex)
								(mpbid (aneq2d @ Lsyl ordLtCongR @ Lsyl mZeroBridge anll) (Lsyl anl @ sylc seq_bound anlr anr)))
							(La1i @ absurd bytes_emptyAt)) @ Lmpd (La1i (! seq_emptySeq V)) @ Lsyl seq_ext anr)
					(La1i b))))
		(theorem F seq_exAll ((bound t x set) (A1 A2 C (wff t x)) (P wff))
			#"A. t A. x (A1 -> A2 -> C) -> E. t E. x ((A1 /\ A2) /\ (C -> P)) -> P"
			'(syl6 (!! eex t @ !! eex x Lid) @ Lsyl exim @ alimi @ Lsyl exim @ alimi @ exp @ Lmpd
				(Lmpd (Lsyl anlr anr) (Lmpd (Lsyl anll anr) anl)) (Lsyl anr anr)))
		(theorem F seq_indSplit ((bound t x set) (V class) (s n m set))
			#"finiteNat n -> seq_of s m V -> zSucc n m -> E. t E. x ((seq_of t n V /\ x ec. V) /\ s = seq_cons x t)"
			(fresh
				'(exp @ exp @ !! opsUseZero e @ Lmpd
					(Lsyl (!! seq_materialize t)
						(seq_tailSeq (anwl @ Lsyl indNatCv anll)
							(anwl @ mpbid (Lsyl seq_lenCong (Lsyl mSuccBridge anr)) anlr))) @ !! eximd t @ exp
					@ Lmpd
					(anwl @ sylc (!! seq_total x)
						(anwl @ mpbid (Lsyl seq_lenCong (Lsyl mSuccBridge anr)) anlr)
						(lit_belowRep (La1i pZeroNat)
							(word_ltI (anwl @ Lsyl indNatCv anll) (Dadd11 (anwl @ Lsyl indNatCv anll)))
							(Lsyl mZeroBridge anr))) @ !! eximd x @ exp @ iand
					(iand
						(mpbird (Lsyl seq_ofCong anlr)
							(seq_tailSeq (anw3l @ Lsyl indNatCv anll)
								(anw3l @ mpbid (Lsyl seq_lenCong (Lsyl mSuccBridge anr)) anlr)))
						(Lsyl anr @ sylc seq_bound
							(anw3l @ mpbid (Lsyl seq_lenCong (Lsyl mSuccBridge anr)) anlr) anr))
					(mEqTrd
						(Lmpd anr @ Lmpd (Lsyl mZeroBridge anllr) @ sylc seq_split
							(anw3l @ Lsyl indNatCv anll)
							(anw3l @ mpbid (Lsyl seq_lenCong (Lsyl mSuccBridge anr)) anlr))
						(Lsyl seq_consCong (opsSym anlr))))))
		(theorem F seq_indStepW
			((bound s t x set) (V class) (P (wff s)) (pc (wff t x)) (n m set)
				(hc #"s = seq_cons x t -> (P <-> pc)"))
			#"finiteNat n -> A. t A. x (seq_of t n V -> x ec. V -> pc) -> zSucc n m -> A. s (seq_of s m V -> P)"
			'(exp @ exp @ !! iald s @ exp @ Lmpd
				(Lsyl (!! eximi t @ !! eximi x @ anim2 (bi2d hc)) @ Lmpd anlr @ sylc seq_indSplit an3l anr) @
				Lsyl seq_exAll anllr))
		(theorem F seq_indW
			((bound s t x n set) (V class) (P (wff s)) (pt (wff t)) (pc (wff t x)) (ht #"s = t -> (P <-> pt)")
				(st #"seq_of t n V -> x ec. V -> pt -> pc"))
			#"A. s (seq_of s n V -> P) -> A. t A. x (seq_of t n V -> x ec. V -> pc)"
			'(!! iald t @ !! iald x @ exp @ exp @ Lmpd
				(Lmpd anlr @ Lsyl
					(!! get s @ bi1d @ imeqd (Lsyl seq_ofCong (bi2i mSetEq)) (Lsyl ht (bi2i mSetEq))) anll) @
				sylc st anlr anr))
		(theorem F seq_indFinish
			((bound s set) (V U N class) (P (wff s)) (pu wff) (k set) (hu #"s = U -> (P <-> pu)"))
			#"seq_of U N V -> k = N -> A. s (seq_of s k V -> P) -> pu"
			'(exp @ exp @ Lmpd
				(anwl @ Lmpd (Lsyl seq_materialize anl) @ !! eximd s @ exp @ iand anr
					(mpbird (Lsyl seq_ofCong anr) (mpbird (Lsyl seq_lenCong (anwl anr)) (anwl anl)))) @ Lsyl
				(syl6 (!! eex s Lid) (Lsyl exim @ alimi @ exp @ mpbid (Lsyl hu anrl) (Lmpd anrr anl))) anr))
		(theorem F pub seq_induction
			((bound s t x n set) (V U N class) (P (wff s)) (p0 pu wff) (pt (wff t)) (pc (wff t x))
				(h0 #"s = bytes_empty -> (P <-> p0)") (hu #"s = U -> (P <-> pu)") (ht #"s = t -> (P <-> pt)")
				(hc #"s = seq_cons x t -> (P <-> pc)") (b #"p0") (st #"seq_of t n V -> x ec. V -> pt -> pc"))
			#"seq_of U N V -> pu"
			(fresh
				'(!! opsUseNat k seq_nat @ Lmpd
					(Lsyl anr @ Lsyl (bi1i seq_indAt) @ sylc finiteInduction
						(La1i @ iani
							(!! ax_gen z @ Lsyl (bi2i seq_indAt) @ iand finiteZero (seq_indBase h0 b))
							(!! ax_gen n @ !! ax_gen m @ exp @ Lsyl (bi2i seq_indAt) @ iand
								(sylc finiteStep (Lsyl anl @ Lsyl (bi1i seq_indAt) anl) anr)
								(Lmpd anr @ Lmpd (Lsyl (seq_indW ht st) @ Lsyl anr @ Lsyl (bi1i seq_indAt) anl) @ Lsyl (seq_indStepW hc) @ Lsyl anl @ Lsyl (bi1i seq_indAt) anl)))
						anrl) @ Lmpd anrr @ Lsyl (seq_indFinish hu) anl)))
		(theorem F seq_oneCong ((X Y class)) #"X = Y -> bytes_one X = bytes_one Y"
			(fresh '(mAbsCond @ exeqd @ exeqd @ aneq2d @ aneq2d Teqeq2)))
		(theorem F pub seq_consCongX ((X Y S class)) #"X = Y -> seq_cons X S = seq_cons Y S"
			(fresh '(mAbsCond @ exeqd @ exeqd @ aneq2d @ oreq1d @ Lsyl seq_edgeCong seq_oneCong)))
		(theorem F pub seq_consInjX ((S N V T M W class) (x y set))
			#"seq_of S N V -> seq_of T M W -> seq_cons x S = seq_cons y T -> x = y"
			(fresh
				'(exp @ exp @ !! opsUseZero z @ Lmpd (Lsyl mZeroBridge anr) @ exp @ mpbid
					(sylc seq_consHead an3lr anr) @ mpbid (Lsyl seq_edgeCong anllr) @ mpbird
					(sylc seq_consHead an4l anr) (La1i mEqId))))
		(theorem F seq_consInjAt
			((G wff) (S N V T M W class) (x y k v set) (s #"G -> seq_of S N V") (t #"G -> seq_of T M W")
				(e #"G -> seq_cons x S = seq_cons y T"))
			#"G -> (bytes_at S k v <-> bytes_at T k v)"
			(fresh
				'(seq_guardIff (exp @ Lsyl anl @ Lsyl anl @ sylc seq_bound (anwl s) anr)
					(exp @ Lsyl anl @ Lsyl anl @ sylc seq_bound (anwl t) anr)
					(exp @ !! opsUseNat i (Lsyl pSuccNat @ Lsyl indNatCv anr) @ bitr3d
						(Lmpd anrr @ sylc seq_consTail (anwll s) anlr) @ bitrd (Lsyl seq_edgeCong @ anwll e)
						(Lmpd anrr @ sylc seq_consTail (anwll t) anlr)))))
		(theorem F pub seq_consInjS ((S N V T M W class) (x y set))
			#"seq_of S N V -> seq_of T M W -> seq_cons x S = seq_cons y T -> S = T"
			(fresh
				'(exp @ exp @ Lmpd (!! iald i @ !! iald b @ seq_consInjAt anll anlr anr) @ Lmpd anlr @ Lsyl
					seq_ext anll)))))
