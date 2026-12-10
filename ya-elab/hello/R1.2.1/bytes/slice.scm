# Transpiled from R1.2.1/bytes/slice.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.2.1 bytes slice)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.2.1 bytes empty) F) R1.2.1/bytes/empty:))
	(export F)
	(begin
		(define F (unit "R1.2.1/bytes/slice.mm1"))
		(import-unit F R1.2.1/bytes/empty:F)
		(theorem F pub bytes_sliceIndex ((A S K class) (i b set) (bound j set))
			#"pAdd S i = j -> (bytes_at (bytes_slice A S K) i b <-> word_below K i /\ bytes_at A j b)"
			(fresh
				'(syl5bb (!! bytes_sliceAt h) @ aneq2d @ ibid
					(!! opsElim h @ exp @ mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) (mEqTrd (opsSym anrl) anl)))
						anrr)
					(exp @ !! put h @ exp @ iand (mEqTrd anrl (opsSym (Lsyl (bi2i mSetEq) anl)))
						(mpbird (Lsyl edgeL anl) anrr)))))
		(theorem F bytes_shiftLt
			((G wff) (S I K class) (s #"G -> pNat S") (i #"G -> pNat I") (lt #"G -> paLT I K"))
			#"G -> paLT (pAdd S I) (pAdd S K)"
			(fresh
				'(!! opsUse d lt @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
					(Lsyl Taddeq1 (opsSym (DaddS2 (anwl s) (anwl i)))) @ mEqTrd
					(Daddass (anwl s) (Lsyl pSuccNat (anwl i)) (Lsyl indNatCv anrl)) (Lsyl Taddeq2 anrr))))
		(theorem F bytes_sliceBelow
			((G wff) (S K N class) (i j set) (s #"G -> pNat S") (n #"G -> word_below K i")
				(e #"G -> j = pAdd S i") (f #"G -> finiteNat j")
				(lim #"G -> (pAdd S K = N \/ paLT (pAdd S K) N)"))
			#"G -> word_below N j"
			'(iand f @ Lmpd lim @ eord
				(exp @ mpbid (Lsyl ordLtCongR anr) @ mpbird (Lsyl word_ltCongL (anwl e)) @ bytes_shiftLt
					(anwl s) (word_belowNat (anwl n)) (anwl (Lsyl anr n)))
				(exp @ Lmpd anr @ sylc ordTrans (anwl (Lsyl indNatCv f)) @ mpbird (Lsyl word_ltCongL (anwl e))
					@ bytes_shiftLt (anwl s) (word_belowNat (anwl n)) (anwl (Lsyl anr n)))))
		(theorem F bytes_sliceTotal
			((G wff) (A N S K class) (i set) (bound b set) (seq #"G -> bytes_seq A N") (s #"G -> pNat S")
				(lim #"G -> (pAdd S K = N \/ paLT (pAdd S K) N)") (bi #"G -> word_below K i"))
			#"G -> E. b bytes_at (bytes_slice A S K) i b"
			(fresh
				'(!! opsUseNat j (sylc pAddNat s (word_belowNat bi)) @ Lmpd
					(sylc (!! bytes_total j b) (anwl seq)
						(bytes_sliceBelow (anwl s) (anwl bi) anrr anrl (anwl lim))) @ !! eximd b @ exp @
					mpbird (Lsyl bytes_sliceIndex (opsSym (anwl anrr))) (iand (anwll bi) anr))))
		(theorem F bytes_sliceBound
			((bound b set) (G (wff b)) (A N S K class) (i set) (seq #"G -> bytes_seq A N")
				(at #"G -> bytes_at (bytes_slice A S K) i b"))
			#"G -> word_below K i /\ word_below word_mod8 b"
			(fresh
				'(!! opsUse j (Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt j)) at)) @ iand
					(anwl (Lsyl anl (Lsyl (bi1i (!! bytes_sliceAt j)) at)))
					(Lsyl anr (sylc (!! bytes_bound j b) (anwl seq) anrr)))))
		(theorem F bytes_sliceUniq
			((bound b c set) (G (wff b c)) (A N S K class) (i set) (seq #"G -> bytes_seq A N")
				(at #"G -> bytes_at (bytes_slice A S K) i b") (au #"G -> bytes_at (bytes_slice A S K) i c"))
			#"G -> b =s c"
			(fresh
				'(!! opsUse j (Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt j)) at)) @ Lmpd
					(Lsyl anr (mpbid (Lsyl bytes_sliceIndex anrl) (anwl au))) @ sylc (!! bytes_unique j b c)
					(anwl seq) anrr)))
		(theorem F pub bytes_sliceSeq ((A N S K class))
			#"bytes_seq A N -> pNat S -> pNat K -> (pAdd S K = N \/ paLT (pAdd S K) N) -> bytes_seq (bytes_slice A S K) K"
			(fresh
				'(exp @ exp @ exp @ iand
					(iand
						(iand (iand anlr (La1i (!! ax_gen t bytes_cleanRel)))
							(!! iald i @ exp @ !! bytes_sliceTotal b (anwl an3l) (anwl anllr) (anwl anr) anr))
						(!! iald i @ !! iald b @ exp @ bytes_sliceBound (anwl an3l) anr))
					(!! iald i @ !! iald b @ !! iald c @ exp @ exp @ bytes_sliceUniq (anwll an3l) anlr anr))))))
