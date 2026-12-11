# Transpiled once from R1.2.1/bytes/boundary.mm1 at b4bcc39179ce; this is the source
(define-library (R1.2.1 bytes boundary)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R1.2.1 bytes closure) F) R1.2.1/bytes/closure:)
		(prefix (only (R1.2.1 sets sets) F) R1.2.1/sets/sets:))
	(export F)
	(begin
		(define F (unit "R1.2.1/bytes/boundary"))
		(import-unit F R1.2.1/bytes/closure:F)
		(import-unit F R1.2.1/sets/sets:F)
		(theorem F pub bytes_catLeftAt ((A N B M class) (bound i b set))
			#"bytes_seq B M -> word_below N i -> (bytes_at (bytes_cat A N B) i b <-> bytes_at A i b)"
			'(exp @ ibid (exp @ bytes_catLeftOnly anll anlr anr) (La1i bytes_catL)))
		(theorem F pub bytes_catRightAt ((A N B M class) (bound i j b set))
			#"bytes_seq A N -> bytes_seq B M -> finiteNat j -> pAdd N j = i -> (bytes_at (bytes_cat A N B) i b <-> bytes_at B j b)"
			'(exp @ exp @ exp @ ibid
				(exp @ bytes_catRightOnly (anwl an3l) (anwl anllr) (anwl (Lsyl indNatCv anlr)) anlr anr)
				(exp @ sylc (!! bytes_catR j) anr anlr)))
		(theorem F pub bytes_seqEnd ((A N class) (bound i b set))
			#"bytes_seq A N -> i = N -> ~ bytes_at A i b"
			'(exp @ mtd (Lsyl ordIrrefl (Lsyl bytes_nat anl)) @ exp @ mpbid (Lsyl word_ltCongL anlr)
				(Lsyl anr (Lsyl anl (sylc (!! bytes_bound i b) anll anr)))))
		(theorem F pub bytes_endSlice ((A N class)) #"bytes_seq A N -> bytes_slice A N mz = bytes_empty"
			(fresh
				'(Lmpd
					(!! iald i @ !! iald b @ ibid
						(exp @ sylc absurd (La1i bytes_noZeroIndex)
							(Lsyl anl (Lsyl (bi1i (!! bytes_sliceAt j)) anr))) (La1i (absurd bytes_emptyAt)))
					@ Lmpd (La1i bytes_emptySeq) @ Lsyl (!! bytes_ext i b) @ Lmpd
					(orld (Dadd02 (Lsyl bytes_nat Lid))) @ Lmpd (La1i pZeroNat) @ sylc bytes_sliceSeq Lid
					(Lsyl bytes_nat Lid))))
		(theorem F bytes_catEmptyLA
			((bound i b set) (G (wff i b)) (B M class) (s #"G -> bytes_seq B M")
				(at #"G -> bytes_at (bytes_cat bytes_empty mz B) i b"))
			#"G -> bytes_at B i b"
			(fresh
				'(!! bytes_catCases j at (sylc absurd (La1i bytes_emptyAt) anr)
					(mpbid
						(Lsyl edgeL @ Lsyl (bi1i mSetEq) @ mEqTrd
							(opsSym
								(Dadd01 (word_belowNat (Lsyl anl (sylc (!! bytes_bound j b) (anwl s) anrl)))))
							anrr) anrl))))
		(theorem F bytes_catAtR ((A N B class) (i j b set))
			#"bytes_at B j b -> pAdd N j = i -> bytes_at (bytes_cat A N B) i b"
			(fresh
				'(exp @ Lsyl (bi2i (!! bytes_catAt k)) @ orrd @ !! put k @ exp @ iand
					(mpbird (Lsyl edgeL anl) anrl) (mEqTrd (Lsyl Taddeq2 (Lsyl (bi2i mSetEq) anl)) anrr))))
		(theorem F pub bytes_catEmptyL ((B M class)) #"bytes_seq B M -> bytes_cat bytes_empty mz B = B"
			(fresh
				'(Lmpd
					(!! iald i @ !! iald b @ ibid (exp @ bytes_catEmptyLA anl anr)
						(exp @ sylc bytes_catAtR anr
							(Dadd01 (word_belowNat (Lsyl anl (sylc (!! bytes_bound i b) anl anr)))))) @ Lmpd
					Lid @ Lsyl (!! bytes_ext i b) (sylc bytes_catSeq (La1i bytes_emptySeq) Lid))))
		(theorem F pub bytes_catEmptyR ((A N class)) #"bytes_seq A N -> bytes_cat A N bytes_empty = A"
			(fresh
				'(Lmpd
					(!! iald i @ !! iald b @ ibid
						(exp @ !! bytes_catCases j anr anr (sylc absurd (La1i bytes_emptyAt) anrl))
						(La1i bytes_catL)) @ Lmpd Lid @ Lsyl (!! bytes_ext i b)
					(sylc bytes_catSeq Lid (La1i bytes_emptySeq)))))))
