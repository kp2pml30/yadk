# Transpiled from R2.4.1/host/delivery.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.4.1 host delivery)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.4.1 host admit) F) R2.4.1/host/admit:)
		(prefix (only (hello R1.2.1 sets sets) F) R1.2.1/sets/sets:))
	(export F)
	(begin
		(define F (unit "R2.4.1/host/delivery.mm1"))
		(import-unit F R2.4.1/host/admit:F)
		(import-unit F R1.2.1/sets/sets:F)
		(theorem F pub sys_atEq ((A B class) (i b set)) #"A = B -> (bytes_at A i b <-> bytes_at B i b)"
			(fresh '(!! exeqd t @ aneq2d (!! eal t))))
		(theorem F sys_seqEq ((A B N class)) #"A = B -> (bytes_seq A N <-> bytes_seq B N)"
			(fresh
				'(aneqd
					(aneqd
						(aneqd (aneq2d (!! aleqd t @ imeq1d (!! eal t)))
							(!! aleqd i @ imeq2d @ !! exeqd b sys_atEq))
						(!! aleqd i @ !! aleqd b @ imeq1d sys_atEq))
					(!! aleqd i @ !! aleqd b @ !! aleqd c @ imeqd sys_atEq (imeq1d sys_atEq)))))
		(theorem F sys_sliceLimit ((N R class)) #"sys_count N R -> (pAdd mz R = N \/ paLT (pAdd mz R) N)"
			'(mpbird (oreqd (Teqeq1d (Dadd01 anll)) (Lsyl word_ltCongL (Dadd01 anll))) anr))
		(theorem F pub sys_prefixSeq ((B N R class))
			#"bytes_seq B N -> sys_count N R -> bytes_seq (bytes_slice B mz R) R"
			'(exp @ Lmpd (Lsyl sys_sliceLimit anr)
				(Lmpd (Lsyl anll anr) (sylc bytes_sliceSeq anl (La1i pZeroNat)))))
		(theorem F pub sys_prefixAt ((B R class) (i b set))
			#"bytes_at (bytes_slice B mz R) i b <-> word_below R i /\ bytes_at B i b"
			(fresh
				'(ibii
					(iand (Lsyl anl (bi1i (!! bytes_sliceAt j)))
						(!! opsUse j (Lsyl anr (bi1i (!! bytes_sliceAt j))) @ mpbid
							(Lsyl edgeL
								(Lsyl (bi1i mSetEq) (mEqTrd (opsSym anrl) (Dadd01 (word_belowNat (anwl (Lsyl anl (bi1i (!! bytes_sliceAt k)))))))))
							anrr))
					(Lsyl (bi2i (!! bytes_sliceAt j)) @ iand anl @ !! put j @ exp @ iand
						(mEqTrd (Dadd01 (word_belowNat anrl)) (opsSym (Lsyl (bi2i mSetEq) anl)))
						(mpbird (Lsyl edgeL anl) anrr)))))
		(theorem F pub sys_resultNat ((B N R D class)) #"sys_response B N R D -> pNat R"
			'(Lsyl (eor an3l an3l) anr))
		(theorem F pub sys_deliverySeq ((B N R D class))
			#"sys_response B N R D -> (bytes_seq D R \/ bytes_seq D mz)"
			'(Lmpd anr @ eord
				(exp @ orld @ mpbird (Lsyl sys_seqEq anrr) (sylc sys_prefixSeq (Lsyl anll anl) anrl))
				(exp @ orrd @ mpbird (Lsyl sys_seqEq anrr) (La1i bytes_emptySeq))))
		(theorem F pub sys_deliverySet ((B N R D class) (bound d set)) #"sys_response B N R D -> E. d d = D"
			'(Lsyl (eor (!! bytes_materialize d) (!! bytes_materialize d)) sys_deliverySeq))
		(theorem F pub sys_deliveredAt ((B N R D class) (i b set))
			#"sys_response B N R D -> bytes_at D i b -> bytes_at B i b"
			'(exp @ Lmpd (Lsyl anr anl) @ eord
				(exp @ Lsyl anr (Lsyl (bi1i sys_prefixAt) (mpbid (Lsyl sys_atEq anrr) anlr)))
				(exp @ sylc absurd (La1i bytes_emptyAt) (mpbid (Lsyl sys_atEq anrr) anlr))))
		(theorem F pub sys_sameByte ((B N R D class) (bound i b c set))
			#"sys_response B N R D -> bytes_at D i b -> bytes_at B i c -> b =s c"
			'(exp @ exp @ Lmpd anr
				(sylc (!! bytes_unique i b c) (Lsyl anll anll) (sylc sys_deliveredAt anll anlr))))))
