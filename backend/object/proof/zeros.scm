# Windows of the arena that are all 0
(define-library (backend object proof zeros)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-lt bkM-mul)
		(backend object proof tac)
		(prefix (only (backend object proof heapset) F) backend/object/proof/heapset:)
		(prefix (only (backend object proof moves) F) backend/object/proof/moves:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/zeros"))
		(import-unit F backend/object/proof/heapset:F)
		(import-unit F backend/object/proof/moves:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		# --The octets of the number 0
		(theorem F obl_zeroBelow ((K class) (r set)) #"pNat r /\ paLT r K -> paLT mz K" (proof (by lia :cert ((0 1)))))
		(theorem F obl_divPos ((X K Q class) (bound r set)) #"word_div X K Q -> paLT mz K"
			'(!! eex r (Lsyl obl_zeroBelow (iand (Lsyl indNatCv anll) anlr))))
		(theorem F obl_divZero ((X K class) (bound r set)) #"(pNat K /\ paLT mz K) /\ X = mz -> word_div X K mz"
			`(!! xPut r ,(num 0) (iand
				(iand (Lsyl powFin (mpbird (Lsyl congr_pNat anr) (La1i pZeroNat))) (mpbird (Lsyl word_ltCongL anr) (Lsyl anr anll)))
				(mEqTrd (sylc pAddEq (Dmul01 (Lsyl anl anll)) anr) (mEqTrd (Dadd02 (La1i pZeroNat)) (opsSym anlr))))))
		(theorem F obl_octetZero ((x b set) (bound i w set)) #"word_octet x i b -> x = mz -> b = mz"
			`(exp (Lmpd (Lsyl (!! abpD_octDiv i w) anl) (!! opsElim w (exp
				(word_uniqueD (La1i word_mod8Nat) (Lsyl indNatCv (Lsyl anl (Lsyl (!! xOctetBelow i) anll))) (La1i pZeroNat)
					(mpbid (Lsyl word_remCongT (!! word_quoUniqueD r s (La1i word_powNat) (Lsyl indNatCv anrl) (La1i pZeroNat) (Lsyl anl anrr)
						(Lsyl (!! obl_divZero r) (iand (iand (La1i word_powNat) (Lsyl (!! obl_divPos r) (Lsyl anl anrr))) anlr)))) (Lsyl anr anrr))
					(La1i (gWrap mEqId (ax_mp tru (mEqTrd (Lsyl Taddeq1 (Dmul01 (La1i word_mod8Nat))) (Dadd02 (La1i pZeroNat)))) ,(bkM-lt 0 256) pZeroNat))))))))
		(theorem F obl_leZero ((K class)) #"T. -> mem_raw_le K mz = seq_rep mz K"
			`(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ ibid
				(exp (iand anrl (Lsyl (!! eex x (sylc (!! obl_octetZero i w) anr anl)) anrr)))
				(exp (iand anrl (!! xPut x ,(num 0) (iand anr
					(Lmpd (Lsyl (!! xOctet i c) (iand (Lsyl powFin (mpbird (Lsyl congr_pNat anr) (La1i pZeroNat))) (Lsyl anl (Lsyl anrl anl))))
						(!! opsElim c (exp (mpbid (word_octetCong (La1i eqid) (La1i eqid) (Lsyl (bi1i mSetEq)
							(mEqTrd (sylc (!! obl_octetZero i w) anr anlr) (opsSym (Lsyl anrr anll))))) anr))))))))))

		# --Windows
		(theorem F obl_repSlice ((P K B class)) #"(pNat P /\ (pNat K /\ pNat B)) /\ ~ paLT B (pAdd P K) -> bytes_slice (seq_rep mz B) P K = seq_rep mz K"
			`(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt q))) @ bitrd
				(seq_guardIff (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt q))) (La1i @ Lsyl anl (bi1i seq_repAt)) (exp
					(!! opsUseNat j (sylc pAddNat (Lsyl anl anll) (word_belowNat anr))
						(bitrd (abp_ix anlr (opsSym anrr)) @ bitrd (La1i seq_repAt) @ bitrd
							(aneq1d (ibid (exp (Lsyl anlr anl)) (exp (iand (Lsyl anl anlr)
								,(mps 'obl_belowUp '(Lsyl anll anl) '(iand (word_belowNat anr) (Lsyl anr anr))
									'(iand (Lsyl indNatCv (Lsyl anl anlr)) (opsSym (Lsyl anr anlr))))))))
							(La1i (bicom seq_repAt))))))
				(La1i seq_repAt)))
		(theorem F obl_repC ((X Y N class)) #"X = Y -> seq_rep X N = seq_rep Y N"
			'(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ aneq2d @ ibid (exp @ mEqTrd anr anl) (exp @ mEqTrd anr (opsSym anl))))
		(theorem F obl_repOct ((N class) (bound z set)) #"pNat N -> bytes_seq (seq_rep mz N) N"
			`(Lsyl (bi2i seq_bytes) (!! opsUse z (La1i emptySet) (mpbid (Lsyl seq_ofCong (Lsyl obl_repC (Lsyl mZeroBridge anr)))
				(sylc seq_repSeq anl (Lsyl (bi2i seq_octetsAt) (iand (Lsyl finiteZero anr)
					(mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge anr)) (La1i ,(bkM-lt 0 256))))))))))
		(theorem F pub obl_spaceIn ((W P N J K class)) #"obl_space W P N -> (pNat J /\ pNat K) /\ ~ paLT N (pAdd J K) -> obl_space W (pAdd P J) K"
			(let* ((nats '(Lsyl anl anl)) (in '(iand (Lsyl anl anlr) (iand (Lsyl anr anlr) anr)))
					(zero `(mEqTrd (opsSym (Lsyl obl_sliceSlice (iand (iand (iand (Lsyl anl ,nats) (Lsyl anl anrl)) (iand (Lsyl anr anrl) (Lsyl anr ,nats))) anrr)))
						(mEqTrd (Lsyl congr_bytes_slice (iand (Lsyl anr anlr) (iand ,same ,same)))
							(Lsyl obl_repSlice (iand (iand (Lsyl anl anrl) (iand (Lsyl anr anrl) (Lsyl anr ,nats))) anrr))))))
				`(exp (iand (iand (sylc pAddNat (Lsyl anl ,nats) (Lsyl anl anrl)) (Lsyl anr anrl))
					(iand (mpbird (Lsyl congr_bytes_seq (iand ,zero ,same)) (Lsyl (!! obl_repOct z) (Lsyl anr anrl))) ,zero)))))
		(theorem F pub obl_spaceLoad ((W Q class)) #"obl_space W Q u8 -> mem_raw_loadRel W Q u8 mz"
			`(iand (iand (orrd ,same) anrl) (iand
				(mpbird (Lsyl congr_yb_bits (iand (La1i ,(bkM-mul 8 8)) ,same)) (La1i obl_zeroBits))
				(mEqTrd anrr (opsSym (Lsyl obl_leZero (La1i tru)))))))))
