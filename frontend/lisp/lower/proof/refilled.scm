# The buffer of the runtime after a read
(define-library (frontend lisp lower proof refilled)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof flush) F) frontend/lisp/lower/proof/flush:)
		(prefix (only (frontend lisp lower proof fails) F) frontend/lisp/lower/proof/fails:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/refilled"))
		(import-unit F frontend/lisp/lower/proof/flush:F)
		(import-unit F frontend/lisp/lower/proof/fails:F)
		(define V 'xSetS)

		(theorem F lzRefillSum ((N class)) #"pNat N -> pAdd mz N = N /\ pAdd N mz = N" (proof (by lia)))
		(theorem F lzRefillC ((M A U D W N class)) #"A = U /\ D = W -> (skm_buf (seq_write M A W N) U u10000 D <-> skm_buf (seq_write M U W N) U u10000 W)" (proof (by congr)))
		(define refill #"lz_buffer M U /\ (bytes_seq W N /\ ~ paLT u10000 N)")
		(theorem F lzRefillBuf ((M U N W class)) (str refill " -> skm_buf (seq_write M U W N) U u10000 W")
			(let ((sum (λ (p) `(Lsyl lzRefillSum ,p))) (nn (pth 'anr 'anl)))
				`(mpbid
					(Lsyl lzRefillC (iand
						(mEqTrd (La1i (ax_mp lzNilLen Taddeq2)) ,(snd (sum (pth 'anl 'anl 'anl))))
						(Lsyl ioCatNilL ,nn)))
					(Lsyl anl (Lsyl lz_bufPut (iand (Lsyl lz_bufEmpty anl)
						(iand ,nn (mpbird (noteqd (Lsyl ordLtCongR (mEqTrd (La1i (ax_mp lzNilLen Taddeq1)) ,(fst (sum `(Lsyl bytes_nat ,nn)))))) ,(pth 'anr 'anr)))))))))
		(theorem F pub lz_refilled ((M U N W class)) (str refill " -> lz_buffer (seq_write M U W N) U /\\ skm_buf (seq_write M U W N) U u10000 W")
			'(iand (iand (Lsyl anl anl) (Lsyl anl (Lsyl anr lzRefillBuf))) lzRefillBuf))

		(theorem F lzHeadFit ((K N R class)) #"(pNat K /\ (pNat N /\ pNat R)) /\ (~ paLT N K /\ ~ paLT K R) -> ~ paLT N R" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lzBufHead ((M A N W K R class) (bound i b t j k q set)) #"skm_buf M A N W /\ (bytes_seq W K /\ (pNat R /\ ~ paLT K R)) -> skm_buf M A N (bytes_slice W mz R)"
			(let*
				((buf (λ (d . path) (apply pth (append (list (up d) 'anl) path)))) (seq (λ (d) (pth (up d) 'anr 'anl))) (nk (λ (d) `(Lsyl bytes_nat ,(seq d)))) (nr (λ (d) (pth (up d) 'anr 'anr 'anl)))
					(len (λ (d) `(Lsyl x_seqLength ,(seq d)))))
				(note '(Lsyl skmTakeSeq anr)
					`(iand
						(iand ,(buf 1 'anl 'anl) (iand (Lsyl x_seqView anr)
							(mpbird (noteqd (Lsyl ordLtCongR (Lsyl x_seqLength anr))) (Lsyl lzHeadFit (iand (iand ,(nk 1) (iand ,(buf 1 'anl 'anl 'anr) ,(nr 1)))
								(iand (mpbid (noteqd (Lsyl ordLtCongR ,(len 1))) ,(buf 1 'anl 'anr 'anr)) ,(pth (up 1) 'anr 'anr 'anr)))))))
						(iand ,(buf 1 'anr 'anl)
							(mEqTrd (Lsyl skmSliceLenC (Lsyl x_seqLength anr))
								(mEqTrd (opsSym (Lsyl (!! skmSliceHead i b t j k q) (iand ,(buf 1 'anl 'anl 'anl) (iand (iand ,(nr 1) ,(nk 1)) ,(pth (up 1) 'anr 'anr 'anr)))))
									(Lsyl xSliceC (mEqTrd (Lsyl skmSliceLenC (opsSym ,(len 1))) ,(buf 1 'anr 'anr))))))))))
		(theorem F pub lz_bufHead ((M A N W K R class)) #"skm_buf M A N W /\ (bytes_seq W K /\ (pNat R /\ ~ paLT K R)) -> skm_buf M A N (bytes_slice W mz R)" (named 'lzBufHead))

		(theorem F pub lz_worldRefilled ((Y C L H M Z class) (e set) (bound u set))
			#"(lz_world lz_linuxBuffer Y C L H M Z /\ lz_word H Z u) /\ lz_buffer e u -> lz_world lz_linuxBuffer Y C L H e Z"
			(with-dummies (d1 d2) (let ((world '(Lsyl lzWorldE (Lsyl anl anl))))
				`(iand ,(fst world) (iand ,(ex '(u) '(iand (Lsyl (bi2i lz_linuxBufferAt) anr) (Lsyl anr anl))) ,(snd (snd world)))))))
))
