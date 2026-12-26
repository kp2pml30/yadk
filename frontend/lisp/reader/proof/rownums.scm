# Numbers of a row of the first loop: the octet read lies in the text, `at` is 1 behind it, what a row may add, and the root of the tree of words
(define-library (frontend lisp reader proof rownums)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx text terms) cases* ne)
		(backend object proof tac)
		(prefix (only (frontend lisp reader proof digits) F) frontend/lisp/reader/proof/digits:)
		(prefix (only (frontend lisp reader proof rowstate) F) frontend/lisp/reader/proof/rowstate:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/rownums"))
		(import-unit F frontend/lisp/reader/proof/digits:F)
		(import-unit F frontend/lisp/reader/proof/rowstate:F)
		(define (n k) `(La1i ,(bkM-nat k)))

		(theorem F lrwInsideNext ((K Q class)) #"(pNat K /\ pNat Q) /\ paLT K Q -> ~ paLT Q (ms K) /\ ~ paLT (ms Q) (ms K)" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F lrwNotBelow ((K Q class)) #"(pNat K /\ pNat Q) /\ paLT K Q -> ~ paLT Q K" (proof (by lia :cert ((0 1)))))
		(theorem F lrwNextFlip ((X K class)) #"pNat X /\ pNat K -> pAdd (pAdd X K) u1 = pAdd X (ms K)" (proof (by lia)))
		(theorem F lrwNextUp ((X K class)) #"pNat X /\ pNat K -> ~ paLT (pAdd X (ms K)) (pAdd X K)" (proof (by lia)))
		(theorem F lrwNextBits ((X K class)) #"(pNat X /\ pNat K) /\ yb_bits u40 (pAdd X (ms K)) -> pAdd (pAdd X K) u1 = pAdd X (ms K) /\ (yb_bits u40 (pAdd X (ms K)) /\ yb_bits u40 (pAdd X K))"
			'(iand (Lsyl lrwNextFlip anl) (iand anr (sylc obl_bitsLe anr (iand (sylc pAddNat (Lsyl anl anl) (Lsyl anr anl)) (Lsyl lrwNextUp anl))))))

		# -- What a row adds, for the ledger
		(theorem F lrwNotLess ((U class)) "pNat U -> ~ paLT (pAdd U mz) U" (proof (by lia)))
		(theorem F lrwUpSame ((U class)) "pNat U -> lrnUpTo U U mz" (named '(iand Lid lrwNotLess)))
		(theorem F lrwUpFour ((U class)) "pNat U -> lrnUpTo (pAdd U u4) U u4" (named `(iand (sylc pAddNat Lid ,(n 4)) (Lsyl ordIrrefl (sylc pAddNat Lid ,(n 4))))))

		(theorem F lrwRootAt ((R class)) "pNat R -> R = lrt_at R mz" (proof (by lia)))
		(theorem F lrwRootStep ((R W class)) #"pNat R /\ pr mz mz e. W -> lrt_step R W mz R" `(!! xPut q1 ,(num 0) (mpbird (Lsyl lrwStepC anr) (iand (Lsyl lrwRootAt (Lsyl anl anl)) (Lsyl anr anl)))))
))
