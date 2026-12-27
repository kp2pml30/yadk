# The words of a row that keeps names: the first ones are names, and behind them are as many of 0 as there are names. So they have no shift
(define-library (backend baseline proof saves)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/saves"))
		(import-unit F backend/baseline/proof/zeros:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))

		# --Any word: what it is in memory, before the shift
		(define words "blt_words M T Qc mz Lk Sh En X")
		(define word-at "(pAdd Lk (pMul u8 i))")
		(define (loaded z) (str "(mem_raw_loadRel M " word-at " u8 " z #" /\ ~ paLT u800000000000 (pAdd " word-at " u8))"))
		(define some #"((pr i v e. X /\ (pNat z /\ v = pAdd z Sh)) /\ ")
		(theorem F blr_someWord ((M T Qc Lk Sh En X class) (bound i v h z set))
			(str words #" /\ (pNat i /\ paLT i En) -> E. v E. z " some (loaded "z") ")")
			(let* ((back (λ steps (apply on (cons 'anr steps)))) (at (back 'anr 'anl 'anl)) (place `(Lsyl Taddeq2 (Lsyl Tmuleq2 (Lsyl blr_zeroIs ,(back 'anl))))))
				`(Lmpd (Lmpd anr (Lsyl (!! blr_wordHas i v) anl)) (!! eximd v (exp
					(Lmpd (Lsyl (!! blr_wordOut h z) (Lsyl anr (Lmpd anr (Lsyl (!! blr_wordOf i v) ,(on 'anl 'anl))))) (eord
						(exp (sylc absurd (Lsyl blr_notBelow ,(on 'anl 'anl 'anr 'anl)) anrl))
						(!! opsElim h (!! eximd z (exp (iand
							(iand ,(on 'anl 'anr) (iand (Lsyl blr_atNat ,at) ,(back 'anr 'anr)))
							(iand (mpbid ,(congr 'congr_mem_raw_loadRel same place same same) ,(fst at))
								(mpbid (noteqd ,(congr 'congr_paLT same `(Lsyl Taddeq1 ,place))) ,(back 'anr 'anl 'anr))))))))))))))

		# --Names below Nn, as many as Vn, and then 0
		(define saved #"pr j w e. X -> (paLT j Vn /\ paLT w Nn) \/ (~ paLT j Vn /\ w = mz)")
		(def F pub blr_saves ((X Vn Nn class) (dummy j w set)) wff (str "A. j A. w (" saved ")"))
		(theorem F blr_savesAll ((X Vn Nn class) (bound j w set)) (str "blr_saves X Vn Nn -> A. j A. w (" saved ")") (named 'Lid))
		(theorem F blr_savesAt ((X Vn Nn class) (bound j w set)) (str "blr_saves X Vn Nn -> " saved) '(Lsyl (!! eal w) (Lsyl (!! eal j) (!! blr_savesAll j w))))
		(define kept (str "((" words #" /\ blr_saves X Vn Nn) /\ pNat Sh)"))
		# below the elimination of the word and of what it is in memory: ((KEPT /\ OF) /\ WORD)
		(define nat-z (on 'anl 'anr 'anl 'anr 'anl))
		(define value-is (on 'anl 'anr 'anl 'anr 'anr))
		(define load (on 'anl 'anr 'anr))
		(define (saved-case p) `(Lmpd ,(on 'anr 'anl 'anl) (Lsyl (!! blr_savesAt i v) ,p)))
		# one behind the names
		(theorem F blr_savedNone ((M T Qc Lk Sh En X Vn Nn class) (bound i v h z set))
			(str kept #" /\ ((pNat i /\ paLT i En) /\ ~ paLT i Vn) -> Sh = mz /\ " (loaded "mz"))
			(let ((sum `(iand (iand ,nat-z ,(on 'anl 'anl 'anl 'anr)) (mEqTrd (opsSym ,(on 'anr 'anr)) ,value-is))))
				`(Lmpd (Lsyl (!! blr_someWord i v h z) (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anl))) (!! opsElim v (!! opsElim z (exp
					(Lmpd ,(saved-case (on 'anl 'anl 'anl 'anr)) (eord
						(exp (sylc absurd ,(on 'anl 'anl 'anr 'anr) anrl))
						(exp (iand (Lsyl blr_sumNone2 ,sum) (iand (mpbid ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl blr_sumNone1 ,sum)) ,(fst load)) ,(snd load))))))))))))
		(theorem F blr_savedLessC ((I J K class)) "I = J -> (paLT I K <-> paLT J K)" (proof (by congr)))
		(theorem F blr_savedNoneAt ((M T Qc Lk Sh En X Vn Nn I class) (bound i v h z set)) (str kept #" /\ ((pNat I /\ paLT I En) /\ ~ paLT I Vn) -> Sh = mz")
			(let ((of (λ steps (apply on (append '(anl anr) steps)))))
				(named `(!! opsUseNat i ,(on 'anr 'anl 'anl) (Lsyl anl (Lsyl (!! blr_savedNone i v h z) (iand ,(on 'anl 'anl) (iand
					(iand (mpbird (Lsyl bNatCong anrr) ,(of 'anl 'anl)) (mpbird (Lsyl blr_savedLessC anrr) ,(of 'anl 'anr)))
					(mpbird (noteqd (Lsyl blr_savedLessC anrr)) ,(of 'anr))))))))))

		# --One of the names: so there are names, and so words of 0
		(define counted #"((pNat Vn /\ pNat Nn) /\ pAdd Vn Nn = En)")
		(theorem F blr_savedUnder ((I V N E class)) #"((pNat V /\ pNat N) /\ pAdd V N = E) /\ (pNat I /\ paLT I V) -> paLT I E" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_savedMore ((W V N E class)) #"((pNat V /\ pNat N) /\ pAdd V N = E) /\ (pNat W /\ paLT W N) -> paLT V E" (proof (by lia :cert ((0 1) (1 1)))))
		(define given (str "(" kept #" /\ " counted ")"))
		(theorem F blr_savedName ((M T Qc Lk Sh En X Vn Nn class) (bound i j v h z set))
			(str given #" /\ (pNat i /\ paLT i Vn) -> E. z ((paLT z Nn /\ Sh = mz) /\ " (loaded "z") ")")
			(let* ((under `(iand ,(on 'anr 'anl) (Lsyl blr_savedUnder (iand ,(on 'anl 'anr) anr))))
					(own (λ steps (apply on (append '(anl anl anl) steps)))) (nat-v (own 'anr 'anl 'anl)) (nat-w `(mpbird (Lsyl bNatCong ,value-is) (sylc pAddNat ,nat-z ,(own 'anl 'anr))))
					(shift `(Lsyl (!! blr_savedNoneAt j v h z) (iand ,(own 'anl) (iand (iand ,nat-v (Lsyl blr_savedMore (iand ,(own 'anr) (iand ,nat-w ,(on 'anr 'anr))))) (Lsyl ordIrrefl ,nat-v))))))
				`(Lmpd (Lsyl (!! blr_someWord i v h z) (iand ,(on 'anl 'anl 'anl 'anl) ,under)) (!! opsElim v (!! eximd z (exp
					(Lmpd ,(saved-case (on 'anl 'anl 'anl 'anl 'anr)) (eord
						(exp (iand
							(iand (mpbid (Lsyl blr_savedLessC (mEqTrd ,value-is (mEqTrd (Lsyl Taddeq2 ,shift) (opsSym (Lsyl blm_zero ,nat-z))))) ,(on 'anr 'anr)) ,shift)
							,load))
						(exp (sylc absurd ,(on 'anr 'anl) ,(on 'anl 'anl 'anr 'anr)))))))))))
	))
