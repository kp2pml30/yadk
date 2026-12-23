# The end of the input in `io_step`
(define-library (frontend sx baseline proof endgap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof words) F) frontend/sx/baseline/proof/words:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/endgap"))
		(import-unit F frontend/sx/baseline/proof/words:F)
		(define V 'xSetS)
		(define Z (num 0))
		(define (inj a b c d e) `(xInjD ,a ,b ,c ,d ,e))
		(theorem F skxSmall ((R class) (e set)) #"R = mz -> paLT e u1000 -> pAdd R e = word_mod64 -> finiteNat e -> paLT word_mod64 u1000"
			(proof (by lia :cert ((1 -1) (0 1) (2 1)))))
		(theorem F skxBig () #"~ paLT word_mod64 u1000" (proof (by lia)))
		(theorem F skxNoError ((R class) (Q wff) (bound e set)) #"R = mz /\ linux_amd64_error R -> Q"
			(uses '(e) (snd 'anr)
				`(sylc absurd (La1i skxBig) (Lmpd ,(pth 'anr 'anl 'anl 'anl) (Lmpd ,(snd 'anr) (Lmpd ,(pth 'anr 'anl 'anl 'anr) (Lsyl skxSmall ,(fst 'anl))))))))
		(theorem F skxAtC ((bound i set) (F (class i)) (a b f g set)) #"a = b /\ f = g -> io_at i F a f -> io_at i F b g"
			`(!! alimd i (exp (exp (mEqTrd (opsSym ,(pth 'anl 'anl 'anr)) (Lmpd (mEqTrd anr (opsSym ,(pth 'anl 'anl 'anl))) anlr))))))
		(theorem F pub skx_end ((bound i f set) (F (class i)) (s e a n u set) (bound a1 n1 r1 d1 f1 e1 set))
			#"s = io_reading a /\ e = linux_amd64_readEvent mz n mz mz -> io_read i F s e u -> E. f io_at i F a f"
			# each arm of the read, then what the read is, then what is given: nothing with a bound f is in a context
			(let* ((e1 (snd (inj Z (pS Z V V V) Z (pS Z V Z Z) `(mEqTrd (opsSym ,(pth (at 2 1) 'anr 'anr)) ,(snd 'anr)))))
					(e2 (snd (inj Z (pS V V V) Z (pS V Z Z) e1)))
					(zero (fst (inj V V Z Z (snd (inj V (pS V V) V (pS Z Z) e2)))))
					(same-a (snd (inj Z V Z V `(mEqTrd (opsSym ,(fst (at 2 1))) ,(fst 'anr))))))
				`(Lcom12 ,(foldr (λ (x k) `(!! eex ,x ,k))
					`(imp (Lcom12 (eori
						(eori
							(exp (exp (sylc absurd (La1i (ax_mp pZeroNat ordIrrefl)) (mpbid (Lsyl ordLtCongR ,zero) ,(pth (up 2) 'anl 'anl 'anl 'anl)))))
							(imp (Lcom12 (!! eex f1 (exp (exp (exp
								,(put-as 'f V `(sylc skxAtC (iand (Lsyl ,same-a anl) (opsSym anr)) ,(fst (up 4)))))))))))
						(exp (exp (Lsyl (!! skxNoError e1) (iand ,zero ,(pth (up 2) 'anl 'anl))))))))
					'(a1 n1 r1 d1)))))
))
