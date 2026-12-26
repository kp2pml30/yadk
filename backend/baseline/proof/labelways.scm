# The ways of `emit-label`, for the block Bl, whose word is at E: its address X is known, or P is the last place that waits for it; and those of `fetch`,
# `move` and `alu` for a name that is a label
(define-library (backend baseline proof labelways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) offset saved leads-goal ok-goal)
		(only (backend baseline proof ways) way way-go sum-text)
		(only (backend baseline proof operandways) place-items)
		(prefix (only (backend baseline proof turnways) F) backend/baseline/proof/turnways:))
	(export F label-at label-far label-wait)
	(begin
		(define F (unit "backend/baseline/proof/labelways"))
		(import-unit F backend/baseline/proof/turnways:F)
		(define str string-append)
		(define arena (offset "blc_size_arena"))
		(define max32 (expt 2 32))
		(define max31 (expt 2 31))
		(define round "(pow2 u40)")

		# --emit-label
		(define (entry-items word)
			`((below Bl ,(expt 2 44)) (base E 8) (load A "blocks" (at A ,arena)) (fact (add (at A ,arena) (lin 0 (8 Bl))) (at E 0) "cgr_sum (pAdd A blc_size_arena) (pAdd mz (pMul u8 Bl)) E")
				(load E 0 ,word) (here 16) (load A "emit-label-frame" W)))
		(define known-word '(lin 1 (2 X)))
		(define to-end '("emit-label+29" "emit-label+15"))
		# the address itself
		(define label-at
			(list "blw_labelAt" "emit-label" (cons `(below X ,max32) (entry-items known-word)) '((at A 0) Bl 0) to-end '(out 16) '((low 0 4 "X" #false ()) (load A "pos" (at O 4))) (leads-goal '("A"))))
		# the distance Dw to it from Hr, the address of O, and 4; Dl is that modulo 2^32
		(define label-far
			(list "blw_labelFar" "emit-label"
				(append (cons `(below X ,max32) (cons `(below Hr ,max32) (entry-items known-word)))
					`((load A "bias" Bi) (fact (add (at O 0) Bi) Hr ,(str "paRem (pAdd O Bi) " round #" Hr /\ yb_bits u40 Hr") wrap)
						(word Dw) (fact (sub X (lin 4 (1 Hr))) Dw ,(str "paRem (pAdd Dw (pAdd u4 Hr)) " round #" X /\ (yb_bits u40 X /\ yb_bits u40 Dw)") wrap)
						(word Dl) (fact (trunc 32 Dw) Dl ,(str "(pNat Dl /\\ paRem Dw " (number-text max32) " Dl)"))))
				'((at A 0) Bl 1) to-end '(out 16) '((low 0 4 "Dl" #false ()) (load A "pos" (at O 4))) (leads-goal '("A"))))
		(define label-wait
			(list "blw_labelWait" "emit-label"
				(append (cons `(below Pw ,max31) (cons '(below Fr 2) (cons `(below Io ,max31) (entry-items '(lin 0 (2 Pw))))))
					`((load A "out" Ow) (fact (sub (at O 0) Ow) Io #"pAdd Io Ow = O /\ (yb_bits u40 O /\ yb_bits u40 Io)") (apart A 0 ,arena E 0 8) (apart E 0 8 O 0 16)))
				'((at A 0) Bl Fr) '("emit-label+15") '(out 16 (E 0 8)) `((low 0 4 ,(sum-text 0 '(2 Pw) '(1 Fr)) #false ()) (load E 0 (lin 0 (2 Io))) (load A "pos" (at O 4))) (leads-goal '("A"))))

		(define F (fold (λ (F w) (apply way (cons F w))) F (list label-at label-far label-wait)))
))
