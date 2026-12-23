(define-library (model wasm wasm32 example trace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example small) w32ex-at w32ex-up w32ex-puts w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq)
		(prefix (only (model wasm wasm32 example body) F) body:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/trace"))
		(import-unit F body:F)

		(def F w32ex_reach ((I S A class) (dummy s x y n set)) wff
			#"E. s E. x E. y E. n ((s ec. I /\ (x = pr s mz /\ y = pr A mz)) /\ foldVal x (run_step S) n y)")

		(theorem F pub w32ex_reachZero ((I S A class) (ha #"xSet A"))
			#"A e. I -> w32ex_reach I S A"
			(let ((p (w32ex-pairs 'ha w32ex-zero-set)))
				`(Lsyl (ax_mp (!! ax_gen s
					,(w32ex-puts `((x ,p) (y ,p))
						`(Lmpd (La1i emptySet) @ !! eximd n @ exp @ iand
							(iand (Lsyl anr ,(w32ex-up 3))
								(iand (mEqTrd ,(w32ex-at 3 1) @ opsSym @ Lsyl xEq1 @ Lsyl anl ,(w32ex-up 3)) ,(w32ex-at 3 2)))
							(mpbird (Lsyl foldR @ Lsyl (bi1i mSetEq) @ mEqTrd ,(w32ex-at 3 2) (opsSym ,(w32ex-at 3 1)))
								(Lsyl foldZero anr))))) (!! exim s)) (bi1i (!! df_clel s)))))

		# Append one real run edge; retain the original start and advance the fold index.
		(theorem F w32ex_foldNext ((I S A Y class) (bound s x v m set) (hy #"xSet Y"))
			#"w32ex_reach I S A -> pr (pr A mz) Y e. run_step S -> E. s E. x E. v E. m ((s ec. I /\ (x = pr s mz /\ v = Y)) /\ foldVal x (run_step S) m v)"
			`(Lcom12 @ !! eximd s @ !! eximd x @ Lcom12 @ !! eex y @ !! eex n @ exp
				,(w32ex-puts '((v hy))
					`(Lmpd (La1i successorExists) @ !! eximd m @ exp @ iand
						(iand (Lsyl anl (Lsyl anll ,(w32ex-up 2)))
							(iand (Lsyl anl (Lsyl anllr ,(w32ex-up 2))) ,(w32ex-at 2 1)))
						(Lmpd
							(Lsyl (bi2i xEdge) @ sylc xElL
								(opsSym ,(w32ex-pairEq `(Lsyl anr (Lsyl anllr ,(w32ex-up 2))) (w32ex-at 2 1)))
								(Lsyl anr ,(w32ex-up 2)))
							(sylc foldSucc (Lsyl anlr ,(w32ex-up 2)) anr))))))

		(theorem F pub w32ex_reachStep ((I S A B class) (ha #"xSet A") (hb #"xSet B"))
			#"w32ex_reach I S A -> pr A (pr mz B) e. S -> w32ex_reach I S B"
			(let ((z w32ex-zero-set))
				`(exp @ Lmpd
					(Lsyl (xRunI ha ,z ,z hb ,z) @ iand anr (La1i @ orl @ iani mEqId mEqId))
					(Lsyl (!! w32ex_foldNext s x y n ,(w32ex-pairs 'hb z)) anl))))

		(theorem F w32ex_traceOfFold ((I S Y class) (h set) (bound s t x y n set))
			#"(E. s E. x E. y E. n ((s ec. I /\ (x = pr s mz /\ y = Y)) /\ foldVal x (run_step S) n y)) -> Y = pr t h -> h ec. traces I S"
			'(syl6 (bi2i (!! xTracesAt s t x y n)) @ Lcom12
				@ syl6 (!! excom t s) @ syl6 (!! iex t)
				@ !! eximd s @ !! eximd x @ !! eximd y @ !! eximd n @ exp
				@ iand (iand (Lsyl anl anrl) (iand (Lsyl anrl anrl) (mEqTrd (Lsyl anrr anrl) anl))) anrr))

		(theorem F pub w32ex_reachFinish ((I S A E class) (ha #"xSet A") (he #"xSet E") (ne #"~ E = mz"))
			#"w32ex_reach I S A -> pr A (pr E mz) e. S -> pr E mz e. traces I S"
			(let ((z w32ex-zero-set))
				`(exp @ Lsyl (bi2i (!! df_clel h))
					,(w32ex-puts `((h ,(w32ex-pairs 'he z)))
						`(iand anr @ !! opsUse t (La1i ,z) @ Lmpd
							(opsSym ,(w32ex-pairEq 'anr (w32ex-at 2 1)))
							(Lsyl (!! w32ex_traceOfFold s t x y n) @ Lmpd
								(Lsyl (xRunI ha ,z he ,z ,(w32ex-pairs 'he z)) @ iand (Lsyl anr ,(w32ex-up 2))
									(La1i @ orr @ iani ne mEqId))
								(Lsyl (!! w32ex_foldNext s x y n ,(w32ex-pairs z 'he z)) (Lsyl anl ,(w32ex-up 2)))))))))))
