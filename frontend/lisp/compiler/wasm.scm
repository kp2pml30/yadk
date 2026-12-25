# From a text to a WASM file: what the passes prove, 1 behind the other
(define-library (frontend lisp compiler wasm)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset ialds)
		(prefix (only (frontend lisp compiler passes) F) frontend/lisp/compiler/passes:)
		(prefix (only (frontend lisp source wasip1) F) frontend/lisp/source/wasip1:)
		(prefix (only (backend object proof dec) F) backend/object/proof/dec:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/wasm"))
		(import-unit F frontend/lisp/compiler/passes:F)
		(import-unit F frontend/lisp/source/wasip1:F)
		(import-unit F backend/object/proof/dec:F)

		# -- `lm_wasip1` keeps what 1 set of histories has more than another
		(theorem F lccWasiChainL ((a b y set) (R class)) #"a =s b -> (io_chain a R y <-> io_chain b R y)" '(!! exeqd n (Lsyl foldInit Lid)))
		(theorem F lccWasiAt ((H class) (g set) (bound x y h k set))
			#"g ec. lm_wasip1 H <-> E. x E. y E. h E. k (((x = pr mz mz /\ y = pr h k) /\ (h ec. H /\ io_chain x lw_step y)) /\ io_chain g io_adds k)"
			'(!! mBeta z @ !! exeqd x @ !! exeqd y @ !! exeqd h @ !! exeqd k @ aneq2d lccWasiChainL))
		(theorem F lccWasiMore ((H J class) (g set)) #"refines H J /\ g ec. lm_wasip1 H -> g ec. lm_wasip1 J"
			(open '(Lsyl (bi1i (!! lccWasiAt x y h k)) anr)
				(list '(x y h k)
					`(Lsyl (bi2i (!! lccWasiAt x y h k)) ,(ex '(x y h k)
						`(iand (iand ,(fst (fst 'anr)) (iand (Lmpd ,(fst (snd (fst 'anr))) (Lsyl refines_at ,(fst 'anl))) ,(snd (snd (fst 'anr))))) ,(snd 'anr)))))))
		(theorem F lccWasi0 ((H class)) #"mz e. H -> mz e. lm_wasip1 H"
			`(!! opsUse g (La1i ,(num-set 0)) (!! opsUse x1 (La1i ,(tset '(0 . 0))) (!! opsUse y1 (La1i ,(tset '(0 . 0)))
				(sylc xElL ,(at 3 1) (Lsyl sx_elOf (Lsyl (bi2i (!! lccWasiAt x y h k))
					(!! xPut x ,(tset '(0 . 0)) (!! xPut y ,(tset '(0 . 0)) (!! xPut h ,(num-set 0) (!! xPut k ,(num-set 0)
						(iand
							(iand (iand ,(at 4 1) ,(tr (at 4 2) `(sylc xPairEq ,(sym (at 4 3)) ,(sym (at 4 4)))))
								(iand (Lsyl sx_elAt (sylc xElL ,(sym (at 4 3)) ,(up 7))) (Lsyl ioR0 ,(tr (at 4 2) (sym (at 4 1))))))
							(Lsyl ioR0 ,(tr (at 4 4) (sym (at 7 1))))))))))))))))
		(theorem F lccOnWasi ((E Q H J class)) #"(refines E Q /\ refines Q (lm_wasip1 H)) /\ (refines H J /\ mz e. J) -> refines E (lm_wasip1 J)"
			(let ((start (λ (r p) `(Lmpd ,p (Lsyl refines_start ,r)))) (at-h (λ (r p) `(Lmpd ,p (Lsyl refines_at ,r)))))
				`(iand
					(exp (Lsyl ,(start (fst 'anl) (start (snd 'anl) `(Lsyl lccWasi0 ,(start (fst 'anr) (snd 'anr))))) anl))
					(!! iald h1 (exp (Lsyl lccWasiMore (iand ,(fst (snd 'anl)) ,(at-h (snd (fst 'anl)) (at-h (fst (fst 'anl)) 'anr)))))))))

		# -- The compiler
		(def F lcc_lowersWasip1 ((L class) (dummy q p set)) wff
			#"A. q A. p (pr q p e. L -> sx_isList sxt_LBlock q -> lcc_wellMade (lpd_prog q) -> refines (yo_traces (yod_prog p)) (lm_wasip1 (ll_traces lp_table lp_operations (lpd_prog q))))")
		(def F lcc_makesWasm ((B class) (dummy p o set)) wff #"A. p A. o (pr p o e. B -> refines (wasm_traces (sxd_bytes o)) (yo_traces (yod_prog p)))")
		(theorem F lccWasiLowers ((L class) (bound q p set))
			#"lcc_lowersWasip1 L -> pr q p e. L -> sx_isList sxt_LBlock q -> lcc_wellMade (lpd_prog q) -> refines (yo_traces (yod_prog p)) (lm_wasip1 (ll_traces lp_table lp_operations (lpd_prog q)))"
			'(Lsyl (!! eal p) (!! eal q)))
		(theorem F lccMakesWasm ((B class) (bound p o set)) #"lcc_makesWasm B -> pr p o e. B -> refines (wasm_traces (sxd_bytes o)) (yo_traces (yod_prog p))"
			'(Lsyl (!! eal o) (!! eal p)))
		(theorem F lccWasiTextC ((X Y H class)) #"X = Y -> (lm_text X H <-> lm_text Y H)" (proof (by congr)))
		(theorem F lccWasmC ((X Y S class)) #"X = Y -> (refines (wasm_traces X) S <-> refines (wasm_traces Y) S)" (proof (by congr)))
		(def F local lccWasiAllows ((I O class) (dummy p set)) wff #"E. p (lm_text I p /\ refines (wasm_traces O) (lm_wasip1 (lm_limited lp_table lp_operations p)))")
		(theorem F lccWasiAllowsBack ((I O class) (bound p set))
			#"E. p (lm_text I p /\ refines (wasm_traces O) (lm_wasip1 (lm_limited lp_table lp_operations p))) -> lccWasiAllows I O" 'Lid)
		(theorem F lccWasiAllowsOf ((I O class) (bound p set))
			#"lccWasiAllows I O -> E. p (lm_text I p /\ refines (wasm_traces O) (lm_wasip1 (lm_limited lp_table lp_operations p)))" 'Lid)
		(theorem F lccWasiOne ((L B class) (i o set))
			#"(lcc_lowersWasip1 L /\ lcc_makesWasm B) /\ pr i o e. lcc_compiler L B -> lccWasiAllows i o"
			(open '(Lsyl (bi1i lccCompilerAt) anr)
				(list '(i1 q1 p1 o1)
					(open `(Lsyl lccMeans ,(fst (snd 'anr)))
						(list '(p) `(Lsyl (!! lccWasiAllowsBack p)
							,(ex '(p)
								(let ((passes (snd (snd (at 2 1)))) (given (fst (up 2))))
									`(iand
										(mpbird (Lsyl lccWasiTextC ,(fst (fst (at 2 1)))) ,(fst (fst 'anr)))
										(mpbird (Lsyl lccWasmC ,(snd (fst (at 2 1))))
											(Lsyl lccOnWasi (iand
												(iand
													(Lmpd ,(snd passes) (Lsyl (!! lccMakesWasm p1 o1) ,(snd given)))
													(Lmpd ,(snd (snd 'anr)) (Lmpd ,(snd (fst 'anr)) (Lmpd ,(fst passes) (Lsyl (!! lccWasiLowers q1 p1) ,(fst given))))))
												(iand ,(fst (snd 'anr)) (La1i lcc_mayStop))))))))))))))
		(theorem F pub lcc_wasmCorrect ((L B class)) #"lcc_lowersWasip1 L -> lcc_makesWasm B -> lm_wasmCorrect (lcc_compiler L B)"
			`(exp ,(ialds '(i o) '(exp (Lsyl (!! lccWasiAllowsOf p) lccWasiOne)))))))

