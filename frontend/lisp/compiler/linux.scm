# From a text to an ELF: what the passes prove, 1 behind the other
(define-library (frontend lisp compiler linux)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx source tac) tset ialds)
		(prefix (only (frontend lisp compiler passes) F) frontend/lisp/compiler/passes:)
		(prefix (only (frontend lisp source linux) F) frontend/lisp/source/linux:)
		(prefix (only (backend object proof dec) F) backend/object/proof/dec:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/linux"))
		(import-unit F frontend/lisp/compiler/passes:F)
		(import-unit F frontend/lisp/source/linux:F)
		(import-unit F backend/object/proof/dec:F)

		# -- `lm_linux` keeps what 1 set of histories has more than another
		(theorem F lccChainL ((a b y set) (R class)) #"a =s b -> (io_chain a R y <-> io_chain b R y)" '(!! exeqd n (Lsyl foldInit Lid)))
		(theorem F lccLinuxAt ((H class) (g set) (bound x y h k set))
			#"g ec. lm_linux H <-> E. x E. y E. h E. k (((x = pr mz mz /\ y = pr h k) /\ (h ec. H /\ io_chain x lk_step y)) /\ io_chain g io_adds k)"
			'(!! mBeta z @ !! exeqd x @ !! exeqd y @ !! exeqd h @ !! exeqd k @ aneq2d lccChainL))
		(theorem F lccLinuxMore ((H J class) (g set)) #"refines H J /\ g ec. lm_linux H -> g ec. lm_linux J"
			(open '(Lsyl (bi1i (!! lccLinuxAt x y h k)) anr)
				(list '(x y h k)
					`(Lsyl (bi2i (!! lccLinuxAt x y h k)) ,(ex '(x y h k)
						`(iand (iand ,(fst (fst 'anr)) (iand (Lmpd ,(fst (snd (fst 'anr))) (Lsyl refines_at ,(fst 'anl))) ,(snd (snd (fst 'anr))))) ,(snd 'anr)))))))
		(theorem F lccLinux0 ((H class)) #"mz e. H -> mz e. lm_linux H"
			`(!! opsUse g (La1i ,(num-set 0)) (!! opsUse x1 (La1i ,(tset '(0 . 0))) (!! opsUse y1 (La1i ,(tset '(0 . 0)))
				(sylc xElL ,(at 3 1) (Lsyl sx_elOf (Lsyl (bi2i (!! lccLinuxAt x y h k))
					(!! xPut x ,(tset '(0 . 0)) (!! xPut y ,(tset '(0 . 0)) (!! xPut h ,(num-set 0) (!! xPut k ,(num-set 0)
						(iand
							(iand (iand ,(at 4 1) ,(tr (at 4 2) `(sylc xPairEq ,(sym (at 4 3)) ,(sym (at 4 4)))))
								(iand (Lsyl sx_elAt (sylc xElL ,(sym (at 4 3)) ,(up 7))) (Lsyl ioR0 ,(tr (at 4 2) (sym (at 4 1))))))
							(Lsyl ioR0 ,(tr (at 4 4) (sym (at 7 1))))))))))))))))
		(theorem F lccOnLinux ((E Q H J class)) #"(refines E Q /\ refines Q (lm_linux H)) /\ (refines H J /\ mz e. J) -> refines E (lm_linux J)"
			(let ((start (λ (r p) `(Lmpd ,p (Lsyl refines_start ,r)))) (at-h (λ (r p) `(Lmpd ,p (Lsyl refines_at ,r)))))
				`(iand
					(exp (Lsyl ,(start (fst 'anl) (start (snd 'anl) `(Lsyl lccLinux0 ,(start (fst 'anr) (snd 'anr))))) anl))
					(!! iald h1 (exp (Lsyl lccLinuxMore (iand ,(fst (snd 'anl)) ,(at-h (snd (fst 'anl)) (at-h (fst (fst 'anl)) 'anr)))))))))

		# -- The compiler
		(def F lcc_lowersLinux ((L class) (dummy q p set)) wff
			#"A. q A. p (pr q p e. L -> sx_isList sxt_LBlock q -> lcc_wellMade (lpd_prog q) -> refines (yo_traces (yod_prog p)) (lm_linux (ll_traces lp_table lp_operations (lpd_prog q))))")
		(def F lcc_makesElf ((B class) (dummy p o set)) wff #"A. p A. o (pr p o e. B -> refines (elf_regTraces (sxd_bytes o)) (yo_traces (yod_prog p)))")
		(theorem F lccLowers ((L class) (bound q p set))
			#"lcc_lowersLinux L -> pr q p e. L -> sx_isList sxt_LBlock q -> lcc_wellMade (lpd_prog q) -> refines (yo_traces (yod_prog p)) (lm_linux (ll_traces lp_table lp_operations (lpd_prog q)))"
			'(Lsyl (!! eal p) (!! eal q)))
		(theorem F lccMakes ((B class) (bound p o set)) #"lcc_makesElf B -> pr p o e. B -> refines (elf_regTraces (sxd_bytes o)) (yo_traces (yod_prog p))"
			'(Lsyl (!! eal o) (!! eal p)))
		(theorem F lccTextC ((X Y H class)) #"X = Y -> (lm_text X H <-> lm_text Y H)" (proof (by congr)))
		# apart, as mm0-c takes 55 variables in a theorem at most
		(define F (congr-lemmas F '((elf_regStep 1 #f))))
		(theorem F lccElfC ((X Y S class)) #"X = Y -> (refines (elf_regTraces X) S <-> refines (elf_regTraces Y) S)" (proof (by congr)))
		(def F local lccAllows ((I O class) (dummy p set)) wff #"E. p (lm_text I p /\ refines (elf_regTraces O) (lm_linux (lm_limited lp_table lp_operations p)))")
		(theorem F lccAllowsBack ((I O class) (bound p set))
			#"E. p (lm_text I p /\ refines (elf_regTraces O) (lm_linux (lm_limited lp_table lp_operations p))) -> lccAllows I O" 'Lid)
		(theorem F lccAllowsOf ((I O class) (bound p set))
			#"lccAllows I O -> E. p (lm_text I p /\ refines (elf_regTraces O) (lm_linux (lm_limited lp_table lp_operations p)))" 'Lid)
		(theorem F lccLinuxOne((L B class) (i o set))
			#"(lcc_lowersLinux L /\ lcc_makesElf B) /\ pr i o e. lcc_compiler L B -> lccAllows i o"
			(open '(Lsyl (bi1i lccCompilerAt) anr)
				(list '(i1 q1 p1 o1)
					(open `(Lsyl lccMeans ,(fst (snd 'anr)))
						(list '(p) `(Lsyl (!! lccAllowsBack p)
							,(ex '(p)
								(let ((passes (snd (snd (at 2 1)))) (given (fst (up 2))))
									`(iand
										(mpbird (Lsyl lccTextC ,(fst (fst (at 2 1)))) ,(fst (fst 'anr)))
										(mpbird (Lsyl lccElfC ,(snd (fst (at 2 1))))
											(Lsyl lccOnLinux (iand
												(iand
													(Lmpd ,(snd passes) (Lsyl (!! lccMakes p1 o1) ,(snd given)))
													(Lmpd ,(snd (snd 'anr)) (Lmpd ,(snd (fst 'anr)) (Lmpd ,(fst passes) (Lsyl (!! lccLowers q1 p1) ,(fst given))))))
												(iand ,(fst (snd 'anr)) (La1i lcc_mayStop))))))))))))))
		(theorem F pub lm_linuxCorrect ((L B class)) #"lcc_lowersLinux L -> lcc_makesElf B -> lm_correct (lcc_compiler L B)"
			`(exp ,(ialds '(i o) '(exp (Lsyl (!! lccAllowsOf p) lccLinuxOne)))))))
