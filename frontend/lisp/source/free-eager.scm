# The runs of machine.mm0, eager from left to right, are among those of free.mm0: no value of them is a suspension, so neither what is
# forbidden before a suspension is evaluated nor what may be done besides is met, but for the choice to pass an argument unevaluated
(define-library (frontend lisp source free-eager)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) fine)
		(only (frontend lisp source keeps) add-decided)
		(prefix (only (frontend lisp source free) F) frontend/lisp/source/free:)
		(prefix (only (frontend lisp source fine-text) F) frontend/lisp/source/fine-text:)
		(prefix (only (frontend lisp source linux) F) frontend/lisp/source/linux:)
		(prefix (only (frontend lisp source wasip1) F) frontend/lisp/source/wasip1:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-eager"))
		(import-unit F frontend/lisp/source/free:F)
		(import-unit F frontend/lisp/source/linux:F)
		(import-unit F frontend/lisp/source/wasip1:F)
		(import-unit F frontend/lisp/source/fine-text:F)

		# -- In a fine state there is no suspension, and nothing waits for the head form of one
		(define (none-of kind tuple) (str "(A. z (z es. i -> z ec. sxuOf lfRule) /\\ lfStep i x) /\\ x = pr " kind " (" tuple ") -> mz = u1"))
		(define (by-rules step) `(!! sxuInv x1 j1 z1 lfMono (Lsyl (!! ,step z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfStepAt) ,(snd 'anl))) anr))))
		(theorem F lfeSusRow ((i x e g set) (bound z set)) (none-of "mz" "lf_sus e g") (proof (by decide)))
		(theorem F lfeNoSus ((e g set)) (str (fine 0 '(lf_sus e g)) " -> mz = u1") (by-rules 'lfeSusRow))
		(theorem F lfeLookRow ((i x r t set) (bound z set)) (none-of "(Tb1 u2)" "lf_kLook r t") (proof (by decide)))
		(theorem F lfeNoLook ((r t set)) (str (fine 5 '(lf_kLook r t)) " -> mz = u1") (by-rules 'lfeLookRow))

		# -- Nor in a fine list
		(def F local lfePut ((i y set) (dummy s v a l m set)) wff
			(flat #"E. s E. v (y = lf_put s v s v \/
				E. l y = lf_put s v (lm_pair s l) (lm_pair v l) \/
				E. a E. l E. m (lf_put s v l m e. i /\ y = lf_put s v (lm_pair a l) (lm_pair a m)))"))
		(theorem F lfePutC ((i y j x set)) #"i = j /\ y = x -> (lfePut i y <-> lfePut j x)" (proof (by congr)))
		(theorem F lfePutAt ((i y set)) #"iterEdge i y lf_putRule <-> lfePut i y"
			(with-dummies (d1 d2 d3 d4 d5) `(!! relationAt i1 y1 (exp (Lsyl lfePutC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(def F local lfeNone ((T class) (dummy e g l m set)) wff (str "A. e A. g A. l A. m (T = lf_put (lf_sus e g) mz l m -> " (fine 0 'l) " -> mz = u1)"))
		(def F local lfeNones ((dummy t set)) class #"{t | lfeNone t}")
		(theorem F lfeNoneC ((T S class)) #"T = S -> (lfeNone T <-> lfeNone S)" (proof (by congr)))
		(theorem F lfeNoneAt ((T class)) #"T e. lfeNones -> lfeNone T" '(!! sx_abE t v lfeNoneC))
		(theorem F lfeNoneIn ((y set)) #"lfeNone y -> y ec. lfeNones" '(bi2i (ax_mp mEqId (!! indBeta t lfeNoneC))))
		(theorem F lfeNoneUse ((e g l m set)) (str "lf_put (lf_sus e g) mz l m e. lfeNones /\\ " (fine 0 'l) " -> mz = u1")
			(inst '(e1 g1 l1 m1) '(e g l m) '(Lsyl lfeNoneAt anl)
				(λ (p)
					`(Lmpd (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,(at 4 3))) ,(snd (up 4)))
						(Lmpd (sylc xPairEq (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 4 1)) ,(sym (at 4 2)))) ,refl) (sylc xPairEq ,(sym (at 4 3)) ,(sym (at 4 4))))
							,p)))))
		(define F
			(add-decided F 'lfePutStep '((i y e g l m set) (bound z set))
				(str "((A. z (z es. i -> z ec. lfeNones) /\\ lfePut i y) /\\ y = lf_put (lf_sus e g) mz l m) /\\ " (fine 0 'l) " -> mz = u1")
				'(through lfeNoSus lfeNoneUse)))
		(theorem F lfePutAll ((X class)) #"sx_ind lf_putRule X -> X e. lfeNones"
			`(!! sx_indInd2 i y z (exp (Lsyl lfeNoneIn (!! iald e (!! iald g (!! iald l (!! iald m (exp (exp
				(Lsyl (!! lfePutStep z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i lfePutAt) ,(snd (fst 'anl)))) ,(snd 'anl)) anr))))))))))))
		(theorem F lfeNoList ((e g l m set)) (str "lf_inList (lf_sus e g) mz l m /\\ " (fine 0 'l) " -> mz = u1") '(Lsyl lfeNoneUse (anim1 lfePutAll)))

		# -- So a fine state may do what machine.mm0 says, and may do more only where that says something too
		(define F (add-decided F 'lfeEarly '((s set)) (str (fine 6 's) " /\\ lf_early s -> mz = u1") '(through lfeNoSus lfeNoList)))
		(define F (add-decided F 'lfeLooks '((s u e g set)) (str (fine 6 's) " /\\ lf_looks (lf_sus e g) mz s u -> mz = u1") '(through lfeNoSus lfeNoList)))
		(def F local lfeAtArg ((S class) (dummy a b g k set)) wff #"E. a E. b E. g E. k S = lm_ev (lm_arg a b) g k")
		(define F
			(add-decided F 'lfeLazy '((s t set)) (str (fine 6 's) " /\\ lf_lazyStep s t -> lfeAtArg s") '(through lfeNoSus lfeNoLook lfeLooks)))
		(def F local lfeCan ((P O S class) (dummy g w set)) wff #"E. g E. w lm_go P O S g w")
		(theorem F lfeArg ((P O class) (s a b g k set)) #"s = lm_ev (lm_arg a b) g k -> lfeCan P O s"
			`(!! xPut g1 ,(num-set 0) (!! xPut w1 ,(tset '(0 a g (2 b . g) . k))
				(mpbird (Lsyl (lmArg xSetS xSetS xSetS xSetS) ,(up 2)) (iand ,(at 2 1) ,(at 2 2))))))
		(theorem F lfeGoes ((P O class) (s e t set)) (str (fine 6 's) " /\\ lf_go P O s e t -> lfeCan P O s")
			(cases* 'anr
				`(!! xPut g1 xSetS (!! xPut w1 xSetS (mpbird (Lsyl lmGoC (iand (iand ,refl ,(at 3 2)) ,(at 3 3))) ,(snd (at 3 1)))))
				(open `(Lsyl lfeLazy (iand ,(fst (up 1)) ,(snd 'anr))) (list '(a b g k) '(Lsyl lfeArg anr)))))

		# -- The steps of the machine that may give up
		(theorem F lfeLimitedC ((P O class) (s y a b set))
			#"s = a /\ y = b -> (pr s y e. lm_step P O \/ ~ s = mz /\ y = pr lm_gaveUp mz <-> pr a b e. lm_step P O \/ ~ a = mz /\ b = pr lm_gaveUp mz)"
			(proof (by congr)))
		(theorem F lfeLimited ((P O class) (s y set)) #"iterEdge s y (lm_stepLimited P O) <-> pr s y e. lm_step P O \/ ~ s = mz /\ y = pr lm_gaveUp mz"
			`(!! relationAt a b (exp (Lsyl lfeLimitedC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(define gives-up (tset '(4 . 0)))
		(define ended (num-set 0))
		(theorem F lfeSteps ((P O class) (s e t set))
			#"pr s (pr e t) e. lm_stepLimited P O -> (lm_go P O s e t \/ lmErr P O s e t) \/ ~ s = mz /\ (e = lm_gaveUp /\ t = mz)"
			`(!! opsUse y1 (La1i (xSetP xSetS xSetS))
				,(cases* `(Lsyl (bi1i lfeLimited) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) anl)))
					`(orld (mpbid (Lsyl (lmStepAt xSetS) ,refl) (sylc xElL (sylc xPairEq ,refl ,(at 2 1)) anr)))
					`(orrd (iand ,(fst 'anr) (xInjD xSetS xSetS ,gives-up ,ended ,(tr2 (at 2 1) (snd 'anr))))))))
		(theorem F lfeGivesUp ((P O class) (s set) (bound p set)) #"~ s = mz -> E. p pr s p e. lm_stepLimited P O"
			`(!! xPut p (xSetP ,gives-up ,ended) (Lsyl (bi1i xEdge) (Lsyl (bi2i lfeLimited) (orrd Lid)))))
		(theorem F lfeNoUb ((P O class) (s set)) #"~ run_ub (lm_stepLimited P O) s" '(ax_mp (sylc absurd anr (Lsyl (!! lfeGivesUp p) anl)) inot))
		(theorem F lfeErrorIs ((P O class) (s e t set) (bound f u m n set))
			#"lmErr P O s e t -> (~ s = mz /\ ~ E. f E. u lm_go P O s f u) /\ (E. m E. n (bytes_seq m n /\ e = lm_err m) /\ t = mz)" 'Lid)
		(theorem F lfeFine ((s e t set)) (str (fine 6 's) " /\\ pr s (pr e t) e. lm_stepLimited lp_table lp_operations -> " (fine 6 't))
			(cases* '(Lsyl lfeSteps anr)
				(cases* 'anr `(Lsyl klGo (iand ,(fst (up 2)) anr)) (list 'Lsyl 'klDone (snd (snd '(Lsyl (!! lfeErrorIs f1 u1 m1 n1) anr)))))
				(list 'Lsyl 'klDone (snd (snd 'anr)))))

		# -- Each of them from a fine state is a step of the free machine
		(def F local lfeDo ((P O class) (s e t set) (dummy m n set)) wff
			(flat #"lf_go P O s e t \/
				t = mz /\ (lf_fails P O s /\ E. m E. n (bytes_seq m n /\ e = lm_err m) \/ ~ s = mz /\ e = lm_gaveUp)"))
		(theorem F lfeGoC ((P O S E T V D U class)) #"S = V /\ (E = D /\ T = U) -> (lf_go P O S E T <-> lf_go P O V D U)" (proof (by congr)))
		(theorem F lfeFailsC ((P O S V class)) #"S = V -> (lf_fails P O S <-> lf_fails P O V)" (proof (by congr)))
		(theorem F lfeDoC ((P O class) (s e t v d u set)) #"s = v /\ (e = d /\ t = u) -> (lfeDo P O s e t <-> lfeDo P O v d u)" (proof (by congr)))
		(def F local lfeMay ((P O class) (s y set) (dummy e t set)) wff #"E. e E. t (y = pr e t /\ lfeDo P O s e t)")
		(theorem F lfeMayC ((P O class) (s y v x set)) #"s = v /\ y = x -> (lfeMay P O s y <-> lfeMay P O v x)" (proof (by congr)))
		(theorem F lfeMayAt ((P O class) (s y set)) #"iterEdge s y (lf_step P O) <-> lfeMay P O s y"
			(with-dummies (d1 d2 d3 d4) `(!! relationAt s1 y1 (exp (Lsyl lfeMayC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F lfeMayIn ((P O class) (s e t set)) #"lfeDo P O s e t -> pr s (pr e t) e. lf_step P O"
			`(!! opsUse y1 (La1i (xSetP xSetS xSetS))
				(sylc xElL (sylc xPairEq ,refl anr) (Lsyl (bi1i xEdge) (Lsyl (bi2i lfeMayAt)
					(!! xPut e1 xSetS (!! xPut t1 xSetS
						(iand ,(tr (at 3 1) `(sylc xPairEq ,(sym (at 3 2)) ,(sym (at 3 3))))
							(mpbird (Lsyl lfeDoC (iand ,refl (iand ,(at 3 2) ,(at 3 3)))) ,(up 3))))))))))
		(theorem F lfeFailsIn ((P O class) (s set) (bound e t set)) #"~ s = mz /\ ~ E. e E. t lf_go P O s e t -> lf_fails P O s" 'orl)
		(theorem F lfeGoesAny ((P O class) (s set) (bound e t set)) (str "E. e E. t lf_go P O s e t -> " (fine 6 's) " -> lfeCan P O s")
			(el-ex '(e t) '(Lcom12 (exp lfeGoes))))
		(theorem F lfeFails ((P O class) (s set) (bound e t set)) (str (fine 6 's) " /\\ (~ s = mz /\\ ~ lfeCan P O s) -> lf_fails P O s")
			`(Lsyl (!! lfeFailsIn e t) (iand ,(fst 'anr)
				(Lsyl inot (exp (sylc absurd ,(snd (snd 'anl)) (sylc (!! lfeGoesAny e t) anr ,(fst (up 1)))))))))
		(theorem F lfeDoes ((P O class) (s e t set)) (str (fine 6 's) " /\\ pr s (pr e t) e. lm_stepLimited P O -> lfeDo P O s e t")
			(with-dummies (d1 d2 d3 d4)
				(cases* '(Lsyl lfeSteps anr)
					(cases* 'anr
						`(orld (orld (iand (Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfeEarly (iand ,(fst (up 3)) anr))))) anr)))
						(note '(Lsyl (!! lfeErrorIs f u m n) anr)
							`(orrd (iand ,(snd (snd 'anr))
								(orld (iand (Lsyl (!! lfeFails e1 t1) (iand ,(fst (up 3)) ,(fst 'anr))) ,(fst (snd 'anr))))))))
					`(orrd (iand ,(snd (snd 'anr)) (orrd (iand ,(fst 'anr) ,(fst (snd 'anr)))))))))

		# -- And each run of a text a run of it
		(def F local lfeOk ((V class) (dummy s h set)) wff (str "E. s E. h (V = pr s h /\\ " (fine 6 's) ")"))
		(theorem F lfeOkC ((V W class)) #"V = W -> (lfeOk V <-> lfeOk W)" (proof (by congr)))
		(theorem F lfeOkOf ((v s h set)) (str "lfeOk v /\\ v = pr s h -> " (fine 6 's))
			(open 'anl
				(list '(s1 h1)
					`(mpbid (Lsyl sx_indCong (sylc xPairEq ,refl ,(fst `(xInjD xSetS xSetS xSetS xSetS ,(tr2 (fst 'anr) (snd (up 1))))))) ,(snd 'anr)))))
		(define (eager x) (str "(run_step (lm_stepLimited lp_table lp_operations))" x))
		(define (free x) (str "(run_step (lf_step lp_table lp_operations))" x))
		(theorem F lfeRun ((v w set)) (str "lfeOk v /\\ iterEdge v w " (eager " -> lfeOk w /\\ iterEdge v w ") (free ""))
			(open '(Lsyl ioRunAt anr)
				(list '(s h t k)
					(note `(Lsyl lfeOkOf (iand ,(fst (up 1)) ,(fst (fst 'anr))))
						(open (snd (at 2 1))
							(list '(e)
								(cases* 'anr
									(let ((v= (fst (fst (at 4 1)))) (w= (snd (fst (at 4 1)))) (step `(iand ,(at 4 2) ,(fst 'anr))))
										`(iand ,(ex '(t k) `(iand ,w= (Lsyl lfeFine ,step)))
											(Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,(sym v=) ,(sym w=))
												(Lsyl (xRunI xSetS xSetS xSetS xSetS xSetS) (iand (Lsyl lfeMayIn (Lsyl lfeDoes ,step)) ,(snd 'anr)))))))
									`(sylc absurd (La1i lfeNoUb) ,(fst 'anr)))))))))
		(def F local lfePath ((x set) (dummy v set)) class (str "{v | lfeOk v /\\ io_chain x " (free " v}")))
		(theorem F lfePathAt ((x v set)) (str "v ec. lfePath x <-> lfeOk v /\\ io_chain x " (free " v")) '(!! mBeta u1 (aneqd (Lsyl lfeOkC (bi2i mSetEq)) ioRC)))
		(theorem F lfePathStep ((G wff) (x v w set)) (str "(G /\\ v ec. lfePath x) /\\ iterEdge v w " (eager " -> w ec. lfePath x"))
			(note '(Lsyl (bi1i lfePathAt) (Lsyl anr anl))
				(note `(Lsyl lfeRun (iand ,(fst 'anr) ,(snd 'anl)))
					`(Lsyl (bi2i lfePathAt) (iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd (at 2 1)) ,(snd 'anr))))))))
		(def F local lfeStart ((E S class)) wff #"S = lm_ev E mz (pr lm_kRun mz)")
		(theorem F lfeStartC ((E S T class)) #"S = T -> (lfeStart E S <-> lfeStart E T)" (proof (by congr)))
		(theorem F lfeStartAt ((E class) (s set)) #"s ec. lm_start E <-> lfeStart E s" '(ax_mp mEqId (!! indBeta t1 lfeStartC)))
		(define F (add-decided F 'lfeStartFine '((p s set)) (str (fine 3 'p) " /\\ s = lm_ev p mz (pr lm_kRun mz) -> " (fine 6 's))))
		(theorem F lfeStarts ((i p s x set)) #"(lm_text i p /\ s ec. lm_start p) /\ x = pr s mz -> x ec. lfePath x"
			`(Lsyl (bi2i lfePathAt) (iand
				(!! xPut s1 xSetS (!! xPut h1 ,(num-set 0)
					(iand ,(tr (snd (up 2)) `(sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))))
						(mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,(at 2 1)))
							(Lsyl lfeStartFine (iand (Lsyl ltTextFine ,(fst (fst (up 2)))) (Lsyl (bi1i lfeStartAt) ,(snd (fst (up 2))))))))))
				(Lsyl ioR0 ,refl))))
		(theorem F lfeTrace ((i p h set)) #"lm_text i p /\ h ec. lm_limited lp_table lp_operations p -> h ec. lf_limited lp_table lp_operations p"
			(open '(Lsyl (bi1i (!! xTracesAt s t x y n)) anr)
				(list '(s t x y n)
					(let ((starts (fst 'anr)))
						(open `(Lsyl anr (Lsyl (bi1i lfePathAt) (Lsyl (!! ioInd v w lfePathStep) (iand
								(iand (La1i tru) (Lsyl lfeStarts (iand (iand ,(fst (up 1)) ,(fst starts)) ,(fst (snd starts)))))
								,(ex '(n) (snd 'anr))))))
							(list '(m) `(Lsyl (bi2i (!! xTracesAt s t x y m)) ,(ex '(s t x y m) `(iand ,(fst (at 2 1)) anr)))))))))
		(theorem F lfeMayStopIn ((S class) (e set)) #"mz e. traces (lm_start e) S"
			`(ax_mp tru (!! opsUse s (La1i ,(tset '(0 e 0 (6 . 0) . 0))) (!! opsUse h (La1i ,(num-set 0))
				(sylc xElL anr (Lsyl sx_elOf (Lsyl xTrace0 (iand (Lsyl (bi2i lfeStartAt) ,(at 2 1)) anr))))))))
		(theorem F lfeMayStop ((P O class) (e set)) #"mz e. lm_limited P O e" 'lfeMayStopIn)
		(theorem F lfeFreeMayStop ((P O class) (e set)) #"mz e. lf_limited P O e" 'lfeMayStopIn)
		(theorem F pub lf_eagerIsAllowed ((i p set)) #"lm_text i p -> refines (lm_limited lp_table lp_operations p) (lf_limited lp_table lp_operations p)"
			'(iand (La1i (ax_1 lfeMayStop)) (!! iald h (exp lfeTrace))))

		(def F lf_correct ((K class) (dummy i o p set)) wff
			#"A. i A. o (pr i o e. K -> E. p (lm_text i p /\ refines (elf_regTraces o) (lm_linux (lf_limited lp_table lp_operations p))))")
		(def F lf_wasmCorrect ((K class) (dummy i o p set)) wff
			#"A. i A. o (pr i o e. K -> E. p (lm_text i p /\ refines (wasm_traces o) (lm_wasip1 (lf_limited lp_table lp_operations p))))")))
