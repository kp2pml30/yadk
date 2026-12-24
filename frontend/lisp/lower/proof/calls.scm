# What a machine that does 1 call of a platform at a time does is allowed on it
(define-library (frontend lisp lower proof calls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (frontend lisp source linux) F) frontend/lisp/source/linux:)
		(prefix (only (frontend sx baseline proof run) F) frontend/sx/baseline/proof/run:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/calls"))
		(import-unit F frontend/lisp/source/linux:F)
		(import-unit F frontend/sx/baseline/proof/run:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(define V 'xSetS)
		(define P2 (pS V V))
		(define P3 (pS V V V))
		(define Z (num 0))
		(define eq-set '(Lsyl Teqeq1 (bi2i mSetEq)))
		# eliminations prove X -> G -> Q, so that no context has X, whose bound names are then in use
		(define (el-ex names k) (foldr (λ (x k) `(!! eex ,x ,k)) k names))
		(define (el-and k) (list (quote xAnd) k))
		(define (el-note p k) `(Lcom12 (Lmpd ,p (exp (Lcom12 ,k)))))
		(define (leaf body) `(Lcom12 (exp ,body)))
		(define (exs names p) (foldr (λ (x p) `(!! exeqd ,x ,p)) p names))

		(def F lz_callStart ((I class) (dummy x s set)) class #"{x | E. s (s ec. I /\ x = pr s (pr mz mz))}")
		(def F lz_callRow ((E S class) (x y set) (dummy s g h e f t i k set)) wff
			(flat #"y = pr mz x \/ E. s E. g E. h (x = pr s (pr g h) /\ (
				E. t ((pr s (pr mz t) e. S /\ h = g) /\ y = pr mz (pr t (pr g h))) \/
				E. f E. t ((pr s (pr f t) e. S /\ ~ f = mz) /\ (pr f (pr g h) e. E /\ y = pr mz (pr t (pr h h)) \/
					E. e E. i E. k (((~ e = mz /\ i = pr e h) /\ (pr f (pr g k) e. E /\ io_chain i io_adds k)) /\ y = pr e (pr s (pr g i)))))))"))
		(def F lz_callStep ((E S class) (dummy x y set)) class #"relationClass x y (lz_callRow E S x y)")

		# -- What a run keeps: `S` is in s after the events j, whose calls are g, and the calls h are g or begin those of a next event

		(def F lz_eventStep ((E class) (dummy x y h g e k set)) class
			#"relationClass x y (E. h E. g E. e E. k ((x = pr h g /\ y = pr (pr e h) k) /\ pr e (pr g k) e. E))")
		(def F lz_callsOf ((E H class) (dummy x y h g k set)) class
			#"{g | E. x E. y E. h E. k (((x = pr mz mz /\ y = pr h k) /\ (h ec. H /\ io_chain x (lz_eventStep E) y)) /\ io_chain g io_adds k)}")
		(def F local lzAt ((E J G class) (dummy x y set)) wff #"E. x E. y ((x = pr mz mz /\ y = pr J G) /\ io_chain x (lz_eventStep E) y)")
		(def F local lzDue ((E S class) (s g h set) (dummy f t k set)) wff
			#"h = g \/ E. f E. t E. k ((pr s (pr f t) e. S /\ ~ f = mz) /\ (pr f (pr g k) e. E /\ io_chain h io_adds k))")
		(def F local lzOld ((E I S class) (s g h j set)) wff #"(skr_reach I S s j /\ lzAt E j g) /\ lzDue E S s g h")
		(def F local lzJ ((E I S class) (dummy y s g h j set)) class #"{y | E. s E. g E. h E. j (y = pr (pr s (pr g h)) h /\ lzOld E I S s g h j)}")
		(theorem F lzRowL ((E S class) (x y set)) #"y = pr mz x -> lz_callRow E S x y" (with-dummies (s g h e f t i k) (quote (orld Lid))))
		(theorem F lzDueL ((E S class) (s g h set)) #"h = g -> lzDue E S s g h" (with-dummies (f t k) (quote (orld Lid))))
		(theorem F lzJAt ((E I S class) (y set) (bound s g h j set))
			#"y ec. lzJ E I S <-> E. s E. g E. h E. j (y = pr (pr s (pr g h)) h /\ lzOld E I S s g h j)"
			`(!! mBeta x ,(exs '(s g h j) `(aneq1d ,eq-set))))
		(theorem F lzJI ((E I S class) (y set) (bound s g h j set)) #"y = pr (pr s (pr g h)) h /\ lzOld E I S s g h j -> y ec. lzJ E I S"
			`(Lsyl (bi2i (!! lzJAt s g h j)) ,(ex '(s g h j) 'Lid)))
		(theorem F lzChainL ((a b y set) (R class)) #"a =s b -> (io_chain a R y <-> io_chain b R y)" '(!! exeqd n (Lsyl foldInit Lid)))
		(theorem F lzAtC ((E J G K class)) #"G = K -> (lzAt E J G <-> lzAt E J K)" (exs '(x y) '(aneq1d (aneq2d (Lsyl Teqeq2 xEq2)))))
		(theorem F lzEventC ((E class) (f g b k set)) #"g = b -> (pr f (pr g k) e. E <-> pr f (pr b k) e. E)" (proof (by congr)))
		(theorem F lzOldC ((E I S class) (s g h j a b c set)) #"s = a /\ (g = b /\ h = c) -> (lzOld E I S s g h j <-> lzOld E I S a b c j)"
				`(aneqd (aneqd (Lsyl skrReachEq anl) (Lsyl lzAtC (Lsyl anl anr)))
					(oreqd (Teqeqd (Lsyl anr anr) (Lsyl anl anr))
						,(exs '(f t k) '(aneqd (aneq1d (Lsyl skrElL (Lsyl xEq1 anl)))
								(aneqd (Lsyl lzEventC (Lsyl anl anr)) (Lsyl lzChainL (Lsyl (bi1i mSetEq) (Lsyl anr anr)))))))))

		# the calls of 1 event more
		(theorem F lzEdge ((E class) (bound h g e k set)) #"pr e (pr g k) e. E -> pr (pr h g) (pr (pr e h) k) e. lz_eventStep E"
			(wits `((x ,P2) (y (xSetP ,P2 ,V)))
				`(Lsyl (!! xRelI x y ,P2 (xSetP ,P2 ,V))
					,(ex '(x y) `(iand (iand ,(at 2 1) ,(at 2 2)) ,(ex '(h g e k) `(iand (iand ,(at 2 1) ,(at 2 2)) ,(up 2))))))))
		(theorem F lzAtS ((E class) (bound f g h j set) (q set)) #"(lzAt E j g /\ pr f (pr g h) e. E) /\ q = pr f j -> lzAt E q h"
			(uses '(x y) '(Lsyl anl anl)
				(wits `((z (xSetP ,P2 ,V)))
					(ex '(x z)
						`(iand (iand ,(pth '(Lsyl anr anl) 'anl 'anl) (mEqTrd anr (Lsyl xEq1 (opsSym ,(pth (up 2) 'anr)))))
							(Lsyl ioRS (iand ,(pth '(Lsyl anr anl) 'anr)
								(Lsyl (bi2i xEdge) (sylc xElL (opsSym ,(cong2 (pth '(Lsyl anr anl) 'anl 'anr) 'anr))
									(Lsyl (!! lzEdge j g f h) ,(pth (up 2) 'anl 'anr)))))))))))

		# -- The 3 steps that do something

		(theorem F lzGo1 ((E I S class) (w set) (bound s g h j t set))
			#"(w = pr (pr t (pr g h)) h /\ lzOld E I S s g h j) /\ (pr s (pr mz t) e. S /\ h = g) -> w ec. lzJ E I S"
			`(Lsyl (!! lzJI t g h j)
				(iand ,(pth 'anl 'anl)
					(iand (iand (Lsyl skrReachS (iand ,(pth 'anl 'anr 'anl 'anl) (Lsyl (xRunI ,V ,V ,Z ,V ,V) (iand ,(pth 'anr 'anl) (La1i (orl (iani mEqId mEqId)))))))
							,(pth 'anl 'anr 'anl 'anr))
						(Lsyl lzDueL ,(pth (quote anr) (quote anr)))))))
		# a step with the event f, which Q has besides
		(theorem F lzReachS ((I S class) (s j f t q set)) #"(skr_reach I S s j /\ (pr s (pr f t) e. S /\ ~ f = mz)) /\ q = pr f j -> skr_reach I S t q"
			`(Lsyl skrReachS (iand ,(pth 'anl 'anl) (Lsyl (xRunI ,V ,V ,V ,V ,V) (iand ,(pth 'anl 'anr 'anl) (orrd (iand ,(pth 'anl 'anr 'anr) anr)))))))
		(theorem F lzGo2 ((E I S class) (w set) (bound s g h j t f set))
			#"(w = pr (pr t (pr h h)) h /\ lzOld E I S s g h j) /\ ((pr s (pr f t) e. S /\ ~ f = mz) /\ pr f (pr g h) e. E) -> w ec. lzJ E I S"
			(wits `((q ,P2) (m ,V))
				(let ((of (λ steps (apply pth (cons (up 2) steps)))))
					`(Lsyl (!! lzJI t m h q)
						(iand (mEqTrd ,(of 'anl 'anl) (Lsyl xEq1 (Lsyl xEq2 (Lsyl xEq1 (opsSym anr)))))
							(iand
								(iand (Lsyl lzReachS (iand (iand ,(of 'anl 'anr 'anl 'anl) ,(of 'anr 'anl)) ,(at 2 1)))
									(mpbird (Lsyl lzAtC anr) (Lsyl (!! lzAtS f g h j) (iand (iand ,(of 'anl 'anr 'anl 'anr) ,(of 'anr 'anr)) ,(at 2 1)))))
								(Lsyl lzDueL (opsSym anr))))))))
		(theorem F lzGo3 ((E I S class) (w set) (bound s g h i j t f k set))
			#"(w = pr (pr s (pr g i)) i /\ lzOld E I S s g h j) /\ ((pr s (pr f t) e. S /\ ~ f = mz) /\ (pr f (pr g k) e. E /\ io_chain i io_adds k)) -> w ec. lzJ E I S"
			`(Lsyl (!! lzJI s g i j)
				(iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anr 'anl) (orrd ,(ex '(f t k) 'anr))))))

		# -- A step of the machine

		(theorem F lzSame ((c l h set)) #"(c = mz /\ l = h \/ ~ c = mz /\ l = pr c h) /\ c = mz -> l = h"
			(split 'anl (snd 'anr) `(sylc absurd ,(fst 'anr) ,(snd (up 1)))))
		(theorem F lzMore ((c l h set)) #"(c = mz /\ l = h \/ ~ c = mz /\ l = pr c h) /\ ~ c = mz -> l = pr c h"
			(split 'anl `(sylc absurd ,(snd (up 1)) ,(fst 'anr)) (snd 'anr)))
		(theorem F lzDo ((E I S class) (a b c l w set) (bound s g h j set))
			#"((a = pr s (pr g h) /\ lzOld E I S s g h j) /\ (w = pr b l /\ pr a (pr c b) e. lz_callStep E S)) /\ (c = mz /\ l = h \/ ~ c = mz /\ l = pr c h) -> w ec. lzJ E I S"
			(let* ((of (λ (d . steps) (apply pth (cons (up d) steps))))
					(same (λ (d p) `(Lsyl lzSame (iand ,(of d 'anr) ,p))))
					(w-is (λ (d b l) `(mEqTrd ,(of d 'anl 'anr 'anl) ,(cong2 b l))))
					# what the step is, from the last fact Y = <C, B>
					(did (λ (d e E p) `(xInjD ,V ,V ,e ,E ,(tr2 (snd (at d 1)) p)))))
				(uses2 '(x y) `(Lsyl (!! xRelE x y ,V ,P2) ,(pth 'anl 'anr 'anr)) '()
					(el2 (at 2 2)
						`(exp ,(note (did 3 Z V 'anr)
								`(Lsyl (!! lzJI s g h j)
									(iand ,(w-is 4 `(mEqTrd ,(snd 'anr) (mEqTrd ,(fst (at 4 1)) ,(of 4 'anl 'anl 'anl))) (same 4 (fst 'anr)))
										,(of 4 'anl 'anl 'anr)))))
						`(Lcom12
							,(el-ex '(s1 g1 h1)
								(el-and
									(el-note `(xInjD ,V ,P2 ,V ,P2 ,(tr2 `(mEqTrd ,(fst (at 3 1)) ,(of 3 'anl 'anl 'anl)) 'anr))
										(el-note `(xInjD ,V ,V ,V ,V ,(snd 'anr))
											(el-note `(mpbid (Lsyl lzOldC (iand ,(fst (at 5 4)) ,(at 5 5))) ,(of 5 'anl 'anl 'anr))
												`(eori
													,(el-ex '(t)
														(leaf
															(note (did 7 Z P3 (snd 'anr))
																`(Lsyl (!! lzGo1 s1 g1 h1 j t)
																	(iand (iand ,(w-is 8 (snd 'anr) `(mEqTrd ,(same 8 (fst 'anr)) ,(snd (at 8 5)))) ,(at 8 6)) ,(fst (at 8 7)))))))
													,(el-ex '(f t)
														(el-and
															`(eori
																,(leaf
																	(note (did 8 Z P3 (snd 'anr))
																		`(Lsyl (!! lzGo2 s1 g1 h1 j t f)
																			(iand (iand ,(w-is 9 (snd 'anr) `(mEqTrd ,(same 9 (fst 'anr)) ,(snd (at 9 5)))) ,(at 9 6))
																				(iand ,(at 9 7) ,(fst (at 9 8)))))))
																,(el-ex '(e i k)
																	(leaf
																		(note (did 8 V P3 (snd 'anr))
																			`(Lsyl (!! lzGo3 s1 g1 h1 i j t f k)
																				(iand
																					(iand
																						,(w-is 9 (snd 'anr)
																							`(mEqTrd (Lsyl lzMore (iand ,(of 9 'anr) (mpbird (noteqd (Lsyl Teqeq1 ,(fst 'anr))) ,(pth (at 9 8) 'anl 'anl 'anl))))
																								,(to (cong2 (fst 'anr) (snd (at 9 5))) (pth (at 9 8) 'anl 'anl 'anr))))
																						,(at 9 6))
																					(iand ,(at 9 7) ,(pth (at 9 8) 'anl 'anr)))))))))))))))))))))
		(theorem F lzStay ((E S class) (a set) (bound p set)) #"E. p pr a p e. lz_callStep E S"
			`(ax_mp tru ,(put-as 'p (pS Z V)
					`(sylc xElL ,(cong2 refl '(opsSym anr))
						,(wits `((x ,V) (y ,(pS Z V)))
							`(Lsyl (!! xRelI x y ,V ,(pS Z V))
								,(ex '(x y) `(iand (iand ,(at 3 2) ,(at 3 3)) (Lsyl lzRowL (mEqTrd ,(at 3 3) (Lsyl xEq2 (opsSym ,(at 3 2)))))))))))))
		(theorem F lzJS ((G wff) (E I S class) (v w set)) #"(G /\ v ec. lzJ E I S) /\ iterEdge v w (run_step (lz_callStep E S)) -> w ec. lzJ E I S"
			(uses '(s g h j) `(Lsyl (bi1i (!! lzJAt s g h j)) ,(snd 'anl))
				(uses2 '(x y) `(Lsyl (!! xRelE x y ,V ,V) (Lsyl (bi1i xEdge) ,(snd (up 1)))) '(a m c b l)
					(note `(xInjD ,P3 ,V ,V ,V ,(tr2 `(mEqTrd ,(fst (at 3 2)) ,(fst (at 3 1))) (fst (fst 'anr))))
						(split (snd (at 4 3))
							`(Lsyl (!! lzDo s g h j)
								(iand (iand (iand (opsSym ,(fst (at 5 4))) ,(snd (at 5 1))) (iand ,(tr2 (snd (at 5 2)) (snd (fst (at 5 3)))) ,(fst 'anr)))
									(mpbird (oreqd (aneq2d (Lsyl Teqeq2 ,(snd (at 5 4)))) (aneq2d (Lsyl Teqeq2 (Lsyl xEq2 ,(snd (at 5 4)))))) ,(snd 'anr))))
							`(sylc absurd ,(snd (fst 'anr)) (La1i (!! lzStay p))))))))

		# -- A run from its start, and what its history is

		(theorem F lzStartAt ((I class) (b set) (bound s set)) #"b ec. lz_callStart I <-> E. s (s ec. I /\ b = pr s (pr mz mz))"
			`(!! mBeta x (!! exeqd s (aneq2d ,eq-set))))
		(theorem F lzAt0 ((E class) (j g set)) #"j = mz /\ g = mz -> lzAt E j g"
			(wits `((x ,(pS Z Z)) (y ,(pS Z Z)))
				(ex '(x y)
					`(iand (iand ,(at 2 1) (mEqTrd ,(at 2 2) ,(cong2 `(opsSym ,(fst (up 2))) `(opsSym ,(snd (up 2)))))) (Lsyl ioR0 ,(to (at 2 2) (at 2 1)))))))
		(theorem F lzJ0 ((E I S class) (x b set)) #"x = pr b mz /\ b ec. lz_callStart I -> x ec. lzJ E I S"
			(uses '(s) '(Lsyl (bi1i (!! lzStartAt s)) anr)
				(wits `((g ,Z) (h ,Z) (j ,Z))
					`(Lsyl (!! lzJI s g h j)
						(iand
							(mEqTrd ,(fst (up 4)) ,(cong2 `(mEqTrd ,(snd (at 4 1)) (Lsyl xEq2 ,(cong2 `(opsSym ,(at 4 2)) `(opsSym ,(at 4 3))))) `(opsSym ,(at 4 3))))
							(iand (iand (mpbird (Lsyl skrReachEqH anr) (Lsyl skrReach0 ,(fst (at 4 1)))) (Lsyl lzAt0 (iand anr ,(at 4 2))))
								(Lsyl lzDueL ,(to (at 4 3) (at 4 2)))))))))
		(theorem F lzLinuxAt ((E H class) (l set) (bound x y h k set))
			#"l ec. lz_callsOf E H <-> E. x E. y E. h E. k (((x = pr mz mz /\ y = pr h k) /\ (h ec. H /\ io_chain x (lz_eventStep E) y)) /\ io_chain l io_adds k)"
			`(!! mBeta z ,(exs '(x y h k) '(aneq2d lzChainL))))
		(theorem F lzMake ((E H class) (l set) (bound i k set)) #"(i ec. H /\ lzAt E i k) /\ io_chain l io_adds k -> l ec. lz_callsOf E H"
			(uses '(x y) (snd 'anl)
				`(Lsyl (bi2i (!! lzLinuxAt x y i k))
					,(ex '(x y i k) `(iand (iand ,(fst 'anr) (iand ,(fst (fst (up 1))) ,(snd 'anr))) ,(snd (up 1)))))))
		(theorem F lzOut ((E I S class) (y a l set)) #"y = pr a l /\ y ec. lzJ E I S -> l ec. lz_callsOf E (traces I S)"
			(uses '(s g h j) '(Lsyl (bi1i (!! lzJAt s g h j)) anr)
				(note `(xInjD ,V ,V ,P3 ,V ,(tr2 (fst (up 1)) (fst 'anr)))
					(let ((l=h (λ (d) (snd (at d 2)))) (old (λ (d . steps) (apply pth (ilist (at d 1) 'anr steps)))))
						(split-ex (old 2 'anr)
							`(Lsyl (!! lzMake j g)
								(iand (iand (Lsyl (!! skrOut1 s) (iand ,(old 3 'anl 'anl) (La1i mEqId))) ,(old 3 'anl 'anr))
									(Lsyl ioR0 (opsSym (mEqTrd ,(l=h 3) anr)))))
							'(f t k)
							(wits `((q ,P2))
								`(Lsyl (!! lzMake q k)
									(iand
										(iand
											(Lsyl (!! skrOut1 t) (iand (Lsyl lzReachS (iand (iand ,(old 4 'anl 'anl) ,(fst (at 4 3))) anr)) (La1i mEqId)))
											(Lsyl (!! lzAtS f g k j) (iand (iand ,(old 4 'anl 'anr) ,(pth (at 4 3) 'anr 'anl)) anr)))
										(mpbird (Lsyl lzChainL (Lsyl (bi1i mSetEq) ,(l=h 4))) ,(pth (at 4 3) 'anr 'anr))))))))))

		# the output starts if the input does
		(theorem F lzStarts ((E I S class)) #"mz e. lz_callsOf E (traces I S) -> mz e. traces (lz_callStart I) (lz_callStep E S)"
			(uses '(x) '(Lsyl (bi1i (!! df_clel x)) Lid)
				(uses '(x1 y1 h k) '(Lsyl (bi1i (!! lzLinuxAt x1 y1 h k)) (Lsyl anr anr))
					(uses '(s t x2 y2 n) `(Lsyl (bi1i (!! xTracesAt s t x2 y2 n)) ,(pth 'anr 'anl 'anr 'anl))
						(wits `((b ,(pS V Z Z)))
							`(Lsyl (bi2i (!! df_clel x)) (Lsyl (!! iex x)
								(iand ,(fst (at 4 1))
									(Lsyl xTrace0 (iand (Lsyl (bi2i (!! lzStartAt s)) ,(ex '(s) `(iand ,(pth (at 4 3) 'anl 'anl) anr))) ,(fst (at 4 1))))))))))))
		(theorem F lzEnds ((E I S class) (h set)) #"h ec. traces (lz_callStart I) (lz_callStep E S) -> h ec. lz_callsOf E (traces I S)"
			(uses '(b t x y n) '(Lsyl (bi1i (!! xTracesAt b t x y n)) Lid)
				`(Lsyl lzOut
					(iand ,(pth 'anr 'anl 'anr 'anr)
						(Lsyl (!! xReach v w lzJS)
							(iand (iand (La1i tru) (Lsyl lzJ0 (iand ,(pth 'anr 'anl 'anr 'anl) ,(pth 'anr 'anl 'anl)))) ,(pth 'anr 'anr)))))))
		(theorem F pub lz_callsRefine ((E I S class)) #"refines (traces (lz_callStart I) (lz_callStep E S)) (lz_callsOf E (traces I S))"
			'(iani lzStarts (!! ax_gen h lzEnds)))

		# -- Linux
		(def F lz_linuxCalls ((dummy x e g h set)) class #"{x | E. e E. g E. h (x = pr e (pr g h) /\ lk_event e g h)}")
		(def F local lzLinuxRow ((X class) (dummy e g h set)) wff #"E. e E. g E. h (X = pr e (pr g h) /\ lk_event e g h)")
		(theorem F lzLinuxRowC ((X Z class)) #"X = Z -> (lzLinuxRow X <-> lzLinuxRow Z)" (proof (by congr)))
		(theorem F lzLinuxRowE ((X class) (bound e g h set)) #"lzLinuxRow X -> E. e E. g E. h (X = pr e (pr g h) /\ lk_event e g h)" 'Lid)
		(theorem F lzLinuxRowI ((X class) (bound e g h set)) #"X = pr e (pr g h) /\ lk_event e g h -> lzLinuxRow X" (ex '(e g h) 'Lid))
		(theorem F lzLinuxIn1 ((x1 set) (bound x e g h set)) #"x1 ec. lz_linuxCalls <-> E. e E. g E. h (x1 = pr e (pr g h) /\ lk_event e g h)"
			`(!! mBeta x ,(exs '(e g h) `(aneq1d ,eq-set))))
		(theorem F lzLinuxIn ((x1 set)) #"x1 ec. lz_linuxCalls <-> lzLinuxRow x1" '(!! lzLinuxIn1 x e g h))
		(theorem F lzEventAll ((e g h a b c set)) #"e = a /\ (g = b /\ h = c) -> (lk_event e g h <-> lk_event a b c)" (proof (by congr)))
		(theorem F lzLinuxTo ((e g h set)) #"lzLinuxRow (pr e (pr g h)) -> lk_event e g h"
			(uses '(e1 g1 h1) '(!! lzLinuxRowE e1 g1 h1)
				(note `(xInjD ,V ,P2 ,V ,P2 ,(fst 'anr))
					`(mpbird (Lsyl lzEventAll (iand ,(fst 'anr) (xInjD ,V ,V ,V ,V ,(snd 'anr)))) ,(snd (at 2 1))))))
		(theorem F lzLinuxFrom ((e g h set)) #"lk_event e g h -> lzLinuxRow (pr e (pr g h))"
			(wits `((e1 ,V) (g1 ,V) (h1 ,V))
				`(Lsyl (!! lzLinuxRowI e1 g1 h1)
					(iand (opsSym ,(cong2 (at 3 1) (cong2 (at 3 2) (at 3 3)))) (mpbird (Lsyl lzEventAll (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(up 3))))))
		(theorem F lzLinuxOf ((X class)) #"X e. lz_linuxCalls -> lzLinuxRow X"
			(uses '(x) '(bi1i (!! df_clel x)) `(mpbid (Lsyl lzLinuxRowC ,(fst 'anr)) (Lsyl (bi1i lzLinuxIn) ,(snd 'anr)))))
		(theorem F lzLinuxInto ((X class) (hX #"xSet X")) #"lzLinuxRow X -> X e. lz_linuxCalls"
			'(!! opsUse x (La1i hX) (Lsyl (bi2i (!! df_clel x)) (Lsyl (!! iex x) (iand anr (Lsyl (bi2i lzLinuxIn) (mpbird (Lsyl lzLinuxRowC anr) anl)))))))
		(theorem F pub lz_linuxCallsAt ((e g h set)) #"pr e (pr g h) e. lz_linuxCalls <-> lk_event e g h"
			`(ibii (Lsyl lzLinuxTo lzLinuxOf) (Lsyl (lzLinuxInto ,P3) lzLinuxFrom)))
		(theorem F lzRelCong ((bound x y set) (P Q (wff x y)) (h #"P <-> Q")) #"relationClass x y P = relationClass x y Q"
			'(ax_mp tru (!! mAbsCond x1 (!! exeqd x (!! exeqd y (aneq2d (La1i h)))))))
		(theorem F lzLinuxStep () #"lz_eventStep lz_linuxCalls = lk_step"
			`(!! lzRelCong x y (ax_mp tru ,(exs '(h g e k) '(aneq2d (La1i lz_linuxCallsAt))))))
		(theorem F lzChainR ((R S class) (x y set)) #"R = S -> (io_chain x R y <-> io_chain x S y)" (proof (by congr)))
		(theorem F pub lz_linuxIs ((H class)) #"lz_callsOf lz_linuxCalls H = lm_linux H"
			`(ax_mp tru (!! mAbsCond g ,(exs '(x y h k) '(aneq1d (aneq2d (aneq2d (La1i (ax_mp lzLinuxStep lzChainR)))))))))
		(theorem F pub lz_callsReach ((E I S class) (s p h set) (bound j set)) #"skr_reach (lz_callStart I) (lz_callStep E S) (pr s p) h -> E. j skr_reach I S s j"
			(uses '(b x y) 'Lid
				(uses '(a g l i)
					`(Lsyl (bi1i (!! lzJAt a g l i))
						(Lsyl (!! ioInd v w lzJS) (iand (iand (La1i tru) (Lsyl lzJ0 (iand ,(pth 'anr 'anl 'anr 'anl) ,(pth 'anr 'anl 'anl)))) ,(pth 'anr 'anr))))
					(put-as 'j V
						`(mpbird (Lsyl skrReachEqH anr)
							(mpbird (Lsyl skrReachEq ,(fst `(xInjD ,V ,V ,V ,P2 ,(fst `(xInjD ,P2 ,V ,P3 ,V ,(tr2 (pth (at 3 1) 'anl 'anr 'anr) (fst (at 3 2)))))))) ,(pth (at 3 2) 'anr 'anl 'anl)))))))
))
