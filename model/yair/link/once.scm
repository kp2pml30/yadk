(define-library (model yair link once)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(prefix (only (model yair link link) F) model/yair/link/link:))
	(export F)
	(begin
		(define F (unit "model/yair/link/once"))
		(import-unit F model/yair/link/link:F)
		(define (str . xs) (foldr string-append "" xs))
		(define Z '(xSetN pZeroNat))
		(define (sym p) `(opsSym ,p))
		(def F yl_once ((T A class) (dummy h e f set)) wff
			#"A. h A. e A. f (pr e h e. T /\ pr f h e. T -> pr e f e. A)")
		(def F yl_alike ((dummy a b f n r s d o set)) class
			#"relationClass a b (a = b \/ (E. f E. n E. r E. s E. d E. o (a = linux_amd64_readEvent f n r d /\ b = linux_amd64_readEvent f n s o) \/ E. f E. d E. r E. s (a = linux_amd64_writeEvent f d r /\ b = linux_amd64_writeEvent f d s)))")
		(def F yl_exact ((Q R A class) (dummy e f set)) wff
			#"A. e A. f (pr e f e. A /\ (yl_eventOf Q R e \/ yl_eventOf Q R f) -> e = f)")
		(define (event-eq p) `(Lsyl congr_yl_eventOf ,(iands same same p)))

		(theorem F onPut ((A C class) (y set)) #"y = A /\ y ec. C -> A e. C"
			(named (wits `((z1 ,V)) `(Lsyl (!! ylMemR z1) (iand (mEqTrd anr ,(fst (up 1))) (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) ,(snd (up 1))))))))
		(theorem F onOnce ((T A class) (h e f set)) #"yl_once T A /\ (pr e h e. T /\ pr f h e. T) -> pr e f e. A"
			(named (wits `((h1 ,V) (e1 ,V) (f1 ,V))
				`(mpbid (Lsyl ylElL ,(cong2 (at 3 2) (at 3 3))) (Lmpd
					(iand (mpbird (Lsyl ylElL ,(cong2 (at 3 2) (at 3 1))) ,(fst (snd (up 3))))
						(mpbird (Lsyl ylElL ,(cong2 (at 3 3) (at 3 1))) ,(snd (snd (up 3)))))
					,(all-of '(h1 e1 f1) (fst (up 3))))))))
		(theorem F onExact ((Q R A class) (e f set)) #"yl_exact Q R A /\ (pr e f e. A /\ yl_eventOf Q R f) -> e = f"
			(named (wits `((e1 ,V) (f1 ,V))
				`(mEqTrd (opsSym ,(at 2 1)) (mEqTrd (Lmpd
					(iand (mpbird (Lsyl ylElL ,(cong2 (at 2 1) (at 2 2))) ,(fst (snd (up 2))))
						(orrd (mpbird ,(event-eq (at 2 2)) ,(snd (snd (up 2))))))
					,(all-of '(e1 f1) (fst (up 2)))) ,(at 2 2))))))

		# The histories of an open program T from which all is known: 2 events after 1 history, 1 of them of the interface, are equal
		(def F local onFix ((T A Q R class)) wff #"yl_once T A /\ yl_exact Q R A")
		(theorem F onNext ((T A Q R class) (h e f set)) #"onFix T A Q R /\ ((pr e h e. T /\ pr f h e. T) /\ yl_eventOf Q R f) -> e = f"
			`(Lsyl onExact (iand ,(snd 'anl) (iand (Lsyl onOnce (iand ,(fst 'anl) ,(fst 'anr))) ,(snd 'anr)))))

		# More events of the interface
		(def F local onAdds ((Q R class) (dummy x y e set)) class #"relationClass x y (E. e (y = pr e x /\ yl_eventOf Q R e))")
		(theorem F onAddsAt ((Q R class) (x y set) (bound e set)) #"iterEdge x y (onAdds Q R) <-> E. e (y = pr e x /\ yl_eventOf Q R e)"
			`(!! relationAt a b @ exp @ !! exeqd e @ aneq1d @ bitrd (Lsyl Teqeq1 ,(eqs 'anr)) (Lsyl Teqeq2 (Lsyl xEq2 ,(eqs 'anl)))))
		(theorem F onAddsI ((Q R class) (x y e set)) #"y = pr e x /\ yl_eventOf Q R e -> iterEdge x y (onAdds Q R)"
			(named `(Lsyl (bi2i (!! onAddsAt e1)) ,(put-as 'e1 V `(iand (mEqTrd ,(fst (up 1)) (Lsyl xEq1 (opsSym anr))) (mpbird ,(event-eq 'anr) ,(snd (up 1))))))))
		(theorem F onTail ((I S class) (e k y set)) #"y ec. traces I S /\ y = pr e k -> k ec. traces I S"
			`(Lsyl traces_tail (Lsyl onPut (iand anr anl))))
		(def F local onHad ((T class) (a set) (dummy y set)) class #"{y | y ec. T -> a ec. T}")
		(theorem F onHadAt ((T class) (a y set)) #"y ec. onHad T a <-> (y ec. T -> a ec. T)" '(!! mBeta x (imeq1d xClel)))
		(theorem F onHadS ((I S Q R class) (a set) (bound v w set)) #"(T. /\ v ec. onHad (traces I S) a) /\ iterEdge v w (onAdds Q R) -> w ec. onHad (traces I S) a"
			(named `(Lsyl (bi2i onHadAt) (exp ,(uses '(e1) `(Lsyl (bi1i (!! onAddsAt e1)) ,(snd 'anl))
				`(Lmpd (Lsyl onTail (iand ,(snd (up 1)) ,(fst 'anr))) (Lsyl (bi1i onHadAt) ,(snd (fst (fst (up 1)))))))))))
		(theorem F onDown ((I S Q R class) (a y set)) #"io_chain a (onAdds Q R) y /\ y ec. traces I S -> a ec. traces I S"
			(named `(Lmpd anr (Lsyl (bi1i onHadAt) (Lsyl (!! ioInd v w onHadS) (iand (iand (La1i tru) (Lsyl (bi2i onHadAt) (La1i Lid))) anl))))))
		# From a, where the interface may do the 1st event of y, or another event is next
		(theorem F onHead ((I S A Q R class) (a y f k set))
			#"(onFix (traces I S) A Q R /\ (io_chain a (onAdds Q R) y /\ y ec. traces I S)) /\ (k = pr f a /\ k ec. traces I S) -> y = a \/ (yl_eventOf Q R f /\ io_chain k (onAdds Q R) y)"
			(named (split-ex `(Lsyl (!! ylHead t1) ,(fst (snd 'anl))) '(orld anr) '(t1)
				(uses '(e1) `(Lsyl (bi1i (!! onAddsAt e1)) ,(fst 'anr))
					(note `(Lsyl onNext (iand ,(fst (fst (up 2))) (iand (iand
							(Lsyl onPut (iand ,(fst (snd (up 2))) ,(snd (snd (up 2)))))
							(Lsyl onPut (iand ,(fst 'anr) (Lsyl onDown (iand ,(snd (at 2 1)) ,(snd (snd (fst (up 2)))))))))
							,(snd 'anr))))
						`(orrd (iand (mpbird ,(event-eq 'anr) ,(snd (at 3 2)))
							(mpbid (Lsyl ylChainL (Lsyl (bi1i mSetEq) (mEqTrd ,(fst (at 3 2)) (mEqTrd (Lsyl xEq1 (opsSym anr)) (opsSym ,(fst (snd (up 3)))))))) ,(snd (at 3 1))))))))))
		(theorem F onGrow ((I S A Q R class) (a y f k set))
			#"(onFix (traces I S) A Q R /\ (io_chain a (onAdds Q R) y /\ y ec. traces I S)) /\ (k = pr f a /\ k ec. traces I S) -> y = a \/ io_chain k (onAdds Q R) y"
			(split 'onHead '(orld anr) `(orrd ,(snd 'anr))))
		(theorem F onStay ((I S A Q R class) (a y f k set))
			#"((onFix (traces I S) A Q R /\ (io_chain a (onAdds Q R) y /\ y ec. traces I S)) /\ (k = pr f a /\ k ec. traces I S)) /\ ~ yl_eventOf Q R f -> y = a"
			(split '(Lsyl onHead anl) 'anr `(sylc absurd ,(snd (up 1)) ,(fst 'anr))))

		# What a pair <u, l> of `yl_cause Q R mz` has, by induction: an l that is empty, one with a last event g, and 2 of 1 l
		(def F local onEnd ((Q R class) (g k u set) (dummy c d set)) wff
			#"E. c E. d (((pr c k e. yl_cause Q R mz /\ ~ yl_eventOf Q R g) /\ d = pr g c) /\ io_chain d (onAdds Q R) u)")
		(def F local onNil ((Q R class) (z set) (dummy w u l set)) class
			#"{w | w ec. yl_cause Q R mz /\ A. u A. l (w = pr u l -> l = mz -> io_chain z (onAdds Q R) u)}")
		(def F local onLast ((Q R class) (g k set) (dummy w u l set)) class
			#"{w | w ec. yl_cause Q R mz /\ A. u A. l (w = pr u l -> l = pr g k -> onEnd Q R g k u)}")
		(def F local onLine ((T Q R class) (dummy w u l v set)) class
			#"{w | w ec. yl_cause Q R mz /\ A. u A. l (w = pr u l -> A. v (u ec. T /\ (pr v l e. yl_cause Q R mz /\ v ec. T) -> io_chain u (onAdds Q R) v \/ io_chain v (onAdds Q R) u))}")
		(define at-proof '(!! mBeta y @ aneqd xClel (!! aleqd u @ !! aleqd l @ imeq1d (Lsyl Teqeq1 (bi2i mSetEq)))))
		(define (in-proof at) `(Lmpd anr (Lsyl (!! eal l) (Lsyl (!! eal u) (Lsyl anr (Lsyl (bi1i ,at) anl))))))
		(theorem F onNilAt ((Q R class) (z w set) (bound u l set))
			#"w ec. onNil Q R z <-> w ec. yl_cause Q R mz /\ A. u A. l (w = pr u l -> l = mz -> io_chain z (onAdds Q R) u)" at-proof)
		(theorem F onLastAt ((Q R class) (g k w set) (bound u l set))
			#"w ec. onLast Q R g k <-> w ec. yl_cause Q R mz /\ A. u A. l (w = pr u l -> l = pr g k -> onEnd Q R g k u)" at-proof)
		(theorem F onLineAt ((T Q R class) (w set) (bound u l v set))
			#"w ec. onLine T Q R <-> w ec. yl_cause Q R mz /\ A. u A. l (w = pr u l -> A. v (u ec. T /\ (pr v l e. yl_cause Q R mz /\ v ec. T) -> io_chain u (onAdds Q R) v \/ io_chain v (onAdds Q R) u))" at-proof)
		(theorem F onNilIn ((Q R class) (z w set) (bound u l set))
			#"w ec. onNil Q R z /\ w = pr u l -> l = mz -> io_chain z (onAdds Q R) u" (in-proof '(!! onNilAt u l)))
		(theorem F onLastIn ((Q R class) (g k w set) (bound u l set))
			#"w ec. onLast Q R g k /\ w = pr u l -> l = pr g k -> onEnd Q R g k u" (in-proof '(!! onLastAt u l)))
		(theorem F onLineIn ((T Q R class) (w set) (bound u l v set))
			#"w ec. onLine T Q R /\ w = pr u l -> A. v (u ec. T /\ (pr v l e. yl_cause Q R mz /\ v ec. T) -> io_chain u (onAdds Q R) v \/ io_chain v (onAdds Q R) u)"
			(in-proof '(!! onLineAt u l v)))
		(theorem F onEndMore ((Q R class) (g k u e x set)) #"onEnd Q R g k u /\ (x = pr e u /\ yl_eventOf Q R e) -> onEnd Q R g k x"
			(named (uses '(c d) 'anl (ex '(c d) `(iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) (Lsyl onAddsI ,(snd (up 1))))))))))

		# A step of a pair: 3 deep are w = pr u1 l1, v = pr u2 l2 and the case of the edge. OWN and BOTH take u1 = and l1 =
		(define (go rule own both)
			(let ((ends (λ (B b) (inj V V B b (tr2 (at 3 1) (snd 'anr))))))
				(named `(Lsyl (bi2i ,rule) (iand (Lsyl ylCauseS (iand (Lsyl anl (Lsyl (bi1i ,rule) ,(snd 'anl))) anr))
					(!! iald u1 (!! iald l1 (exp
						,(el `(Lsyl (bi1i (!! ylCauseEdgeAt u2 l2 e2 f2 t2)) ,(snd (up 1))) (el-ex '(u2 l2 e2) (el-and (el-or
							(el-or (leaf (own (ends (vars 2) V))) (leaf (both (ends (vars 2) (vars 2)))))
							(el-ex '(f2 t2) (leaf `(Lsyl xNone (iand ,same ,(snd (fst 'anr))))))))))))))))))
		(define (down k p) `(Lsyl ,p ,(up k)))
		# what the old pair has
		(define (old rule d) `(Lsyl ,rule (iand ,(snd (fst (up d))) ,(at d 2))))
		(define (adds d is) `(Lsyl onAddsI (iand ,(down (- d 3) (fst is)) ,(fst (at d 3)))))
		(theorem F onNilS ((Q R class) (z set) (bound v w set)) #"(T. /\ v ec. onNil Q R z) /\ iterEdge v w (yl_causeEdge Q R mz) -> w ec. onNil Q R z"
			(go '(!! onNilAt u1 l1)
				(λ (is) `(exp (Lsyl ioRS (iand (Lmpd (mEqTrd (opsSym ,(down 1 (snd is))) anr) ,(old '(!! onNilIn u2 l2) 4)) ,(adds 4 is)))))
				(λ (is) `(exp (sylc absurd (La1i (xPairNe ,V)) (mEqTrd (opsSym ,(down 1 (snd is))) anr))))))
		(theorem F onLastS ((Q R class) (g k set) (bound v w set))
			#"(T. /\ v ec. onLast Q R g k) /\ iterEdge v w (yl_causeEdge Q R mz) -> w ec. onLast Q R g k"
			(go '(!! onLastAt u1 l1)
				(λ (is) `(exp (Lsyl onEndMore (iand (Lmpd (mEqTrd (opsSym ,(down 1 (snd is))) anr) ,(old '(!! onLastIn u2 l2) 4)) (iand ,(down 1 (fst is)) ,(fst (at 4 3)))))))
				(λ (is) `(exp ,(note (inj V V V V `(mEqTrd (opsSym ,(down 1 (snd is))) anr))
					(put-as 'c V (put-as 'd (vars 2) `(iand (iand (iand
						(mpbird (Lsyl ylElL ,(cong2 (at 7 6) (sym (snd (at 7 5)))))
							(Lsyl onPut (iand ,(at 7 2) (Lsyl anl (Lsyl (bi1i (!! onLastAt u1 l1)) ,(snd (fst (up 7))))))))
						(mpbid (noteqd ,(event-eq (fst (at 7 5)))) ,(fst (at 7 3)))) anr)
						(Lsyl ioR0 (mEqTrd ,(down 4 (fst is)) (opsSym (mEqTrd anr ,(cong2 (sym (fst (at 7 5))) (at 7 6))))))))))))))
		# Induction from the empty pair
		(theorem F onStart ((Q R class) (w set) (bound z set))
			#"w ec. yl_cause Q R mz -> E. z ((z = pr mz mz /\ z ec. yl_cause Q R mz) /\ io_chain z (yl_causeEdge Q R mz) w)"
			(named `(Lsyl (!! eximi z (iand (iand anl (Lsyl ylMem (iand anl (La1i ylCauseNil)))) anr)) (bi1i (!! ylCauseAt z)))))
		(theorem F onEmpty ((z u l set)) #"(z = pr mz mz /\ z = pr u l) -> u = mz /\ l = mz"
			`(iand (opsSym ,(fst (inj Z Z V V (tr2 'anl 'anr)))) (opsSym ,(snd (inj Z Z V V (tr2 'anl 'anr))))))
		(define S2 (vars 2))
		# from the chain of <u, l>, whose start is empty; BASE has the start z1 = pr u1 l1 last
		(define (from-start given rule step in w-is base)
			(let ((nil `(!! iald u1 (!! iald l1 (exp ,(base `(Lsyl onEmpty (iand ,(fst (fst (at 3 2))) anr))))))))
				(wits `((w1 ,S2))
					(uses '(z1) `(Lsyl (!! onStart z1) (Lsyl ylMem (iand anr ,(down 1 w-is))))
						`(Lsyl ,in (iand
							(Lsyl (!! ioInd v w ,step) (iand (iand ,given (Lsyl (bi2i ,rule) (iand ,(snd (fst 'anr)) ,nil))) ,(snd 'anr)))
							,(at 2 1)))))))
		(theorem F onNilOf ((Q R class) (bound u l set) (z set)) #"pr u l e. yl_cause Q R mz /\ (l = mz /\ z = mz) -> io_chain z (onAdds Q R) u"
			(named `(Lmpd ,(fst 'anr) ,(from-start '(La1i tru) '(!! onNilAt u1 l1) 'onNilS '(!! onNilIn u l) 'anl
				(λ (is) `(exp (Lsyl ioR0 (mEqTrd ,(down 1 (fst is)) (opsSym ,(snd (snd (up 4))))))))))))
		(theorem F onLastOf ((Q R class) (bound u l set) (g k set)) #"pr u l e. yl_cause Q R mz /\ l = pr g k -> onEnd Q R g k u"
			(named `(Lmpd anr ,(from-start '(La1i tru) '(!! onLastAt u1 l1) 'onLastS '(!! onLastIn u l) 'anl
				(λ (is) `(exp (sylc absurd (La1i (xPairNe ,V)) (mEqTrd (opsSym anr) ,(down 1 (snd is))))))))))
		(theorem F onLineS ((I S A Q R class) (bound v w set))
			#"(onFix (traces I S) A Q R /\ v ec. onLine (traces I S) Q R) /\ iterEdge v w (yl_causeEdge Q R mz) -> w ec. onLine (traces I S) Q R"
			(let* ((fix (fst (fst (up 4)))) (u-in (fst (at 4 4))) (v-in (snd (snd (at 4 4)))) (v-of (fst (snd (at 4 4))))
					# what the old pair says of X, given that its u2 and X are histories and the pair of X
					(before (λ (d x u2-in x-of x-in) `(Lmpd (iand ,u2-in (iand ,x-of ,x-in)) (Lsyl (!! eal ,x) ,(old `(!! onLineIn u2 l2 ,x) d))))))
				(go '(!! onLineAt u1 l1 v1)
					(λ (is) `(!! iald v1 (exp ,(split
						(before 4 'v1 `(Lsyl onTail (iand ,u-in ,(down 1 (fst is)))) `(mpbid (Lsyl ylElL (Lsyl xEq2 ,(down 1 (snd is)))) ,v-of) v-in)
						(split `(Lsyl onGrow (iand (iand ,(down 1 fix) (iand anr ,(down 1 v-in))) (iand ,(down 2 (fst is)) ,(down 1 u-in))))
							`(orrd (Lsyl ioRS (iand (Lsyl ioR0 (opsSym anr)) ,(adds 6 is))))
							'(orld anr))
						`(orrd (Lsyl ioRS (iand anr ,(adds 5 is))))))))
					(λ (is) `(!! iald v1 (exp
						,(uses '(c d) `(Lsyl (!! onLastOf v1 l1) (iand ,v-of ,(down 1 (snd is))))
							(let* ((d-is (snd (fst 'anr))) (d-in `(Lsyl onDown (iand ,(snd 'anr) ,(down 1 v-in)))) (c-in `(Lsyl onTail (iand ,d-in ,d-is)))
									(u2-in `(Lsyl onTail (iand ,(down 1 u-in) ,(down 2 (fst is))))) (no (down 1 (fst (at 5 3)))) (no (fst (at 6 3)))
									(stay (λ (chain y-in k-is k-in) `(Lsyl onStay (iand (iand (iand ,(down 2 fix) (iand anr ,(down 1 y-in))) (iand ,(down 1 k-is) ,(down 1 k-in))) ,no))))
									# d is u1, given that c is u2
									(done (λ (c-is) `(orld (mpbid (Lsyl ylChainL (Lsyl (bi1i mSetEq) (mEqTrd ,(down 1 d-is) (mEqTrd (Lsyl xEq2 ,c-is) (opsSym ,(down 3 (fst is))))))) ,(down 1 (snd 'anr)))))))
								(split (before 5 'c u2-in (fst (fst (fst 'anr))) c-in)
									(done (stay #f c-in (down 2 (fst is)) (down 1 u-in)))
									(done (sym (stay #f u2-in d-is d-in))))))))))))
		(theorem F onLineOf ((I S A Q R class) (bound u v l set))
			#"(onFix (traces I S) A Q R /\ pr u l e. yl_cause Q R mz) /\ (u ec. traces I S /\ (pr v l e. yl_cause Q R mz /\ v ec. traces I S)) -> io_chain u (onAdds Q R) v \/ io_chain v (onAdds Q R) u"
			(named `(Lmpd anr (Lsyl (!! eal v) ,(from-start (fst (fst (up 2))) '(!! onLineAt u1 l1 v1) 'onLineS '(!! onLineIn u l v) (snd 'anl)
				(λ (is) `(!! iald v1 (exp (orld (Lsyl (!! onNilOf v1 l1) (iand ,(fst (snd 'anr)) (iand ,(down 1 (snd is)) ,(down 1 (fst is))))))))))))))

		# A history that one of T explains: before its last event is a history of T with the same event next
		(def F local onPrev ((T Q R class) (e h set) (dummy c set)) wff #"E. c ((pr c h e. yl_cause Q R mz /\ ~ yl_eventOf Q R e) /\ pr e c e. T)")
		(theorem F onTop ((I S Q R class) (e h set)) #"pr e h e. yl_img (yl_cause Q R mz) (traces I S) -> onPrev (traces I S) Q R e h"
			(named (wits `((x1 ,S2))
				(uses '(u1) `(Lsyl (bi1i (!! ylImgAt u1)) (Lsyl ylMem (iand anr anl)))
					(uses '(c d) `(Lsyl (!! onLastOf u1 x1) (iand ,(snd 'anr) ,(at 2 1)))
						(ex '(c) `(iand ,(fst (fst 'anr)) (Lsyl onPut (iand ,(snd (fst 'anr)) (Lsyl onDown (iand ,(snd 'anr) ,(fst (at 2 1))))))))))))) 
		(theorem F onSub ((T S A class)) #"refines T S /\ A e. T -> A e. S"
			(named (uses '(x1) '(Lsyl (bi1i (!! df_clel x1)) anr)
				`(Lsyl (!! ylMemR x1) (iand ,(fst 'anr) (Lmpd ,(snd 'anr) (Lsyl refines_at ,(fst (up 1)))))))))
		(theorem F onImg ((I S A Q R class)) #"onFix (traces I S) A Q R -> yl_once (yl_img (yl_cause Q R mz) (traces I S)) A"
			(named `(!! iald h1 (!! iald e1 (!! iald f1 (exp
				,(uses '(c1) `(Lsyl onTop ,(fst 'anr)) (uses '(c2) `(Lsyl onTop ,(snd (at 2 1)))
					(wits `((k1 ,S2) (k2 ,S2))
						(let* ((fix (fst (up 4))) (in1 (snd (at 5 2))) (in2 (snd (at 5 3)))
								(k1-in `(Lsyl ylMem (iand ,(at 5 4) ,in1))) (k2-in `(Lsyl ylMem (iand ,(at 5 5) ,in2)))
								(c1-in `(Lsyl onTail (iand ,k1-in ,(at 5 4)))) (c2-in `(Lsyl onTail (iand ,k2-in ,(at 5 5))))
								(end (λ (same) `(Lsyl onOnce (iand ,(down 1 (list 'Lsyl 'anl fix)) (iand ,(down 1 in1)
									(mpbid (Lsyl ylElL (Lsyl xEq2 ,same)) ,(down 1 in2)))))))
								(stay (λ (y-in k-is k-in no) `(Lsyl onStay (iand (iand (iand ,(down 1 fix) (iand anr ,(down 1 y-in))) (iand ,(down 1 k-is) ,(down 1 k-in))) ,(down 1 no))))))
							(split `(Lsyl (!! onLineOf c1 c2 h1) (iand (iand ,fix ,(fst (fst (at 5 2)))) (iand ,c1-in (iand ,(fst (fst (at 5 3))) ,c2-in))))
								(end (stay c2-in (at 5 4) k1-in (snd (fst (at 5 2)))))
								(end (sym (stay c1-in (at 5 5) k2-in (snd (fst (at 5 3)))))))))))))))))
		(theorem F pub yl_onceRefines ((T S A class)) #"refines T S -> yl_once S A -> yl_once T A"
			(named `(exp (!! iald h1 (!! iald e1 (!! iald f1 (exp (Lsyl onOnce (iand ,(snd (up 1)) (iand (Lsyl onSub (iand ,(fst (up 1)) ,(fst 'anr))) (Lsyl onSub (iand ,(fst (up 1)) ,(snd 'anr)))))))))))))
		(theorem F pub yl_linkOnce ((P1 P2 N1 X1 Q1 R1 N X Q R M Y O S A class) (links #"yl_links P1 P2 N1 X1 Q1 R1 mz N X Q R")
				(part #"yl_part M Y O S (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)") (safe #"yl_safe (yl_start P1 M) (yl_step P1 M Y O S)")
				(exact #"yl_exact Q1 R1 A") (once #"yl_once (yl_traces P1 M Y O S) A"))
			#"yl_once (yl_traces (yl_or P1 P2) N X Q R) A"
			'(ax_mp (ax_mp (iani once exact) onImg) (ax_mp (yl_link links part safe) yl_onceRefines)))
))
