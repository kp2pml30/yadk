# `io_tracesSay` is an invariant of the run: what the history says of each kind of state, `ioJ`
(define-library (model linux io-history)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model linux io) F) model/linux/io:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:))
	(export F)
	(begin
		(define F (unit "model/linux/io-history"))
		(import-unit F model/linux/io:F)
		(import-unit F model/yair/bottom/example:F)

		# A context is G /\ P1 /\ ... /\ Pd; `(at d i)` proves Pi in it, `(up k)` drops the last k
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		# BODY in the context with P added; `uses` adds P once the names of its E. are taken
		(define (note p body) (list 'Lmpd p (list 'exp body)))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (uses names p body) (list 'Lmpd p (list 'Lcom12 (el-ex names (list 'Lcom12 (list 'exp body))))))
		(define (split p l r) (list 'Lmpd p (list 'eord (list 'exp l) (list 'exp r))))
		(define (case-ex names body) (list 'Lcom12 (el-ex names (list 'Lcom12 (list 'exp body)))))
		# The 2nd case is E. NAMES R, which is not kept, as its names are in use then
		(define (split-ex p l names r) (list 'Lmpd p (list 'eord (list 'exp l) (case-ex names r))))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		(define (wits xs body)
			(foldr (λ (x body) (list '!! 'opsUse (car x) (list 'La1i (cadr x)) body)) body xs))
		(define (cong2 a b) (list 'sylc 'xPairEq a b))
		(define (to a b) (list 'mEqTrd a (list 'opsSym b)))
		(define (tr2 a b) (list 'sylc 'Teqtr3 a b))
		(define (eqs p) (list 'Lsyl '(bi2i mSetEq) p))
		# Numerals: that N is one, that it is a set, and that 2 differ
		(define (nat n)
			(if (= n 0) 'pZeroNat (list (if (= (modulo n 2) 0) 'gd0 'gd1) (nat (quotient n 2)))))
		(define (suc n)
			(let ((h (quotient n 2)))
				(cond
					((= n 0) '(Teqcom Tb10))
					((= (modulo n 2) 0) (list 'Tsucb0 (nat h)))
					(else (list 'Teqtr (list 'Tsucb1 (nat h)) (list 'Tb0eq (suc h)))))))
		(define (add a b)
			(lets ((x (quotient a 2)) (y (quotient b 2)) (nx (nat x)) (ny (nat y)) (i (modulo a 2)) (j (modulo b 2)))
				(cond
					((= a 0) (list 'Tadd01 (nat b)))
					((= b 0) (list 'Tadd0 (nat a)))
					((= (+ i j) 0) (list 'Teqtr (list 'Taddb00 nx ny) (list 'Tb0eq (add x y))))
					((= i 0) (list 'Teqtr (list 'Taddb01 nx ny) (list 'Tb1eq (add x y))))
					((= j 0) (list 'Teqtr (list 'Taddb10 nx ny) (list 'Tb1eq (add x y))))
					(else
						(list 'Teqtr (list 'Taddb11 nx ny)
							(list 'Tb0eq (list 'Teqtr (list 'Tsuceq (add x y)) (suc (+ x y)))))))))
		(define (lt a b)
			(let ((d (- (- b a) 1)))
				(list 'gLt (nat d) (list 'Teqtr (list 'Taddeq1 (suc a)) (add (+ a 1) d)))))
		(define (ne a b)
			(if (< a b) (list 'xLtNe (nat a) (lt a b)) (list 'mt 'Teqcom (list 'xLtNe (nat b) (lt b a)))))
		(define (N n) (list 'xSetN (nat n)))
		(define Z (N 0))
		# The parts of 2 equal tuples, whose parts are the sets AS and BS
		(define (pS xs) (if (null? (cdr xs)) (car xs) (list 'xSetP (car xs) (pS (cdr xs)))))
		(define (parts as bs e)
			(if (null? (cdr as)) (list e)
				(let ((i (list 'xInjD (car as) (pS (cdr as)) (car bs) (pS (cdr bs)) e)))
					(cons (list 'Lsyl 'anl i) (parts (cdr as) (cdr bs) (list 'Lsyl 'anr i))))))
		# Anything, from X = <I, ..> and X = <J, ..> for numerals I and J
		(define (clash i j e f) (list 'xTag (N i) (N j) (ne i j) e f))
		(define (inj2 a b c d e) (list 'xInjD a b c d e))
		(define (inj e) (inj2 'xSetS 'xSetS 'xSetS 'xSetS e))
		# Anything, from mz = <a, B>
		(define (no-pair p) (list 'sylc 'absurd '(La1i (xPairNe xSetS)) (list 'opsSym p)))
		# `d` for `b` in the goal E. d P, from a proof of P in the context with `d = b` added
		(define (put-as d b body)
			(list '! 'put d b '_ '_ (list 'Lcom12 (list 'exp (note (eqs 'anr) body)))))

		# Chains: 0 steps, 1 more, the last step, and induction
		(def F io_chain ((x set) (R class) (y set) (dummy n set)) wff #"E. n foldVal x R n y")
		(theorem F ioR0 ((x y set) (R class)) #"y = x -> io_chain x R y"
			'(!! opsUse e (La1i emptySet) @ Lsyl (!! iex e) @ mpbird (Lsyl foldR (Lsyl (bi1i mSetEq) anl)) (Lsyl foldZero anr)))
		(theorem F ioRC ((x a b set) (R class)) #"a =s b -> (io_chain x R a <-> io_chain x R b)"
			'(!! exeqd n foldR))
		(theorem F ioRSB ((x set) (bound v y set) (R class)) #"io_chain x R v /\ iterEdge v y R -> io_chain x R y"
			(uses '(n) 'anl
				(wits '((m successorExists)) (ex '(m) `(Lmpd ,(snd (up 2)) (sylc foldSucc ,(at 2 1) anr))))))
		(theorem F ioRS ((x v y set) (R class)) #"io_chain x R v /\ iterEdge v y R -> io_chain x R y"
			(wits '((a xSetS) (b xSetS))
				(let ((s (λ (i) `(Lsyl (bi1i mSetEq) ,(at 2 i)))))
					`(mpbid (Lsyl ioRC ,(s 2))
						(Lsyl (!! ioRSB a b)
							(iand (mpbird (Lsyl ioRC ,(s 1)) ,(fst (up 2)))
								(mpbird (Lsyl edgeL ,(s 1)) (mpbird (Lsyl edgeR ,(s 2)) ,(snd (up 2))))))))))
		(def F local ioI ((x set) (R class) (dummy y v set)) class
			#"{y | io_chain x R y /\ (y = x \/ E. v (io_chain x R v /\ iterEdge v y R))}")
		(theorem F ioIAt ((x y set) (R class) (bound v set))
			#"y ec. ioI x R <-> io_chain x R y /\ (y = x \/ E. v (io_chain x R v /\ iterEdge v y R))"
			'(!! mBeta t @ aneqd ioRC (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (!! exeqd v @ aneq2d edgeR))))
		(theorem F ioI0 ((G wff) (x set) (R class)) #"G -> x ec. ioI x R"
			'(Lsyl (bi2i (!! ioIAt v)) (iand (Lsyl ioR0 (La1i mEqId)) (orld (La1i mEqId)))))
		(theorem F ioIS ((G wff) (x v w set) (R class)) #"(G /\ v ec. ioI x R) /\ iterEdge v w R -> w ec. ioI x R"
			(note (fst `(Lsyl (bi1i (!! ioIAt u)) ,(snd 'anl)))
				`(Lsyl (bi2i (!! ioIAt u))
					(iand (Lsyl ioRS (iand anr ,(snd (up 1))))
						(orrd ,(put-as 'u 'v
							`(iand (mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) anr)) ,(at 3 1))
								(mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) anr)) ,(snd (up 3))))))))))
		(theorem F ioInd
			((G wff) (bound v w set) (R P class) (x y set) (step #"(G /\ v ec. P) /\ iterEdge v w R -> w ec. P"))
			#"(G /\ x ec. P) /\ io_chain x R y -> y ec. P"
			'(!! opsUse n anr @ Lsyl (!! xReach v w step) (iand (Lsyl anl anl) anr)))
		(theorem F ioInv ((x y set) (R class) (bound v set))
			#"io_chain x R y -> y = x \/ E. v (io_chain x R v /\ iterEdge v y R)"
			(snd '(Lsyl (bi1i ioIAt) (Lsyl (!! ioInd a b ioIS) (iand (iand (La1i tru) ioI0) Lid)))))

		# The events of a history
		(def F io_adds ((dummy x y e set)) class #"relationClass x y (E. e y = pr e x)")
		(def F io_has ((h e set) (dummy k x set)) wff #"E. k E. x (x = pr e k /\ io_chain x io_adds h)")
		(theorem F ioAddAt ((x y set) (bound e set)) #"iterEdge x y io_adds <-> E. e y = pr e x"
			`(!! relationAt a b @ exp @ !! exeqd e @ bitrd (Lsyl Teqeq1 ,(eqs 'anr)) (Lsyl Teqeq2 (Lsyl xEq2 ,(eqs 'anl)))))
		(theorem F ioHasHere ((h e k set)) #"h = pr e k -> io_has h e"
			(put-as 'j 'k
				(put-as 'x 'h
					`(iand (mEqTrd anr (mEqTrd ,(up 4) (Lsyl xEq2 (opsSym ,(at 4 2))))) (Lsyl ioR0 (opsSym anr))))))
		(theorem F ioHasC ((h e f set)) #"e = f -> (io_has h e <-> io_has h f)"
			'(!! exeqd j @ !! exeqd x @ aneq1d @ Lsyl Teqeq2 xEq1))
		(theorem F ioHasMore ((h e f k set)) #"io_has h f /\ k = pr e h -> io_has k f"
			(uses '(j x) 'anl
				(ex '(j x)
					`(iand ,(fst 'anr)
						(Lsyl ioRS (iand ,(snd 'anr) (Lsyl (bi2i (!! ioAddAt d)) ,(put-as 'd 'e `(mEqTrd ,(snd (up 3)) (Lsyl xEq1 (opsSym anr)))))))))))
		(theorem F ioHasNil ((h f set) (Q wff)) #"h = mz /\ io_has h f -> Q"
			(uses '(j x) 'anr
				(split-ex `(Lsyl (!! ioInv v) ,(snd 'anr))
					(no-pair `(mEqTrd (opsSym ,(fst (up 2))) (mEqTrd anr ,(fst (at 2 1))))) '(v)
					(uses '(d) `(Lsyl (bi1i (!! ioAddAt d)) ,(snd 'anr)) (no-pair (tr2 (fst (up 3)) 'anr))))))
		(theorem F ioHasCons ((h e f k set)) #"io_has k f /\ k = pr e h -> f = e \/ io_has h f"
			(uses '(j x) 'anl
				(split-ex `(Lsyl (!! ioInv v) ,(snd 'anr))
					`(orld ,(fst (inj `(mEqTrd (opsSym ,(fst (at 2 1))) (mEqTrd (opsSym anr) ,(snd (up 2)))))))
					'(v)
					(uses '(d) `(Lsyl (bi1i (!! ioAddAt d)) ,(snd 'anr))
						`(orrd ,(ex '(j x)
								`(iand ,(fst (at 3 1))
									(mpbid (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(snd (inj (tr2 'anr (snd (up 3)))))))
										,(fst (at 3 2))))))))))

		# The log: congruence, the empty history, 1 more event
		(theorem F ioLenC ((A B class)) #"A = B -> x_len A = x_len B"
			'(Lsyl xThe @ !! mAbsCond n @ aneq2d xSeqC))
		(theorem F ioCatC ((A B C D class)) #"A = B /\ C = D -> io_cat A C = io_cat B D"
			'(!! mAbsCond p @ !! exeqd i @ !! exeqd b @ aneq2d @ oreqd (Lsyl xEdgeC anl)
				(!! exeqd j @ aneqd (Lsyl xEdgeC anr) (Lsyl Teqeq1 (Lsyl Taddeq1 (Lsyl ioLenC anl))))))
		(def F io_octets ((W E class) (dummy x n r d b set)) class
			#"{x | E. n E. r E. d (E = linux_amd64_readEvent W n r d /\ x ec. d) \/ E. b E. r ((E = linux_amd64_writeEvent W b r /\ ~ linux_amd64_error r) /\ x ec. seq_take b r)}")
		(theorem F ioOctC ((W A B class)) #"A = B -> io_octets W A = io_octets W B"
			'(!! mAbsCond x @ oreqd (!! exeqd n @ !! exeqd r @ !! exeqd d @ aneq1d Teqeq1)
				(!! exeqd b @ !! exeqd r @ aneq1d @ aneq1d Teqeq1)))
		(def F io_logStep ((W class) (dummy x y h a e b set)) class
			#"relationClass x y (E. h E. a E. e E. b ((x = pr h a /\ y = pr (pr e h) b) /\ b = io_cat a (io_octets W e)))")
		(def F io_log ((W class) (h a set) (dummy x y set)) wff
			#"E. x E. y ((x = pr mz mz /\ y = pr h a) /\ io_chain x (io_logStep W) y)")
		(def F io_in ((h a set)) wff #"io_log mz h a")
		(def F io_out ((h a set)) wff #"io_log u1 h a")
		(def F io_allRead ((h set) (dummy e n set)) wff
			#"E. e E. n ((paLT mz n /\ e = linux_amd64_readEvent mz n mz mz) /\ io_has h e)")
		(def F io_exits ((h set) (C class) (dummy e set)) wff #"E. e (e = linux_amd64_exitEvent C /\ io_has h e)")
		(def F io_call ((E class) (dummy n r d b set)) wff
			#"E. n E. r E. d E = linux_amd64_readEvent mz n r d \/ E. b E. r E = linux_amd64_writeEvent u1 b r \/ ((E = linux_amd64_exitEvent mz \/ E = linux_amd64_exitEvent u1) \/ (E = linux_amd64_exitEvent u2 \/ E = linux_amd64_exitEvent (Tb1 u1)))")
		(theorem F ioLogAt((W class) (x y set) (bound h a e b set))
			#"iterEdge x y (io_logStep W) <-> E. h E. a E. e E. b ((x = pr h a /\ y = pr (pr e h) b) /\ b = io_cat a (io_octets W e))"
			`(!! relationAt u v @ exp @ !! exeqd h @ !! exeqd a @ !! exeqd e @ !! exeqd b @ aneq1d @
				aneqd (Lsyl Teqeq1 ,(eqs 'anl)) (Lsyl Teqeq1 ,(eqs 'anr))))
		(theorem F ioLogEq ((W class) (h j a c set)) #"io_log W h a /\ (h = j /\ a = c) -> io_log W j c"
			(uses '(x y) 'anl
				(ex '(x y)
					`(iand (iand ,(fst (fst 'anr)) (mEqTrd ,(snd (fst 'anr)) ,(cong2 (fst (snd 'anl)) (snd (snd 'anl))))) ,(snd 'anr)))))
		(theorem F ioLogNil ((W class) (h a set)) #"h = mz /\ a = mz -> io_log W h a"
			(wits `((x (xSetP ,Z ,Z)) (y (xSetP xSetS xSetS)))
				(ex '(x y)
					`(iand (iand ,(at 2 1) ,(at 2 2)) (Lsyl ioR0 ,(to `(mEqTrd ,(at 2 2) ,(cong2 (fst (up 2)) (snd (up 2)))) (at 2 1)))))))
		(theorem F ioLogCons ((W class) (h e k a c set))
			#"(io_log W h a /\ k = pr e h) /\ c = io_cat a (io_octets W e) -> io_log W k c"
			(uses '(x y) (fst 'anl)
				(wits '((z (xSetP xSetS xSetS)) (j xSetS) (d xSetS) (g xSetS) (b xSetS))
					(let ((h (λ (i) (at 6 i))) (g (up 6)))
						(ex '(x z)
							`(iand (iand ,(fst (fst (h 1))) ,(h 2))
								(Lsyl ioRS
									(iand ,(snd (h 1))
										(Lsyl (bi2i (!! ioLogAt j d g b))
											,(ex '(j d g b)
												`(iand
													(iand ,(to (snd (fst (h 1))) (cong2 (h 3) (h 4)))
														(mEqTrd ,(h 2)
															,(cong2 (to (snd (fst g)) (cong2 (h 5) (h 3))) `(opsSym ,(h 6)))))
													(mEqTrd ,(h 6)
														,(to (snd g)
															`(Lsyl ioCatC (iand ,(h 4) (Lsyl ioOctC ,(h 5)))))))))))))))))
		(theorem F ioLogConsE ((W class) (h e k c set) (bound a set))
			#"io_log W k c /\ k = pr e h -> E. a (io_log W h a /\ c = io_cat a (io_octets W e))"
			(uses '(x y) 'anl
				(split-ex `(Lsyl (!! ioInv v) ,(snd 'anr))
					(no-pair
						(tr2
							(fst (inj2 'xSetS 'xSetS Z Z (tr2 (snd (fst (at 2 1))) `(mEqTrd anr ,(fst (fst (at 2 1)))))))
							(snd (up 2)))) '(v)
					(uses '(j d g b) `(Lsyl (bi1i (!! ioLogAt j d g b)) ,(snd 'anr))
						(note (inj2 'xSetS 'xSetS '(xSetP xSetS xSetS) 'xSetS (tr2 (snd (fst (at 3 1))) (snd (fst 'anr))))
							(note (inj (tr2 (snd (up 4)) (fst 'anr)))
								(put-as 'a 'd
									`(iand
										,(ex '(x v)
											`(iand
												(iand ,(fst (fst (at 7 1)))
													(mEqTrd ,(fst (fst (at 7 3))) ,(cong2 `(opsSym ,(snd (at 7 5))) '(opsSym anr))))
												,(fst (at 7 2))))
										(mEqTrd ,(snd (at 7 4))
											(mEqTrd ,(snd (at 7 3))
												(Lsyl ioCatC (iand (opsSym anr) (Lsyl ioOctC (opsSym ,(fst (at 7 5))))))))))))))))
		(theorem F ioLogNilE ((W class) (h c set)) #"io_log W h c /\ h = mz -> c = mz"
			(uses '(x y) 'anl
				(split-ex `(Lsyl (!! ioInv v) ,(snd 'anr))
					(snd (inj2 'xSetS 'xSetS Z Z (tr2 (snd (fst (at 2 1))) `(mEqTrd anr ,(fst (fst (at 2 1))))))) '(v)
					(uses '(j a g b) `(Lsyl (bi1i (!! ioLogAt j a g b)) ,(snd 'anr))
						(no-pair
							(tr2 (snd (up 3))
								(fst (inj2 'xSetS 'xSetS '(xSetP xSetS xSetS) 'xSetS (tr2 (snd (fst (at 3 1))) (snd (fst 'anr)))))))))))

		# A history has 1 log
		(def F local ioU ((W class) (dummy y h a c set)) class
			#"{y | E. h E. a (y = pr h a /\ A. c (io_log W h c -> c = a))}")
		(theorem F ioUAt ((W class) (y set) (bound h a c set))
			#"y ec. ioU W <-> E. h E. a (y = pr h a /\ A. c (io_log W h c -> c = a))"
			`(!! mBeta t @ !! exeqd h @ !! exeqd a @ aneq1d @ Lsyl Teqeq1 ,(eqs 'Lid)))
		(theorem F ioAllUse ((W class) (h a d set) (bound c set))
			#"A. c (io_log W h c -> c = a) /\ io_log W h d -> d = a"
			`(imp
				(!! get c
					(bi1d
						(imeqd
							(ibid (exp (Lsyl ioLogEq (iand anr (iand (La1i mEqId) ,(eqs 'anl)))))
								(exp (Lsyl ioLogEq (iand anr (iand (La1i mEqId) (opsSym ,(eqs 'anl)))))))
							(Lsyl Teqeq1 ,(eqs 'Lid)))))))
		(theorem F ioU0((W class) (x set)) #"x = pr mz mz -> x ec. ioU W"
			(wits `((h ,Z) (a ,Z))
				`(Lsyl (bi2i (!! ioUAt h a c))
					,(ex '(h a)
						`(iand ,(to (up 2) (cong2 (at 2 1) (at 2 2)))
							(!! iald c @ exp ,(to `(Lsyl ioLogNilE (iand anr ,(at 3 1))) (at 3 2))))))))
		(theorem F ioUS ((G wff) (W class) (v w set)) #"(G /\ v ec. ioU W) /\ iterEdge v w (io_logStep W) -> w ec. ioU W"
			(uses '(h a) `(Lsyl (bi1i (!! ioUAt h a c)) ,(snd 'anl))
				(uses '(j d g b) `(Lsyl (bi1i (!! ioLogAt j d g b)) ,(snd (up 1)))
					(note (inj (tr2 (fst (at 2 1)) (fst (fst 'anr))))
						(wits '((k (xSetP xSetS xSetS)))
							`(Lsyl (bi2i (!! ioUAt k b c1))
								,(ex '(k b)
									`(iand ,(to (snd (fst (at 4 2))) `(Lsyl xEq1 anr))
										(!! iald c1 @ exp
											,(uses '(a1) `(Lsyl (!! ioLogConsE a1) (iand anr ,(at 5 4)))
												`(mEqTrd ,(snd 'anr)
													,(to
														`(Lsyl ioCatC
															(iand
																(mEqTrd
																	(Lsyl (!! ioAllUse c)
																		(iand ,(snd (at 6 1))
																			(Lsyl ioLogEq (iand ,(fst 'anr) (iand (opsSym ,(fst (at 6 3))) (La1i mEqId))))))
																	,(snd (at 6 3)))
																(La1i mEqId))) (snd (at 6 2))))))))))))))
		(theorem F pub io_logOne ((W class) (h a b set)) #"io_log W h a -> io_log W h b -> a = b"
			`(exp ,(uses '(x y) 'anl
					(uses '(j d) `(Lsyl (bi1i (!! ioUAt j d c))
							(Lsyl (!! ioInd v w ioUS) (iand (iand (La1i tru) (Lsyl ioU0 ,(fst (fst 'anr)))) ,(snd 'anr))))
						(note (inj (tr2 (snd (fst (at 2 1))) (fst 'anr)))
							`(mEqTrd ,(snd 'anr)
								(opsSym
									(Lsyl (!! ioAllUse c)
										(iand ,(snd (at 3 2)) (Lsyl ioLogEq (iand ,(snd (up 3)) (iand ,(fst 'anr) (La1i mEqId)))))))))))))

		# What each event moved
		(theorem F ioTakeC ((B C R T class)) #"B = C /\ R = T -> seq_take B R = seq_take C T"
			'(!! mAbsCond p @ !! exeqd i @ !! exeqd b @ aneq2d @ aneqd (aneq2d (Lsyl ordLtCongR anr))
				(!! exeqd j @ aneq2d (Lsyl xEdgeC anl))))
		(theorem F ioTakeNil ((B R class) (x set) (Q wff)) #"x ec. seq_take B R /\ R = mz -> Q"
			(with-dummies (k)
				(uses '(i j) '(Lsyl (bi1i (!! relationBit i j)) anl)
					`(sylc absurd (La1i bytes_noZeroIndex)
						(mpbid (aneq2d (Lsyl ordLtCongR ,(snd (up 1)))) ,(fst (snd 'anr)))))))
		(theorem F ioErrC((R T class)) #"R = T -> (linux_amd64_error R <-> linux_amd64_error T)"
			'(aneqd bNatCong (!! exeqd e @ aneq2d (Lsyl Teqeq1 Taddeq1))))
		(theorem F ioOctAt ((W E class) (x set) (bound n r d b set))
			#"x ec. io_octets W E <-> E. n E. r E. d (E = linux_amd64_readEvent W n r d /\ x ec. d) \/ E. b E. r ((E = linux_amd64_writeEvent W b r /\ ~ linux_amd64_error r) /\ x ec. seq_take b r)"
			'(!! mBeta t @ oreqd (!! exeqd n @ !! exeqd r @ !! exeqd d @ aneq2d xClel) (!! exeqd b @ !! exeqd r @ aneq2d xClel)))
		(define (rd-sets v) (list Z v 'xSetS 'xSetS 'xSetS))
		(define (wr-sets v) (list (N 1) v 'xSetS 'xSetS))
		(theorem F ioOctRead ((W V class) (e n r d x set) (hw #"xSet W") (hv #"xSet V"))
			#"e = linux_amd64_readEvent V n r d -> (x ec. io_octets W e <-> V = W /\ x ec. d)"
			`(ibid
				(exp
					(Lmpd (Lsyl (bi1i (!! ioOctAt n1 r1 d1 b1)) anr)
						(eord
							,(case-ex '(n1 r1 d1)
								(let ((p (parts (rd-sets 'hv) (rd-sets 'hw) (tr2 (fst (up 1)) '(Lsyl anl anr)))))
									`(iand ,(list-ref p 1)
										(mpbird (Lsyl tagElt ,(list-ref p 4)) ,(snd 'anr)))))
							,(case-ex '(b1 r1) (clash 0 1 (fst (up 1)) (fst (fst 'anr)))))))
				(exp
					,(wits '((n1 xSetS) (r1 xSetS) (d1 xSetS))
						`(Lsyl (bi2i (!! ioOctAt n1 r1 d1 b1))
							(orld
								,(ex '(n1 r1 d1)
									`(iand
										,(to `(mEqTrd ,(fst (up 3)) (La1i mEqId))
											`(Lsyl xEq2 ,(cong2 `(opsSym ,(fst (snd (up 3)))) (cong2 (at 4 2) (cong2 (at 4 3) 'anr)))))
										(mpbird (Lsyl tagElt anr) ,(snd (snd (up 3))))))))))))
		(theorem F ioOctWrite ((W V class) (e b r x set) (hw #"xSet W") (hv #"xSet V"))
			#"e = linux_amd64_writeEvent V b r -> (x ec. io_octets W e <-> (V = W /\ ~ linux_amd64_error r) /\ x ec. seq_take b r)"
			`(ibid
				(exp
					(Lmpd (Lsyl (bi1i (!! ioOctAt n1 r1 d1 b1)) anr)
						(eord
							,(case-ex '(n1 r1 d1) (clash 1 0 (fst (up 1)) (fst 'anr)))
							,(case-ex '(b1 r1)
								(let ((p (parts (wr-sets 'hv) (wr-sets 'hw) (tr2 (fst (up 1)) '(Lsyl anl (Lsyl anl anr))))))
									`(iand
										(iand ,(list-ref p 1)
											(mpbird (noteqd (Lsyl ioErrC ,(list-ref p 3))) ,(snd (fst 'anr))))
										(mpbird (Lsyl tagElt (Lsyl ioTakeC (iand ,(list-ref p 2) ,(list-ref p 3)))) ,(snd 'anr))))))))
				(exp
					,(wits '((b1 xSetS) (r1 xSetS))
						`(Lsyl (bi2i (!! ioOctAt n1 r1 d1 b1))
							(orrd
								,(ex '(b1 r1)
									`(iand
										(iand
											,(to (fst (up 2))
												`(Lsyl xEq2 ,(cong2 `(opsSym ,(fst (fst (snd (up 2))))) (cong2 (at 3 2) 'anr))))
											(mpbird (noteqd (Lsyl ioErrC anr)) ,(snd (fst (snd (up 2))))))
										(mpbird (Lsyl tagElt (Lsyl ioTakeC (iand ,(at 3 2) anr))) ,(snd (snd (up 2))))))))))))
		# X is empty, given anything from x ec. X
		(define (none p) `(!! iald x (ibid (exp ,p) (exp (sylc absurd (La1i mNoBits) anr)))))
		(define (from at) `(mpbid (Lsyl ,at ,(up 1)) anr))
		(theorem F ioReadIn ((e n r d set)) #"e = linux_amd64_readEvent mz n r d -> io_octets mz e = d"
			`(!! iald x (bitrd (ioOctRead ,Z ,Z) (La1i (ax_mp mEqId bian1)))))
		(theorem F ioReadOut ((e n r d set)) #"e = linux_amd64_readEvent mz n r d -> io_octets u1 e = mz"
			(none `(sylc absurd (La1i ,(ne 0 1)) ,(fst (from `(ioOctRead ,(N 1) ,Z))))))
		(theorem F ioWriteIn ((e b r set)) #"e = linux_amd64_writeEvent u1 b r -> io_octets mz e = mz"
			(none `(sylc absurd (La1i ,(ne 1 0)) ,(fst (fst (from `(ioOctWrite ,Z ,(N 1))))))))
		(theorem F ioWriteErr ((e b r set)) #"e = linux_amd64_writeEvent u1 b r /\ (r = mz \/ linux_amd64_error r) -> io_octets u1 e = mz"
			(none
				(note `(mpbid (Lsyl (ioOctWrite ,(N 1) ,(N 1)) ,(fst (up 1))) anr)
					(split (snd (up 2))
						`(Lsyl ioTakeNil (iand ,(snd (at 3 2)) anr))
						`(sylc absurd ,(snd (fst (at 3 2))) anr)))))
		(theorem F ioWriteOut ((e b r set))
			#"e = linux_amd64_writeEvent u1 b r /\ ~ linux_amd64_error r -> io_octets u1 e = seq_take b r"
			`(!! iald x (bitrd (Lsyl (ioOctWrite ,(N 1) ,(N 1)) anl) (Lsyl bian1 (iand (La1i mEqId) anr)))))
		(theorem F ioExitNo ((W C class) (e set)) #"e = linux_amd64_exitEvent C -> io_octets W e = mz"
			(none
				`(Lmpd (Lsyl (bi1i (!! ioOctAt n1 r1 d1 b1)) anr)
					(eord ,(case-ex '(n1 r1 d1) (clash 60 0 (fst (up 1)) (fst 'anr)))
						,(case-ex '(b1 r1) (clash 60 1 (fst (up 1)) (fst (fst 'anr))))))))

		# Sequences
		(theorem F ioSeqC ((A B class)) #"A = B -> (x_seq A <-> x_seq B)"
			'(bitrd xSeqC (syl5bb seq_bytes (syl6bbr seq_bytes (Lsyl seq_lenCong ioLenC)))))
		(theorem F ioSeqNil () #"x_seq mz"
			'(ax_mp bytes_emptySeq x_seqView))
		(theorem F ioCatNil ((A B class)) #"x_seq A /\ B = mz -> io_cat A B = A"
			'(mEqTrd (Lsyl ioCatC (iand (La1i mEqId) anr)) (Lsyl bytes_catEmptyR anl)))
		(theorem F ioCatSeq ((A B M class)) #"x_seq A /\ bytes_seq B M -> x_seq (io_cat A B)"
			'(Lsyl x_seqView (sylc bytes_catSeq anl anr)))
		(theorem F ioLtNat ((A B class)) #"pNat A /\ paLT A B -> pNat B"
			`(!! opsUse d anr
				(mpbid (Lsyl bNatCong ,(snd 'anr)) (sylc pAddNat (Lsyl pSuccNat ,(fst (up 1))) (Lsyl indNatCv ,(fst 'anr))))))
		(theorem F ioTakeSeq ((B N R class)) #"bytes_seq B N /\ io_moved N R -> bytes_seq (seq_take B R) R"
			(note `(Lsyl ioLtNat (iand (La1i pZeroNat) ,(fst (fst 'anr))))
				(note
					`(bytes_leCases anr
						(Lmpd (Lmpd anr (Lmpd (Lsyl bytes_nat ,(fst (up 1))) (La1i word_compare)))
							(eord (exp anr) (exp (sylc absurd ,(snd (fst (snd (up 2)))) anr)))))
					`(Lmpd (mpbird (oreqd (Teqeq1d (Dadd01 ,(at 2 1))) (Lsyl word_ltCongL (Dadd01 ,(at 2 1)))) anr)
						(Lmpd ,(at 2 1) (Lmpd (La1i pZeroNat) (Lsyl bytes_sliceSeq ,(fst (up 2)))))))))
		(theorem F ioStartsC ((S A B class)) #"A = B -> (io_starts S A <-> io_starts S B)"
			'(aneqd ioSeqC (!! aleqd i @ !! aleqd b @ imeq1d xEdgeC)))
		(theorem F ioStartsTake ((S A B R M class))
			#"(io_starts S (io_cat A B) /\ x_seq A) /\ bytes_seq (seq_take B R) M -> io_starts S (io_cat A (seq_take B R))"
			`(iand (Lsyl ioCatSeq (iand ,(snd 'anl) anr))
				(!! iald i @ !! iald b @ exp @ Lmpd
					(!! bytes_catCases j anr (Lsyl bytes_catL anr)
						(sylc bytes_catAtR (Lsyl anr (Lsyl (bi1i seq_takeAt) ,(fst 'anr))) ,(snd 'anr)))
					(Lsyl (!! eal b) (Lsyl (!! eal i) ,(snd (fst (fst (up 1)))))))))

		# The predicates of the invariant on a history H. `ioAns`: the end of stdin is read, `F` of the input is f, and b is
		# written of it. `ioSafe`: nothing is written or that is so. `ioOpen`: no exit with 0 or 1
		(def F local ioBeg ((f b set) (dummy o set)) wff #"E. o (f = io_ok o /\ io_starts (io_low o) b)")
		(def F local ioPre ((f b set)) wff #"b = mz \/ ioBeg f b")
		(theorem F ioPre0 ((f b set)) #"b = mz -> ioPre f b"
			'orl)
		(def F local ioArg ((bound i set) (F (class i)) (h f set) (dummy a set)) wff
			#"E. a ((io_log mz h a /\ x_seq a) /\ io_at i F a f)")
		(def F local ioAns ((bound i set) (F (class i)) (h f b set)) wff
			#"(io_allRead h /\ ioArg i F h f) /\ ((io_log u1 h b /\ x_seq b) /\ ioPre f b)")
		(def F local ioLogs ((h set) (dummy a set)) wff #"E. a (io_log mz h a /\ x_seq a)")
		(def F local ioNone ((h set) (dummy b set)) wff #"E. b (b = mz /\ io_log u1 h b)")
		(def F local ioSome ((bound i set) (F (class i)) (h set) (dummy f b set)) wff #"E. f E. b ioAns i F h f b")
		(def F local ioSafe ((bound i set) (F (class i)) (h set)) wff #"ioLogs h /\ (ioNone h \/ ioSome i F h)")
		(def F local ioOpen ((h set)) wff #"~ io_exits h mz /\ ~ io_exits h u1")
		(def F local ioQuiet ((e set)) wff #"io_octets mz e = mz /\ io_octets u1 e = mz")
		(def F local ioGoes ((e set)) wff #"~ e = linux_amd64_exitEvent mz /\ ~ e = linux_amd64_exitEvent u1")
		# An event without octets keeps them
		(theorem F ioLogKeep ((W class) (h e k a set))
			#"((io_log W h a /\ x_seq a) /\ k = pr e h) /\ io_octets W e = mz -> io_log W k a"
			`(Lsyl ioLogCons
				(iand (iand ,(fst (fst 'anl)) ,(snd 'anl)) (opsSym (Lsyl ioCatNil (iand ,(snd (fst 'anl)) anr))))))
		(theorem F ioLogsQ ((h e k set)) #"(ioLogs h /\ k = pr e h) /\ io_octets mz e = mz -> ioLogs k"
			(uses '(a) (fst 'anl)
				(ex '(a) `(iand (Lsyl ioLogKeep (iand (iand anr ,(snd (fst (up 1)))) ,(snd (up 1)))) ,(snd 'anr)))))
		(theorem F ioNoneQ ((h e k set)) #"(ioNone h /\ k = pr e h) /\ io_octets u1 e = mz -> ioNone k"
			(uses '(b) (fst 'anl)
				(ex '(b)
					`(iand ,(fst 'anr)
						(Lsyl ioLogKeep
							(iand
								(iand (iand ,(snd 'anr) (mpbird (Lsyl ioSeqC ,(fst 'anr)) (La1i ioSeqNil)))
									,(snd (fst (up 1)))) ,(snd (up 1))))))))
		(theorem F ioReadMore ((h e k set)) #"io_allRead h /\ k = pr e h -> io_allRead k"
			(uses '(f n) 'anl (ex '(f n) `(iand ,(fst 'anr) (Lsyl ioHasMore (iand ,(snd 'anr) ,(snd (up 1))))))))
		(theorem F ioArgQ ((bound i set) (F (class i)) (h f e k set))
			#"(ioArg i F h f /\ k = pr e h) /\ io_octets mz e = mz -> ioArg i F k f"
			(uses '(a) (fst 'anl)
				(ex '(a)
					`(iand
						(iand (Lsyl ioLogKeep (iand (iand ,(fst 'anr) ,(snd (fst (up 1)))) ,(snd (up 1)))) ,(snd (fst 'anr)))
						,(snd 'anr)))))
		(theorem F ioAnsQ ((bound i set) (F (class i)) (h f b e k set))
			#"(ioAns i F h f b /\ k = pr e h) /\ ioQuiet e -> ioAns i F k f b"
			(let ((a (fst 'anl)) (k (snd 'anl)))
				`(iand
					(iand (Lsyl ioReadMore (iand ,(fst (fst a)) ,k))
						(Lsyl ioArgQ (iand (iand ,(snd (fst a)) ,k) ,(fst 'anr))))
					(iand
						(iand (Lsyl ioLogKeep (iand (iand ,(fst (snd a)) ,k) ,(snd 'anr))) ,(snd (fst (snd a))))
						,(snd (snd a))))))
		(theorem F ioSafeQ ((bound i set) (F (class i)) (h e k set))
			#"(ioSafe i F h /\ k = pr e h) /\ ioQuiet e -> ioSafe i F k"
			`(iand (Lsyl ioLogsQ (iand (iand ,(fst (fst 'anl)) ,(snd 'anl)) ,(fst 'anr)))
				,(split (snd (fst 'anl))
					`(orld (Lsyl ioNoneQ (iand (iand anr ,(snd (fst (up 1)))) ,(snd (snd (up 1))))))
					`(orrd
						,(uses '(f b) 'anr
							(ex '(f b) `(Lsyl ioAnsQ (iand (iand anr ,(snd (fst (up 2)))) ,(snd (up 2))))))))))
		(theorem F ioAnsSafe ((bound i set) (F (class i)) (h set) (bound f b set)) #"ioAns i F h f b -> ioSafe i F h"
			`(iand ,(uses '(a) '(Lsyl anr anl) (ex '(a) (fst 'anr))) (orrd ,(ex '(f b) 'Lid))))
		# Exits
		(theorem F ioExitCons ((h e k set) (C class)) #"io_exits k C /\ k = pr e h -> e = linux_amd64_exitEvent C \/ io_exits h C"
			(uses '(f) 'anl
				(split `(Lsyl ioHasCons (iand ,(snd 'anr) ,(snd (up 1))))
					`(orld (mEqTrd (opsSym anr) ,(fst (at 2 1))))
					`(orrd ,(ex '(f) `(iand ,(fst (at 2 1)) anr))))))
		(define (neg p) (list 'Lsyl 'inot (list 'exp p)))
		(theorem F ioOpenS ((h e k set)) #"(ioOpen h /\ k = pr e h) /\ ioGoes e -> ioOpen k"
			(let
				((no (λ (side)
							(neg
								(split `(Lsyl ioExitCons (iand anr ,(snd (fst (up 1)))))
									`(sylc absurd ,(side (snd (up 2))) anr)
									`(sylc absurd ,(side (fst (fst (up 2)))) anr))))))
				`(iand ,(no fst) ,(no snd))))
		(theorem F ioReadGoes ((e n r d set)) #"e = linux_amd64_readEvent mz n r d -> ioGoes e"
			`(iand ,(neg (clash 60 0 'anr 'anl)) ,(neg (clash 60 0 'anr 'anl))))
		(theorem F ioWriteGoes ((e b r set)) #"e = linux_amd64_writeEvent u1 b r -> ioGoes e"
			`(iand ,(neg (clash 60 1 'anr 'anl)) ,(neg (clash 60 1 'anr 'anl))))
		(define (exit-ne i j e f) `(sylc absurd (La1i ,(ne i j)) ,(cadr (parts (list (N 60) (N i)) (list (N 60) (N j)) (tr2 e f)))))
		(theorem F ioGiveUpGoes ((e set))
			#"e = linux_amd64_exitEvent u2 \/ e = linux_amd64_exitEvent (Tb1 u1) -> ioGoes e"
			`(eori (iand ,(neg (exit-ne 2 0 'anl 'anr)) ,(neg (exit-ne 2 1 'anl 'anr)))
				(iand ,(neg (exit-ne 3 0 'anl 'anr)) ,(neg (exit-ne 3 1 'anl 'anr)))))

		# The invariant on a state S and a history H, by the kind of S; 2 is given up or about to, 4 ended with 0 or 1
		(def F local ioRest ((s h set) (dummy a set)) wff #"E. a (s = io_reading a /\ (io_log mz h a /\ x_seq a))")
		(def F local io1 ((s h set)) wff #"ioOpen h /\ (ioRest s h /\ ioNone h)")
		(def F local io2 ((bound i set) (F (class i)) (s h set)) wff #"ioOpen h /\ ((s = io_failed \/ s = mz) /\ ioSafe i F h)")
		(def F local ioHas ((bound i set) (F (class i)) (s h set) (dummy f b set)) wff
			#"E. f E. b (s = io_result f b /\ ioAns i F h f b)")
		(def F local io3 ((bound i set) (F (class i)) (s h set)) wff #"ioOpen h /\ ioHas i F s h")
		(def F local ioWhole ((f b set) (dummy o set)) wff #"E. o (f = io_ok o /\ b = io_low o)")
		(def F local ioLast ((h f b set)) wff
			#"(io_exits h mz -> ioWhole f b) /\ (io_exits h u1 -> f = io_err /\ b = mz)")
		(def F local ioDone ((bound i set) (F (class i)) (h set) (dummy f b set)) wff
			#"E. f E. b (ioAns i F h f b /\ ioLast h f b)")
		(def F local io4 ((bound i set) (F (class i)) (s h set)) wff #"s = mz /\ ioDone i F h")
		(def F local ioJ ((bound i set) (F (class i)) (s h set)) wff
			#"(io1 s h \/ io2 i F s h) \/ (io3 i F s h \/ io4 i F s h)")
		# A state that is one tuple is no other
		(define (not-mz ha e m) `(sylc absurd (La1i (xPairNe ,ha)) ,(tr2 e m)))
		(define (not-2 i d)
			(split (fst (snd (up (- d 1)))) (clash 2 i 'anr '(Lsyl anr an3l)) (not-mz (N i) '(Lsyl anr an3l) 'anr)))
		(theorem F ioKinds ((bound i set) (F (class i)) (s h set)) #"ioJ i F s h -> ioOpen h /\ ioSafe i F h \/ io4 i F s h"
			(split 'Lid
				(split 'anr
					`(orld (iand ,(fst 'anr)
							(iand ,(uses '(a) (fst (snd 'anr)) (ex '(a) (snd 'anr))) (orld ,(snd (snd 'anr))))))
					`(orld (iand ,(fst 'anr) ,(snd (snd 'anr)))))
				(split 'anr
					`(orld (iand ,(fst 'anr) ,(uses '(f b) (snd 'anr) `(Lsyl (!! ioAnsSafe i f b) ,(snd 'anr)))))
					'(orrd anr))))
		(theorem F ioLive ((bound i set) (F (class i)) (s h set)) #"ioJ i F s h /\ ~ s = mz -> ioOpen h /\ ioSafe i F h"
			(split '(Lsyl ioKinds anl) 'anr `(sylc absurd ,(snd (up 1)) ,(fst 'anr))))
		(theorem F ioIsRead ((bound i set) (F (class i)) (s h set) (A class))
			#"ioJ i F s h /\ s = io_reading A -> io1 s h"
			(split 'anl
				(split 'anr 'anr
					(split (fst (snd 'anr)) (clash 2 0 'anr (snd (up 3))) (not-mz Z (snd (up 3)) 'anr)))
				(split 'anr
					(uses '(f b) (snd 'anr) (clash 1 0 (fst 'anr) (snd (up 3))))
					(not-mz Z (snd (up 2)) (fst 'anr)))))
		(theorem F ioIsRes ((bound i set) (F (class i)) (s h set) (A B class))
			#"ioJ i F s h /\ s = io_result A B -> io3 i F s h"
			(split 'anl
				(split 'anr
					(uses '(a) (fst (snd 'anr)) (clash 0 1 (fst 'anr) (snd (up 3))))
					(split (fst (snd 'anr)) (clash 2 1 'anr (snd (up 3))) (not-mz (N 1) (snd (up 3)) 'anr)))
				(split 'anr 'anr (not-mz (N 1) (snd (up 2)) (fst 'anr)))))
		(theorem F ioDrop ((bound i set) (F (class i)) (h e t k set))
			#"((ioOpen h /\ ioSafe i F h) /\ k = pr e h) /\ ((ioQuiet e /\ ioGoes e) /\ (t = io_failed \/ t = mz)) -> ioJ i F t k"
			(let ((k (snd 'anl)))
				`(orld (orrd
						(iand (Lsyl ioOpenS (iand (iand ,(fst (fst 'anl)) ,k) ,(snd (fst 'anr))))
							(iand ,(snd 'anr) (Lsyl ioSafeQ (iand (iand ,(snd (fst 'anl)) ,k) ,(fst (fst 'anr))))))))))

		# A step keeps it: reads
		(def F local ioEnd ((bound i set) (F (class i)) (a t set) (dummy f set)) wff
			#"E. f (io_at i F a f /\ t = io_result f mz)")
		(theorem F ioReadAt ((bound i set) (F (class i)) (s e t set) (bound a n r d set))
			#"io_read i F s e t -> E. a E. n E. r E. d ((s = io_reading a /\ (paLT mz n /\ e = linux_amd64_readEvent mz n r d)) /\ ((io_moved n r /\ bytes_seq d r) /\ t = io_reading (io_cat a d) \/ (r = mz /\ d = mz) /\ ioEnd i F a t \/ (linux_amd64_error r /\ d = mz) /\ t = io_failed))"
			'Lid)
		(theorem F ioAtC ((bound i set) (F (class i)) (a c f set)) #"a = c -> (io_at i F a f <-> io_at i F c f)"
			'(!! aleqd i @ imeq1d Teqeq2))
		(theorem F ioReadEnd ((h e k n r d set))
			#"((paLT mz n /\ e = linux_amd64_readEvent mz n r d) /\ (r = mz /\ d = mz)) /\ k = pr e h -> io_allRead k"
			(wits '((f xSetS) (m xSetS))
				(let ((g (up 2)))
					(ex '(f m)
						`(iand
							(iand (mpbird (Lsyl ordLtCongR anr) ,(fst (fst (fst g))))
								(mEqTrd ,(at 2 1)
									(mEqTrd ,(snd (fst (fst g)))
										(Lsyl xEq2 (Lsyl xEq2 ,(cong2 '(opsSym anr) (cong2 (fst (snd (fst g))) (snd (snd (fst g))))))))))
							(mpbird (Lsyl ioHasC ,(at 2 1)) (Lsyl ioHasHere ,(snd g))))))))
		(theorem F ioReadS ((bound i set) (F (class i)) (s e t h k set))
			#"(io_read i F s e t /\ ioJ i F s h) /\ k = pr e h -> ioJ i F t k"
			(uses '(a n r d) `(Lsyl (!! ioReadAt i a n r d),(fst 'anl))
				(note `(Lsyl ioIsRead (iand ,(snd (fst (up 1))) ,(fst (fst 'anr))))
					(uses '(c) (fst (snd 'anr))
						(let*
							((g (λ (d) (up d))) (k (λ (d) (snd (up d)))) (ev (λ (d) (snd (snd (fst (at d 1))))))
								(lg (λ (d) (snd (at d 3)))))
							(note (cadr (parts (list Z 'xSetS) (list Z 'xSetS) (tr2 (fst (fst (at 3 1))) (fst 'anr))))
								(note `(Lsyl ioOpenS (iand (iand ,(fst (at 4 2)) ,(k 4)) (Lsyl ioReadGoes ,(ev 4))))
									(note `(Lsyl ioNoneQ (iand (iand ,(snd (snd (at 5 2))) ,(k 5)) (Lsyl ioReadOut ,(ev 5))))
										(split (snd (at 6 1))
											(split 'anr
												(uses '(q) `(Lsyl (!! bytes_materialize q) (Lsyl ioCatSeq (iand ,(snd (lg 8)) ,(snd (fst 'anr)))))
													`(orld (orld
															(iand ,(at 9 5)
																(iand
																	,(ex '(q)
																		`(iand
																			(mEqTrd ,(snd (at 9 8))
																				(Lsyl xEq2 (mEqTrd (Lsyl ioCatC (iand ,(at 9 4) (La1i mEqId))) (opsSym anr))))
																			(iand
																				(Lsyl ioLogCons
																					(iand (iand ,(fst (lg 9)) ,(k 9))
																						(mEqTrd anr (Lsyl ioCatC (iand (La1i mEqId) (opsSym (Lsyl ioReadIn ,(ev 9))))))))
																				(mpbird (Lsyl ioSeqC anr) (Lsyl ioCatSeq (iand ,(snd (lg 9)) ,(snd (fst (at 9 8)))))))))
																	,(at 9 6))))))
												(uses '(f) (snd 'anr)
													(uses '(b) (at 9 6)
														`(orrd (orld
																(iand ,(at 10 5)
																	,(ex '(f b)
																		`(iand (mEqTrd ,(snd (at 10 9)) (Lsyl xEq2 (Lsyl xEq2 (opsSym ,(fst 'anr)))))
																			(iand
																				(iand
																					(Lsyl ioReadEnd (iand (iand ,(snd (fst (at 10 1))) ,(fst (at 10 8))) ,(k 10)))
																					,(ex '(c)
																						`(iand
																							(iand
																								(Lsyl ioLogKeep
																									(iand (iand ,(lg 10) ,(k 10))
																										(mEqTrd (Lsyl ioReadIn ,(ev 10)) ,(snd (fst (at 10 8))))))
																								,(snd (lg 10)))
																							(mpbid (Lsyl ioAtC ,(at 10 4)) ,(fst (at 10 9))))))
																				(iand
																					(iand ,(snd 'anr) (mpbird (Lsyl ioSeqC ,(fst 'anr)) (La1i ioSeqNil)))
																					(Lsyl ioPre0 ,(fst 'anr))))))))))))
											`(Lsyl ioDrop
												(iand
													(iand
														(Lsyl ioLive
															(iand ,(snd (fst (up 7)))
																(mpbird (noteqd (Lsyl Teqeq1 ,(fst (fst (at 7 1))))) (La1i (xPairNe ,Z)))))
														,(k 7))
													(iand
														(iand
															(iand (mEqTrd (Lsyl ioReadIn ,(ev 7)) ,(snd (fst 'anr))) (Lsyl ioReadOut ,(ev 7)))
															(Lsyl ioReadGoes ,(ev 7)))
														(orld ,(snd 'anr))))))))))))))

		# Writes
		(define (ok-sets) (list (N 1) `(xSetP ,Z xSetS) 'xSetS))
		(define (res-sets) (list (N 1) 'xSetS 'xSetS))
		(theorem F ioWriteS ((bound i set) (F (class i)) (s e t h k set))
			#"(io_write s e t /\ ioJ i F s h) /\ k = pr e h -> ioJ i F t k"
			(uses '(o w n b r) (fst 'anl)
				(note `(Lsyl ioIsRes (iand ,(snd (fst (up 1))) ,(fst (fst (fst 'anr)))))
					(uses '(f c) (snd 'anr)
						(let*
							((k (λ (d) (snd (up d)))) (ev (λ (d) (snd (fst (at d 1))))) (pre (λ (d) (fst (fst (at d 1)))))
								(ps (λ (d) (parts (ok-sets) (res-sets) (tr2 (fst (pre d)) (fst (at d 3))))))
								(ans (λ (d) (snd (at d 3)))) (out (λ (d) (fst (snd (ans d))))))
							(note (cadr (ps 3))
								(note (caddr (ps 4))
									(split (snd (at 5 1))
										(note `(Lsyl ioTakeSeq (iand ,(fst (snd (snd (pre 6)))) ,(fst 'anr)))
											(uses '(q) `(Lsyl (!! bytes_materialize q) (Lsyl ioCatSeq (iand ,(snd (out 7)) anr)))
												`(orrd (orld
														(iand
															(Lsyl ioOpenS (iand (iand ,(fst (at 8 2)) ,(k 8)) (Lsyl ioWriteGoes ,(ev 8))))
															,(ex '(f q)
																`(iand
																	(mEqTrd ,(snd (at 8 6))
																		(Lsyl xEq2
																			,(cong2 (at 8 4)
																				`(mEqTrd (Lsyl ioCatC (iand ,(at 8 5) (La1i mEqId))) (opsSym anr)))))
																	(iand
																		(iand (Lsyl ioReadMore (iand ,(fst (fst (ans 8))) ,(k 8)))
																			(Lsyl ioArgQ
																				(iand (iand ,(snd (fst (ans 8))) ,(k 8)) (Lsyl ioWriteIn ,(ev 8)))))
																		(iand
																			(iand
																				(Lsyl ioLogCons
																					(iand (iand ,(fst (out 8)) ,(k 8))
																						(mEqTrd anr
																							(Lsyl ioCatC
																								(iand (La1i mEqId)
																									(opsSym (Lsyl ioWriteOut (iand ,(ev 8) ,(snd (fst (at 8 6)))))))))))
																				(mpbird (Lsyl ioSeqC anr) (Lsyl ioCatSeq (iand ,(snd (out 8)) ,(at 8 7)))))
																			(orrd
																				,(ex '(o)
																					`(iand (opsSym ,(at 8 4))
																						(mpbird
																							(Lsyl ioStartsC
																								(mEqTrd anr (Lsyl ioCatC (iand (opsSym ,(at 8 5)) (La1i mEqId)))))
																							(Lsyl ioStartsTake
																								(iand
																									(iand ,(snd (snd (snd (pre 8))))
																										(mpbird (Lsyl ioSeqC ,(at 8 5)) ,(snd (out 8))))
																									,(at 8 7))))))))))))))))
										`(Lsyl ioDrop
											(iand
												(iand
													(Lsyl ioLive
														(iand ,(snd (fst (up 6)))
															(mpbird (noteqd (Lsyl Teqeq1 ,(fst (pre 6)))) (La1i (xPairNe ,(N 1))))))
													,(k 6))
												(iand
													(iand
														(iand (Lsyl ioWriteIn ,(ev 6)) (Lsyl ioWriteErr (iand ,(ev 6) ,(fst 'anr))))
														(Lsyl ioWriteGoes ,(ev 6)))
													(orld ,(snd 'anr)))))))))))))

		# Exits
		(def F local ioAll ((s set) (dummy o w set)) wff #"E. o E. w (s = io_result (io_ok o) w /\ w = io_low o)")
		(theorem F ioExitAt ((s e set))
			#"io_exit s e -> ioAll s /\ e = linux_amd64_exitEvent mz \/ s = io_result io_err mz /\ e = linux_amd64_exitEvent u1 \/ ~ s = mz /\ (e = linux_amd64_exitEvent u2 \/ e = linux_amd64_exitEvent (Tb1 u1))"
			'Lid)
		(theorem F ioExitI ((s e set))
			#"ioAll s /\ e = linux_amd64_exitEvent mz \/ s = io_result io_err mz /\ e = linux_amd64_exitEvent u1 \/ ~ s = mz /\ (e = linux_amd64_exitEvent u2 \/ e = linux_amd64_exitEvent (Tb1 u1)) -> io_exit s e"
			'Lid)
		(theorem F ioExitQuiet ((e set) (C class)) #"e = linux_amd64_exitEvent C -> ioQuiet e"
			'(iand ioExitNo ioExitNo))
		# There is no exit with J: by E the last event is one with I, and by NONE there was none before
		(define (no-exit i j e none k)
			(split `(Lsyl ioExitCons (iand anr ,k)) (exit-ne i j e 'anr) `(sylc absurd ,none anr)))
		(theorem F ioExitS ((bound i set) (F (class i)) (s e t h k set))
			#"((io_exit s e /\ t = mz) /\ ioJ i F s h) /\ k = pr e h -> ioJ i F t k"
			(let
				((end (λ (d) (snd (fst (fst (up d)))))) (j (λ (d) (snd (fst (up d))))) (k (λ (d) (snd (up d)))))
				(split '(Lsyl ioExitAt (Lsyl anl (Lsyl anl anl)))
					(split 'anr
						(uses '(o w) (fst 'anr)
							(note `(Lsyl ioIsRes (iand ,(j 3) ,(fst 'anr)))
								(uses '(f c) (snd 'anr)
									(let ((ps (λ (d) (parts (ok-sets) (res-sets) (tr2 (fst (at d 3)) (fst (at d 5)))))))
										`(orrd (orrd
												(iand ,(end 5)
													,(ex '(f c)
														`(iand
															(Lsyl ioAnsQ (iand (iand ,(snd 'anr) ,(k 5)) (Lsyl ioExitQuiet ,(snd (at 5 2)))))
															(iand
																(exp ,(ex '(o)
																		`(iand (opsSym ,(cadr (ps 6)))
																			(mEqTrd (opsSym ,(caddr (ps 6))) ,(snd (at 6 3))))))
																(exp ,(no-exit 0 1 (snd (at 7 2)) (snd (fst (at 7 4))) (k 6)))))))))))))
						(note `(Lsyl ioIsRes (iand ,(j 2) ,(fst 'anr)))
							(uses '(f c) (snd 'anr)
								(let
									((ps (λ (d)
												(parts (list (N 1) `(xSetP ,(N 1) ,Z) Z) (res-sets) (tr2 (fst (at d 2)) (fst (at d 4)))))))
									`(orrd (orrd
											(iand ,(end 4)
												,(ex '(f c)
													`(iand
														(Lsyl ioAnsQ (iand (iand ,(snd 'anr) ,(k 4)) (Lsyl ioExitQuiet ,(snd (at 4 2)))))
														(iand (exp ,(no-exit 1 0 (snd (at 6 2)) (fst (fst (at 6 3))) (k 5)))
															(exp (iand (opsSym ,(cadr (ps 5))) (opsSym ,(caddr (ps 5)))))))))))))))
					`(Lsyl ioDrop
						(iand (iand (Lsyl ioLive (iand ,(j 1) ,(fst 'anr))) ,(k 1))
							(iand
								(iand (Lmpd ,(snd 'anr) (La1i (eori ioExitQuiet ioExitQuiet))) (Lsyl ioGiveUpGoes ,(snd 'anr)))
								(orrd ,(end 1))))))))

		# Any step, with the event it makes
		(def F local ioAny ((bound i set) (F (class i)) (s e t set)) wff
			#"io_read i F s e t \/ io_write s e t \/ io_exit s e /\ t = mz")
		(def F local ioAnyP ((bound i set) (F (class i)) (s p set) (dummy e t set)) wff #"E. e E. t (p = pr e t /\ ioAny i F s e t)")
		(theorem F ioAnyC ((bound i set) (F (class i)) (s e t s1 e1 t1 set))
			#"(s = s1 /\ e = e1) /\ t = t1 -> (ioAny i F s e t <-> ioAny i F s1 e1 t1)"
			(let ((s '(Lsyl Teqeq1 (Lsyl anl anl))) (e '(Lsyl Teqeq1 (Lsyl anr anl))) (t '(Lsyl Teqeq1 anr)))
				`(oreqd
					(oreqd
						(!! exeqd a @ !! exeqd n @ !! exeqd r @ !! exeqd d @ aneqd (aneqd ,s (aneq2d ,e))
							(oreqd (oreqd (aneq2d ,t) (aneq2d @ !! exeqd f @ aneq2d ,t)) (aneq2d ,t)))
						(!! exeqd o @ !! exeqd w @ !! exeqd n @ !! exeqd b @ !! exeqd r @ aneqd (aneqd (aneq1d ,s) ,e)
							(oreqd (aneq2d ,t) (aneq2d ,t))))
					(aneqd
						(oreqd (oreqd (aneqd (!! exeqd o @ !! exeqd w @ aneq1d ,s) ,e) (aneqd ,s ,e))
							(aneqd (noteqd ,s) (oreqd ,e ,e))) ,t))))
		(theorem F ioStepAt ((bound i set) (F (class i)) (s p set)) #"iterEdge s p (io_step i F) <-> ioAnyP i F s p"
			`(!! relationAt a b @ exp @ !! exeqd e @ !! exeqd t @ aneqd (Lsyl Teqeq1 ,(eqs 'anr))
				(Lsyl ioAnyC (iand (iand ,(eqs 'anl) (La1i mEqId)) (La1i mEqId)))))
		(theorem F ioStepE ((bound i set) (F (class i)) (s e t set)) #"pr s (pr e t) e. io_step i F -> ioAny i F s e t"
			(wits '((p (xSetP xSetS xSetS)))
				(uses '(g u) `(Lsyl (bi1i ioStepAt) (Lsyl (bi2i xEdge) (sylc xElL (Lsyl xEq2 (opsSym anr)) anl)))
					(note (inj (tr2 (fst 'anr) (at 2 1)))
						`(mpbid (Lsyl ioAnyC (iand (iand (La1i mEqId) ,(fst 'anr)) ,(snd 'anr))) ,(snd (at 3 2)))))))
		(theorem F ioStepI ((bound i set) (F (class i)) (s p e t set)) #"p = pr e t /\ ioAny i F s e t -> pr s p e. io_step i F"
			`(Lsyl (bi1i xEdge) (Lsyl (bi2i ioStepAt)
					,(wits '((g xSetS) (u xSetS))
						(ex '(g u)
							`(iand ,(to (fst (up 2)) (cong2 (at 2 1) 'anr))
								(mpbird (Lsyl ioAnyC (iand (iand (La1i mEqId) ,(at 2 1)) anr)) ,(snd (up 2)))))))))
		(theorem F ioCallC ((A B class)) #"A = B -> (io_call A <-> io_call B)"
			'(oreqd (oreqd (!! exeqd n @ !! exeqd r @ !! exeqd d Teqeq1) (!! exeqd b @ !! exeqd r Teqeq1))
				(oreqd (oreqd Teqeq1 Teqeq1) (oreqd Teqeq1 Teqeq1))))
		(def F local ioCan ((S class) (s set) (dummy p set)) wff #"E. p pr s p e. S")
		(theorem F ioGiveUp ((bound i set) (F (class i)) (s set)) #"~ s = mz -> ioCan (io_step i F) s"
			(wits `((p (xSetP (xSetP ,(N 60) ,(N 2)) ,Z)) (e (xSetP ,(N 60) ,(N 2))) (t ,Z))
				(ex '(p)
					`(Lsyl ioStepI
						(iand ,(to (at 3 1) (cong2 (at 3 2) 'anr))
							(orrd (iand (Lsyl ioExitI (orrd (iand ,(up 3) (orld ,(at 3 2))))) anr)))))))
		(theorem F ioNoUb ((bound i set) (F (class i)) (s set)) #"~ run_ub (io_step i F) s"
			'(ax_mp (sylc absurd anr (Lsyl ioGiveUp anl)) inot))
		(def F local ioCallR ((e set) (dummy n r d set)) wff #"E. n E. r E. d e = linux_amd64_readEvent mz n r d")
		(def F local ioCallW ((e set) (dummy b r set)) wff #"E. b E. r e = linux_amd64_writeEvent u1 b r")
		(theorem F ioCallAt ((e set))
			#"(ioCallR e \/ ioCallW e) \/ ((e = linux_amd64_exitEvent mz \/ e = linux_amd64_exitEvent u1) \/ (e = linux_amd64_exitEvent u2 \/ e = linux_amd64_exitEvent (Tb1 u1))) -> io_call e"
			'Lid)
		(theorem F ioAnyCall ((bound i set) (F (class i)) (s e t set)) #"ioAny i F s e t -> io_call e"
			`(Lsyl ioCallAt
				(eori
					(eori
						(orld (orld ,(uses '(a n r d) '(!! ioReadAt i a n r d) (ex '(n r d) (snd (snd (fst 'anr)))))))
						(orld (orrd ,(uses '(o w n b r) 'Lid (ex '(b r) (snd (fst 'anr)))))))
					(orrd
						(Lsyl
							(eori (eori (Lsyl orl (Lsyl orl anr)) (Lsyl orl (Lsyl orr anr))) (Lsyl orr anr)) (Lsyl ioExitAt anl))))))
		(theorem F ioCallNe ((e set) (Q wff)) #"io_call e /\ e = mz -> Q"
			(let* ((no (λ (n) (list 'exp (not-mz (N n) 'anl 'anr)))) (x (no 60)))
				`(imp (eori (eori ,(el-ex '(n r d) (no 0)) ,(el-ex '(b r) (no 1))) (eori (eori ,x ,x) (eori ,x ,x))))))
		(theorem F ioAnyS ((bound i set) (F (class i)) (s e t h k set))
			#"(ioAny i F s e t /\ ioJ i F s h) /\ k = pr e h -> ioJ i F t k"
			(let ((go (λ (x) `(Lsyl ,x (iand (iand anr ,(snd (fst (up 2)))) ,(snd (up 2)))))))
				(split (fst 'anl) (split 'anr (go 'ioReadS) (go 'ioWriteS))
					`(Lsyl ioExitS (iand (iand anr ,(snd (fst (up 1)))) ,(snd (up 1)))))))

		# Runs. The step of a machine with a history, and what a history has
		(def F local ioTake ((S class) (s h t k set) (dummy e set)) wff
			#"E. e (pr s (pr e t) e. S /\ (e = mz /\ k = h \/ ~ e = mz /\ k = pr e h) \/ run_ub S s /\ (t = s /\ k = pr e h))")
		(def F local ioTakes ((S class) (v w set) (dummy s h t k set)) wff
			#"E. s E. h E. t E. k ((v = pr s h /\ w = pr t k) /\ ioTake S s h t k)")
		(theorem F ioRunAt ((S class) (v w set)) #"iterEdge v w (run_step S) -> ioTakes S v w"
			`(Lsyl
				(!! eex s @ !! eex h @ !! eex e @ !! eex t @ !! eex k
					,(ex '(s h t k)
						`(iand anl ,(ex '(e) 'anr))))
				(bi1i (!! relationAt a b @ exp @ !! exeqd s @ !! exeqd h @ !! exeqd e @ !! exeqd t @ !! exeqd k @ aneq1d @
						aneqd (Lsyl Teqeq1 ,(eqs 'anl)) (Lsyl Teqeq1 ,(eqs 'anr))))))
		(def F local ioCalls ((h set) (dummy e set)) wff #"A. e (io_has h e -> io_call e)")
		(theorem F ioCallsS ((h e k set)) #"(ioCalls h /\ k = pr e h) /\ io_call e -> ioCalls k"
			`(!! iald f @ exp
				,(split `(Lsyl ioHasCons (iand anr ,(snd (fst (up 1)))))
					`(mpbird (Lsyl ioCallC anr) ,(snd (up 2)))
					`(Lmpd anr (Lsyl (!! eal f) ,(fst (fst (up 2))))))))
		(theorem F ioTakeS ((bound i set) (F (class i)) (s h t k set))
			#"(ioJ i F s h /\ ioCalls h) /\ ioTake (io_step i F) s h t k -> ioJ i F t k /\ ioCalls k"
			(uses '(e) 'anr
				(split 'anr
					(note `(Lsyl ioStepE ,(fst 'anr))
						(note '(Lsyl ioAnyCall anr)
							(split (snd (at 4 2))
								`(Lsyl ioCallNe (iand ,(at 5 4) ,(fst 'anr)))
								`(iand (Lsyl ioAnyS (iand (iand ,(at 5 3) ,(fst (fst (up 5)))) ,(snd 'anr)))
									(Lsyl ioCallsS (iand (iand ,(snd (fst (up 5))) ,(snd 'anr)) ,(at 5 4)))))))
					`(sylc absurd (La1i ioNoUb) ,(fst 'anr)))))
		(def F local ioI1 ((bound i set) (F (class i)) (dummy v s h set)) class
			#"{v | E. s E. h (v = pr s h /\ (ioJ i F s h /\ ioCalls h))}")
		(theorem F ioI1At ((bound i set) (F (class i)) (v set) (bound s h set))
			#"v ec. ioI1 i F <-> E. s E. h (v = pr s h /\ (ioJ i F s h /\ ioCalls h))"
			'(!! mBeta x @ !! exeqd s @ !! exeqd h @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
		(theorem F ioUbC ((S class) (d b set)) #"d = b -> (run_ub S d <-> run_ub S b)"
			'(aneqd (noteqd Teqeq1) (noteqd @ !! exeqd p @ ibid (Lsyl xElL xEq1) (Lsyl xElL @ Lsyl xEq1 @ opsSym Lid))))
		(theorem F ioStepC ((S class) (a b c d t k set)) #"a = c /\ b = d -> (ioTake S a b t k <-> ioTake S c d t k)"
			'(!! exeqd e @ oreqd
				(aneqd (ibid (Lsyl xElL (Lsyl xEq1 anl)) (Lsyl xElL (Lsyl xEq1 (opsSym anl))))
					(oreqd (aneq2d (Lsyl Teqeq2 anr)) (aneq2d (Lsyl Teqeq2 (Lsyl xEq2 anr)))))
				(aneqd (Lsyl ioUbC anl) (aneqd (Lsyl Teqeq2 anl) (Lsyl Teqeq2 (Lsyl xEq2 anr))))))
		(theorem F ioExitsNil ((h set) (C class) (Q wff)) #"h = mz /\ io_exits h C -> Q"
			(uses '(e) 'anr `(Lsyl ioHasNil (iand ,(fst (up 1)) ,(snd 'anr)))))
		(def F local ioStart ((dummy s set)) class #"{s | s = io_reading mz}")
		(theorem F ioStartAt ((s set)) #"s ec. ioStart <-> s = io_reading mz"
			'(!! mBeta y (Lsyl Teqeq1 (bi2i mSetEq))))
		(theorem F ioTracesAt ((bound i set) (F (class i)) (h set) (bound s t x y n set))
			#"h ec. io_traces i F <-> E. s E. t E. x E. y E. n ((s ec. ioStart /\ (x = pr s mz /\ y = pr t h)) /\ foldVal x (run_step (io_step i F)) n y)"
			(with-dummies (z) 'xTracesAt))
		# What holds of a history H of a run that is at any state
		(def F local ioEndJ ((bound i set) (F (class i)) (h set) (dummy s g set)) wff
			#"E. s E. g (h = g /\ (ioJ i F s g /\ ioCalls g))")
		(theorem F ioI1S ((bound i set) (F (class i)) (G wff) (v w set))
			#"(G /\ v ec. ioI1 i F) /\ iterEdge v w (run_step (io_step i F)) -> w ec. ioI1 i F"
			(uses '(s h) `(Lsyl (bi1i (!! ioI1At i s h)) ,(snd 'anl))
				(uses '(s1 h1 t k) `(Lsyl ioRunAt ,(snd (up 1)))
					(note (inj (tr2 (fst (at 2 1)) (fst (fst 'anr))))
						`(Lsyl (bi2i (!! ioI1At i t k))
							,(ex '(t k)
								`(iand ,(snd (fst (at 3 2)))
									(Lsyl ioTakeS (iand ,(snd (at 3 1)) (mpbird (Lsyl ioStepC anr) ,(snd (at 3 2))))))))))))
		(theorem F ioI10 ((bound i set) (F (class i)) (x s set)) #"s = io_reading mz /\ x = pr s mz -> x ec. ioI1 i F"
			(wits `((g xSetS) (h ,Z) (a ,Z))
				(let ((no (neg `(Lsyl ioExitsNil (iand ,(at 4 2) anr)))))
					`(Lsyl (bi2i (!! ioI1At i g h))
						,(ex '(g h)
							`(iand ,(to (snd (up 3)) (cong2 (at 3 1) (at 3 2)))
								(iand
									(orld (orld
											(iand (iand ,no ,no)
												(iand
													,(ex '(a)
														`(iand (mEqTrd ,(at 3 1) (mEqTrd ,(fst (up 3)) (Lsyl xEq2 (opsSym anr))))
															(iand (Lsyl ioLogNil (iand ,(at 3 2) anr)) (mpbird (Lsyl ioSeqC anr) (La1i ioSeqNil)))))
													,(ex '(a) `(iand anr (Lsyl ioLogNil (iand ,(at 3 2) anr))))))))
									(!! iald f @ exp (Lsyl ioHasNil (iand ,(at 4 2) anr))))))))))
		(theorem F ioTraces ((bound i set) (F (class i)) (h set)) #"h ec. io_traces i F -> ioEndJ i F h"
			(uses '(s t x y n) '(bi1i (!! ioTracesAt i s t x y n))
				(note
					`(Lsyl (!! ioInd v w ioI1S)
						(iand
							(iand (La1i tru)
								(Lsyl ioI10 (iand (Lsyl (bi1i ioStartAt) ,(fst (fst 'anr))) ,(fst (snd (fst 'anr))))))
							(Lsyl (!! iex n) ,(snd 'anr))))
					(uses '(s1 h1) '(Lsyl (bi1i (!! ioI1At i s1 h1)) anr)
						(ex '(s1 h1) `(iand ,(snd (inj (tr2 (snd (snd (fst (at 3 1)))) (fst 'anr)))) ,(snd 'anr)))))))

		# What the invariant says of the input i and the output b
		(theorem F ioPreC ((f c b set)) #"c = b -> (ioPre f c <-> ioPre f b)"
			'(oreqd Teqeq1 (!! exeqd o @ aneq2d ioStartsC)))
		(theorem F ioBegin ((f b set)) #"ioPre f b /\ ~ b = mz -> ioBeg f b"
			(split 'anl `(sylc absurd ,(snd (up 1)) anr) 'anr))
		(theorem F ioAnsF ((bound i set) (F (class i)) (h f c b set))
			#"ioAns i F h f c /\ (io_log mz h i /\ io_log u1 h b) -> (io_allRead h /\ f = F) /\ (c = b /\ ioPre f b)"
			(note `(sylc io_logOne ,(fst (fst (snd 'anl))) ,(snd 'anr))
				`(iand
					(iand ,(fst (fst (fst 'anl)))
						,(uses '(a) (snd (fst (fst 'anl)))
							`(Lmpd (sylc io_logOne ,(fst (snd (up 2))) ,(fst (fst 'anr))) (Lsyl (!! eal i) ,(snd 'anr)))))
					(iand anr
						(mpbid (Lsyl ioPreC anr) ,(snd (snd (fst 'anl))))))))
		(theorem F ioAnsSay ((bound i o set) (F (class i)) (h f c b set))
			#"(ioAns i F h f c /\ (io_log mz h i /\ io_log u1 h b)) /\ ~ b = mz -> io_allRead h /\ E. o (F = io_ok o /\ io_starts (io_low o) b)"
			(note '(Lsyl ioAnsF anl)
				`(iand ,(fst (fst 'anr))
					(Lmpd (Lsyl ioBegin (iand ,(snd (snd 'anr)) ,(at 2 1)))
						(!! eximd o @ exp (iand (mEqTrd (opsSym ,(snd (fst (at 3 2)))) ,(fst 'anr)) ,(snd 'anr)))))))
		(theorem F ioNoneB ((h b set) (Q wff)) #"(ioNone h /\ io_log u1 h b) /\ ~ b = mz -> Q"
			(uses '(c) (fst 'anl) `(sylc absurd ,(snd (up 1)) (mEqTrd (sylc io_logOne ,(snd (fst (up 1))) ,(snd 'anr)) ,(fst 'anr)))))
		(theorem F ioSafeSay ((bound i o set) (F (class i)) (h b set))
			#"(ioSafe i F h /\ (io_log mz h i /\ io_log u1 h b)) /\ ~ b = mz -> io_allRead h /\ E. o (F = io_ok o /\ io_starts (io_low o) b)"
			(split (snd (fst 'anl)) `(Lsyl ioNoneB (iand (iand anr ,(snd (snd (fst (up 1))))) ,(snd (up 1))))
				(uses '(f c) 'anr `(Lsyl ioAnsSay (iand (iand anr ,(snd (fst (up 2)))) ,(snd (up 2)))))))
		# The same for ended with 0 or 1, and for all others
		(theorem F ioDoneSay ((bound i o set) (F (class i)) (h b set))
			#"ioDone i F h /\ (io_log mz h i /\ io_log u1 h b) -> ((~ b = mz -> io_allRead h /\ E. o (F = io_ok o /\ io_starts (io_low o) b)) /\ (io_exits h mz -> io_allRead h /\ E. o (F = io_ok o /\ b = io_low o))) /\ (io_exits h u1 -> io_allRead h /\ (F = io_err /\ b = mz))"
			(uses '(f c) 'anl
				(note `(Lsyl ioAnsF (iand ,(fst 'anr) ,(snd (up 1))))
					`(iand
						(iand (exp (Lsyl ioAnsSay (iand (iand ,(fst (at 3 1)) ,(snd (up 3))) anr)))
							(exp
								(iand ,(fst (fst (at 3 2)))
									(Lmpd (Lmpd anr ,(fst (snd (at 3 1))))
										(!! eximd o @ exp
											(iand (mEqTrd (opsSym ,(snd (fst (at 4 2)))) ,(fst 'anr))
												(mEqTrd (opsSym ,(fst (snd (at 4 2)))) ,(snd 'anr))))))))
						(exp
							(iand ,(fst (fst (at 3 2)))
								(iand (mEqTrd (opsSym ,(snd (fst (at 3 2)))) ,(fst `(Lmpd anr ,(snd (snd (at 3 1))))))
									(mEqTrd (opsSym ,(fst (snd (at 3 2)))) ,(snd `(Lmpd anr ,(snd (snd (at 3 1)))))))))))))
		(theorem F ioSay ((bound i o set) (F (class i)) (s h b set))
			#"ioJ i F s h /\ (io_log mz h i /\ io_log u1 h b) -> ((~ b = mz -> io_allRead h /\ E. o (F = io_ok o /\ io_starts (io_low o) b)) /\ (io_exits h mz -> io_allRead h /\ E. o (F = io_ok o /\ b = io_low o))) /\ (io_exits h u1 -> io_allRead h /\ (F = io_err /\ b = mz))"
			(split '(Lsyl ioKinds anl)
				`(iand
					(iand (exp (Lsyl ioSafeSay (iand (iand ,(snd (at 2 1)) ,(snd (up 2))) anr)))
						(exp (sylc absurd ,(fst (fst (at 2 1))) anr)))
					(exp (sylc absurd ,(snd (fst (at 2 1))) anr)))
				`(Lsyl ioDoneSay (iand ,(snd 'anr) ,(snd (up 1))))))
		(def F local ioOuts ((h set) (dummy b set)) wff #"E. b (io_log u1 h b /\ x_seq b)")
		(theorem F ioSafeOuts ((bound i set) (F (class i)) (h set)) #"ioSafe i F h -> ioOuts h"
			(split 'anr
				(uses '(b) 'anr (ex '(b) `(iand ,(snd 'anr) (mpbird (Lsyl ioSeqC ,(fst 'anr)) (La1i ioSeqNil)))))
				(uses '(f b) 'anr (ex '(b) (fst (snd 'anr))))))
		(theorem F ioLogsAll ((bound i set) (F (class i)) (s h set)) #"ioJ i F s h -> ioLogs h /\ ioOuts h"
			(note
				(split 'ioKinds (snd 'anr)
					(uses '(f b) (snd 'anr) `(Lsyl (!! ioAnsSafe i f b) ,(fst 'anr))))
				`(iand ,(fst 'anr) (Lsyl ioSafeOuts anr))))
		(theorem F ioCallsAt ((h e set)) #"ioCalls h /\ io_has h e -> io_call e"
			`(imp (!! get f (bi1d (imeqd (Lsyl ioHasC ,(eqs 'Lid)) (Lsyl ioCallC ,(eqs 'Lid)))))))
		# Equal histories
		(theorem F ioHasH ((h g e set)) #"h = g -> (io_has h e <-> io_has g e)"
			'(!! exeqd j @ !! exeqd x @ aneq2d @ Lsyl ioRC (bi1i mSetEq)))
		(theorem F ioExitsH ((h g set) (C class)) #"h = g -> (io_exits h C <-> io_exits g C)"
			'(!! exeqd e @ aneq2d ioHasH))
		(theorem F ioReadH ((h g set)) #"h = g -> (io_allRead h <-> io_allRead g)"
			'(!! exeqd e @ !! exeqd n @ aneq2d ioHasH))
		(theorem F ioLogH ((W class) (h g a set)) #"h = g -> (io_log W h a <-> io_log W g a)"
			'(ibid (exp (Lsyl ioLogEq (iand anr (iand anl (La1i mEqId)))))
				(exp (Lsyl ioLogEq (iand anr (iand (opsSym anl) (La1i mEqId)))))))
		(theorem F pub io_inOut ((bound i a b set) (F (class i)) (h set))
			#"h ec. io_traces i F -> E. a (io_in h a /\ x_seq a) /\ E. b (io_out h b /\ x_seq b)"
			(uses '(s g) 'ioTraces
				(note `(Lsyl ioLogsAll ,(fst (snd 'anr)))
					`(iand (mpbird (!! exeqd a (aneq1d (Lsyl ioLogH ,(fst (at 2 1))))) (Lsyl anl anr))
						(mpbird (!! exeqd b (aneq1d (Lsyl ioLogH ,(fst (at 2 1))))) (Lsyl anr anr))))))
		(theorem F pub io_tracesSay ((bound i o set) (F (class i)) (h b e set))
			#"h ec. io_traces i F -> io_in h i -> io_out h b -> ((~ b = mz -> io_allRead h /\ E. o (F = io_ok o /\ io_starts (io_low o) b)) /\ (io_exits h mz -> io_allRead h /\ E. o (F = io_ok o /\ b = io_low o))) /\ ((io_exits h u1 -> io_allRead h /\ (F = io_err /\ b = mz)) /\ (io_has h e -> io_call e))"
			(let*
				((eq (λ (d) (fst (at d 1)))) (say (λ (d) (at d 2)))
					(read (λ (p) `(iand (mpbird (Lsyl ioReadH ,(eq 3)) ,(fst p)) ,(snd p))))
					(exits `(mpbid (Lsyl ioExitsH ,(eq 3)) anr))
					(log (λ (p) `(mpbid (Lsyl ioLogH ,(eq 1)) ,p))))
				`(exp (exp
						,(uses '(s g) '(Lsyl ioTraces (Lsyl anl anl))
							(note
								`(Lsyl (!! ioSay i o)
									(iand ,(fst (snd 'anr)) (iand ,(log (snd (fst (up 1)))) ,(log (snd (up 1))))))
								`(iand
									(iand (exp ,(read `(Lmpd anr ,(fst (fst (say 3)))))) (exp ,(read `(Lmpd ,exits ,(snd (fst (say 3)))))))
									(iand (exp ,(read `(Lmpd ,exits ,(snd (say 3)))))
										(exp (Lsyl ioCallsAt (iand ,(snd (snd (at 3 1))) (mpbid (Lsyl ioHasH ,(eq 3)) anr))))))))))))

		# The histories of any machine, without their last event
		(def F local ioFrom ((I S class) (y set) (dummy s x set)) wff
			#"E. s E. x ((s ec. I /\ x = pr s mz) /\ io_chain x (run_step S) y)")
		(theorem F ioFromS ((I S class) (v w set)) #"ioFrom I S v /\ iterEdge v w (run_step S) -> ioFrom I S w"
			(uses '(s x) 'anl (ex '(s x) `(iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) ,(snd (up 1))))))))
		(theorem F ioFromT ((I S class) (y t h set)) #"ioFrom I S y /\ y = pr t h -> h ec. traces I S"
			(uses '(s x) 'anl
				(uses '(n) (snd 'anr)
					(wits '((t1 xSetS) (y1 xSetS))
						`(Lsyl (bi2i (!! xTracesAt s t1 x y1 n))
							,(ex '(s t1 x y1 n)
								`(iand
									(iand ,(fst (fst (at 4 1)))
										(iand ,(snd (fst (at 4 1)))
											(mEqTrd ,(at 4 4) ,(to (snd (up 4)) '(Lsyl xEq1 (Lsyl anr anl))))))
									(mpbird (Lsyl foldR (Lsyl (bi1i mSetEq) anr)) ,(at 4 2)))))))))
		(def F local ioTail ((T class) (h set) (dummy f j set)) wff #"A. f A. j (h = pr f j -> j ec. T)")
		(theorem F ioTailAt ((T class) (h e k set)) #"ioTail T h /\ h = pr e k -> k ec. T"
			(wits '((f xSetS) (j xSetS))
				`(mpbid (Lsyl xClel (Lsyl (bi1i mSetEq) anr))
					(Lmpd (mEqTrd ,(snd (up 2)) (opsSym ,(cong2 (at 2 1) 'anr))) (Lsyl (!! eal j) (Lsyl (!! eal f) ,(fst (up 2))))))))
		(theorem F ioTailC ((T class) (h k set)) #"ioTail T h /\ k = h -> ioTail T k"
			`(!! iald f @ !! iald j @ exp (Lsyl ioTailAt (iand ,(fst (up 1)) (mEqTrd (opsSym ,(snd (up 1))) anr)))))
		(theorem F ioTailNew ((T class) (h e k set)) #"h ec. T /\ k = pr e h -> ioTail T k"
			`(!! iald f @ !! iald j @ exp
				(mpbid (Lsyl xClel (Lsyl (bi1i mSetEq) ,(snd (inj (tr2 (snd (up 1)) 'anr))))) ,(fst (up 1)))))
		(def F local ioKept ((I S class) (dummy y t g set)) class
			#"{y | E. t E. g (y = pr t g /\ (ioFrom I S y /\ ioTail (traces I S) g))}")
		(theorem F ioFromC ((I S class) (a b set)) #"a =s b -> (ioFrom I S a <-> ioFrom I S b)"
			'(!! exeqd s @ !! exeqd x @ aneq2d ioRC))
		(theorem F ioKeptAt ((I S class) (y set) (bound t g set))
			#"y ec. ioKept I S <-> E. t E. g (y = pr t g /\ (ioFrom I S y /\ ioTail (traces I S) g))"
			`(!! mBeta z @ !! exeqd t @ !! exeqd g @ aneqd (Lsyl Teqeq1 ,(eqs 'Lid)) (aneq1d ioFromC)))
		(theorem F ioFrom0 ((I S class) (s x set)) #"s ec. I /\ x = pr s mz -> ioFrom I S x"
			(wits '((s1 xSetS) (y xSetS))
				(ex '(s1 y)
					`(iand
						(iand (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) ,(at 2 1))) ,(fst (up 2)))
							(mEqTrd anr (mEqTrd ,(snd (up 2)) (Lsyl xEq1 (opsSym ,(at 2 1))))))
						(Lsyl ioR0 (opsSym anr))))))
		(theorem F ioKept0 ((I S class) (s t x y h set)) #"s ec. I /\ (x = pr s mz /\ y = pr t h) -> x ec. ioKept I S"
			(wits `((t1 xSetS) (g ,Z))
				`(Lsyl (bi2i (!! ioKeptAt t1 g))
					,(ex '(t1 g)
						`(iand ,(to (fst (snd (up 2))) (cong2 (at 2 1) 'anr))
							(iand (Lsyl ioFrom0 (iand ,(fst (up 2)) ,(fst (snd (up 2)))))
								(!! iald f @ !! iald j @ exp ,(no-pair (tr2 (at 3 2) 'anr)))))))))
		(theorem F ioKeptS ((G wff) (I S class) (v w set))
			#"(G /\ v ec. ioKept I S) /\ iterEdge v w (run_step S) -> w ec. ioKept I S"
			(uses '(t g) `(Lsyl (bi1i (!! ioKeptAt t g)) ,(snd 'anl))
				(uses '(s h t1 k) `(Lsyl ioRunAt ,(snd (up 1)))
					(let ((new (λ (d p) `(Lsyl ioTailNew (iand (Lsyl ioFromT (iand ,(fst (snd (at d 1))) ,(fst (fst (at d 2))))) ,p)))))
						`(Lsyl (bi2i (!! ioKeptAt t1 k))
							,(ex '(t1 k)
								`(iand ,(snd (fst 'anr))
									(iand (Lsyl ioFromS (iand ,(fst (snd (at 2 1))) ,(snd (up 2))))
										,(uses '(e) (snd 'anr)
											(split 'anr
												(split (snd 'anr)
													`(Lsyl ioTailC
														(iand ,(snd (snd (at 5 1)))
															(mEqTrd ,(snd 'anr)
																(opsSym ,(snd (inj (tr2 (fst (at 5 1)) (fst (fst (at 5 2))))))))))
													(new 5 (snd 'anr)))
												(new 4 (snd (snd 'anr)))))))))))))
		(theorem F pub traces_tail ((I S class) (e h set)) #"pr e h e. traces I S -> h ec. traces I S"
			(uses '(k) '(bi1i (!! df_clel k))
				(uses '(s t x y n) `(Lsyl (bi1i (!! xTracesAt s t x y n)) ,(snd 'anr))
					(note
						`(Lsyl (!! ioInd v w ioKeptS)
							(iand
								(iand (La1i tru) (Lsyl ioKept0 ,(fst 'anr)))
								(Lsyl (!! iex n) ,(snd 'anr))))
						(uses '(t1 g) '(Lsyl (bi1i (!! ioKeptAt t1 g)) anr)
							`(Lsyl ioTailAt
								(iand ,(snd (snd 'anr))
									(mEqTrd ,(snd (inj (tr2 (fst 'anr) (snd (snd (fst (at 4 2))))))) ,(fst (at 4 1))))))))))
		(theorem F pub io_noUb ((bound i set) (F (class i)) (s set)) #"~ run_ub (io_step i F) s"
			'ioNoUb)

		# The example: facts of 1 octet
		(theorem F ioLenEq ((A B C class)) #"B = C -> (bytes_seq A B <-> bytes_seq A C)"
			'(syl5bb seq_bytes (syl6bbr seq_bytes seq_lenCong)))
		(theorem F ioOneSeq ((x set)) #"word_below word_mod8 x -> bytes_seq (bytes_one x) u1"
			'(mpbird (Lsyl ioLenEq (La1i Tb10)) (sylc bytes_oneSeq Lid (La1i mEqId))))
		(theorem F ioMovedC ((A B C D class)) #"A = C /\ B = D -> (io_moved A B <-> io_moved C D)"
			'(aneqd (aneqd (Lsyl ordLtCongR anr) (noteqd (bitrd (Lsyl word_ltCongL anl) (Lsyl ordLtCongR anr))))
				(noteqd (Lsyl ioErrC anr))))
		# A count of 1 is no error, as 1 + 0x1000 is below 2^64
		(theorem F ioOneErr ((Q wff)) #"linux_amd64_error u1 -> Q"
			`(imp
				,(case-ex '(e)
					`(sylc absurd (La1i (ordIrrefl ,(nat (expt 2 64))))
						(Lmpd (La1i ,(lt 4097 (expt 2 64)))
							(Lmpd
								(mpbid (bitrd (Lsyl word_ltCongL ,(snd 'anr)) (La1i (ordLtCongR ,(add 1 4096))))
									(bytes_shiftLt (La1i tu1) (Lsyl indNatCv ,(fst (fst (fst 'anr)))) ,(snd (fst (fst 'anr)))))
								(La1i (ordTrans ,(nat (expt 2 64))))))))))
		(theorem F ioOneOk () #"~ linux_amd64_error u1" '(ax_mp ioOneErr inot))
		(theorem F ioOneMoved () #"io_moved u1 u1"
			`(iani (iani ,(lt 0 1) (ax_mp tu1 ordIrrefl)) ioOneOk))
		(theorem F ioTakeAll ((B N class)) #"bytes_seq B N /\ io_moved N N -> seq_take B N = B"
			`(Lmpd
				(!! iald i @ !! iald b
					(bitrd (La1i seq_takeAt)
						(ibid (La1i anr) (exp (iand ,(fst `(sylc (!! bytes_bound i b) ,(fst 'anl) anr)) anr)))))
				(Lmpd anl (Lsyl (!! bytes_ext i b) ioTakeSeq))))
		(theorem F ioCatN ((N K B class)) #"N = K -> bytes_cat mz N B = bytes_cat mz K B"
			'(!! mAbsCond p @ !! exeqd i @ !! exeqd b @ aneq2d @ oreq2d @ !! exeqd j @ aneq2d @ Lsyl Teqeq1 Taddeq1))
		(theorem F ioCatNilL ((B M class)) #"bytes_seq B M -> io_cat mz B = B"
			'(mEqTrd (Lsyl ioCatN (La1i (ax_mp bytes_emptySeq x_seqLength))) bytes_catEmptyL))
		(theorem F ioLowC ((A B class)) #"A = B -> io_low A = io_low B"
			'(!! mAbsCond p @ !! exeqd i @ !! exeqd b @ aneq2d @ aneq2d @ !! exeqd y @ aneq1d xEdgeC))
		# x mod 256 is x, from P that it is an octet
		(define (small p) `(Lmpd ,(snd p) (Lmpd (word_belowNat ,p) (La1i (ax_mp word_mod8Nat word_remSmall)))))
		(theorem F ioLowGet ((x i b set) (bound y set))
			#"word_below word_mod8 x /\ finiteNat b -> E. y (bytes_at (bytes_one x) i y /\ paRem y word_mod8 b) -> i = mz /\ b = x"
			(case-ex '(y)
				(note `(Lsyl (bi1i bytes_oneAt) ,(fst 'anr))
					`(iand ,(fst 'anr)
						(word_uniqueD (La1i word_mod8Nat) (Lsyl indNatCv ,(snd (up 2))) (word_belowNat ,(fst (up 2)))
							(mpbid (Lsyl word_remCongT ,(snd 'anr)) ,(snd (at 2 1)))
							,(small (fst (up 2))))))))
		(def F local ioLows ((A class) (i b set) (dummy y set)) wff #"E. y (bytes_at A i y /\ paRem y word_mod8 b)")
		(theorem F ioLowPut ((x i b set)) #"word_below word_mod8 x /\ (i = mz /\ b = x) -> ioLows (bytes_one x) i b"
			(wits '((y xSetS))
				(ex '(y)
					`(iand (Lsyl (bi2i bytes_oneAt) (iand ,(fst (snd (up 1))) anr))
						(mpbird (Lsyl word_remCongT anr)
							(mpbird (Lsyl word_remCongR ,(snd (snd (up 1)))) ,(small (fst (up 1)))))))))
		(theorem F ioLowOne ((x set)) #"word_below word_mod8 x -> io_low (bytes_one x) = bytes_one x"
			(with-dummies (y)
				`(!! mAbsCond p @ !! exeqd i @ !! exeqd b @ aneq2d
					(ibid
						(exp (Lmpd ,(snd 'anr) (Lsyl ioLowGet (iand anl ,(fst 'anr)))))
						(exp
							(iand (mpbird (Lsyl bFin (Lsyl (bi1i mSetEq) ,(snd 'anr))) ,(fst 'anl)) ioLowPut))))))

		# Reaching a state S with a history H, and steps from their parts
		(def F local ioReach ((bound i set) (F (class i)) (s h set) (dummy y set)) wff
			#"E. y (y = pr s h /\ ioFrom ioStart (io_step i F) y)")
		(theorem F ioReach0 ((bound i set) (F (class i)) (s h set)) #"s = io_reading mz /\ h = mz -> ioReach i F s h"
			(wits '((y (xSetP xSetS xSetS)))
				(ex '(y)
					`(iand anr
						(Lsyl ioFrom0 (iand (Lsyl (bi2i ioStartAt) ,(fst (up 1))) (mEqTrd anr (Lsyl xEq2 ,(snd (up 1))))))))))
		(theorem F ioReachS ((bound i set) (F (class i)) (s e t h k set))
			#"(ioReach i F s h /\ ioAny i F s e t) /\ k = pr e h -> ioReach i F t k"
			(uses '(y) (fst 'anl)
				(wits '((z (xSetP xSetS xSetS)) (p (xSetP xSetS xSetS)))
					(let ((g (up 3)))
						(ex '(z)
							`(iand ,(at 3 2)
								(Lsyl ioFromS
									(iand ,(snd (at 3 1))
										(Lsyl (bi2i xEdge)
											(sylc xElL (opsSym ,(cong2 (fst (at 3 1)) (at 3 2)))
												(Lsyl (xRunI xSetS xSetS xSetS xSetS xSetS)
													(iand (sylc xElL (Lsyl xEq2 anr) (Lsyl ioStepI (iand anr ,(snd (fst g)))))
														(orrd (iand ,(neg `(Lsyl ioCallNe (iand (Lsyl ioAnyCall ,(snd (fst (up 4)))) anr))) ,(snd g)))))))))))))))
		(theorem F ioReachT ((bound i set) (F (class i)) (s h set)) #"ioReach i F s h -> h ec. io_traces i F"
			(with-dummies (z) (uses '(y) 'Lid `(Lsyl ioFromT (iand ,(snd 'anr) ,(fst 'anr))))))
		(theorem F ioReadI ((bound i set) (F (class i)) (s e t set) (bound a n r d set))
			#"E. a E. n E. r E. d ((s = io_reading a /\ (paLT mz n /\ e = linux_amd64_readEvent mz n r d)) /\ ((io_moved n r /\ bytes_seq d r) /\ t = io_reading (io_cat a d) \/ (r = mz /\ d = mz) /\ ioEnd i F a t \/ (linux_amd64_error r /\ d = mz) /\ t = io_failed)) -> io_read i F s e t"
			'Lid)
		(theorem F ioWriteI ((s e t set) (bound o w n b r set))
			#"E. o E. w E. n E. b E. r (((s = io_result (io_ok o) w /\ (paLT mz n /\ (bytes_seq b n /\ io_starts (io_low o) (io_cat w b)))) /\ e = linux_amd64_writeEvent u1 b r) /\ (io_moved n r /\ t = io_result (io_ok o) (io_cat w (seq_take b r)) \/ (r = mz \/ linux_amd64_error r) /\ t = io_failed)) -> io_write s e t"
			'Lid)
		(theorem F ioStartsAll ((S A class)) #"x_seq A /\ S = A -> io_starts S A"
			'(iand anl (!! iald i @ !! iald b (bi2d (Lsyl xEdgeC anr)))))
		(theorem F pub io_catRuns ((bound i set) (x set))
			#"word_below word_mod8 x -> pr (linux_amd64_exitEvent mz) (pr (linux_amd64_writeEvent u1 (bytes_one x) u1) (pr (linux_amd64_readEvent mz u1 mz mz) (pr (linux_amd64_readEvent mz u1 u1 (bytes_one x)) mz))) e. io_traces i (io_ok i)"
			(let*
				((U (N 1)) (C '(xOneSet xSetS)) (O (list 'xSetP Z C))
					(E1 (pS (list Z Z U U C))) (E2 (pS (list Z Z U Z Z))) (E3 (pS (list U U C U))) (E4 (list 'xSetP (N 60) Z))
					(H1 (list 'xSetP E1 Z)) (H2 (list 'xSetP E2 H1)) (H3 (list 'xSetP E3 H2)) (H4 (list 'xSetP E4 H3))
					(h (λ (d i) (at d i))) (oct (λ (d) (up d)))
					# at depth D: 0 < n, the counts n and r, [x] after nothing, the low octets of [x]
					(pos (λ (d) `(mpbird (Lsyl ordLtCongR ,(h d 3)) (La1i ,(lt 0 1)))))
					(moved (λ (d) `(mpbird (Lsyl ioMovedC (iand ,(h d 3) ,(h d 4))) (La1i ioOneMoved))))
					(cat (λ (d c) `(mEqTrd (Lsyl ioCatC (iand ,(h d 1) ,c)) (Lsyl ioCatNilL (Lsyl ioOneSeq ,(oct d))))))
					(low (λ (d) `(mEqTrd (Lsyl ioLowC ,(h d 5)) (Lsyl ioLowOne ,(oct d)))))
					(go (λ (d any k) `(Lsyl ioReachS (iand (iand anr ,any) ,k)))))
				(wits
					`((z ,Z) (z2 ,Z) (n ,U) (r ,U) (c ,C) (c2 ,C) (f ,O) (e1 ,E1) (e2 ,E2) (e3 ,E3) (e4 ,E4) (s0 (xSetP ,Z ,Z))
						(t1 (xSetP ,Z ,C)) (t2 ,(pS (list U O Z))) (t3 ,(pS (list U O C))) (h1 ,H1) (h2 ,H2) (h3 ,H3) (h4 ,H4))
					(note `(mpbird (Lsyl xSeqC ,(h 19 5)) (mpbird (Lsyl ioLenEq ,(h 19 4)) (Lsyl ioOneSeq ,(oct 19))))
						(note `(mpbird (Lsyl xSeqC ,(h 20 6)) (mpbird (Lsyl ioLenEq ,(h 20 3)) (Lsyl ioOneSeq ,(oct 20))))
							(note `(!! iald i @ exp ,(to (h 22 7) `(Lsyl xEq2 (mEqTrd anr ,(h 22 5)))))
								(note `(Lsyl ioReach0 (iand ,(h 22 12) ,(h 22 1)))
									(note
										(go 23
											`(orld (orld
													(Lsyl (!! ioReadI i z n r c)
														,(ex '(z n r c)
															`(iand
																(iand ,(to (h 23 12) `(Lsyl xEq2 ,(h 23 1)))
																	(iand ,(pos 23)
																		,(to (h 23 8)
																			`(Lsyl xEq2 (Lsyl xEq2 ,(cong2 (h 23 3) (cong2 (h 23 4) (h 23 5))))))))
																(orld (orld
																		(iand (iand ,(moved 23) ,(h 23 20))
																			,(to (h 23 13) `(Lsyl xEq2 ,(cat 23 (h 23 5)))))))))))) (to (h 23 16) (cong2 (h 23 8) (h 23 1))))
										(note
											(go 24
												`(orld (orld
														(Lsyl (!! ioReadI i c n z z2)
															,(ex '(c n z z2)
																`(iand
																	(iand ,(to (h 24 13) `(Lsyl xEq2 ,(h 24 5)))
																		(iand ,(pos 24)
																			,(to (h 24 9)
																				`(Lsyl xEq2 (Lsyl xEq2 ,(cong2 (h 24 3) (cong2 (h 24 1) (h 24 2))))))))
																	(orld (orrd
																			(iand (iand ,(h 24 1) ,(h 24 2))
																				,(ex '(f) `(iand ,(h 24 22) ,(to (h 24 14) `(Lsyl xEq2 (Lsyl xEq1 ,(h 24 7)))))))))))))) (to (h 24 17) (cong2 (h 24 9) (h 24 16))))
											(note
												(go 25
													`(orld (orrd
															(Lsyl (!! ioWriteI c z n c2 r)
																,(ex '(c z n c2 r)
																	`(iand
																		(iand
																			(iand ,(to (h 25 14) `(Lsyl xEq2 ,(cong2 `(Lsyl xEq2 ,(h 25 5)) (h 25 1))))
																				(iand ,(pos 25)
																					(iand ,(h 25 21)
																						(mpbird (Lsyl ioStartsC ,(to (cat 25 (h 25 6)) (h 25 6)))
																							(Lsyl ioStartsAll (iand (Lsyl x_seqView ,(h 25 21)) ,(to (low 25) (h 25 6))))))))
																			,(to (h 25 10) `(Lsyl xEq2 (Lsyl xEq2 ,(cong2 (h 25 6) (h 25 4))))))
																		(orld
																			(iand ,(moved 25)
																				,(to (h 25 15)
																					`(Lsyl xEq2
																						,(cong2 `(Lsyl xEq2 ,(h 25 5))
																							(cat 25
																								`(mEqTrd (Lsyl ioTakeC (iand ,(h 25 6) ,(h 25 4)))
																									(Lsyl ioTakeAll (iand (Lsyl ioOneSeq ,(oct 25)) (La1i ioOneMoved))))))))))))))) (to (h 25 18) (cong2 (h 25 10) (h 25 17))))
												(note
													(go 26
														`(orrd
															(iand
																(Lsyl ioExitI
																	(orld (orld
																			(iand
																				,(ex '(c c2)
																					`(iand
																						,(to (h 26 15) `(Lsyl xEq2 ,(cong2 `(Lsyl xEq2 ,(h 26 5)) (h 26 6))))
																						,(to (h 26 6) (low 26))))
																				,(h 26 11)))))
																,(h 26 1))) (to (h 26 19) (cong2 (h 26 11) (h 26 18))))
													`(Lsyl (bi2i (!! df_clel h4))
														,(ex '(h4)
															`(iand ,(at 27 19)
																(Lsyl ioReachT anr)))))))))))))))
		))
