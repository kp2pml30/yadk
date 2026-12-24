(define-library (model yair link returns)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(only (model yair link rel) wait-set types-set at-set)
		(only (model yair link run) nil-set set-eq)
		(prefix (only (model yair link halts) F) model/yair/link/halts:)
		(prefix (only (model yair link under) F) model/yair/link/under:))
	(export F)
	(begin
		(define F (unit "model/yair/link/returns"))
		(import-unit F model/yair/link/halts:F)
		(import-unit F model/yair/link/under:F)
		(define (str . xs) (foldr string-append "" xs))
		(define (sym p) `(opsSym ,p))
		(define (hist x l k) (str "(" x " = mz /\\ " k " = " l " \\/ ~ " x " = mz /\\ " k " = pr " x " " l ")"))

		# How 2 histories grow together
		(def F local rbLink ((D A B Q0 L class) (dummy x w set)) wff #"E. x E. w ((x = pr A B /\ io_chain x D w) /\ w = pr Q0 L)")
		(def F local rbFrom ((G D H A B class) (dummy x w u l set)) wff #"A. x A. w A. u A. l (((x = pr A B /\ io_chain x D w) /\ w = pr u l) /\ l ec. H -> u ec. G)")
		(theorem F rbFromE ((G D H class) (a b set) (bound q l set)) #"rbFrom G D H a b /\ (rbLink D a b q l /\ l ec. H) -> q ec. G"
			(named (uses '(x1 w1) (fst (snd 'Lid)) `(Lmpd (iand anr ,(snd (snd (up 1)))) ,(all-of '(x1 w1 q l) (fst (up 1)))))))
		(theorem F rbLink0 ((D class) (a b set)) #"T. -> rbLink D a b a b"
			(named (put-as 'x1 (vars 2) (put-as 'w1 (vars 2) `(iand (iand ,(at 2 1) (Lsyl ioR0 ,(to 'anr (at 2 1)))) anr)))))
		(theorem F rbLinkS ((D class) (a b q l q2 l2 v w set)) #"rbLink D a b q l /\ (iterEdge v w D /\ (v = pr q l /\ w = pr q2 l2)) -> rbLink D a b q2 l2"
			(named (uses '(x1 v1) 'anl (ex '(x1) (put-as 'w1 V
				`(iand (iand ,(fst (fst (at 2 1))) (Lsyl ioRS (iand ,(snd (fst (at 2 1)))
						(mpbird (bitrd (Lsyl edgeL ,(set-eq (to (snd (at 2 1)) (fst (snd (snd (up 2))))))) (Lsyl edgeR ,(set-eq 'anr))) ,(fst (snd (up 2)))))))
					(mEqTrd anr ,(snd (snd (snd (up 2)))))))))))
		(theorem F rbLinkA ((D A B Q0 L E C class)) #"A = E /\ Q0 = C -> (rbLink D A B Q0 L <-> rbLink D E B C L)" (proof (by congr)))
		(theorem F rbLinkQ ((D A B Q0 L C E class)) #"Q0 = C /\ L = E -> (rbLink D A B Q0 L <-> rbLink D A B C E)" (proof (by congr)))
		(theorem F rbLinkC ((D class) (a b q l q2 l2 set)) #"(q2 = q /\ l2 = l) /\ rbLink D a b q l -> rbLink D a b q2 l2"
			(named (uses '(x1 w1) 'anr (ex '(x1 w1) `(iand ,(fst 'anr) (mEqTrd ,(snd 'anr) (opsSym ,(cong2 (fst (fst (up 1))) (snd (fst (up 1)))))))))))
		(define eu (cong2 (at 5 3) (at 5 1)))
		(define el2 (cong2 (at 5 3) (at 5 2)))
		(define (silent p q-is l-is) `(Lsyl rbLinkC (iand (iand ,q-is ,l-is) ,p)))
		(def F yl_both ((dummy x y k l e set)) class #"relationClass x y (E. k E. l E. e (x = pr k l /\ y = pr (pr e k) (pr e l)))")
		(theorem F rbBothAt ((v w set) (bound k l e set)) #"iterEdge v w yl_both <-> E. k E. l E. e (v = pr k l /\ w = pr (pr e k) (pr e l))"
			(named `(!! relationAt x1 y1 (exp (!! exeqd k (!! exeqd l (!! exeqd e (aneqd (Lsyl Teqeq1 ,(eqs 'anl)) (Lsyl Teqeq1 ,(eqs 'anr))))))))))
		(theorem F rbTwo ((a b k l x k2 l2 set)) #"rbLink yl_both a b k l /\ (k2 = pr x k /\ l2 = pr x l) -> rbLink yl_both a b k2 l2"
			(named (wits `((u1 ,V) (l1 ,V) (e1 ,V) (v1 ,(vars 2)) (w1 ,(vars 2)))
				`(Lsyl rbLinkS (iand ,(fst (up 5)) (iand (Lsyl (bi2i (!! rbBothAt u1 l1 e1)) ,(ex '(u1 l1 e1) `(iand (mEqTrd ,(at 5 4) ,(sym (cong2 (at 5 1) (at 5 2))))
						(mEqTrd ,(at 5 5) ,(cong2 `(mEqTrd ,(fst (snd (up 5))) ,(sym eu)) `(mEqTrd ,(snd (snd (up 5))) ,(sym el2)))))))
					(iand ,(at 5 4) ,(at 5 5))))))))
		(theorem F rbTwoH ((a b k l x k2 l2 set)) (str "rbLink yl_both a b k l /\\ (" (hist "x" "k" "k2") " /\\ " (hist "x" "l" "l2") ") -> rbLink yl_both a b k2 l2")
			(split (fst 'anr)
				(split (snd (snd (up 1))) (silent (fst (up 2)) (snd (at 2 1)) (snd 'anr)) `(sylc absurd ,(fst 'anr) ,(fst (at 2 1))))
				(split (snd (snd (up 1))) `(sylc absurd ,(fst (at 2 1)) ,(fst 'anr)) `(Lsyl rbTwo (iand ,(fst (up 2)) (iand ,(snd (at 2 1)) ,(snd 'anr)))))))

		# A history doesn't go on to itself, so the 2nd of 2 that grow together fixes how much they have grown
		(define (no-mz p) `(sylc absurd (La1i (xPairNe ,V)) ,p))
		(def F local rbFin ((l set) (dummy z set)) wff #"E. z (z = mz /\ io_chain z io_adds l)")
		(def F local rbAcyc ((b set) (dummy x l set)) wff #"A. x A. l (b = pr x l -> ~ io_chain b io_adds l)")
		(theorem F rbAcycE ((b set) (bound x l set)) #"rbAcyc b -> b = pr x l -> ~ io_chain b io_adds l" (named (all-of '(x l) 'Lid)))
		(theorem F rbAcycNo ((b x l set) (J wff)) #"rbAcyc b /\ (b = pr x l /\ io_chain b io_adds l) -> J"
			(named (wits `((x1 ,V) (l1 ,V)) `(sylc absurd (Lmpd (mEqTrd ,(fst (snd (up 2))) ,(sym (cong2 (at 2 1) (at 2 2)))) (Lsyl (!! rbAcycE x1 l1) ,(fst (up 2))))
				(mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) anr)) ,(snd (snd (up 2))))))))
		(theorem F rbAcycS ((e v w set)) #"rbAcyc v /\ w = pr e v -> rbAcyc w"
			(named `(!! iald x1 (!! iald l1 (exp ,(let ((l-is (λ (d) (list 'Lsyl (snd (inj V V V V (tr2 'anr (snd 'anl)))) (up d)))) (w-is (λ (d) (list 'Lsyl (snd 'anl) (up d)))))
				`(inotda ,(split-ex '(Lsyl (!! ioInv v1) anr)
					`(Lsyl rbAcycNo (iand ,(fst (fst (up 2))) (iand (mEqTrd ,(sym (l-is 2)) (mEqTrd anr ,(w-is 2))) (La1i (ax_mp mEqId ioR0)))))
					'(v1) (uses '(e2) `(Lsyl (bi1i (!! ioAddAt e2)) ,(snd 'anr))
						`(Lsyl rbAcycNo (iand ,(fst (fst (up 3))) (iand (mEqTrd ,(sym (l-is 3)) anr)
							(Lsyl ylCons (iand (Lsyl (bi2i (!! ioAddAt e3)) ,(put-as 'e3 V `(mEqTrd ,(list 'Lsyl (w-is 3) 'anl) (Lsyl xEq1 ,(sym 'anr))))) ,(fst (at 3 2))))))))))))))))
		(def F local rbAcyclic ((dummy y set)) class #"{y | rbAcyc y}")
		(theorem F rbAcycC ((a b set)) #"a = b -> (rbAcyc a <-> rbAcyc b)" (named '(!! aleqd x (!! aleqd l (imeqd Teqeq1 (noteqd (Lsyl ylChainL (bi1i mSetEq))))))))
		(theorem F rbAcyclicAt ((y set)) #"y ec. rbAcyclic <-> rbAcyc y" (named '(!! mBeta x1 (Lsyl rbAcycC (bi2i mSetEq)))))
		(theorem F rbAcyclicS ((bound v w set)) #"(T. /\ v ec. rbAcyclic) /\ iterEdge v w io_adds -> w ec. rbAcyclic"
			(named (uses '(e) '(Lsyl (bi1i (!! ioAddAt e)) anr) `(Lsyl (bi2i rbAcyclicAt) (Lsyl rbAcycS (iand (Lsyl (bi1i rbAcyclicAt) ,(snd (fst (up 1)))) anr))))))
		(theorem F rbAcycOf ((l set)) #"rbFin l -> rbAcyc l"
			(named (uses '(z) 'Lid `(Lsyl (bi1i rbAcyclicAt) (Lsyl (!! ioInd v w rbAcyclicS) (iand (iand (La1i tru) (Lsyl (bi2i rbAcyclicAt)
				(!! iald x1 (!! iald l1 (exp ,(no-mz `(mEqTrd ,(sym 'anr) ,(fst (at 2 1))))))))) ,(snd 'anr)))))))
		(theorem F rbLinkInv ((a b k l set) (bound x k1 l1 set)) #"rbLink yl_both a b k l -> (k = a /\ l = b) \/ E. x E. k1 E. l1 ((k = pr x k1 /\ l = pr x l1) /\ rbLink yl_both a b k1 l1)"
			(named (uses '(z w) 'Lid (split-ex `(Lsyl (!! ioInv v1) ,(snd (fst 'anr)))
				`(orld ,(let ((e (inj V V V V (tr2 (snd (at 2 1)) `(mEqTrd anr ,(fst (fst (at 2 1)))))))) `(iand ,(fst e) ,(snd e))))
				'(v1) (uses '(k2 l2 x2) `(Lsyl (bi1i (!! rbBothAt k2 l2 x2)) ,(snd 'anr))
					`(orrd ,(put-as 'x V (put-as 'k1 V (put-as 'l1 V
						(let ((e (inj V V (vars 2) (vars 2) (tr2 (snd (at 6 1)) (snd (at 6 3))))))
							`(iand (iand (mEqTrd ,(fst e) ,(sym (cong2 (at 6 4) (at 6 5)))) (mEqTrd ,(snd e) ,(sym (cong2 (at 6 4) (at 6 6)))))
								,(put-as 'x5 V (put-as 'w5 V `(iand (iand (mEqTrd ,(at 8 7) ,(fst (fst (at 8 1))))
										(mpbird (bitrd (Lsyl ylChainL (Lsyl (bi1i mSetEq) ,(at 8 7))) (Lsyl ioRC (Lsyl (bi1i mSetEq) anr))) ,(fst (at 8 2))))
									(mEqTrd anr (mEqTrd ,(fst (at 8 3)) ,(sym (cong2 (at 8 5) (at 8 6)))))))))))))))))))
		(def F local rbUq ((a b k l set) (dummy k2 set)) wff #"(io_chain b io_adds l /\ rbAcyc b) /\ A. k2 (rbLink yl_both a b k2 l -> k2 = k)")
		(def F local rbUqs ((a b set) (dummy y k l set)) class #"{y | E. k E. l (y = pr k l /\ rbUq a b k l)}")
		(theorem F rbUqAt ((a b y set) (bound k l set)) #"y ec. rbUqs a b <-> E. k E. l (y = pr k l /\ rbUq a b k l)"
			(named '(!! mBeta x1 (!! exeqd k (!! exeqd l (aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))))))
		(theorem F rbLinkCB ((D class) (a b q l q2 l2 set)) #"q2 = q /\ l2 = l -> (rbLink D a b q2 l2 <-> rbLink D a b q l)"
			(named '(!! exeqd x1 (!! exeqd w1 (aneq2d (Lsyl Teqeq2 (sylc xPairEq anl anr)))))))
		(def F local rbOver ((b set) (dummy y k l set)) class #"{y | E. k E. l (y = pr k l /\ io_chain b io_adds l)}")
		(theorem F rbOverAt ((b y set) (bound k l set)) #"y ec. rbOver b <-> E. k E. l (y = pr k l /\ io_chain b io_adds l)"
			(named '(!! mBeta x1 (!! exeqd k (!! exeqd l (aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))))))
		(theorem F rbOverS ((b set) (bound v w set)) #"(T. /\ v ec. rbOver b) /\ iterEdge v w yl_both -> w ec. rbOver b"
			(named (uses '(k l) `(Lsyl (bi1i (!! rbOverAt k l)) ,(snd 'anl)) (uses '(k2 l2 x2) `(Lsyl (bi1i (!! rbBothAt k2 l2 x2)) ,(snd (up 1)))
				`(Lsyl (bi2i (!! rbOverAt k3 l3)) ,(put-as 'k3 (vars 2) (put-as 'l3 (vars 2) `(iand (mEqTrd ,(snd (at 4 2)) ,(sym (cong2 (at 4 3) (at 4 4))))
					(Lsyl ioRS (iand ,(snd (at 4 1)) (Lsyl (bi2i (!! ioAddAt x3)) ,(put-as 'x3 V
						`(mEqTrd ,(at 5 4) ,(cong2 (sym 'anr) (snd (inj V V V V (tr2 (fst (at 5 2)) (fst (at 5 1)))))))))))))))))))
		(theorem F rbLinkAdds ((a b k l set)) #"rbLink yl_both a b k l -> io_chain b io_adds l"
			(named (uses '(z w) 'Lid (uses '(k1 l1) `(Lsyl (bi1i (!! rbOverAt k1 l1)) (Lsyl (!! ioInd v1 w1 rbOverS) (iand (iand (La1i tru) (Lsyl (bi2i (!! rbOverAt k2 l2))
					,(put-as 'k2 V (put-as 'l2 V `(iand (mEqTrd ,(fst (fst (at 3 1))) ,(sym (cong2 (at 3 2) (at 3 3)))) (Lsyl ioR0 anr)))))) ,(snd (fst 'anr)))))
				`(mpbid (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(snd (inj V V V V (tr2 (fst 'anr) (snd (at 2 1))))))) ,(snd 'anr))))))
		(theorem F rbUqE ((a b k l set) (bound k2 set)) #"rbUq a b k l -> rbLink yl_both a b k2 l -> k2 = k" (named '(Lsyl (!! eal k2) anr)))
		(theorem F rbUqC ((a b k l m n set)) #"m = k /\ n = l -> (rbUq a b m n <-> rbUq a b k l)"
			(named '(aneqd (aneq1d (Lsyl ioRC (Lsyl (bi1i mSetEq) anr))) (!! aleqd k3 (imeqd (Lsyl rbLinkCB (iand (La1i mEqId) anr)) (Lsyl Teqeq2 anl))))))
		(theorem F rbUq0 ((a b set)) #"rbAcyc b -> rbUq a b a b"
			(named `(iand (iand (La1i (ax_mp mEqId ioR0)) Lid) (!! iald k3 (exp ,(split-ex '(Lsyl (!! rbLinkInv x1 k1 l1) anr) (fst 'anr) '(x1 k1 l1)
				`(Lsyl rbAcycNo (iand ,(up 2) (iand ,(snd (fst 'anr)) ,(list 'Lsyl 'rbLinkAdds (snd 'anr)))))))))))
		(theorem F rbUqS ((a b x k l m n set)) #"rbUq a b k l /\ (m = pr x k /\ n = pr x l) -> rbUq a b m n"
			(named (let ((n-is (λ (d) (snd (snd (up d))))) (old (λ (d) (fst (fst (up d))))))
				`(iand (iand (Lsyl ioRS (iand ,(fst (old 0)) (Lsyl (bi2i (!! ioAddAt x1)) ,(put-as 'x1 V `(mEqTrd ,(n-is 1) (Lsyl xEq1 ,(sym 'anr))))))) ,(snd (old 0)))
					(!! iald k3 (exp ,(split-ex '(Lsyl (!! rbLinkInv x2 k1 l1) anr)
						`(Lsyl rbAcycNo (iand ,(snd (old 2)) (iand (mEqTrd ,(sym (snd 'anr)) ,(n-is 2)) ,(fst (old 2)))))
						'(x2 k1 l1)
						(let ((e (inj V V V V (tr2 (n-is 2) (snd (fst 'anr))))))
							`(mEqTrd ,(fst (fst 'anr)) (mEqTrd ,(cong2 (sym (fst e)) `(Lmpd (mpbid (Lsyl rbLinkCB (iand (La1i mEqId) ,(sym (snd e)))) ,(snd 'anr)) (Lsyl (!! rbUqE k1) ,(fst (up 2))))) ,(sym (fst (snd (up 2))))))))))))))
		(theorem F rbUqsS ((a b set) (bound v w set)) #"(T. /\ v ec. rbUqs a b) /\ iterEdge v w yl_both -> w ec. rbUqs a b"
			(named (uses '(k l) `(Lsyl (bi1i (!! rbUqAt k l)) ,(snd 'anl)) (uses '(k2 l2 x2) `(Lsyl (bi1i (!! rbBothAt k2 l2 x2)) ,(snd (up 1)))
				`(Lsyl (bi2i (!! rbUqAt k3 l3)) ,(put-as 'k3 (vars 2) (put-as 'l3 (vars 2) (let ((e (inj V V V V (tr2 (fst (at 4 2)) (fst (at 4 1))))))
					`(iand (mEqTrd ,(snd (at 4 2)) ,(sym (cong2 (at 4 3) (at 4 4))))
						(Lsyl rbUqS (iand ,(snd (at 4 1)) (iand (mEqTrd ,(at 4 3) (Lsyl xEq2 ,(fst e))) (mEqTrd ,(at 4 4) (Lsyl xEq2 ,(snd e)))))))))))))))
		(theorem F rbSame ((a b k l k2 set)) #"rbFin b /\ (rbLink yl_both a b k l /\ rbLink yl_both a b k2 l) -> k2 = k"
			(named (uses '(z w) (fst 'anr) (uses '(k1 l1) `(Lsyl (bi1i (!! rbUqAt k1 l1)) (Lsyl (!! ioInd v1 w1 rbUqsS) (iand (iand (La1i tru) (Lsyl (bi2i (!! rbUqAt k3 l3))
					,(put-as 'k3 V (put-as 'l3 V `(iand (mEqTrd ,(fst (fst (at 3 1))) ,(sym (cong2 (at 3 2) (at 3 3)))) (mpbird (Lsyl rbUqC (iand ,(at 3 2) ,(at 3 3))) (Lsyl rbUq0 (Lsyl rbAcycOf ,(fst (up 3))))))))))
					,(snd (fst 'anr)))))
				(let ((e (inj V V V V (tr2 (fst 'anr) (snd (at 2 1))))))
					(wits `((k4 ,V)) `(mEqTrd ,(sym 'anr) (Lmpd (mpbird (Lsyl rbLinkCB (iand anr (La1i mEqId))) ,(snd (snd (up 3)))) (Lsyl (!! rbUqE k4) (mpbid (Lsyl rbUqC (iand ,(list 'Lsyl (fst e) 'anl) ,(list 'Lsyl (snd e) 'anl))) ,(snd (at 3 2))))))))))))
		# from no history, which no set variable is
		(theorem F rbLinkD ((D A B Q0 L E class)) #"A = E -> (rbLink D A B Q0 L <-> rbLink D E B Q0 L)" (proof (by congr)))
		(define (at-none body) (wits `((o ,nil-set)) body))
		(theorem F rbLink0Z ((b set)) #"T. -> rbLink yl_both mz b mz b"
			(named (at-none `(mpbid (Lsyl rbLinkA (iand anr anr)) (Lsyl rbLink0 (La1i tru))))))
		(theorem F rbTwoZ ((b k l x k2 l2 set)) (str "rbLink yl_both mz b k l /\\ (" (hist "x" "k" "k2") " /\\ " (hist "x" "l" "l2") ") -> rbLink yl_both mz b k2 l2")
			(named (at-none `(mpbid (Lsyl rbLinkD anr) (Lsyl rbTwoH (iand (mpbird (Lsyl rbLinkD anr) ,(fst 'anl)) ,(snd 'anl)))))))
		(theorem F rbSameZ ((b k l k2 set)) #"rbFin b /\ (rbLink yl_both mz b k l /\ rbLink yl_both mz b k2 l) -> k2 = k"
			(named (at-none `(Lsyl rbSame (iand ,(fst 'anl) (iand (mpbird (Lsyl rbLinkD anr) ,(fst (snd 'anl))) (mpbird (Lsyl rbLinkD anr) ,(snd (snd 'anl)))))))))

		# K tells an answer to the call d by what was done since: n is that, k, on top of a, that p explains
		(def F local rbRestart ((Q R K P A class) (dummy d k n f set)) wff
			#"A. d A. k A. n A. f (((yl_eventOf Q mz d /\ pr (pr d mz) k e. K) /\ rbLink yl_both mz A k n) /\ (yl_eventOf mz R f /\ pr (pr f (pr d P)) n e. K) -> pr (pr f (pr d mz)) k e. K)")
		(define (as-event p) `(Lsyl congr_yl_eventOf ,(iands same same p)))
		(theorem F rbRestartE ((Q R K class) (p a d k n f set))
			#"rbRestart Q R K p a /\ (((yl_eventOf Q mz d /\ pr (pr d mz) k e. K) /\ rbLink yl_both mz a k n) /\ (yl_eventOf mz R f /\ pr (pr f (pr d p)) n e. K)) -> pr (pr f (pr d mz)) k e. K"
			(named (wits `((d1 ,V) (k1 ,V) (n1 ,V) (f1 ,V))
				(let ((given (snd (up 4))) (d-is (at 4 1)) (k-is (at 4 2)) (n-is (at 4 3)))
					`(sylc xElL ,(cong2 (cong2 'anr `(Lsyl xEq1 ,d-is)) k-is)
						(Lmpd (iand (iand (iand (mpbird ,(as-event d-is) ,(fst (fst (fst given)))) (sylc xElL ,(sym (cong2 `(Lsyl xEq1 ,d-is) k-is)) ,(snd (fst (fst given)))))
								(mpbird (Lsyl rbLinkQ (iand ,k-is ,n-is)) ,(snd (fst given))))
							(iand (mpbird ,(as-event 'anr) ,(fst (snd given))) (sylc xElL ,(sym (cong2 (cong2 'anr `(Lsyl xEq1 ,d-is)) n-is)) ,(snd (snd given)))))
							,(all-of '(d1 k1 n1 f1) (fst (up 4)))))))))
		(def F local rbAt ((Z X N class) (dummy v set)) wff #"E. v (v = pr X N /\ v ec. Z)")
		(theorem F rbAtC ((Z A B C E class)) #"A = B /\ C = E -> (rbAt Z A C <-> rbAt Z B E)" (proof (by congr)))
		(theorem F rbAtE ((Z class) (s n v set)) #"rbAt Z s n /\ v = pr s n -> v ec. Z"
			(named (uses '(v1) 'anl `(mpbid (Lsyl xClel (Lsyl (bi1i mSetEq) ,(to (fst 'anr) (snd (up 1))))) ,(snd 'anr)))))
		(theorem F rbAtI ((Z class) (s n v set)) #"v = pr s n /\ v ec. Z -> rbAt Z s n"
			(named (put-as 'v1 V `(iand (mEqTrd anr ,(fst (up 1))) (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) ,(snd (up 1)))))))
		(theorem F rbAnswer ((P R Q K class) (c h m g d p a s n k set))
			#"rbAt (yl_answers P R K c h m g (pr d p)) s n /\ ((rbRestart Q R K p a /\ yl_eventOf Q mz d) /\ (pr (pr d mz) k e. K /\ rbLink yl_both mz a k n)) -> rbAt (yl_answers P R K c h m g (pr d mz)) s k"
			(named (uses '(v) 'anl (el `(Lsyl (bi1i (!! ylAnswersAt f k1 i j a1 t1 l1)) ,(snd 'anr)) (el-ex '(f k1 i j a1 t1 l1) (leaf
				(let ((e (inj V V V V (tr2 (fst (at 2 1)) (fst (fst 'anr))))) (row (snd (fst 'anr))) (given (snd (up 2))))
					(put-as 'v1 (vars 2) `(iand anr (Lsyl (bi2i (!! ylAnswersAt f k1 i j a1 t1 l2)) ,(ex '(f k1 i j a1 t1) (put-as 'l2 V
						(let ((of (λ (p) (list 'Lsyl p (up 2)))))
							`(iand (iand (mEqTrd ,(at 4 3) ,(cong2 (of (fst e)) (sym 'anr))) ,(of row))
								(iand ,(of (fst (snd 'anr))) (sylc xElL (Lsyl xEq2 ,(sym 'anr)) (Lsyl rbRestartE (iand ,(of (fst (fst given)))
									(iand (iand (iand ,(of (snd (fst given))) ,(of (fst (snd given)))) ,(of (snd (snd given))))
										(iand (Lsyl (ylEvR0 ,at-set ,(pS V at-set)) ,(of row)) (sylc xElL (Lsyl xEq2 ,(of (sym (snd e)))) ,(of (snd (snd 'anr))))))))))))))))))))))))

		# D has <<a, b>, <<q, l>, k>> where the history q of an open program, from a, may have l below it, from b, with k the library's part
		# since its last call. What it has to say, for the calls Q, R that K tells
		(define (lk q l k) (str "pr (pr A B) (pr (pr " q " " l ") " k ") e. D"))
		(def F local rbHas ((D A B Q0 L class) (dummy k set)) wff "E. k pr (pr A B) (pr (pr Q0 L) k) e. D")
		(define GROW (str "((" (lk "Q0" "L" "K0") " /\\ (Q0 = pr C T0 /\\ yl_eventOf Q mz C)) /\\ (yl_low O S X /\\ (" (hist "X" "L" "M") " /\\ " (hist "X" "K0" "N") ")))"))
		(def F local rbStarts ((D A B Z class)) wff (str "Z = mz -> " (lk "A" "B" "Z")))
		(def F local rbSteps ((O S D A B Q0 L X P M class)) wff (str "rbHas D A B Q0 L /\\ (yl_low O S X /\\ (" (hist "X" "Q0" "P") " /\\ " (hist "X" "L" "M") ")) -> rbHas D A B P M"))
		(def F local rbAsks ((Q D A B Q0 L C P Z class)) wff (str "rbHas D A B Q0 L /\\ ((yl_eventOf Q mz C /\\ P = pr C Q0) /\\ Z = mz) -> " (lk "P" "L" "Z")))
		(def F local rbRuns ((Q O S K D A B Q0 L K0 X M N C T0 class)) wff (str GROW " /\\ pr (pr C mz) N e. K -> " (lk "Q0" "M" "N")))
		(def F local rbGives ((Q R O S K D A B Q0 L K0 X M N C T0 E P class)) wff
			(str GROW " /\\ ((yl_eventOf mz R E /\\ P = pr E Q0) /\\ pr (pr E (pr C mz)) N e. K) -> rbHas D A B P M"))
		(def F local rbGrows ((Q R O S K D class) (dummy a b q l k x m n c t e p z set)) wff
			(str "A. a A. b A. z rbStarts D a b z /\\ (A. a A. b A. q A. l A. x A. p A. m rbSteps O S D a b q l x p m /\\ (A. a A. b A. q A. l A. c A. p A. z rbAsks Q D a b q l c p z /\\ "
				"(A. a A. b A. q A. l A. k A. x A. m A. n A. c A. t rbRuns Q O S K D a b q l k x m n c t /\\ "
				"A. a A. b A. q A. l A. k A. x A. m A. n A. c A. t A. e A. p rbGives Q R O S K D a b q l k x m n c t e p)))"))
		(define F (own-congr F '((rbStarts 4 #t) (rbSteps 10 #t) (rbAsks 9 #t) (rbRuns 15 #t) (rbGives 18 #t))))
		# the I-th of them, by CONG for the sets it takes after its KEPT classes
		(define (tell i cong kept names)
			(let* ((n (length names)) (rest (fold (λ (p s) `(Lsyl anr ,p)) (up n) (iota 0 1 i))))
				(named (wits (map (λ (x) (list x V)) names)
					`(mpbid (Lsyl ,cong ,(apply iands (append (map (λ (i) same) (iota 0 1 kept)) (map (λ (i) (at n i)) (iota 1 1 (+ n 1))))))
						,(all-of names (if (= i 4) rest (fst rest))))))))
		(theorem F rbStartsE ((Q R O S K D class) (a b z set)) #"rbGrows Q R O S K D -> rbStarts D a b z" (tell 0 'ylc_rbStarts 1 '(a1 b1 z1)))
		(theorem F rbStepsE ((Q R O S K D class) (a b q l x p m set)) #"rbGrows Q R O S K D -> rbSteps O S D a b q l x p m" (tell 1 'ylc_rbSteps 3 '(a1 b1 q9 l1 x1 p1 m1)))
		(theorem F rbAsksE ((Q R O S K D class) (a b q l c p z set)) #"rbGrows Q R O S K D -> rbAsks Q D a b q l c p z" (tell 2 'ylc_rbAsks 2 '(a1 b1 q9 l1 c1 p1 z1)))
		(theorem F rbRunsE ((Q R O S K D class) (a b q l k x m n c t set)) #"rbGrows Q R O S K D -> rbRuns Q O S K D a b q l k x m n c t"
			(tell 3 'ylc_rbRuns 5 '(a1 b1 q9 l1 k1 x1 m1 n1 c1 t1)))
		(theorem F rbGivesE ((Q R O S K D class) (a b q l k x m n c t e p set)) #"rbGrows Q R O S K D -> rbGives Q R O S K D a b q l k x m n c t e p"
			(tell 4 'ylc_rbGives 6 '(a1 b1 q9 l1 k1 x1 m1 n1 c1 t1 e1 p1)))
		(def F local rbUpto ((G D H A B class) (dummy q l set)) wff #"A. q A. l (rbHas D A B q l /\ l ec. H -> q ec. G)")
		(theorem F rbUptoC ((G D H A B E C class)) #"A = E /\ B = C -> (rbUpto G D H A B <-> rbUpto G D H E C)" (proof (by congr)))
		(theorem F rbHasC ((D A B Q0 L C E class)) #"Q0 = C /\ L = E -> (rbHas D A B Q0 L <-> rbHas D A B C E)" (proof (by congr)))
		(theorem F rbUptoE ((G D H class) (a b set) (bound q l set)) #"rbUpto G D H a b /\ (rbHas D a b q l /\ l ec. H) -> q ec. G" (named `(Lmpd anr ,(all-of '(q l) 'anl))))

		# The members of the set z of a run that goes on, off Z and with the history in H
		(theorem F rbEarlyE ((H class) (x l k set)) #"(yl_early H /\ k = pr x l) /\ k ec. H -> l ec. H"
			(named (wits `((x1 ,V) (l1 ,V) (k1 ,V))
				`(mpbid (Lsyl xClel ,(set-eq (at 3 2)))
					(Lmpd (Lsyl (!! ylMemR k1) (iand (mEqTrd ,(at 3 3) (mEqTrd ,(snd (fst (up 3))) ,(sym (cong2 (at 3 1) (at 3 2))))) (mpbird (Lsyl xClel ,(set-eq (at 3 3))) ,(snd (up 3)))))
						,(all-of '(x1 l1) (snd (fst (fst (up 3))))))))))
		(def F local rbNext ((R class) (z y set) (dummy w set)) wff #"E. w (w es. z /\ iterEdge y w R)")
		(theorem F rbOnE ((R class) (z set) (bound y set)) #"run_on R z /\ y es. z -> rbNext R z y" (named `(Lmpd anr ,(all-of '(y) 'anl))))
		(theorem F rbNotAt ((R Z class) (z set) (bound y set)) #"run_on (yl_off R Z) z /\ y es. z -> ~ y ec. Z"
			(named (uses '(w) 'rbOnE `(Lsyl anr (Lsyl (bi1i ylOffAt) ,(snd 'anr))))))
		(theorem F rbHeldIn ((T H Z class) (z s l set) (bound y set) (hE #"yl_early H")) #"(run_on (yl_off (yl_held T H) Z) z /\ y es. z) /\ (~ run_ub T s /\ y = pr s l) -> l ec. H"
			(named (uses '(w) (list 'Lsyl 'rbOnE 'anl)
				(note `(Lsyl (bi1i hlHeldAt) (Lsyl anl (Lsyl (bi1i ylOffAt) ,(snd 'anr))))
					(uses '(e t k) `(Lsyl (!! ylRunE e t k) (iand ,(snd (up 2)) ,(fst 'anr)))
						(note `(Lsyl hlInE (iand ,(snd (at 3 2)) ,(fst 'anr)))
							(split (snd (snd (at 4 3))) `(mpbid (Lsyl xClel ,(set-eq (snd 'anr))) ,(at 5 4))
								`(Lsyl rbEarlyE (iand (iand (La1i hE) ,(snd 'anr)) ,(at 5 4))))))))))
		# What a step has to give for `run_endlessSim`
		(def F local rbGo ((S J class) (z v set) (dummy w t set)) wff #"E. w E. t ((t es. z /\ iterEdge v w S) /\ iterEdge w t J)")
		(theorem F rbGoI ((S J class) (z v w t set)) #"(t es. z /\ iterEdge v w S) /\ iterEdge w t J -> rbGo S J z v"
			(named (put-as 'w1 V (put-as 't1 V `(iand
				(iand (mpbird (Lsyl elemEq ,(set-eq 'anr)) ,(fst (fst (up 2)))) (mpbird (Lsyl edgeR ,(set-eq (at 2 1))) ,(snd (fst (up 2)))))
				(mpbird (bitrd (Lsyl edgeL ,(set-eq (at 2 1))) (Lsyl edgeR ,(set-eq 'anr))) ,(snd (up 2))))))))

		# Each call that B may get returns. The run of B with its own history k, from a, and the one with that of the linked program, l, from b,
		# go on together. j is what B did since the call
		(theorem F rbDoes ((P T P2 N Q R K class) (bound b c h m g j e u l s set))
			#"yl_does P T P2 N Q R K /\ ((((pr b (pr (yb_types g) c) e. N /\ (yl_fun g /\ yo_enters P2 b g j)) /\ (pr c (pr (yl_at h m g) e) e. Q /\ yl_ready P R c (pr h m) g)) /\ (pr u l e. K /\ pr (pr e u) l e. K)) /\ s = yo_state h m g j) -> ylGoing T K (yl_answers P R K c h m g (pr e u)) (pr e u) s l"
			(named (let ((run (λ (d) `(Lsyl (!! ylDoesE b c h m g j e u l s x1 z1) (iand ,(fst (up d)) (iand (iand ,(fst (fst (snd (up d)))) ,(fst (snd (fst (snd (up d)))))) ,(snd (snd (up d)))))))))
				`(iand (iand ,(fst (run 0)) ,(snd (snd (fst (snd (up 0)))))) (!! iald x1 (!! iald z1 (exp (exp (Lmpd (iand ,(snd (up 1)) anr) ,(snd (run 2)))))))))))
		(define Tl "(yl_loStep A B M Y O S)")
		(define ANSL "(yl_answers (yl_lo A B M) R K2 c2 h1 m1 g1 (pr d mz))")
		(define ZL "(yl_answers (yl_lo A B M) R K2 c2 h1 m1 g1 (pr d p))")
		(define (since b j l) (str "rbLink yl_both mz " b " " j " " l))
		(define (own a b k l) (str "rbLink yl_both " a " " b " " k " " l))
		# where one of both is at its answer
		(def F local rbEnds ((A B M R K2 class) (c2 h1 m1 g1 d p a b set) (dummy y s l k j set)) class
			(str "{y | E. s E. l E. k E. j ((y = pr s l /\\ (" (since "b" "j" "l") " /\\ " (own "a" "b" "k" "l") ")) /\\ (rbAt " ZL " s k \\/ rbAt " ANSL " s j))}"))
		(define ZB "(rbEnds A B M R K2 c2 h1 m1 g1 d p a b)")
		(theorem F rbEndsAt ((A B M R K2 class) (c2 h1 m1 g1 d p a b y set) (bound s l k j set))
			(str "y ec. " ZB " <-> E. s E. l E. k E. j ((y = pr s l /\\ (" (since "b" "j" "l") " /\\ " (own "a" "b" "k" "l") ")) /\\ (rbAt " ZL " s k \\/ rbAt " ANSL " s j))")
			(named '(!! mBeta x1 (!! exeqd s (!! exeqd l (!! exeqd k (!! exeqd j (aneq1d (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))))))
		(theorem F rbEndsI ((A B M R K2 class) (c2 h1 m1 g1 d p a b y s l k j set))
			(str "(y = pr s l /\\ (" (since "b" "j" "l") " /\\ " (own "a" "b" "k" "l") ")) /\\ (rbAt " ZL " s k \\/ rbAt " ANSL " s j) -> y ec. " ZB)
			(named `(Lsyl (bi2i (!! rbEndsAt s1 l1 k1 j1)) ,(put-as 's1 V (put-as 'l1 V (put-as 'k1 V (put-as 'j1 V
				(let ((given (fst (up 4))) (s-is (at 4 1)) (l-is (at 4 2)) (k-is (at 4 3)) (j-is (at 4 4)))
					`(iand (iand (mEqTrd ,(fst given) ,(sym (cong2 s-is l-is)))
							(iand (mpbird (Lsyl rbLinkQ (iand ,j-is ,l-is)) ,(fst (snd given))) (mpbird (Lsyl rbLinkQ (iand ,k-is ,l-is)) ,(snd (snd given)))))
						,(split (snd (up 4)) `(orld (mpbird (Lsyl rbAtC (iand ,(list 'Lsyl s-is 'anl) ,(list 'Lsyl k-is 'anl))) anr))
							`(orrd (mpbird (Lsyl rbAtC (iand ,(list 'Lsyl s-is 'anl) ,(list 'Lsyl j-is 'anl))) anr)))))))))))) 
		(def F local rbTwin ((A B M R Y O S K2 class) (c2 h1 m1 g1 d p a b set) (dummy v y s k l j set)) class
			(str "relationClass v y (E. s E. k E. l E. j ((v = pr s k /\\ y = pr s l) /\\ ((" (since "b" "j" "l") " /\\ " (own "a" "b" "k" "l") ") /\\ ylGoing " Tl " K2 " ZL " (pr d p) s k)))"))
		(define Tw "(rbTwin A B M R Y O S K2 c2 h1 m1 g1 d p a b)")
		(theorem F rbTwinAt ((A B M R Y O S K2 class) (c2 h1 m1 g1 d p a b v y set) (bound s k l j set))
			(str "iterEdge v y " Tw " <-> E. s E. k E. l E. j ((v = pr s k /\\ y = pr s l) /\\ ((" (since "b" "j" "l") " /\\ " (own "a" "b" "k" "l") ") /\\ ylGoing " Tl " K2 " ZL " (pr d p) s k))")
			(named `(!! relationAt x1 y1 (exp (!! exeqd s (!! exeqd k (!! exeqd l (!! exeqd j (aneq1d (aneqd (Lsyl Teqeq1 ,(eqs 'anl)) (Lsyl Teqeq1 ,(eqs 'anr))))))))))))
		(theorem F rbTwinI ((A B M R Y O S K2 class) (c2 h1 m1 g1 d p a b v y s k l set))
			(str "((v = pr s k /\\ y = pr s l) /\\ (k = a /\\ l = b)) /\\ ylGoing " Tl " K2 " ZL " (pr d p) s k -> iterEdge v y " Tw)
			(named `(Lsyl (bi2i (!! rbTwinAt s1 k1 l1 j1)) ,(put-as 's1 V (put-as 'k1 V (put-as 'l1 V (put-as 'j1 nil-set
				(let ((given (up 4)) (s-is (at 4 1)) (k-is (at 4 2)) (l-is (at 4 3)))
					`(iand
						(iand (mEqTrd ,(fst (fst (fst given))) ,(sym (cong2 s-is k-is))) (mEqTrd ,(snd (fst (fst given))) ,(sym (cong2 s-is l-is))))
						(iand
							(iand (mpbird (Lsyl rbLinkQ (iand anr (mEqTrd ,l-is ,(snd (snd (fst given)))))) (Lsyl rbLink0Z (La1i tru)))
								(mpbird (Lsyl rbLinkQ (iand (mEqTrd ,k-is ,(fst (snd (fst given)))) (mEqTrd ,l-is ,(snd (snd (fst given)))))) (Lsyl rbLink0 (La1i tru))))
							(mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,k-is))) (Lsyl ylGoingSt (iand ,s-is ,(snd given))))))))))))))
		(define RB (str "(yl_off (yl_off (yl_held " Tl " H) Z) " ZB ")"))
		(define SB (str "(yl_off (yl_held " Tl " G2) " ZL ")"))
		(theorem F rbTwinOf ((A B M R Y O S K2 Z G2 H class) (c2 h1 m1 g1 d p a b z v set) (bound y set) (hE #"yl_early H"))
			(str "(rbFrom G2 yl_both H a b /\\ run_on " RB " z) /\\ (y es. z /\\ iterEdge v y " Tw ") -> rbGo " SB " " Tw " z v")
			(named (el `(Lsyl (bi1i (!! rbTwinAt s k l j)) ,(snd 'anr)) (el-ex '(s k l j) (leaf
				(let ((in-z (λ (d) `(iand ,(snd (fst (up d))) ,(fst (snd (up d)))))) (ends (λ (d) (fst (at d 1)))) (links (λ (d) (fst (snd (at d 1))))) (going (λ (d) (snd (snd (at d 1))))))
					(uses '(y2) `(Lsyl rbOnE ,(in-z 1))
						(note `(Lsyl (bi1i hlHeldAt) (Lsyl anl (Lsyl (bi1i ylOffAt) (Lsyl anl (Lsyl (bi1i ylOffAt) ,(snd 'anr))))))
							(uses '(x s2 l2) `(Lsyl (!! ylRunE x s2 l2) (iand (iand ,(fst (fst (going 3))) ,(snd (ends 3))) ,(fst 'anr)))
								(uses '(k2) '(La1i (ax_mp tru (!! ylHistE k2))) (uses '(j2) '(La1i (ax_mp tru (!! ylHistE j2)))
									(wits `((v2 ,(vars 2)))
										(note `(iand (Lsyl rbTwoZ (iand ,(fst (links 7)) (iand ,(at 7 6) ,(snd (snd (at 7 4)))))) (Lsyl rbTwoH (iand ,(snd (links 7)) (iand ,(at 7 5) ,(snd (snd (at 7 4)))))))
											`(Lsyl rbGoI (iand
												(iand ,(fst (at 8 2))
													(Lsyl (bi2i ylOffAt) (iand
														(Lsyl (bi2i hlHeldAt) (iand
															(Lsyl ylRunI (iand (iand ,(fst (snd (at 8 4))) ,(at 8 5)) (iand ,(fst (ends 8)) ,(at 8 7))))
															(Lsyl hlInI (iand ,(at 8 7) (Lsyl (!! rbFromE k2 l2) (iand ,(fst (fst (up 8))) (iand ,(snd 'anr) (Lsyl hlInE (iand ,(snd (at 8 3)) ,(fst (at 8 4)))))))))))
														(inotda (sylc absurd (Lsyl rbNotAt ,(in-z 9)) (Lsyl rbEndsI (iand (iand ,(snd (ends 9)) ,(links 9)) (orld (Lsyl rbAtI (iand ,(fst (ends 9)) anr))))))))))
												,(split `(Lsyl ylGoingS (iand (iand ,(going 8) ,(fst (snd (at 8 4)))) (iand ,(at 8 5) ,(at 8 7))))
													`(sylc absurd (Lsyl rbNotAt (iand ,(snd (fst (up 9))) ,(fst (at 9 2)))) (Lsyl rbEndsI (iand (iand ,(fst (at 9 4)) ,(at 9 8)) (orld (Lsyl rbAtI (iand ,(at 9 7) anr))))))
													`(Lsyl (bi2i (!! rbTwinAt s2 k2 l2 j2)) ,(ex '(s2 k2 l2 j2) `(iand (iand ,(at 9 7) ,(fst (at 9 4))) (iand ,(at 9 8) anr))))))))))))))))))))
		(theorem F rbTwinS ((A B M R Y O S K2 Z G2 H class) (c2 h1 m1 g1 d p a b set) (bound z v y w t set) (hE #"yl_early H"))
			(str "(rbFrom G2 yl_both H a b /\\ run_on " RB " z) /\\ (y es. z /\\ iterEdge v y " Tw ") -> E. w E. t ((t es. z /\\ iterEdge v w " SB ") /\\ iterEdge w t " Tw ")")
			'(rbTwinOf hE))
		(theorem F rbLowEnds ((A B M N Q R Y O S K2 Z G2 H class) (bound h1 m1 g1 c2 d s l y p a set) (hE #"yl_early H") (hC #"yl_owns K2 Q mz")
				(hL #"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) B N (yl_among Q ylEvery) R K2") (hR #"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R K2 G2"))
			(str "(ylAsk A B M N Q R h1 m1 g1 c2 d s /\\ y = pr s l) /\\ (pr p a e. K2 /\\ rbFrom G2 yl_both H a l) -> ~ run_endless (yl_off (yl_off (yl_held " Tl " H) Z) (rbEnds A B M R K2 c2 h1 m1 g1 d p a l)) y")
			(named (el (fst 'anl) (el-ex '(b j) (leaf
				(wits `((v ,(vars 2)))
					(let ((row (λ (d) (snd (fst (at d 1))))) (is (λ (d) (snd (at d 1)))) (base (λ (d) (snd (up d)))))
						`(inotda (sylc absurd
							(Lmpd (iand (iand ,(fst (at 3 1)) ,(fst (base 3))) (iand ,(is 3) ,(at 3 2))) (La1i (ax_mp hR (!! hlReturnsE b c2 h1 m1 g1 j d p a s v))))
							(Lsyl (!! run_endlessSim z1 v1 y1 w1 t1 (!! rbTwinS z1 v1 y1 w1 t1 hE)) (iand ,(snd (base 3)) (iand anr
								(Lsyl rbTwinI (iand (iand (iand ,(at 3 2) ,(snd (fst (up 3)))) (iand ,same ,same))
									(Lsyl (!! rbDoes b c2 h1 m1 g1 j d p a s) (iand (La1i hL) (iand
										(iand
											(iand ,(fst (fst (at 3 1))) (iand (Lsyl (ylAmongI ,at-set) (iand ,(fst (row 3)) (La1i ylEveryIn))) ,(snd (row 3))))
											(iand ,(fst (base 3)) (Lsyl (ylOwnsE xSetS) (iand (La1i hC) (iand ,(fst (base 3)) (Lsyl (ylEvQ0 ,at-set) ,(fst (row 3))))))))
										,(is 3))))))))))))))))))

		# The run of B in the linked program from the call d of N, whose history the open one has as q, up to its answer. r is what the open
		# program did since e, and p and a are of the run of B alone
		(define Tu "(yl_upStep A N X Q R M Y O S)")
		(define Zu "(yl_answers (yl_up A N M) R1 K1 c h m g (pr e mz))")
		(define Zp "(yl_answers (yl_up A N M) R1 K1 c h m g (pr e p))")
		(define Zf "(yl_answers (yl_lo A B M) R1 K3 c h m g (pr e u))")
		(define (link q l) (str "rbHas D a b " q " " l))
		(define (last q l k) (str "pr (pr a b) (pr (pr " q " " l ") " k ") e. D"))
		(define (in-l r l k) (str "pr (pr e u) (pr (pr " r " " l ") " k ") e. L"))
		(define (lefts k n l) (str "(rbLink yl_both mz i " k " " n " /\\ (" (since "o" k l) " /\\ " (own "i" "o" n l) "))"))
		(define h-names '(La1i (ax_mp hU (Lsyl anl anl))))
		(define h-own-n '(La1i (ax_mp hU (Lsyl anr anl))))
		(define (not-silent event) `(Lsyl ylNotLow (Lmpd ,event (Lsyl (!! ylEventsAt f0) ,h-own-n))))
		(define (told rule) `(La1i (ax_mp (ax_mp hU (Lsyl anr anr)) ,rule)))
		(define (is-in p eq) `(sylc xElL ,eq ,p))
		(define (grown rule) `(La1i (ax_mp hV ,rule)))
		(define (kept going) (snd (fst going)))
		(def F local rbIn ((A B M Q R Y O S K2 L D W class) (e u r h1 m1 g1 c2 d a b q i o set) (dummy s l k n set)) wff
			(str "E. s E. l E. k E. n (((W = pr s l /\\ " (in-l "r" "l" "k") ") /\\ (" (last "q" "l" "k") " /\\ " (lefts "k" "n" "l") ")) /\\ ylGoing " Tl " K2 " ANSL " (pr d mz) s k)"))
		(def F local rbOut ((A B M Q R Y O S K2 L D W class) (e u r h1 m1 g1 c2 d a b q i o set) (dummy l k v s2 l2 k2 n2 set)) wff
			(str "E. l E. k E. v E. s2 E. l2 E. k2 E. n2 (((W = pr s2 l2 /\\ yl_low O S v) /\\ (" (hist "v" "l" "l2") " /\\ " (hist "v" "k" "k2") ")) /\\ "
				"((" (in-l "r" "l" "k") " /\\ " (last "q" "l" "k") ") /\\ (rbAt " ANSL " s2 k2 /\\ (" (since "o" "k2" "l2") " /\\ " (own "i" "o" "n2" "l2") "))))"))
		(define (In y) (str "rbIn A B M Q R Y O S K2 L D " y " e u r h1 m1 g1 c2 d a b q i o"))
		(define (Out y) (str "rbOut A B M Q R Y O S K2 L D " y " e u r h1 m1 g1 c2 d a b q i o"))
		(theorem F rbInC ((A B M Q R Y O S K2 L D W J class) (e u r h1 m1 g1 c2 d a b q i o set)) (str "W = J -> (" (In "W") " <-> " (In "J") ")") (proof (by congr)))
		(theorem F rbInI ((A B M Q R Y O S K2 L D class) (e u r h1 m1 g1 c2 d a b q i o y s l k n set))
			(str "((y = pr s l /\\ " (in-l "r" "l" "k") ") /\\ (" (last "q" "l" "k") " /\\ " (lefts "k" "n" "l") ")) /\\ ylGoing " Tl " K2 " ANSL " (pr d mz) s k -> " (In "y"))
			(named (put-as 's1 V (put-as 'l1 V (put-as 'k1 V (put-as 'n1 V
				(let* ((given (up 4)) (s-is (at 4 1)) (l-is (at 4 2)) (k-is (at 4 3)) (n-is 'anr) (links (snd (snd (fst given)))) (link-as (λ (a b p) `(mpbird (Lsyl rbLinkQ (iand ,a ,b)) ,p))))
					`(iand
						(iand (iand (mEqTrd ,(fst (fst (fst given))) ,(sym (cong2 s-is l-is))) ,(is-in (snd (fst (fst given))) `(Lsyl xEq2 ,(cong2 `(Lsyl xEq2 ,(sym l-is)) (sym k-is)))))
							(iand ,(is-in (fst (snd (fst given))) `(Lsyl xEq2 ,(cong2 `(Lsyl xEq2 ,(sym l-is)) (sym k-is))))
								(iand ,(link-as k-is n-is (fst links)) (iand ,(link-as k-is l-is (fst (snd links))) ,(link-as n-is l-is (snd (snd links)))))))
						(mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,k-is))) (Lsyl ylGoingSt (iand ,s-is ,(snd given))))))))))))
		(theorem F rbOutC ((A B M Q R Y O S K2 L D W J class) (e u r h1 m1 g1 c2 d a b q i o set)) (str "W = J -> (" (Out "W") " <-> " (Out "J") ")") (proof (by congr)))
		(define CB "((ylTop r d /\\ yl_eventOf Q mz d) /\\ q = pr d t)")
		(theorem F rbInS ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D class) (e u r h1 m1 g1 c2 d a b q i o t y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S ylEvery K1 K2 K3 J L") (hV #"rbGrows Q R O S K2 D"))
			(str "(" CB " /\\ " (In "y") ") /\\ iterEdge y y2 (run_step " Tl ") -> " (Out "y2") " \\/ " (In "y2"))
			(named (el (snd 'anl) (el-ex '(s l k n) (leaf
				(let ((cb (λ (d) (fst (fst (up d))))) (known (λ (d) (fst (fst (at d 1))))) (links (λ (d) (snd (fst (at d 1))))) (going (λ (d) (snd (at d 1)))) (new (λ (d) (fst (at d 2)))))
					(uses '(v s2 l2 k2 z1) `(Lsyl (ylBbSTo hU) (iand (iand ,(known 1) (iand ,(fst (cb 1)) ,(going 1))) ,(snd (up 1))))
						(uses '(n2) '(La1i (ax_mp tru (!! ylHistE n2)))
							(note `(iand (Lsyl rbTwoZ (iand ,(fst (snd (links 3))) (iand ,(snd (snd (new 3))) ,(at 3 3))))
									(iand (Lsyl rbTwoZ (iand ,(fst (snd (snd (links 3)))) (iand ,(snd (snd (new 3))) ,(fst (snd (new 3))))))
										(Lsyl rbTwoH (iand ,(snd (snd (snd (links 3)))) (iand ,(at 3 3) ,(fst (snd (new 3))))))))
								(split (snd (snd (at 4 2)))
									`(orld ,(ex '(l k v s2 l2 k2 n2) `(iand ,(new 5) (iand (iand ,(snd (known 5)) ,(fst (links 5)))
										(iand (Lsyl rbAtI (iand ,(fst (snd (at 5 2))) anr)) ,(snd (at 5 4)))))))
									`(orrd ,(ex '(s2 l2 k2 n2) `(iand
										(iand (iand ,(fst (fst (new 5))) ,(fst 'anr))
											(iand (Lmpd (iand (iand (iand ,(fst (links 5)) (iand ,(snd (cb 5)) ,(snd (fst (cb 5))))) (iand ,(snd (fst (new 5))) ,(snd (new 5)))) ,(kept (snd 'anr))) ,(grown 'rbRunsE))
												,(at 5 4)))
										,(snd 'anr))))))))))))))
		(define ZE "(rbEnds A B M R K2 c2 h1 m1 g1 d p i o)")
		(def F local rbBs ((A B M Q R Y O S K2 L D class) (e u r h1 m1 g1 c2 d a b q i o set) (dummy y set)) class (str "{y | " (Out "y") " \\/ " (In "y") "}"))
		(define Bs "(rbBs A B M Q R Y O S K2 L D e u r h1 m1 g1 c2 d a b q i o)")
		(theorem F rbBsAt ((A B M Q R Y O S K2 L D class) (e u r h1 m1 g1 c2 d a b q i o y set)) (str "y ec. " Bs " <-> " (Out "y") " \\/ " (In "y"))
			(named '(!! mBeta x1 (oreqd (Lsyl rbOutC (bi2i mSetEq)) (Lsyl rbInC (bi2i mSetEq))))))
		(theorem F rbOutZ ((A B M Q R Y O S K2 L D class) (e u r h1 m1 g1 c2 d p a b q i o y set)) (str (Out "y") " -> y ec. " ZE)
			(named (el 'Lid (el-ex '(l k v s2 l2 k2 n2) (leaf `(Lsyl rbEndsI (iand (iand ,(fst (fst (fst 'anr))) ,(snd (snd (snd 'anr)))) (orrd ,(fst (snd (snd 'anr))))))))))) 
		(define RT (str "(yl_off (yl_off (yl_held " Tl " H) Z) " ZE ")"))
		(theorem F rbBsS ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D Z H class) (e u r h1 m1 g1 c2 d p a b q i o t set) (bound y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S ylEvery K1 K2 K3 J L") (hV #"rbGrows Q R O S K2 D"))
			(str "(" CB " /\\ y ec. " Bs ") /\\ iterEdge y y2 " RT " -> y2 ec. " Bs)
			(named (note '(Lsyl (bi1i ylOffAt) anr)
				`(Lsyl (bi2i rbBsAt) ,(split `(Lsyl (bi1i rbBsAt) ,(snd (fst (up 1))))
					`(sylc absurd ,(snd (at 2 1)) (Lsyl rbOutZ anr))
					`(Lsyl (rbInS hU hV) (iand (iand ,(fst (fst (up 2))) anr) ,(fst `(Lsyl (bi1i hlHeldAt) ,(fst `(Lsyl (bi1i ylOffAt) ,(fst (at 2 1)))))))))))))
		(define CP (str "(" CB " /\\ (rbRestart Q R K2 p i /\\ rbFin o))"))
		(theorem F rbInOut ((A B M Q R Y O S K2 L D class) (e u r h1 m1 g1 c2 d p a b q i o t y set)) (str "(" CP " /\\ " (In "y") ") /\\ y ec. " ZE " -> " (Out "y"))
			(named (el (snd 'anl) (el-ex '(s l k n) (leaf
				(el `(Lsyl (bi1i (!! rbEndsAt s3 l3 n3 k3)) ,(snd (up 1))) (el-ex '(s3 l3 n3 k3) (leaf
					(let*
						((cp (λ (d) (fst (fst (up d))))) (fin (λ (d) (snd (snd (cp d))))) (known (λ (d) (fst (fst (at d 1))))) (links (λ (d) (snd (snd (fst (at d 1)))))) (theirs (λ (d) (fst (at d 2))))
							(e (inj V V V V (tr2 (fst (theirs 2)) (fst (known 2))))) (of-l (λ (p) `(mpbid (Lsyl rbLinkQ (iand ,same ,(snd e))) ,p))))
						(note `(Lsyl rbSameZ (iand ,(fin 2) (iand ,(fst (snd (links 2))) ,(of-l (fst (snd (theirs 2)))))))
							(note `(Lsyl rbSame (iand ,(fin 3) (iand ,(snd (snd (links 3))) ,(list 'Lsyl (of-l (snd (snd (theirs 2)))) 'anl))))
								(note (split (snd (at 4 2))
										`(Lsyl rbAnswer (iand (mpbid (Lsyl rbAtC (iand ,(list 'Lsyl (fst e) (up 3)) ,(at 5 4))) anr) (iand (iand ,(fst (snd (cp 5))) ,(snd (fst (fst (cp 5))))) (iand ,(kept (snd (at 5 1))) ,(fst (links 5))))))
										`(mpbid (Lsyl rbAtC (iand ,(list 'Lsyl (fst e) (up 3)) ,(at 5 3))) anr))
									(wits `((v ,nil-set) (s2 ,V) (l2 ,V) (k2 ,V) (n2 ,V))
										(ex '(l k v s2 l2 k2 n2) `(iand
											(iand (iand (mEqTrd ,(fst (known 10)) ,(sym (cong2 (at 10 7) (at 10 8)))) (orld (orld ,(at 10 6))))
												(iand (orld (iand ,(at 10 6) ,(at 10 8))) (orld (iand ,(at 10 6) ,(at 10 9)))))
											(iand (iand ,(snd (known 10)) ,(fst (snd (fst (at 10 1)))))
												(iand (mpbird (Lsyl rbAtC (iand ,(at 10 7) ,(at 10 9))) ,(at 10 5))
													(iand (mpbird (Lsyl rbLinkQ (iand ,(at 10 9) ,(at 10 8))) ,(fst (snd (links 10)))) (mpbird (Lsyl rbLinkQ (iand ,(at 10 10) ,(at 10 8))) ,(snd (snd (links 10))))))))))))))))))))))
		(theorem F rbOutAt ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D Z H class) (e u r h1 m1 g1 c2 d p a b q i o t y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S ylEvery K1 K2 K3 J L") (hV #"rbGrows Q R O S K2 D"))
			(str "(" CP " /\\ " (In "y") ") /\\ (io_chain y " RT " y2 /\\ y2 ec. " ZE ") -> " (Out "y2"))
			(named (split `(Lsyl (bi1i rbBsAt) (Lsyl (!! ioInd v1 w1 (!! rbBsS v1 w1 hU hV)) (iand (iand ,(fst (fst 'anl)) (Lsyl (bi2i rbBsAt) (orrd ,(snd 'anl)))) ,(fst 'anr))))
				'anr `(Lsyl rbInOut (iand (iand ,(fst (fst (up 1))) anr) ,(snd (snd (up 1))))))))

		# Not at an answer of the open program: the linked one would be at its own, and a call of N is none
		(define (BaAt s l t r) (str "(pr (pr e u) (pr " r " " l ") e. J /\\ (yl_rel B N M " t " " s " /\\ ylGoing " Tu " K1 " Zu " (pr e mz) " t " " r "))"))
		(define EXPLAINED "(yl_eventOf Q1 mz e /\\ rbRestart Q1 R1 K1 p a)")
		(theorem F rbUpNot ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L class) (c h m g e u p a s l t r q v y set) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S ylEvery K1 K2 K3 J L"))
			(str "(" (BaAt "s" "l" "t" "r") " /\\ (y = pr s l /\\ v = pr t q)) /\\ ((rbLink yl_both mz a r q /\\ " EXPLAINED ") /\\ v ec. " Zp ") -> y ec. " Zf)
			(named (wits `((x1 ,nil-set) (z1 ,(vars 2)))
				(let* ((ba (fst (fst (up 2)))) (ends (snd (fst (up 2)))) (more (snd (up 2))) (none (at 2 1)))
					`(Lsyl (ylTurnAt hU) (iand
						(iand (iand (Lmpd (iand (iand ,(fst ba) (orld (orld ,none))) (iand (orld (iand ,none ,same)) (orld (iand ,none ,same)))) ,(told 'ylAboveE)) ,(fst (snd ba))) (iand anr ,(fst ends)))
						(Lsyl rbAtE (iand
							(Lsyl rbAnswer (iand (Lsyl rbAtI (iand ,(snd ends) ,(snd more)))
								(iand (iand ,(snd (snd (fst more))) ,(fst (snd (fst more)))) (iand ,(kept (snd (snd ba))) ,(fst (fst more))))))
							anr))))))))
		(theorem F rbCallNot ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L class) (c h m g e p h1 m1 g1 c2 w q v set) (T0 wff) (hU #"ylUnder A B Q1 R1 N X Q R M Y O S ylEvery K1 K2 K3 J L"))
			(str "(ylCall N X h1 m1 g1 w c2 /\\ v = pr w q) /\\ v ec. " Zp " -> T0")
			(named (el '(Lsyl (bi1i (!! ylAnswersAt f k1 i n a1 t1 l1)) anr) (el-ex '(f k1 i n a1 t1 l1) (leaf
				(el (snd (fst (fst (up 1)))) (el-ex '(b) (leaf
					`(Lsyl (ylBackWait ,(vars 2)) (iand ,(snd (fst h-names)) (iand
						(mpbird (Lsyl congr_yl_back ,(iands same same same same same same (fst (inj V V V V (tr2 (snd (fst (up 2))) (fst (fst (at 2 1)))))))) ,(fst (snd (at 2 1))))
						,(snd 'anr))))))))))))

		# The 2 runs side by side: between the calls of N, and at the entry of one
		(define CLS "A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D")
		(define Asked (str "((ylAsk A B M N Q R h1 m1 g1 c2 d s /\\ ylCall N X h1 m1 g1 w c2) /\\ ((ylTop r d /\\ yl_eventOf Q mz d) /\\ (ylGoing " Tu " K1 " Zu " (pr e mz) w r /\\ ylGoing " Tl " K2 " ANSL " (pr d mz) s z)))"))
		(def F local rbJa ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D V W class) (c h m g e u a b set) (dummy s l t r q set)) wff
			(str "E. s E. l E. t E. r E. q ((W = pr s l /\\ V = pr t q) /\\ (" (BaAt "s" "l" "t" "r") " /\\ (" (link "q" "l") " /\\ rbLink yl_both mz a r q)))"))
		(def F local rbJb ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D V W class) (c h m g e u a b set) (dummy s l h1 m1 g1 c2 w d r q t z set)) wff
			(str "E. s E. l E. h1 E. m1 E. g1 E. c2 E. w E. d E. r E. q E. t E. z ((W = pr s l /\\ V = pr w q) /\\ ((((" (in-l "r" "l" "z") " /\\ z = mz) /\\ q = pr d t) /\\ (" (last "q" "l" "z") " /\\ rbLink yl_both mz a r q)) /\\ " Asked "))"))
		(define (Ja v y) (str "rbJa " CLS " " v " " y " c h m g e u a b"))
		(define (Jb v y) (str "rbJb " CLS " " v " " y " c h m g e u a b"))
		(theorem F rbJaC ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D V W V2 W2 class) (c h m g e u a b set)) (str "V = V2 /\\ W = W2 -> (" (Ja "V" "W") " <-> " (Ja "V2" "W2") ")") (proof (by congr)))
		(theorem F rbJbC ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D V W V2 W2 class) (c h m g e u a b set)) (str "V = V2 /\\ W = W2 -> (" (Jb "V" "W") " <-> " (Jb "V2" "W2") ")") (proof (by congr)))
		(def F local rbJ ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D class) (c h m g e u a b set) (dummy v y set)) class (str "relationClass v y (" (Ja "v" "y") " \\/ " (Jb "v" "y") ")"))
		(define JJ (str "(rbJ " CLS " c h m g e u a b)"))
		(theorem F rbJAt ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D class) (c h m g e u a b v y set)) (str "iterEdge v y " JJ " <-> " (Ja "v" "y") " \\/ " (Jb "v" "y"))
			(named (let ((both '(iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))) `(!! relationAt x1 y1 (exp (oreqd (Lsyl rbJaC ,both) (Lsyl rbJbC ,both)))))))
		(define RR (str "(yl_off (yl_held " Tl " H) " Zf ")"))
		(define S1 (str "(yl_off (yl_held " Tu " G) " Zp ")"))
		(define GIVE (str "((" EXPLAINED " /\\ rbUpto G D H a b) /\\ run_on " RR " z)"))
		(define GO (str "rbGo " S1 " " JJ " z v"))
		(define (explained d) (fst (fst (fst (up d)))))
		(define (from d) (snd (fst (fst (up d)))))
		(define (in-z d) `(iand ,(snd (fst (up d))) ,(fst (snd (up d)))))
		(define (ends d) (fst (at d 1)))
		# 1 step of the open program: the edge, from the parts of it
		(define (up-edge l step v-is new-is linked in-h not-there)
			`(Lsyl (bi2i ylOffAt) (iand
				(Lsyl (bi2i hlHeldAt) (iand (Lsyl ylRunI (iand ,step (iand ,v-is ,new-is)))
					(Lsyl hlInI (iand ,new-is (Lsyl (!! rbUptoE q2 ,l) (iand ,linked (iand ,(car in-h) ,(cadr in-h))))))))
				(inotda ,not-there))))
		(define (more event is) `(orrd (iand ,(not-silent event) ,is)))
		(theorem F rbHasI ((D class) (a b q l k set)) (str (last "q" "l" "k") " -> " (link "q" "l"))
			(named (put-as 'k1 V `(sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,(sym 'anr))) ,(up 1)))))
		(theorem F rbStepA ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D G H class) (c h m g e u a b p z v set) (bound y set)
				(hU #"ylUnder A B Q1 R1 N X Q R M Y O S ylEvery K1 K2 K3 J L") (hV #"rbGrows Q R O S K2 D") (hE #"yl_early H"))
			(str GIVE " /\\ (y es. z /\\ " (Ja "v" "y") ") -> " GO)
			(named (el (snd (snd 'Lid)) (el-ex '(s l t r q) (leaf
				(let*
					((ba (λ (d) (fst (snd (at d 1))))) (linked (λ (d) (snd (snd (at d 1)))))
						(defined (λ (d) `(Lsyl (ylBaDef hU) (iand ,(ex '(s l t r) `(iand (iand ,(fst (ends d)) ,(fst (ba d))) ,(snd (ba d)))) ,(fst (ends d))))))
						(in-h (λ (d) `(Lsyl (!! rbHeldIn y hE) (iand ,(in-z d) (iand ,(defined d) ,(fst (ends d)))))))
						(not-there (λ (d) `(sylc absurd (Lsyl (!! rbNotAt y) ,(in-z d)) (Lsyl (rbUpNot hU) (iand (iand ,(ba d) ,(ends d)) (iand (iand ,(snd (linked d)) ,(explained d)) anr)))))))
					(uses '(y2) `(Lsyl (!! rbOnE y) ,(in-z 1))
						(note `(Lsyl (bi1i hlHeldAt) (Lsyl anl (Lsyl (bi1i ylOffAt) ,(snd 'anr))))
							(split `(Lsyl (!! ylBaSTo s l hU) (iand (iand ,(ba 3) ,(fst (ends 3))) ,(fst 'anr)))
								(el 'anr (el-ex '(h1 m1 g1 c2 w d) (leaf
									(let* ((d-ev (λ (n) (snd (fst (snd (fst (at n 5))))))) (call (λ (n) `(Lsyl ylEvCall ,(d-ev n)))) (asked (λ (n) (fst (fst (at n 5))))) (goings (λ (n) (snd (snd (fst (at n 5)))))))
										(wits `((r2 ,(vars 2)) (q2 ,(vars 2)) (v2 ,(vars 2)) (z1 ,nil-set))
											(note `(Lmpd (iand ,(fst (linked 9)) (iand (iand ,(d-ev 9) ,(at 9 7)) ,(at 9 9))) ,(grown 'rbAsksE))
												(note `(Lsyl rbTwoZ (iand ,(snd (linked 10)) (iand ,(more (call 10) (at 10 6)) ,(more (call 10) (at 10 7)))))
													`(Lsyl rbGoI (iand
														(iand ,(fst (snd (up 11)))
															,(up-edge 'l `(iand ,(snd (asked 11)) ,(more (call 11) (at 11 7))) (snd (ends 11)) (at 11 8) (from 11)
																(list `(Lsyl rbHasI ,(at 11 10)) (in-h 11)) (not-there 12)))
														(Lsyl (bi2i rbJAt) (orrd ,(ex '(s l h1 m1 g1 c2 w d r2 q2 q z1)
															`(iand
																(iand ,(fst (ends 11)) ,(at 11 8))
																(iand
																	(iand (iand (iand ,(is-in (snd (at 11 5)) `(Lsyl xEq2 ,(cong2 `(Lsyl xEq1 ,(sym (at 11 6))) (sym (at 11 9))))) ,(at 11 9)) ,(at 11 7)) (iand ,(at 11 10) anr))
																	(iand (iand ,(fst (asked 11)) ,(fst (fst (snd (fst (at 11 5))))))
																		(iand (iand (Lsyl ylTopI ,(at 11 6)) ,(d-ev 11))
																			(iand (mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,(at 11 6)))) ,(fst (goings 11)))
																				(mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,(at 11 9)))) ,(snd (goings 11))))))))))))))))))))
								(el 'anr (el-ex '(x s2 l2 o r2) (leaf
									(split (snd (snd 'anr))
										`(sylc absurd (Lsyl (!! rbNotAt y2) (iand ,(snd (fst (up 6))) ,(fst (at 6 2)))) anr)
										(uses '(q2) '(La1i (ax_mp tru (!! ylHistE q2)))
											(wits `((v2 ,(vars 2)))
												(let* ((new (λ (n) (fst (at n 5)))) (hists (λ (n) (fst (snd (at n 5))))) (low (λ (n) (snd (snd (new n))))))
													(note `(Lmpd (iand ,(fst (linked 8)) (iand ,(low 8) (iand ,(at 8 7) ,(fst (hists 8))))) ,(grown 'rbStepsE))
														`(Lsyl rbGoI (iand
															(iand ,(fst (at 9 2))
																,(up-edge 'l2 `(iand ,(fst (snd (new 9))) ,(at 9 7)) (snd (ends 9)) (at 9 8) (from 9)
																	(list 'anr `(Lsyl hlInE (iand ,(snd (at 9 3)) ,(fst (new 9))))) (not-there 10)))
															(Lsyl (bi2i rbJAt) (orld ,(ex '(s2 l2 o r2 q2)
																`(iand (iand ,(fst (new 9)) ,(at 9 8)) (iand ,(at 9 6)
																	(iand ,(at 9 9) (Lsyl rbTwoZ (iand ,(snd (linked 9)) (iand ,(snd (hists 9)) ,(at 9 7)))))))))))))))))))))))))))))
		(theorem F rbFinE ((U K3 class) (l set) (bound u v set) (hU #"xSet U") (hF #"A. u A. v (pr u v e. K3 -> rbFin v)")) #"pr U l e. K3 -> rbFin l"
			(named (wits `((u hU) (v ,V)) `(mpbid (!! exeqd z1 (aneq2d (Lsyl ioRC (Lsyl (bi1i mSetEq) anr)))) (Lmpd ,(is-in (up 2) (sym (cong2 (at 2 1) (at 2 2)))) (La1i (ax_mp hF ,(all-of '(u v) 'Lid))))))))
		(theorem F rbFromC ((G D H A B E C class)) #"A = E /\ B = C -> (rbFrom G D H A B <-> rbFrom G D H E C)" (proof (by congr)))
		(theorem F rbRestartC ((Q R K A B E C class)) #"A = E /\ B = C -> (rbRestart Q R K A B <-> rbRestart Q R K E C)" (proof (by congr)))
		(theorem F rbBaseEB ((K Q R G D H class) (l set) (bound l0 p0 a0 p a set) (hB #"A. l0 E. p0 E. a0 ((pr p0 a0 e. K /\ rbRestart Q R K p0 a0) /\ rbFrom G D H a0 l0)"))
			#"T. -> E. p E. a ((pr p a e. K /\ rbRestart Q R K p a) /\ rbFrom G D H a l)"
			(named (wits `((l0 ,V)) (uses '(p0 a0) `(La1i (ax_mp hB ,(all-of '(l0) 'Lid))) (put-as 'p V (put-as 'a V
				`(iand (iand ,(is-in (fst (fst (at 4 2))) (sym (cong2 (at 4 3) 'anr))) (mpbird (Lsyl rbRestartC (iand ,(at 4 3) anr)) ,(snd (fst (at 4 2)))))
					(mpbird (Lsyl rbFromC (iand anr ,(sym (at 4 1)))) ,(snd (at 4 2))))))))))
		(theorem F rbStepB ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D G G2 H class) (c h m g e u a b p z v set) (bound y l0 p0 a0 u0 v0 set)
				(hU #"ylUnder A B Q1 R1 N X Q R M Y O S ylEvery K1 K2 K3 J L") (hV #"rbGrows Q R O S K2 D") (hE #"yl_early H")
				(hR #"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R K2 G2") (hC #"yl_owns K2 Q mz") (hF #"A. u0 A. v0 (pr u0 v0 e. K3 -> rbFin v0)")
				(hB #"A. l0 E. p0 E. a0 ((pr p0 a0 e. K2 /\ rbRestart Q R K2 p0 a0) /\ rbFrom G2 yl_both H a0 l0)"))
			(str GIVE " /\\ (y es. z /\\ " (Jb "v" "y") ") -> " GO)
			(named (el (snd (snd 'Lid)) (el-ex '(s l h1 m1 g1 c2 w d r q t z1) (leaf
				(let*
					((known (λ (d) (fst (snd (at d 1))))) (in-l-z (λ (d) (fst (fst (fst (known d)))))) (z-is (λ (d) (snd (fst (fst (known d)))))) (q-is (λ (d) (snd (fst (known d))))) (linked (λ (d) (snd (known d))))
						(Ask (λ (d) (snd (snd (at d 1))))) (ask (λ (d) (fst (fst (Ask d))))) (call (λ (d) (snd (fst (Ask d)))))
						(top (λ (d) (fst (snd (Ask d))))) (above (λ (d) (fst (snd (snd (Ask d)))))) (below (λ (d) (snd (snd (snd (Ask d))))))
						(base (λ (d) (at d 2))) (in-p (λ (d) `(iand ,(snd (fst (up d))) ,(fst (fst (at d 3)))))))
					(uses '(p3 i) '(Lsyl (!! rbBaseEB l0 p0 a0 p3 i hB) (La1i tru))
						(uses '(p1) `(Lsyl hlReach (iand ,(in-z 2) (Lsyl (!! rbLowEnds h1 m1 g1 c2 d s l y p3 i hE hC (ax_mp hU (Lsyl anl anr)) hR)
								(iand (iand ,(ask 2) ,(fst (ends 2))) (iand ,(fst (fst (base 2))) ,(snd (base 2)))))))
							(el `(Lsyl (rbOutAt hU hV) (iand
									(iand
										(iand (iand ,(top 3) ,(q-is 3)) (iand ,(snd (fst (base 3))) (Lsyl (!! rbFinE u0 v0 ,(vars 2) hF) (Lmpd ,(in-l-z 3) ,(snd (told 'ylHoldsE))))))
										(Lsyl rbInI (iand (iand (iand ,(fst (ends 3)) ,(in-l-z 3))
												(iand ,(fst (linked 3)) (iand (mpbird (Lsyl rbLinkQ (iand ,(z-is 3) ,same)) (Lsyl rbLink0Z (La1i tru)))
													(iand (mpbird (Lsyl rbLinkQ (iand ,(z-is 3) ,same)) (Lsyl rbLink0Z (La1i tru))) (Lsyl rbLink0 (La1i tru))))))
											,(below 3))))
									(iand ,(snd (fst 'anr)) ,(snd 'anr))))
								(el-ex '(l1 k v1 s2 l2 k2 n2) (leaf
									(let ((new (λ (n) (fst (at n 4)))) (old (λ (n) (fst (snd (at n 4))))) (answer (λ (n) (fst (snd (snd (at n 4)))))))
										(wits `((z2 ,(vars 2))) (uses '(f o)
											`(Lsyl (!! ylBackTo s2 l2 h1 m1 g1 c2 f o hU) (iand
												(iand
													(iand ,(fst (old 5)) (iand (iand ,(call 5) ,(top 5)) ,(above 5)))
													(iand ,(snd (new 5)) ,(snd (fst (new 5)))))
												(iand (iand anr (Lsyl rbAtE (iand ,(answer 5) anr))) ,(fst (fst (new 5))))))
											(split (snd 'anr)
												`(sylc absurd (Lsyl (!! rbNotAt p1) ,(in-p 7)) anr)
												(wits `((r2 ,(vars 2)) (q2 ,(vars 2)) (v2 ,(vars 2)))
													(let* ((step (λ (n) (fst (fst (at n 6))))) (f-ev (λ (n) (fst (snd (fst (at n 6)))))) (f-any (λ (n) `(Lsyl ylEvAns ,(f-ev n))))
															(BA (λ (n) `(iand ,(is-in (fst (at n 7)) `(Lsyl xEq2 (Lsyl xEq1 ,(sym (at n 8))))) (iand ,(fst (snd (at n 7))) (mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,(at n 8)))) ,(snd (snd (at n 7)))))))))
														(note `(Lmpd (iand (iand (iand ,(snd (old 10)) (iand ,(q-is 10) ,(snd (top 10)))) (iand ,(snd (fst (new 10))) ,(snd (new 10))))
																	(iand (iand ,(f-ev 10) ,(at 10 9)) ,(snd (snd (fst (at 10 6)))))) ,(grown 'rbGivesE))
															`(Lsyl rbGoI (iand
																(iand ,(fst (fst (at 11 3)))
																	,(up-edge 'l2 `(iand ,(step 11) ,(more (f-any 11) (at 11 9))) (snd (ends 11)) (at 11 10) (from 11)
																		(list 'anr `(Lsyl (!! rbHeldIn p1 hE) (iand ,(in-p 11) (iand
																			(Lsyl (ylBaDef hU) (iand ,(ex '(s2 l2 o r2) `(iand (iand ,(fst (fst (new 11))) ,(fst (BA 11))) ,(snd (BA 11)))) ,(fst (fst (new 11)))))
																			,(fst (fst (new 11)))))))
																		`(Lsyl (rbCallNot hU) (iand (iand ,(call 12) ,(snd (ends 12))) anr))))
																(Lsyl (bi2i rbJAt) (orld ,(ex '(s2 l2 o r2 q2)
																	`(iand (iand ,(fst (fst (new 11))) ,(at 11 10)) (iand ,(BA 11) (iand anr
																		(Lsyl rbTwoZ (iand ,(snd (linked 11)) (iand ,(more (f-any 11) (at 11 8)) ,(more (f-any 11) (at 11 9)))))))))))))))))))))))))))))))
		(theorem F rbStep ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D G G2 H class) (c h m g e u a b p set) (bound z v y w t l0 p0 a0 u0 v0 set)
				(hU #"ylUnder A B Q1 R1 N X Q R M Y O S ylEvery K1 K2 K3 J L") (hV #"rbGrows Q R O S K2 D") (hE #"yl_early H")
				(hR #"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R K2 G2") (hC #"yl_owns K2 Q mz") (hF #"A. u0 A. v0 (pr u0 v0 e. K3 -> rbFin v0)")
				(hB #"A. l0 E. p0 E. a0 ((pr p0 a0 e. K2 /\ rbRestart Q R K2 p0 a0) /\ rbFrom G2 yl_both H a0 l0)"))
			(str GIVE " /\\ (y es. z /\\ iterEdge v y " JJ ") -> E. w E. t ((t es. z /\\ iterEdge v w " S1 ") /\\ iterEdge w t " JJ ")")
			(split `(Lsyl (bi1i rbJAt) ,(snd 'anr))
				`(Lsyl (!! rbStepA y hU hV hE) (iand ,(fst (up 1)) (iand ,(fst (snd (up 1))) anr)))
				`(Lsyl (!! rbStepB y l0 p0 a0 u0 v0 hU hV hE hR hC hF hB) (iand ,(fst (up 1)) (iand ,(fst (snd (up 1))) anr)))))
		(theorem F rbJaI ((A B Q1 R1 N X Q R M Y O S K1 K2 K3 J L D class) (c h m g e u a b v y s l q set))
			(str "(y = pr s l /\\ v = pr s q) /\\ (" (BaAt "s" "l" "s" "mz") " /\\ (" (link "q" "l") " /\\ rbLink yl_both mz a mz q)) -> " (Ja "v" "y"))
			(named (put-as 's1 V (put-as 'l1 V (put-as 't1 V (put-as 'r1 nil-set (put-as 'q1 V
				(let ((ends (fst (up 5))) (ba (fst (snd (up 5)))) (links (snd (snd (up 5)))) (s-is (at 5 1)) (l-is (at 5 2)) (t-is (at 5 3)) (r-is (at 5 4)) (q-is (at 5 5)))
					`(iand
						(iand (mEqTrd ,(fst ends) ,(sym (cong2 s-is l-is))) (mEqTrd ,(snd ends) ,(sym (cong2 t-is q-is))))
						(iand
							(iand ,(is-in (fst ba) `(Lsyl xEq2 ,(sym (cong2 r-is l-is))))
								(iand (mpbird (Lsyl congr_yl_rel ,(iands same same same t-is s-is)) ,(fst (snd ba)))
									(mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,r-is))) (Lsyl ylGoingSt (iand ,t-is ,(snd (snd ba)))))))
							(iand (mpbird (Lsyl rbHasC (iand ,q-is ,l-is)) ,(fst links)) (mpbird (Lsyl rbLinkQ (iand ,r-is ,q-is)) ,(snd links)))))))))))))
		(theorem F rbBaseUp ((K Q R G D H class) (l set) (bound l0 p0 a0 p a set) (hG #"A. l0 E. p0 E. a0 ((pr p0 a0 e. K /\ rbRestart Q R K p0 a0) /\ rbUpto G D H a0 l0)"))
			#"T. -> E. p E. a ((pr p a e. K /\ rbRestart Q R K p a) /\ rbUpto G D H a l)"
			(named (wits `((l0 ,V)) (uses '(p0 a0) `(La1i (ax_mp hG ,(all-of '(l0) 'Lid))) (put-as 'p V (put-as 'a V
				`(iand (iand ,(is-in (fst (fst (at 4 2))) (sym (cong2 (at 4 3) 'anr))) (mpbird (Lsyl rbRestartC (iand ,(at 4 3) anr)) ,(snd (fst (at 4 2)))))
					(mpbird (Lsyl rbUptoC (iand anr ,(sym (at 4 1)))) ,(snd (at 4 2))))))))))

		(theorem F rbBelow ((A B P2 N1 Q1 R1 N X Q R M Y O S K1 K2 K3 J L D G G2 H class) (bound b c h m g j e u l s x l0 p0 a0 u0 v0 set)
				(names #"yl_names A B N X Q R M Y O S") (only #"ylOnly B N") (plain #"yl_plain P2") (hU #"ylUnder A B Q1 R1 N X Q R M Y O S ylEvery K1 K2 K3 J L")
				(upper #"yl_does (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 K1")
				(hT #"yl_returns (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 K1 G") (hR #"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R K2 G2")
				(hG #"A. l0 E. p0 E. a0 ((pr p0 a0 e. K1 /\ rbRestart Q1 R1 K1 p0 a0) /\ rbUpto G D H a0 l0)")
				(hB #"A. l0 E. p0 E. a0 ((pr p0 a0 e. K2 /\ rbRestart Q R K2 p0 a0) /\ rbFrom G2 yl_both H a0 l0)")
				(hV #"rbGrows Q R O S K2 D") (hC #"yl_owns K2 Q mz") (hF #"A. u0 A. v0 (pr u0 v0 e. K3 -> rbFin v0)") (hE #"yl_early H"))
			(str "(((pr b (pr (yb_types g) c) e. N1 /\\ (yl_fun g /\\ yo_enters P2 b g j)) /\\ (pr c (pr (yl_at h m g) e) e. Q1 /\\ yl_ready (yl_lo A B M) R1 c (pr h m) g)) /\\ pr u l e. K3) /\\ (s = yo_state h m g j /\\ x = pr s l) -> ~ run_endless " RR " x")
			(named (uses '(p a) '(Lsyl (!! rbBaseUp l0 p0 a0 p a hG) (La1i tru))
				(wits `((v ,(vars 2)) (z1 ,nil-set))
					(let ((call (λ (d) (fst (fst (up d))))) (is (λ (d) (fst (snd (up d))))) (x-is (λ (d) (snd (snd (up d))))) (base (λ (d) (at d 1))))
						`(inotda (sylc absurd
							(Lmpd
								(iand
									(iand (iand ,(fst (call 4)) (iand ,(fst (snd (call 4))) (Lsyl ylReadyUp (iand (La1i (iani (ax_mp names anl) only)) ,(snd (snd (call 4))))))) ,(fst (fst (base 4))))
									(iand ,(is 4) ,(at 4 2)))
								(La1i (ax_mp hT (!! hlReturnsE b c h m g j e p a s v))))
							(Lsyl (!! run_endlessSim z2 v1 y1 w1 t1 (!! rbStep z2 v1 y1 w1 t1 l0 p0 a0 u0 v0 hU hV hE hR hC hF hB)) (iand
								(iand (iand (Lsyl (ylEvQ0 ,at-set) ,(fst (snd (call 4)))) ,(snd (fst (base 4)))) ,(snd (base 4)))
								(iand anr (Lsyl (bi2i rbJAt) (orld (Lsyl rbJaI (iand (iand ,(x-is 4) ,(at 4 2)) (iand
									(Lsyl (!! ylBaStartTo b c h m g j e s names only plain upper (ax_mp hU (Lsyl anr anr))) (iand (iand ,(call 4) ,(snd (fst (up 4)))) ,(is 4)))
									(iand (Lsyl rbHasI (Lmpd ,(at 4 3) ,(grown 'rbStartsE))) (Lsyl rbLink0Z (La1i tru))))))))))))))))))
		(theorem F rbReturns ((A B P2 N1 Q1 R1 N X Q R M Y O S K1 K2 K3 J L D G G2 H class) (bound l0 p0 a0 u0 v0 set)
				(names #"yl_names A B N X Q R M Y O S") (only #"ylOnly B N") (plain #"yl_plain P2") (own #"yl_ownEvents Q R O S")
				(does1 #"yl_does (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 K1") (does2 #"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R K2")
				(tells #"ylTells Q1 R1 Q R O S ylEvery K1 K2 K3 J L")
				(returns1 #"yl_returns (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 K1 G") (returns2 #"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R K2 G2")
				(base1 #"A. l0 E. p0 E. a0 ((pr p0 a0 e. K1 /\ rbRestart Q1 R1 K1 p0 a0) /\ rbUpto G D H a0 l0)")
				(base2 #"A. l0 E. p0 E. a0 ((pr p0 a0 e. K2 /\ rbRestart Q R K2 p0 a0) /\ rbFrom G2 yl_both H a0 l0)")
				(grows #"rbGrows Q R O S K2 D") (calls #"yl_owns K2 Q mz") (finite #"A. u0 A. v0 (pr u0 v0 e. K3 -> rbFin v0)") (early #"yl_early H"))
			#"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) P2 N1 Q1 R1 K3 H"
			(named (foldr (λ (x p) `(!! ax_gen ,x ,p))
				'(!! rbBelow b1 c1 h1 m1 g1 j1 e1 u1 l1 s1 x1 l0 p0 a0 u0 v0 names only plain (iani (iani names own) (iani (ax_mp does2 yl_doesOnly) tells)) does1 returns1 returns2 base1 base2 grows calls finite early)
				'(b1 c1 h1 m1 g1 j1 e1 u1 l1 s1 x1))))

		# The pairs of histories that E links; the 3rd component is any
		(define (row a b q l k) (str "pr (pr " a " " b ") (pr (pr " q " " l ") " k ")"))
		(def F local rbOf ((E class) (dummy w a b q l k set)) class (str "{w | E. a E. b E. q E. l E. k (w = " (row "a" "b" "q" "l" "k") " /\\ rbLink E a b q l)}"))
		(theorem F rbOfAt ((E class) (w set) (bound a b q l k set)) (str "w ec. rbOf E <-> E. a E. b E. q E. l E. k (w = " (row "a" "b" "q" "l" "k") " /\\ rbLink E a b q l)")
			(named '(!! mBeta x1 (!! exeqd a (!! exeqd b (!! exeqd q (!! exeqd l (!! exeqd k (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))))))
		(theorem F rbLinkAll ((D A B Q0 L E C M N class)) #"(A = E /\ B = C) /\ (Q0 = M /\ L = N) -> (rbLink D A B Q0 L <-> rbLink D E C M N)" (proof (by congr)))
		(define S2 (vars 2))
		(define row-set (pS S2 S2 V))
		(theorem F rbOfI ((E class) (a b q l k set)) (str "rbLink E a b q l -> " (row "a" "b" "q" "l" "k") " e. rbOf E")
			(named (wits `((w ,row-set)) `(Lsyl (!! ylMemR w) (iand anr (Lsyl (bi2i (!! rbOfAt a1 b1 q9 l1 k1))
				,(put-as 'a1 V (put-as 'b1 V (put-as 'q9 V (put-as 'l1 V (put-as 'k1 V
					(let ((ab `(iand ,(at 5 1) ,(at 5 2))) (ql `(iand ,(at 5 3) ,(at 5 4))))
						`(iand (mEqTrd ,(snd (up 5)) ,(sym (cong2 (cong2 (at 5 1) (at 5 2)) (cong2 (cong2 (at 5 3) (at 5 4)) (at 5 5)))))
							(mpbird (Lsyl rbLinkAll (iand ,ab ,ql)) ,(fst (up 5))))))))))))))))
		(theorem F rbOfE ((E class) (a b q l k set)) (str (row "a" "b" "q" "l" "k") " e. rbOf E -> rbLink E a b q l")
			(named (wits `((w ,row-set)) (el `(Lsyl (bi1i (!! rbOfAt a1 b1 q9 l1 k1)) (Lsyl ylMem (iand anr anl))) (el-ex '(a1 b1 q9 l1 k1) (leaf
				(let* ((e (inj S2 (pS S2 V) S2 (pS S2 V) (tr2 (snd (up 1)) (fst 'anr)))) (ab (inj V V V V (fst e))) (ql (inj V V V V (fst (inj S2 V S2 V (snd e))))))
					`(mpbird (Lsyl rbLinkAll (iand ,ab ,ql)) ,(snd 'anr)))))))))
		(theorem F rbHasOf ((E class) (a b q l set) (bound k set)) #"rbHas (rbOf E) a b q l -> rbLink E a b q l" '(!! eex k rbOfE))
		(theorem F rbOfHas ((E class) (a b q l set)) #"rbLink E a b q l -> rbHas (rbOf E) a b q l" (named (put-as 'k1 nil-set `(Lsyl rbOfI ,(up 1)))))

		# With `yl_cause`, the call may cause each event at any time
		(define (by-edge body)
			(named (wits `((u1 ,V) (l1 ,V) (e1 ,V) (v1 ,(vars 2)) (w1 ,(vars 2)))
				(let ((v-is `(mEqTrd ,(at 5 4) ,(sym (cong2 (at 5 1) (at 5 2))))))
					`(Lsyl rbLinkS (iand ,(fst (up 5)) (iand (Lsyl (!! ylCauseI u1 l1 e1 f1 t1) (iand ,v-is ,body)) (iand ,(at 5 4) ,(at 5 5)))))))))
		(define eu (cong2 (at 5 3) (at 5 1)))
		(define el2 (cong2 (at 5 3) (at 5 2)))
		(theorem F rbOwn ((Q R C class) (a b q l d p set)) #"rbLink (yl_causeEdge Q R C) a b q l /\ (yl_eventOf Q R d /\ p = pr d q) -> rbLink (yl_causeEdge Q R C) a b p l"
			(by-edge `(orld (orld (iand (mpbird ,(as-event (at 5 3)) ,(fst (snd (up 5))))
				(mEqTrd ,(at 5 5) ,(cong2 `(mEqTrd ,(snd (snd (up 5))) ,(sym eu)) (sym (at 5 2)))))))))
		(theorem F rbBoth ((Q R C class) (a b q l x p k set)) #"rbLink (yl_causeEdge Q R C) a b q l /\ (~ yl_eventOf Q R x /\ (p = pr x q /\ k = pr x l)) -> rbLink (yl_causeEdge Q R C) a b p k"
			(by-edge `(orld (orrd (iand (mpbird (noteqd ,(as-event (at 5 3))) ,(fst (snd (up 5))))
				(mEqTrd ,(at 5 5) ,(cong2 `(mEqTrd ,(fst (snd (snd (up 5)))) ,(sym eu)) `(mEqTrd ,(snd (snd (snd (up 5)))) ,(sym el2)))))))))
		(theorem F rbMore ((Q R C class) (a b q l d t x k set)) #"rbLink (yl_causeEdge Q R C) a b q l /\ ((q = pr d t /\ pr d x e. C) /\ k = pr x l) -> rbLink (yl_causeEdge Q R C) a b q k"
			(by-edge `(orrd ,(put-as 'f1 V (put-as 't1 V
				`(iand
					(iand (mEqTrd ,(at 7 1) (mEqTrd ,(fst (fst (snd (up 7)))) ,(sym (cong2 (at 7 6) (at 7 7))))) (sylc xElL ,(sym (cong2 (at 7 6) (at 7 3))) ,(snd (fst (snd (up 7))))))
					(mEqTrd ,(at 7 5) ,(cong2 (sym (at 7 1)) `(mEqTrd ,(snd (snd (up 7))) ,(sym (cong2 (at 7 3) (at 7 2))))))))))))
		(define (silent p q-is l-is) `(Lsyl rbLinkC (iand (iand ,q-is ,l-is) ,p)))
		(theorem F rbBothH ((Q R C class) (a b q l x p k set)) (str "rbLink (yl_causeEdge Q R C) a b q l /\\ (~ yl_eventOf Q R x /\\ (" (hist "x" "q" "p") " /\\ " (hist "x" "l" "k") ")) -> rbLink (yl_causeEdge Q R C) a b p k")
			(let ((hp (λ (d) (fst (snd (snd (up d)))))) (hk (λ (d) (snd (snd (snd (up d)))))))
				(split (hp 0)
					(split (hk 1) (silent (fst (up 2)) (snd (at 2 1)) (snd 'anr)) `(sylc absurd ,(fst 'anr) ,(fst (at 2 1))))
					(split (hk 1) `(sylc absurd ,(fst (at 2 1)) ,(fst 'anr))
						`(Lsyl rbBoth (iand ,(fst (up 2)) (iand ,(fst (snd (up 2))) (iand ,(snd (at 2 1)) ,(snd 'anr)))))))))
		(theorem F rbMoreH ((Q R C class) (a b q l d t x k set)) (str "rbLink (yl_causeEdge Q R C) a b q l /\\ ((q = pr d t /\\ (~ x = mz -> pr d x e. C)) /\\ " (hist "x" "l" "k") ") -> rbLink (yl_causeEdge Q R C) a b q k")
			(split (snd 'anr) (silent (fst (up 1)) same (snd 'anr))
				`(Lsyl rbMore (iand ,(fst (up 1)) (iand (iand ,(fst (fst (snd (up 1)))) (Lmpd ,(fst 'anr) ,(snd (fst (snd (up 1)))))) ,(snd 'anr))))))
		(define own-qr '(La1i own))
		(define (not-own low) `(inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsAt f0) ,own-qr)) ,(list 'Lsyl low 'anl))))
		(define Kc "(yl_cause Q R C)")
		(theorem F rbWhy ((Q R C O S class) (d k x set) (own #"yl_ownEvents Q R O S"))
			(str "(yl_eventOf Q R d /\\ pr (pr d mz) k e. " Kc ") /\\ (io_has k x /\\ yl_low O S x) -> pr d x e. C")
			(named (wits `((w1 ,(pS V nil-set)))
				(uses '(f) `(Lsyl ylWhyIn (iand
							(iand (iand (orld anr) ,(fst (fst (up 1)))) (sylc xElL (Lsyl xEq1 ,(sym 'anr)) ,(snd (fst (up 1)))))
							(iand ,(fst (snd (up 1))) ,(not-own (snd (snd (up 1)))))))
					`(sylc xElL (Lsyl xEq1 (Lsyl ylInOne (iand ,(fst 'anr) ,(at 2 1)))) ,(snd 'anr))))))
		# with the answer f, the last event of the library may come from the call or from the answer
		(define (edges q l) (str "rbLink (yl_causeEdge Q R C) a b " q " " l))
		(theorem F rbAnswered ((Q R C O S class) (a b d f t v q p l l2 k k2 set) (own #"yl_ownEvents Q R O S"))
			(str "(" (edges "q" "l") " /\\ (q = pr d t /\\ p = pr f q)) /\\ (((yl_eventOf Q R d /\\ yl_eventOf Q R f) /\\ (yl_low O S v /\\ (" (hist "v" "l" "l2") " /\\ " (hist "v" "k" "k2") "))) /\\ pr (pr f (pr d mz)) k2 e. " Kc ") -> " (edges "p" "l2"))
			(let ((ln (λ (d) (fst (fst (up d))))) (q-is (λ (d) (fst (snd (fst (up d)))))) (p-is (λ (d) (snd (snd (fst (up d)))))) (ev-d (λ (d) (fst (fst (fst (snd (up d)))))))
						(ev-f (λ (d) (snd (fst (fst (snd (up d))))))) (low (λ (d) (fst (snd (fst (snd (up d))))))) (hists (λ (d) (snd (snd (fst (snd (up d))))))) (why (λ (d) (snd (snd (up d))))))
				(named (split (fst (hists 0))
					(silent `(Lsyl rbOwn (iand ,(ln 1) (iand ,(ev-f 1) ,(p-is 1)))) same (snd 'anr))
					(wits `((w1 ,(pS V V nil-set)))
						(uses '(g) `(Lsyl ylWhyIn (iand
									(iand (iand (orrd ,(put-as 'f1 V `(iand (mEqTrd ,(at 3 2) (Lsyl xEq1 (opsSym anr))) (mpbird ,(as-event 'anr) ,(ev-f 3))))) ,(ev-d 2)) (sylc xElL (Lsyl xEq1 ,(sym 'anr)) ,(why 2)))
									(iand (Lsyl ylHistHas (iand ,(snd (hists 2)) ,(fst (at 2 1)))) ,(not-own (low 2)))))
							(split `(Lsyl ylInTwo (iand ,(fst 'anr) ,(at 3 2)))
								`(Lsyl rbMore (iand (Lsyl rbOwn (iand ,(ln 4) (iand ,(ev-f 4) ,(p-is 4)))) (iand (iand ,(p-is 4) (sylc xElL (Lsyl xEq1 anr) ,(snd (at 4 3)))) ,(snd (at 4 1)))))
								`(Lsyl rbOwn (iand (Lsyl rbMore (iand ,(ln 4) (iand (iand ,(q-is 4) (sylc xElL (Lsyl xEq1 anr) ,(snd (at 4 3)))) ,(snd (at 4 1))))) (iand ,(ev-f 4) ,(p-is 4)))))))))))
		(define (gen-all names p) (foldr (λ (x p) `(!! ax_gen ,x ,p)) p names))
		(define Dc "(rbOf (yl_causeEdge Q R C))")
		(theorem F rbGrowsC ((Q R C O S class) (own #"yl_ownEvents Q R O S")) (str "rbGrows Q R O S " Kc " " Dc)
			(named
				(let*
					((grow (λ (d) (fst (up d)))) (linked (λ (d) (list 'Lsyl 'rbOfE (fst (fst (grow d)))))) (q-is (λ (d) (fst (snd (fst (grow d))))))
						(ev (λ (d) `(Lsyl ylEvCall ,(snd (snd (fst (grow d))))))) (low (λ (d) (fst (snd (grow d))))) (hl (λ (d) (fst (snd (snd (grow d)))))) (hk (λ (d) (snd (snd (snd (grow d)))))))
					`(iani ,(gen-all '(a1 b1 z1) '(Lsyl rbOfI (Lsyl rbLink0 (La1i tru))))
						(iani ,(gen-all '(a1 b1 q9 l1 x1 p1 m1)
								`(Lsyl rbOfHas (Lsyl rbBothH (iand (Lsyl (!! rbHasOf k9) anl) (iand (inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsAt f0) ,own-qr)) ,(list 'Lsyl (fst 'anr) 'anl))) ,(snd 'anr))))))
							(iani ,(gen-all '(a1 b1 q9 l1 c1 p1 z1)
									`(Lsyl rbOfI (Lsyl rbOwn (iand (Lsyl (!! rbHasOf k9) anl) (iand (Lsyl ylEvCall ,(fst (fst 'anr))) ,(snd (fst 'anr)))))))
								(iani ,(gen-all '(a1 b1 q9 l1 k1 x1 m1 n1 c1 t1)
										`(Lsyl rbOfI (Lsyl rbMoreH (iand ,(linked 0) (iand (iand ,(q-is 0)
											(exp (Lsyl (rbWhy own) (iand (iand ,(ev 1) ,(snd (up 1))) (iand (Lsyl ylHistHas (iand ,(hk 1) anr)) ,(low 1)))))) ,(hl 0))))))
									,(gen-all '(a1 b1 q9 l1 k1 x1 m1 n1 c1 t1 e1 p1)
										`(Lsyl rbOfHas (Lsyl (rbAnswered own) (iand (iand ,(linked 0) (iand ,(q-is 0) ,(snd (fst 'anr))))
											(iand (iand (iand ,(ev 0) (Lsyl ylEvAns ,(fst (fst 'anr)))) (iand ,(low 0) (iand ,(hl 0) ,(hk 0)))) ,(snd 'anr)))))))))))))
		(theorem F rbRestartC1 ((Q R C class) (p a set)) (str "T. -> rbRestart Q R " Kc " p a")
			(named `(!! iald d1 (!! iald k1 (!! iald n1 (!! iald f1 (exp ,(wits `((w1 ,(pS V nil-set)))
				`(sylc xElL (Lsyl xEq1 (Lsyl xEq2 anr)) (Lsyl (yl_causeOwn ,V) (iand (sylc xElL (Lsyl xEq1 ,(sym 'anr)) ,(snd (fst (fst (at 2 1))))) (Lsyl ylEvAns ,(fst (snd (at 2 1)))))))))))))))
		# Each history of it is made of finitely many events
		(theorem F rbFinC ((a b set)) #"a = b -> (rbFin a <-> rbFin b)" (named '(!! exeqd z1 (aneq2d (Lsyl ioRC (bi1i mSetEq))))))
		(theorem F rbFin0 ((l set)) #"l = mz -> rbFin l" (named (put-as 'z1 nil-set `(iand anr (Lsyl ioR0 ,(to (up 1) 'anr))))))
		(theorem F rbFinS ((x l k set)) #"rbFin l /\ k = pr x l -> rbFin k"
			(named (uses '(z1) 'anl (ex '(z1) `(iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) (Lsyl (bi2i (!! ioAddAt e1)) ,(put-as 'e1 V `(mEqTrd ,(snd (up 2)) (Lsyl xEq1 ,(sym 'anr))))))))))))
		(def F local rbFins ((dummy y u l set)) class #"{y | E. u E. l (y = pr u l /\ rbFin l)}")
		(theorem F rbFinsAt ((y set) (bound u l set)) #"y ec. rbFins <-> E. u E. l (y = pr u l /\ rbFin l)"
			(named '(!! mBeta x1 (!! exeqd u (!! exeqd l (aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))))))
		(theorem F rbFinsI ((y u l set)) #"y = pr u l /\ rbFin l -> y ec. rbFins"
			(named `(Lsyl (bi2i (!! rbFinsAt u1 l1)) ,(put-as 'u1 V (put-as 'l1 V `(iand (mEqTrd ,(fst (up 2)) ,(sym (cong2 (at 2 1) (at 2 2)))) (mpbird (Lsyl rbFinC ,(at 2 2)) ,(snd (up 2)))))))))
		(theorem F rbFinsE ((y u l set)) #"y ec. rbFins /\ y = pr u l -> rbFin l"
			(named (uses '(u1 l1) '(Lsyl (bi1i (!! rbFinsAt u1 l1)) anl)
				`(mpbird (Lsyl rbFinC ,(snd (inj V V V V (tr2 (snd (up 1)) (fst 'anr))))) ,(snd 'anr)))))
		(theorem F rbFinsS ((Q R C class) (bound v w set)) #"(T. /\ v ec. rbFins) /\ iterEdge v w (yl_causeEdge Q R C) -> w ec. rbFins"
			(named (el '(Lsyl (bi1i (!! ylCauseEdgeAt u1 l1 e1 f1 t1)) anr) (el-ex '(u1 l1 e1) (leaf
				(let ((fin (λ (d) `(Lsyl rbFinsE (iand ,(snd (fst (up d))) ,(fst (at d 1)))))) (grown (λ (d) `(Lsyl rbFinsI (iand ,(car d) (Lsyl rbFinS (iand ,(cadr d) anr)))))))
					(split (snd 'anr)
						(split 'anr
							(wits `((k1 ,S2)) `(Lsyl rbFinsI (iand (mEqTrd ,(snd (at 2 1)) (Lsyl xEq1 ,(sym 'anr))) ,(fin 4))))
							(wits `((k1 ,S2) (m1 ,S2)) (grown (list `(mEqTrd ,(snd (at 3 1)) ,(sym (cong2 (at 3 2) 'anr))) (fin 5)))))
						(note `(Lsyl (!! eex f1 (!! eex t1 anr)) anr)
							(wits `((k1 ,S2)) (grown (list `(mEqTrd ,(at 2 1) (Lsyl xEq2 ,(sym 'anr))) (fin 4))))))))))))
		(theorem F rbFinCause ((Q R C class) (u l set)) (str "pr u l e. " Kc " -> rbFin l")
			(named (wits `((w1 ,(vars 2))) (uses '(z1) `(Lsyl (bi1i (!! ylCauseAt z1)) (Lsyl ylMem (iand anr anl)))
				`(Lsyl rbFinsE (iand
					(Lsyl (!! ioInd v1 w2 rbFinsS) (iand (iand (La1i tru) ,(wits `((n1 ,nil-set)) `(Lsyl rbFinsI (iand (mEqTrd ,(fst (at 2 1)) ,(sym (cong2 'anr 'anr))) (Lsyl rbFin0 anr))))) ,(snd 'anr)))
					,(at 2 1)))))))

		(def F yl_base ((K G D H class) (dummy l0 v u0 x w u l set)) wff
			#"A. l0 E. v E. u0 (pr v u0 e. K /\ A. x A. w A. u A. l (((x = pr u0 l0 /\ io_chain x D w) /\ w = pr u l) /\ l ec. H -> u ec. G))")
		(theorem F pub yl_baseAll ((K D H class) (bound l set)) #"pr mz mz e. K -> yl_base K {l | T.} D H"
			(named `(!! iald l0 ,(put-as 'v nil-set (put-as 'u0 nil-set `(iand (sylc xElL ,(sym (cong2 (at 2 1) (at 2 2))) ,(up 2))
				(!! iald x (!! iald w (!! iald u (!! iald l1 (exp (La1i (ax_mp tru (bi2i (!! mBeta l (La1i Lbiid))))))))))))))))
		(theorem F rbOwnsMz ((K Q R class)) #"yl_owns K Q R -> yl_owns K Q mz"
			(named `(!! iald u1 (!! iald l1 (!! iald e1 (exp (Lmpd (iand ,(fst 'anr) (Lsyl ylEvCall ,(snd 'anr))) ,(all-of '(u1 l1 e1) 'anl))))))))
		(theorem F rbUptoI ((G E H class) (a b set)) #"rbFrom G E H a b -> rbUpto G (rbOf E) H a b"
			(named `(!! iald q1 (!! iald l1 (exp (Lsyl (!! rbFromE q1 l1) (iand anl (iand (Lsyl (!! rbHasOf k1) ,(fst 'anr)) ,(snd 'anr)))))))))
		(define (rebase cong as)
			(named `(!! iald l0 ,(uses '(p1 a1) (all-of '(l0) 'Lid) (put-as 'p0 V (put-as 'a0 V
				`(iand (iand (sylc xElL ,(sym (cong2 (at 2 1) (at 2 2))) ,(fst (at 3 1))) (Lsyl rbRestartC1 (La1i tru)))
					(mpbird (Lsyl ,cong (iand ,(at 2 2) ,same)) ,(as (snd (at 3 1)))))))))))
		(theorem F rbBase1 ((Q R C G E H class) (bound l0 p0 a0 set)) (str "yl_base " Kc " G E H -> A. l0 E. p0 E. a0 ((pr p0 a0 e. " Kc " /\\ rbRestart Q R " Kc " p0 a0) /\\ rbUpto G (rbOf E) H a0 l0)")
			(rebase 'rbUptoC (λ (p) `(Lsyl rbUptoI ,p))))
		(theorem F rbBase2 ((Q R C G E H class) (bound l0 p0 a0 set)) (str "yl_base " Kc " G E H -> A. l0 E. p0 E. a0 ((pr p0 a0 e. " Kc " /\\ rbRestart Q R " Kc " p0 a0) /\\ rbFrom G E H a0 l0)")
			(rebase 'rbFromC (λ (p) p)))
		(theorem F pub yl_returnsBelow ((A B P2 N1 Q1 R1 C1 N X Q R C M Y O S G G2 H class) (bound b s c set)
				(names #"yl_names A B N X Q R M Y O S") (only #"A. b (yl_has B b -> E. s E. c pr b (pr s c) e. N)") (plain #"yl_plain P2")
				(own1 #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)") (own2 #"yl_ownEvents Q R O S")
				(does1 #"yl_does (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 C1)")
				(does2 #"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_cause Q R C)")
				(returns1 #"yl_returns (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 C1) G")
				(returns2 #"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_cause Q R C) G2")
				(base1 #"yl_base (yl_cause Q1 R1 C1) G (yl_causeEdge Q R C) H") (base2 #"yl_base (yl_cause Q R C) G2 yl_both H") (early #"yl_early H"))
			#"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 (yl_via C1 Q R C)) H"
			(named '(!! rbReturns l0 p0 a0 u0 v0 names only plain own2 does1 does2 (ylTellsCause own1 own2) returns1 returns2
				(ax_mp base1 (!! rbBase1 l0 p0 a0)) (ax_mp base2 (!! rbBase2 l0 p0 a0)) (rbGrowsC own2) (ax_mp yl_ownsCause rbOwnsMz)
				(!! ax_gen u0 (!! ax_gen v0 rbFinCause)) early)))
))
