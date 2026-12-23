# Silent runs of a machine until a set of states, and a simulation with such runs between the related states
(define-library (backend amd64-baseline proof sure)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(prefix (only (backend amd64-bootstrap proof sim refines) F) backend/amd64-bootstrap/proof/sim/refines:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/sure"))
		(import-unit F backend/amd64-bootstrap/proof/sim/refines:F)
		(define set-eq '(Lsyl (bi2i mSetEq)))
		(define (sets p) `(Lsyl (bi1i mSetEq) ,p))
		(define (split p l r) `(Lmpd ,p (eord (exp ,l) (exp ,r))))
		# a case of a disjunction whose E. takes X
		(define (case-ex x body) `(Lcom12 (!! eex ,x (Lcom12 (exp ,body)))))

		(def F abl_runs ((R class) (a c set) (dummy n set)) wff #"E. n foldVal a R n c")
		(def F abl_live ((S class) (c set) (dummy e d set)) wff #"~ run_ub S c /\ A. e A. d (pr c (pr e d) e. S -> e = mz)")
		(def F abl_quiet ((S X class) (dummy a c set)) class #"relationClass a c (~ a ec. X /\ pr a (pr mz c) e. S)")
		(def F abl_sure ((S X class) (a set) (dummy c set)) wff
			#"A. c (abl_runs (abl_quiet S X) a c -> c ec. X \/ abl_live S c)")

		(theorem F abl_elL ((A B C class)) #"A = B -> (A e. C <-> B e. C)" '(ibid xElL (Lsyl xElL (opsSym Lid))))
		(theorem F abl_quietAt ((S X class) (a c set)) #"iterEdge a c (abl_quiet S X) <-> ~ a ec. X /\ pr a (pr mz c) e. S"
			`(!! relationAt x y (exp (aneqd (noteqd (Lsyl xClel anl))
				(Lsyl abl_elL (sylc xPairEq (,@set-eq anl) (Lsyl xEq2 (,@set-eq anr))))))))
		(theorem F abl_runsC ((R class) (a b c set)) #"b = c -> (abl_runs R a b <-> abl_runs R a c)"
			`(!! exeqd n (Lsyl foldR ,(sets 'Lid))))
		(theorem F abl_runs0 ((R class) (a b set)) #"b = a -> abl_runs R a b"
			`(!! opsUse e (La1i emptySet) (Lsyl (!! iex e) (mpbird (Lsyl foldR ,(sets 'anl)) (Lsyl foldZero anr)))))
		(theorem F abl_snocB ((R class) (a set) (bound b c set)) #"abl_runs R a b /\ iterEdge b c R -> abl_runs R a c"
			`(!! opsUse n anl (!! opsUse m (La1i successorExists) (Lsyl (!! iex m)
				(Lmpd ,(snd (up 2)) (sylc foldSucc ,(at 2 1) ,(at 2 2)))))))
		(theorem F abl_snoc ((R class) (a b c set)) #"abl_runs R a b /\ iterEdge b c R -> abl_runs R a c"
			(let ((v (sets 'anlr)) (w (sets 'anr)))
				`(!! opsUse v (La1i xSetS) (!! opsUse w (La1i xSetS) (mpbid (Lsyl (!! exeqd n foldR) ,w)
					(Lsyl (!! abl_snocB v w) (iand (mpbird (Lsyl (!! exeqd n foldR) ,v) ,(fst (up 2)))
						(mpbird (Lsyl edgeL ,v) (mpbird (Lsyl edgeR ,w) ,(snd (up 2)))))))))))
		# What each step keeps a run keeps
		(theorem F abl_keep ((G wff) (R P class) (x y set) (bound v w set) (step #"(G /\ v ec. P) /\ iterEdge v w R -> w ec. P"))
			#"(G /\ x ec. P) /\ abl_runs R x y -> y ec. P"
			`(!! opsUse n anr (Lsyl (!! xReach v w step) (iand anll anr))))

		(def F local abl_from ((R class) (a set) (dummy v set)) class #"{v | abl_runs R a v}")
		(theorem F abl_fromAt ((R class) (a b set)) #"b ec. abl_from R a <-> abl_runs R a b" `(!! mBeta x (Lsyl abl_runsC (bi2i mSetEq))))
		(theorem F abl_runsTrans ((R class) (a b c set)) #"abl_runs R a b /\ abl_runs R b c -> abl_runs R a c"
			`(Lsyl (bi1i abl_fromAt) (Lsyl (!! abl_keep v w (Lsyl (bi2i abl_fromAt) (Lsyl abl_snoc (iand (Lsyl (bi1i abl_fromAt) anlr) anr))))
				(iand (iand (La1i tru) (Lsyl (bi2i abl_fromAt) anl)) anr))))
		# The 1st step of a run
		(def F local abl_heads ((R class) (a set) (dummy v d set)) class #"{v | v = a \/ E. d (iterEdge a d R /\ abl_runs R d v)}")
		(theorem F abl_headsAt ((R class) (a b set) (bound d set))
			#"b ec. abl_heads R a <-> b = a \/ E. d (iterEdge a d R /\ abl_runs R d b)"
			`(!! mBeta x (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (!! exeqd d (aneq2d (Lsyl abl_runsC (bi2i mSetEq)))))))
		(theorem F abl_headsGo ((R class) (a v w set) (bound d set))
			#"iterEdge v w R -> E. d (iterEdge a d R /\ abl_runs R d v) -> E. d (iterEdge a d R /\ abl_runs R d w)"
			'(!! eximd d (anim2d (exp (Lsyl abl_snoc (iand anr anl))))))
		(theorem F abl_headsStep ((G wff) (R class) (a v w set))
			#"(G /\ v ec. abl_heads R a) /\ iterEdge v w R -> w ec. abl_heads R a"
			`(Lsyl (bi2i (!! abl_headsAt d)) (Lmpd (Lsyl (bi1i (!! abl_headsAt d)) anlr) (eord
				(exp (orrd (!! xPut d xSetS (iand
					(mpbird (Lsyl edgeR ,(sets 'anr)) (mpbid (Lsyl edgeL ,(sets 'anlr)) ,(pth 'anl 'anl 'anr)))
					(Lsyl abl_runs0 (opsSym anr))))))
				(syl6 orr (Lsyl (!! abl_headsGo d) anr))))))
		(theorem F abl_head ((R class) (a b set) (bound d set))
			#"abl_runs R a b -> b = a \/ E. d (iterEdge a d R /\ abl_runs R d b)"
			`(Lsyl (bi1i (!! abl_headsAt d)) (Lsyl (!! abl_keep v w abl_headsStep)
				(iand (iand (La1i tru) (Lsyl (bi2i (!! abl_headsAt d)) (orld (La1i mEqId)))) Lid))))

		(theorem F abl_liveC ((S class) (a c set)) #"c = a -> (abl_live S c <-> abl_live S a)"
			'(aneqd (noteqd abpS_ubCong) (!! aleqd e (!! aleqd d (imeqd (Lsyl abl_elL xEq1) (La1i Lbiid))))))
		(theorem F abl_liveE ((S class) (c e d set)) #"abl_live S c /\ pr c (pr e d) e. S -> e = mz"
			`(!! opsUse x (La1i xSetS) (!! opsUse y (La1i xSetS) (mEqTrd (opsSym ,(at 2 1))
				(Lmpd (sylc xElL (Lsyl xEq2 (opsSym (sylc xPairEq ,(at 2 1) ,(at 2 2)))) ,(snd (up 2)))
					(Lsyl (!! eal y) (Lsyl (!! eal x) ,(pth (up 2) 'anl 'anr))))))))
		(theorem F abl_sureE ((S X class) (a c set))
			#"abl_sure S X a /\ abl_runs (abl_quiet S X) a c -> c ec. X \/ abl_live S c"
			`(!! opsUse y (La1i xSetS) (mpbid (oreqd (Lsyl xClel ,(sets 'anr)) (Lsyl abl_liveC anr))
				(Lmpd (mpbird (Lsyl abl_runsC anr) anlr) (Lsyl (!! eal y) anll)))))
		(theorem F pub abl_sureNow ((S X class) (a set)) #"a ec. X -> abl_sure S X a"
			`(!! iald c (exp (Lmpd (Lsyl (!! abl_head d) anr) (eord
				(exp (orld (mpbird (Lsyl xClel ,(sets 'anr)) ,(pth 'anl 'anl))))
				,(case-ex 'd `(sylc absurd (Lsyl anl (Lsyl (bi1i abl_quietAt) ,(pth 'anr 'anl))) ,(pth 'anl 'anl))))))))
		(theorem F abl_here ((S X class) (a set)) #"abl_sure S X a -> a ec. X \/ abl_live S a"
			'(Lsyl abl_sureE (iand Lid (Lsyl abl_runs0 (La1i mEqId)))))
		(theorem F abl_liveI ((G wff) (S class) (a set) (bound p e d set) (hp #"G -> E. p pr a p e. S") (he #"G /\ pr a (pr e d) e. S -> e = mz"))
			#"G -> abl_live S a"
			'(iand (Lsyl (Lsyl (ax_mp anr con3) notnot1) hp) (!! iald e (!! iald d (exp he)))))
		(theorem F pub abl_sureStep ((G wff) (S X class) (a set) (bound p e d set) (hp #"G -> E. p pr a p e. S")
				(hd #"G /\ pr a (pr e d) e. S -> e = mz /\ abl_sure S X d"))
			#"G -> abl_sure S X a"
			`(!! iald c (exp (Lmpd (Lsyl (!! abl_head d) anr) (eord
				(exp (orrd (mpbird (Lsyl abl_liveC anr) (Lsyl (!! abl_liveI p e d hp (Lsyl anl hd)) ,(pth 'anl 'anl)))))
				,(case-ex 'd `(!! opsUse e (La1i (xSetN pZeroNat)) (Lsyl abl_sureE (iand
					(Lsyl anr (Lsyl hd (iand ,(pth 'anl 'anl 'anl)
						(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) (Lsyl anr (Lsyl (bi1i abl_quietAt) ,(pth 'anl 'anr 'anl)))))))
					,(pth 'anl 'anr 'anr))))))))))

		(def F local abl_via ((S X Y class) (a set) (dummy v d set)) class
			#"{v | abl_runs (abl_quiet S Y) a v \/ E. d (d ec. Y /\ abl_runs (abl_quiet S X) d v)}")
		(theorem F abl_viaAt ((S X Y class) (a b set) (bound d set))
			#"b ec. abl_via S X Y a <-> abl_runs (abl_quiet S Y) a b \/ E. d (d ec. Y /\ abl_runs (abl_quiet S X) d b)"
			`(!! mBeta x (oreqd (Lsyl abl_runsC (bi2i mSetEq)) (!! exeqd d (aneq2d (Lsyl abl_runsC (bi2i mSetEq)))))))
		(theorem F abl_viaGo ((R Y class) (v w set) (bound d set))
			#"iterEdge v w R -> E. d (d ec. Y /\ abl_runs R d v) -> E. d (d ec. Y /\ abl_runs R d w)"
			'(!! eximd d (anim2d (exp (Lsyl abl_snoc (iand anr anl))))))
		(theorem F abl_viaStep ((G wff) (S X Y class) (a v w set))
			#"(G /\ v ec. abl_via S X Y a) /\ iterEdge v w (abl_quiet S X) -> w ec. abl_via S X Y a"
			`(Lsyl (bi2i (!! abl_viaAt d)) (Lmpd (Lsyl (bi1i (!! abl_viaAt d)) anlr) (eord
				(exp (casesd
					(exp (orrd (!! xPut d xSetS (iand (mpbird (Lsyl xClel ,(sets 'anr)) ,(pth 'anl 'anr))
						(Lsyl abl_snoc (iand (Lsyl abl_runs0 (opsSym anr)) ,(pth 'anl 'anl 'anl 'anr)))))))
					(exp (orld (Lsyl abl_snoc (iand ,(pth 'anl 'anr) (Lsyl (bi2i abl_quietAt)
						(iand anr (Lsyl anr (Lsyl (bi1i abl_quietAt) ,(pth 'anl 'anl 'anr)))))))))))
				(syl6 orr (Lsyl (!! abl_viaGo d) anr))))))
		(theorem F pub abl_sureVia ((G wff) (S X Y class) (a set) (bound c set) (ha #"G -> abl_sure S Y a")
				(hc #"G /\ c ec. Y -> abl_sure S X c"))
			#"G -> abl_sure S X a"
			`(!! iald x (exp (Lmpd
				(Lsyl (bi1i (!! abl_viaAt c)) (Lsyl (!! abl_keep v w abl_viaStep) (iand (iand (La1i tru)
					(Lsyl (bi2i (!! abl_viaAt c)) (orld (Lsyl abl_runs0 (La1i mEqId))))) anr)))
				(eord
					(exp ,(split `(Lsyl abl_sureE (iand (Lsyl ha ,(pth 'anl 'anl)) anr))
						`(!! opsUse c (La1i xSetS) (Lsyl abl_sureE (iand
							(Lsyl hc (iand ,(pth 'anl 'anl 'anl 'anl) (mpbird (Lsyl xClel ,(sets 'anr)) anlr)))
							(Lsyl abl_runs0 (opsSym anr)))))
						'(orrd anr)))
					,(case-ex 'c `(Lsyl abl_sureE (iand (Lsyl hc (iand ,(pth 'anl 'anl) ,(pth 'anr 'anl))) ,(pth 'anr 'anr)))))))))

		# A step from a state where it is sure, and not there yet
		(theorem F abl_sureNext ((S X class) (a c e set))
			#"(abl_sure S X a /\ ~ a ec. X) /\ pr a (pr e c) e. S -> e = mz /\ abl_sure S X c"
			(let ((quiet `(Lsyl abl_liveE (iand ,(split '(Lsyl abl_here anll) `(sylc absurd ,(pth 'anl 'anl 'anr) anr) 'anr) anr))))
				`(iand ,quiet (!! iald x (exp (Lsyl abl_sureE (iand ,(pth 'anl 'anl 'anl) (Lsyl abl_runsTrans (iand
					(Lsyl abl_snoc (iand (Lsyl abl_runs0 (La1i mEqId)) (Lsyl (bi2i abl_quietAt)
						(iand ,(pth 'anl 'anl 'anr) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (Lsyl ,quiet anl))) ,(pth 'anl 'anr))))))
					anr)))))))))
		(theorem F abl_sureUb ((S X class) (a set)) #"abl_sure S X a /\ run_ub S a -> a ec. X"
			(with-dummies (e d) (split'(Lsyl abl_here anl) 'anr `(sylc absurd (Lsyl anl anr) ,(pth 'anl 'anr)))))

		(def F abl_to ((R class) (b set) (dummy a set)) class #"{a | pr a b e. R}")
		(theorem F abl_toAt ((R class) (a b set)) #"a ec. abl_to R b <-> pr a b e. R"
			'(!! mBeta x (Lsyl abl_elL (Lsyl xEq1 (bi2i mSetEq)))))
		(def F local abl_waits ((S R class) (dummy a b set)) class #"relationClass a b (abl_sure S (abl_to R b) a)")
		(theorem F abl_sureC ((S X class) (a c set)) #"c = a -> (abl_sure S X c <-> abl_sure S X a)"
			`(!! aleqd x (imeqd (!! exeqd n (Lsyl foldInit ,(sets 'Lid))) (La1i Lbiid))))
		(theorem F abl_move ((S R class) (a b x y set)) #"(x = a /\ y = b) /\ abl_sure S (abl_to R b) a -> abl_sure S (abl_to R y) x"
			`(!! abl_sureVia c (mpbird (Lsyl abl_sureC anll) anr)
				(Lsyl abl_sureNow (Lsyl (bi2i abl_toAt) (sylc xElL (Lsyl xEq2 (opsSym ,(pth 'anl 'anl 'anr))) (Lsyl (bi1i abl_toAt) anr))))))
		(theorem F abl_waitsE ((S R class) (a b set)) #"pr a b e. abl_waits S R -> abl_sure S (abl_to R b) a"
			`(Lsyl (!! eex x (!! eex y (Lsyl abl_move (iand (iand (opsSym ,(pth 'anl 'anl)) (opsSym ,(pth 'anl 'anr))) anr))))
				(!! xRelE x y xSetS xSetS)))
		(theorem F abl_waitsI ((S R class) (a b set)) #"abl_sure S (abl_to R b) a -> pr a b e. abl_waits S R"
			`(!! opsUse x (La1i xSetS) (!! opsUse y (La1i xSetS) (Lsyl (!! xRelI x y xSetS xSetS) (Lsyl (!! iex x) (Lsyl (!! iex y)
				(iand (iand anlr anr) (Lsyl abl_move (iand (iand anlr anr) anll)))))))))
		(theorem F pub abl_sureRefines ((G wff) (I1 S1 I2 S2 R class) (bound a b c d e set)
				(st #"G -> E. b b ec. I2 -> E. a a ec. I1")
				(hi #"G -> a ec. I1 -> E. b (b ec. I2 /\ abl_sure S1 (abl_to R b) a)")
				(hu #"G -> pr a b e. R -> run_ub S1 a -> run_ub S2 b")
				(hs #"G -> pr a b e. R -> pr a (pr e c) e. S1 -> e = mz /\ abl_sure S1 (abl_to R b) c \/ E. d (pr b (pr e d) e. S2 /\ abl_sure S1 (abl_to R d) c) \/ run_ub S2 b"))
			#"G -> refines (traces I1 S1) (traces I2 S2)"
			(let ((sure `(Lsyl abl_waitsE ,(pth 'anl 'anr))) (rel (λ (p) `(Lsyl (bi1i abl_toAt) ,p))))
				`(!! abp_simRefines a b c d e st
					(syl6 (!! eximi b (anim2 abl_waitsI)) hi)
					(exp (exp (Lmpd anr (sylc hu ,(pth 'anl 'anl) ,(rel `(Lsyl abl_sureUb (iand ,sure anr)))))))
					(exp (exp (casesd
						(exp (Lsyl (orim (orim (anim2 abl_waitsI) (!! eximi d (anim2 abl_waitsI))) Lid)
							(Lmpd anlr (sylc hs ,(pth 'anl 'anl 'anl) ,(rel 'anr)))))
						(exp (orld (orld (Lsyl (anim2 abl_waitsI) (Lsyl abl_sureNext (iand (iand (Lsyl ,sure anl) anr) anlr))))))))))))))
