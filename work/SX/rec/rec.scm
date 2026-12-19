# Generic recursion for exported SX functions: the graph of a step, its equation
(define-library (SX rec rec)
	(import (owl toplevel)
		(core file)
		(prefix (only (R3.1.1 stage R2.2-zf.1b core pair) F) R3.1.1/stage/R2.2-zf.1b/core/pair:))
	(export F)
	(begin
		(define F (unit "SX/rec/rec"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/core/pair:F)
		# The value of relation `R` at `A`: the union of every `y` with `(A, y)` in `R`
		(def F rec_app ((R A class) (dummy a y w set)) class #"{w | E. a E. y ((a = A /\ iterEdge a y R) /\ w es. y)}")
		(theorem F rec_appAt ((R A class) (w set) (bound u v set))
			#"w ec. rec_app R A <-> E. u E. v ((u = A /\ iterEdge u v R) /\ w es. v)"
			'(!! mBeta x @ !! exeqd u @ !! exeqd v @ aneq2d elemEq))
		(theorem F rec_appEqR ((R S A class)) #"R = S -> rec_app R A = rec_app S A"
			'(!! mAbsCond w @ !! exeqd u @ !! exeqd y @ aneq1d @ aneq2d seq_edgeCong))
		(theorem F rec_appEqA ((R A B class)) #"A = B -> rec_app R A = rec_app R B"
			'(!! mAbsCond w @ !! exeqd u @ !! exeqd y @ aneq1d @ aneq1d Teqeq2))
		(theorem F rec_appCong ((R S class) (a set) (bound y set))
			#"A. y (iterEdge a y R <-> iterEdge a y S) -> rec_app R a = rec_app S a"
			(proof
				(at #"A. y (iterEdge a y R <-> iterEdge a y S) -> (iterEdge a v R <-> iterEdge a v S)"
					(! get y v _ _ (bi1d (bieqd edgeR edgeR))))
				(ue #"A. y (iterEdge a y R <-> iterEdge a y S) /\ u = a -> u =s a" (Lsyl (bi1i mSetEq) anr))
				(step #"A. y (iterEdge a y R <-> iterEdge a y S) /\ u = a -> (iterEdge u v R <-> iterEdge u v S)"
					(bitr4d (bitrd (Lsyl edgeL ue) (Lsyl at anl)) (Lsyl edgeL ue)))
				(!! mAbsCond w @ !! exeqd u @ !! exeqd v @ aneq1d @ aneq2da step)))
		# A value that is the only one is the value
		(theorem F rec_appVal ((R class) (a y set) (bound v set))
			#"iterEdge a y R -> A. v (iterEdge a v R -> v =s y) -> rec_app R a = y"
			(proof
				(at #"A. v (iterEdge a v R -> v =s y) -> iterEdge a t R -> t =s y"
					(! get v t _ _ (bi1d (imeqd edgeR eqeq1))))
				(one #"(iterEdge a y R /\ A. v (iterEdge a v R -> v =s y)) /\ ((u = a /\ iterEdge u t R) /\ w es. t) -> w es. y"
					(mpbid (Lsyl elemEq2 (Lmpd (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) (Lsyl anll anr))) (Lsyl anlr anr))
						(Lsyl at anlr))) (Lsyl anr anr)))
				(back #"iterEdge a y R /\ w es. y -> E. u E. t ((u = a /\ iterEdge u t R) /\ w es. t)"
					(! put u a _ _ (exp (! put t y _ _ (exp (iand
						(iand (Lsyl (bi2i mSetEq) anrl) (mpbird (bitrd (Lsyl edgeR anl) (Lsyl edgeL anrl)) (Lsyl anl (Lsyl anr anr))))
						(mpbird (Lsyl elemEq2 anl) (Lsyl anr (Lsyl anr anr)))))))))
				(both #"iterEdge a y R /\ A. v (iterEdge a v R -> v =s y) -> (w ec. rec_app R a <-> w ec. y)"
					(syl5bb rec_appAt (syl6bbr mMember (ibid (!! opsElim u (!! opsElim t (exp one))) (exp (Lsyl back (iand anll anr)))))))
				(exp (!! iald w both))))

		# --Induction on a measure in the naturals
		(theorem F rec_hba ((bound x set) (a (wff x))) #"A. x a -> A. x A. x a"
			(proof
				(s1 #"A. x a -> ~ A. x ~ A. x a" (Lcon2 (!! eal x)))
				(s2 #"~ A. x ~ A. x a -> A. x a" (Lcon1 ax_10))
				(s3 #"~ A. x ~ A. x a -> A. x ~ A. x ~ A. x a" ax_10)
				(Lsyl (!! alimi x s2) (Lsyl s3 s1))))
		(theorem F rec_alimd ((bound x set) (G wff) (a b (wff x)) (h #"G -> A. x a -> b")) #"G -> A. x a -> A. x b"
			'(syl5 rec_hba (Lsyl alim (!! iald x h))))
		(theorem F rec_ecEq ((a b set) (A class)) #"a =s b -> (a ec. A <-> b ec. A)"
			'(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F rec_ltNat ((A B class)) #"pNat A -> paLT A B -> pNat B"
			'(!! opsElim d @ exp @ mpbid (Lsyl bNatCong (Lsyl anr anr))
				(sylc pAddNat (Lsyl pSuccNat anl) (Lsyl bNatCv (Lsyl anl anr)))))
		(theorem F rec_ltS ((A B class)) #"pNat A -> pNat B -> paLT A (ms B) -> paLT A B \/ A = B"
			'(exp @ exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
				(exp @ orrd @ mpbid (sylc pPeano2 an3l anllr) anr) (exp @ orld @ ordSuccDown an3l anllr anr)))
		(theorem F rec_indQ ((bound x z n m set) (A P class) (M (class x)) (Mz (class z)) (L (wff z x))
				(hW #"L -> pNat Mz /\ paLT Mz M") (hM #"x =s z -> M = Mz") (h #"A. z (L -> z ec. P) -> x ec. P"))
			#"pNat A -> A. x (pNat M -> paLT M A -> x ec. P)"
			(proof
				(qz #"A. x (pNat M -> paLT M m -> x ec. P) -> pNat Mz -> paLT Mz m -> z ec. P"
					(! get x z _ _ (bi1d (imeqd (Lsyl bNatCong hM) (imeqd (Lsyl word_ltCongL hM) rec_ecEq)))))
				(sub #"(A. x (pNat M -> paLT M m -> x ec. P) /\ M = m) /\ L -> z ec. P"
					(Lmpd (mpbid (Lsyl ordLtCongR (Lsyl anr anl)) (Lsyl anr (Lsyl hW anr)))
						(Lmpd (Lsyl anl (Lsyl hW anr)) (Lsyl qz (Lsyl anl anl)))))
				(eqc #"A. x (pNat M -> paLT M m -> x ec. P) /\ M = m -> x ec. P" (Lsyl h (!! iald z (exp sub))))
				(k #"((pNat m /\ A. x (pNat M -> paLT M m -> x ec. P)) /\ pNat M) /\ paLT M (ms m) -> x ec. P"
					(Lmpd (Lmpd anr (sylc rec_ltS anlr (Lsyl anll anl))) (eord
						(exp (Lmpd anr (Lmpd (Lsyl anlr anl) (Lsyl (!! eal x) (Lsyl anlr (Lsyl anl anl))))))
						(exp (Lsyl eqc (iand (Lsyl anlr (Lsyl anl anl)) anr))))))
				(s #"pNat m -> A. x (pNat M -> paLT M m -> x ec. P) -> A. x (pNat M -> paLT M (ms m) -> x ec. P)"
					(!! rec_alimd x (exp (exp (exp k)))))
				(b #"A. x (pNat M -> paLT M mz -> x ec. P)" (!! ax_gen x (Lsyl absurd ordZeroLeast)))
				(!! interpInd n m (!! aleqd x @ imeq2d @ imeq1d ordLtCongR) (!! aleqd x @ imeq2d @ imeq1d ordLtCongR)
					(!! aleqd x @ imeq2d @ imeq1d ordLtCongR) (!! aleqd x @ imeq2d @ imeq1d ordLtCongR) b s)))
		# Induction on `L` from a natural measure `M` that `L` decreases
		(theorem F pub rec_ind ((bound x z set) (P class) (M (class x)) (Mz (class z)) (L (wff z x))
				(hW #"L -> pNat Mz /\ paLT Mz M") (hM #"x =s z -> M = Mz") (h #"A. z (L -> z ec. P) -> x ec. P"))
			#"x ec. P"
			(proof
				(chi #"pNat w -> pNat M -> paLT M w -> x ec. P" (Lsyl (!! eal x) (!! rec_indQ x z n m hW hM h)))
				(yes #"pNat M -> x ec. P"
					(!! opsUseNat w pSuccNat (Lmpd (mpbird (Lsyl ordLtCongR (Lsyl anrr Lid)) (Lsyl ordLtSuccSelf anl))
						(Lmpd anl (Lsyl chi (Lsyl bNatCv anrl))))))
				(none #"~ pNat M /\ L -> z ec. P"
					(sylc absurd anl (sylc rec_ltNat (Lsyl anl (Lsyl hW anr)) (Lsyl anr (Lsyl hW anr)))))
				(cases yes (Lsyl h (!! iald z (exp none))))))

		# --The graph of a step `T` over the call relation `L`
		# `r` is an attempt: every pair `(x, y)` in it has `y` the step at `(r, x)`, and `r` holds a pair at each call of `x`
		(def F rec_ok ((T L class) (r set) (dummy x y z w set)) wff
			#"A. x A. y (iterEdge x y r -> y = rec_app T (ws_pr r x) /\ A. z (iterEdge z x L -> E. w iterEdge z w r))")
		# The union of the attempts
		(def F rec_G ((T L class) (dummy r p set)) class #"{p | E. r (rec_ok T L r /\ p es. r)}")
		# The step sees an attempt only at the calls
		(def F rec_loc ((T L class) (dummy r s x z set)) wff
			#"A. r A. s A. x (A. z (iterEdge z x L -> rec_app r z = rec_app s z) -> rec_app T (ws_pr r x) = rec_app T (ws_pr s x))")
		# The step gives sets
		(def F rec_sets ((T class) (dummy r x y set)) wff #"A. r A. x E. y y = rec_app T (ws_pr r x)")
		# The calls of each `x` form a set
		(def F rec_small ((L class) (dummy x s z set)) wff #"A. x E. s A. z (z es. s <-> iterEdge z x L)")
		# Each call decreases the natural measure `N`
		(def F rec_dec ((L N class) (dummy x z set)) wff
			#"A. x A. z (iterEdge z x L -> pNat (rec_app N z) /\ paLT (rec_app N z) (rec_app N x))")
		(def F rec_core ((T L class)) wff #"rec_loc T L /\ rec_sets T /\ rec_small L")
		# `P` is closed under `L` and induction along `L` holds for it
		(def F rec_cl ((L P class) (dummy x z set)) wff #"A. x (A. z (iterEdge z x L -> z ec. P) -> x ec. P)")
		(def F rec_wf ((L P class) (dummy x set)) wff #"rec_cl L P -> A. x x ec. P")

		(def F local rec_PN ((L N P class) (dummy x set)) class #"{x | rec_dec L N /\ rec_cl L P -> x ec. P}")
		(theorem F rec_PNAt ((L N P class) (b set)) #"b ec. rec_PN L N P <-> (rec_dec L N /\ rec_cl L P -> b ec. P)"
			'(!! mBeta x @ imeq2d rec_ecEq))
		(theorem F rec_wfNat ((L N P class) (bound x z set)) #"rec_dec L N -> rec_wf L P"
			(proof
				(h #"rec_dec L N /\ rec_cl L P -> ((rec_dec L N /\ rec_cl L P) /\ iterEdge z x L -> z ec. rec_PN L N P) -> iterEdge z x L -> z ec. P"
					(exp (exp (Lmpd anll (Lsyl (bi1i rec_PNAt) (Lmpd (iand anll anr) anlr))))))
				(st #"A. z ((rec_dec L N /\ rec_cl L P) /\ iterEdge z x L -> z ec. rec_PN L N P) -> rec_dec L N /\ rec_cl L P -> x ec. P"
					(Lcom12 (exp (Lmpd (imp (!! alimd z h)) (Lsyl (Lsyl (!! eal x) anr) anl)))))
				(at #"x ec. rec_PN L N P"
					(!! rec_ind x z (Lmpd anr (Lsyl (!! eal z) (Lsyl (!! eal x) anll))) (Lsyl rec_appEqA (bi2i mSetEq))
						(Lsyl (bi2i rec_PNAt) st)))
				(exp (!! iald x (bi1i rec_PNAt at)))))

		(theorem F rec_okE ((T L class) (bound r a y z w set))
			#"rec_ok T L r -> iterEdge a y r -> y = rec_app T (ws_pr r a) /\ A. z (iterEdge z a L -> E. w iterEdge z w r)"
			'(Lsyl (!! eal y) (!! eal a)))
		(theorem F rec_okCong ((T L class) (r s set)) #"r =s s -> (rec_ok T L r <-> rec_ok T L s)"
			'(!! aleqd x @ !! aleqd y @ imeqd (Lsyl seq_edgeCong (bi2i mSetEq)) @ aneqd
				(Lsyl Teqeq2 @ Lsyl rec_appEqA @ sylc ws_prEq (bi2i mSetEq) (La1i mEqId))
				(!! aleqd z @ imeq2d @ !! exeqd w @ Lsyl seq_edgeCong (bi2i mSetEq))))

		# --Two attempts agree
		(def F rec_uq ((T L class) (a set) (dummy r s y v set)) wff
			#"A. r A. s (rec_ok T L r -> rec_ok T L s -> A. y A. v (iterEdge a y r -> iterEdge a v s -> y =s v))")
		(def F rec_PU ((T L class) (dummy a set)) class #"{a | rec_core T L -> rec_uq T L a}")
		(theorem F rec_uqCong ((T L class) (a b set)) #"a =s b -> (rec_uq T L a <-> rec_uq T L b)"
			'(!! aleqd r @ !! aleqd s @ imeq2d @ imeq2d @ !! aleqd y @ !! aleqd v @ imeqd edgeL @ imeq1d edgeL))
		(theorem F rec_PUAt ((T L class) (b set)) #"b ec. rec_PU T L <-> (rec_core T L -> rec_uq T L b)"
			'(!! mBeta a @ imeq2d rec_uqCong))
		(theorem F rec_uqYV ((a y v set) (r s set) (bound y1 v1 set))
			#"A. y1 A. v1 (iterEdge a y1 r -> iterEdge a v1 s -> y1 =s v1) -> iterEdge a y r -> iterEdge a v s -> y =s v"
			'(Lsyl (! get v1 v _ _ (bi1d @ imeq2d @ imeqd edgeR eqeq2))
				(! get y1 y _ _ (bi1d @ !! aleqd v1 @ imeqd edgeR @ imeq2d eqeq1))))
		(theorem F rec_uqE ((T L class) (a y v set) (bound r s y1 v1 set))
			#"rec_uq T L a -> rec_ok T L r -> rec_ok T L s -> iterEdge a y r -> iterEdge a v s -> y =s v"
			'(exp @ exp @ Lsyl (!! rec_uqYV y1 v1) @ imp @ imp @ Lsyl (!! eal s) (!! eal r)))
		(theorem F rec_uqFun ((T L class) (a y v set) (bound r s y1 v1 set))
			#"rec_uq T L a -> rec_ok T L r -> iterEdge a y r -> iterEdge a v r -> y =s v"
			(proof
				(rr #"rec_uq T L a -> rec_ok T L r -> rec_ok T L r -> A. y1 A. v1 (iterEdge a y1 r -> iterEdge a v1 r -> y1 =s v1)"
					(Lsyl (! get s r _ _ (bi1d (imeq2d (imeqd rec_okCong
						(!! aleqd y1 @ !! aleqd v1 @ imeq2d @ imeq1d @ Lsyl seq_edgeCong (bi2i mSetEq)))))) (!! eal r)))
				(syl6 (!! rec_uqYV y1 v1) (Lsyl Limidm rr))))
		(theorem F rec_uqAgree ((T L class) (bound z r s w1 w2 v set))
			#"rec_uq T L z -> rec_ok T L r -> rec_ok T L s -> iterEdge z w1 r -> iterEdge z w2 s -> rec_app r z = rec_app s z"
			(proof
				(f1 #"rec_uq T L z /\ rec_ok T L r /\ rec_ok T L s /\ iterEdge z w1 r /\ iterEdge z w2 s -> iterEdge z v r -> v =s w1"
					(Lmpd anlr (com23 (Lmpd an3lr (Lsyl (! rec_uqFun _ _ z v w1 r s1 y1 v1) an4l)))))
				(a1 #"rec_uq T L z /\ rec_ok T L r /\ rec_ok T L s /\ iterEdge z w1 r /\ iterEdge z w2 s -> rec_app r z = w1"
					(sylc rec_appVal anlr (!! iald v f1)))
				(f2 #"rec_uq T L z /\ rec_ok T L r /\ rec_ok T L s /\ iterEdge z w1 r /\ iterEdge z w2 s -> iterEdge z v s -> v =s w2"
					(Lmpd anr (com23 (Lmpd (Lsyl anlr anl) (Lsyl (! rec_uqFun _ _ z v w2 s s1 y1 v1) an4l)))))
				(a2 #"rec_uq T L z /\ rec_ok T L r /\ rec_ok T L s /\ iterEdge z w1 r /\ iterEdge z w2 s -> rec_app s z = w2"
					(sylc rec_appVal anr (!! iald v f2)))
				(e12 #"rec_uq T L z /\ rec_ok T L r /\ rec_ok T L s /\ iterEdge z w1 r /\ iterEdge z w2 s -> w1 =s w2"
					(Lmpd anr (Lmpd anlr (Lmpd (Lsyl anlr anl) (Lmpd an3lr (Lsyl (! rec_uqE _ _ z w1 w2 r s y1 v1) an4l))))))
				(exp (exp (exp (exp (mEqTrd a1 (mEqTrd (Lsyl (bi2i mSetEq) e12) (opsSym a2)))))))))
		(theorem F rec_uqStep ((T L class) (bound x z r s y v q w1 w2 set))
			#"A. z (iterEdge z x L -> z ec. rec_PU T L) -> x ec. rec_PU T L"
			(proof
				(ur #"(((((A. z (iterEdge z x L -> z ec. rec_PU T L)) /\ rec_core T L) /\ rec_ok T L r) /\ rec_ok T L s) /\ iterEdge x y r) /\ iterEdge x v s -> y = rec_app T (ws_pr r x) /\ A. q (iterEdge q x L -> E. w1 iterEdge q w1 r)"
					(sylc (!! rec_okE r x y q w1) an3lr anlr))
				(us #"(((((A. z (iterEdge z x L -> z ec. rec_PU T L)) /\ rec_core T L) /\ rec_ok T L r) /\ rec_ok T L s) /\ iterEdge x y r) /\ iterEdge x v s -> v = rec_app T (ws_pr s x) /\ A. q (iterEdge q x L -> E. w2 iterEdge q w2 s)"
					(sylc (!! rec_okE s x v q w2) (Lsyl anlr anl) anr))
				(ihq #"A. z (iterEdge z x L -> z ec. rec_PU T L) -> iterEdge q x L -> q ec. rec_PU T L"
					(! get z q _ _ (bi1d (imeqd edgeL rec_ecEq))))
				(uqq #"((((((A. z (iterEdge z x L -> z ec. rec_PU T L)) /\ rec_core T L) /\ rec_ok T L r) /\ rec_ok T L s) /\ iterEdge x y r) /\ iterEdge x v s) /\ iterEdge q x L -> rec_uq T L q"
					(Lmpd (Lsyl (Lsyl anr an4l) anl) (Lsyl (bi1i rec_PUAt)
						(Lmpd anr (Lsyl ihq (Lsyl (Lsyl anl an4l) anl))))))
				(agq #"((((((A. z (iterEdge z x L -> z ec. rec_PU T L)) /\ rec_core T L) /\ rec_ok T L r) /\ rec_ok T L s) /\ iterEdge x y r) /\ iterEdge x v s) /\ iterEdge q x L -> rec_app r q = rec_app s q"
					(Lmpd (Lmpd anr (Lsyl (!! eal q) (Lsyl anr (Lsyl us anl))))
						(Lmpd (Lmpd anr (Lsyl (!! eal q) (Lsyl anr (Lsyl ur anl))))
							(!! opsElim w1 (exp (!! opsElim w2 (imp
								(Lmpd (Lsyl (Lsyl anlr anl) anl) (Lmpd (Lsyl an3lr anl) (Lsyl (!! rec_uqAgree q r s w1 w2 v) uqq))))))))))
				(lc #"(((((A. z (iterEdge z x L -> z ec. rec_PU T L)) /\ rec_core T L) /\ rec_ok T L r) /\ rec_ok T L s) /\ iterEdge x y r) /\ iterEdge x v s -> rec_app T (ws_pr r x) = rec_app T (ws_pr s x)"
					(Lmpd (!! iald q (exp agq)) (Lsyl (!! eal x) (Lsyl (!! eal s) (Lsyl (!! eal r) (Lsyl anll (Lsyl anr an4l)))))))
				(fin #"(((((A. z (iterEdge z x L -> z ec. rec_PU T L)) /\ rec_core T L) /\ rec_ok T L r) /\ rec_ok T L s) /\ iterEdge x y r) /\ iterEdge x v s -> y =s v"
					(Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anl ur) (mEqTrd lc (opsSym (Lsyl anl us))))))
				(Lsyl (bi2i rec_PUAt) (exp (!! iald r @ !! iald s @ exp @ exp @ !! iald y @ !! iald v @ exp @ exp fin)))))
		(def F rec_un ((T L class)) wff #"rec_wf L (rec_PU T L) /\ rec_core T L")
		(theorem F rec_uqAt ((T L class) (a set) (bound x z r s y v q w1 w2 set)) #"rec_wf L (rec_PU T L) -> a ec. rec_PU T L"
			'(Lsyl (! get x a _ _ (bi1d rec_ecEq)) (mpi (!! ax_gen x (!! rec_uqStep x z r s y v q w1 w2)) Lid)))
		(theorem F rec_uq1 ((T L class) (a set) (bound x z r s y v q w1 w2 set)) #"rec_un T L -> rec_uq T L a"
			'(Lmpd anr (Lsyl (bi1i rec_PUAt) (Lsyl (!! rec_uqAt x z r s y v q w1 w2) anl))))
		(theorem F rec_uniq ((T L class) (x y v set) (bound r s set))
			#"rec_un T L -> rec_ok T L r -> rec_ok T L s -> iterEdge x y r -> iterEdge x v s -> y =s v"
			'(Lsyl (!! rec_uqE r s y1 v1) (!! rec_uq1 x1 z1 r1 s1 y2 v2 q1 w1 w2)))
		(theorem F rec_uniq1 ((T L class) (x y v set) (bound r set))
			#"rec_un T L -> rec_ok T L r -> iterEdge x y r -> iterEdge x v r -> y =s v"
			'(Lsyl (!! rec_uqFun r s1 y1 v1) (!! rec_uq1 x1 z1 r1 s2 y2 v2 q1 w1 w2)))

		# --The graph is functional and holds the attempts
		(theorem F rec_GAt ((T L class) (q set) (bound r set)) #"q ec. rec_G T L <-> E. r (rec_ok T L r /\ q es. r)"
			'(!! mBeta p @ !! exeqd r @ aneq2d elemEq))
		(theorem F rec_GI ((T L class) (a b set) (bound r p set)) #"rec_ok T L r -> iterEdge a b r -> iterEdge a b (rec_G T L)"
			'(!! eximd p @ anim2d @ exp @ Lsyl (bi2i rec_GAt) @ Lsyl (!! iex r) @ iand anl @ Lsyl (bi1i mMember) anr))
		(theorem F rec_GE ((T L class) (a b set) (bound r p set)) #"iterEdge a b (rec_G T L) -> E. r (rec_ok T L r /\ iterEdge a b r)"
			'(!! eex p @ Lsyl (imp @ !! eximd r @ exp @ iand anrl @ Lsyl (!! iex p) @ iand anl @ Lsyl (bi2i mMember) anrr)
				(anim2 (bi1i rec_GAt))))
		(theorem F rec_GFun ((T L class) (a b c set) (bound r s p set))
			#"rec_un T L -> iterEdge a b (rec_G T L) -> iterEdge a c (rec_G T L) -> b =s c"
			'(exp @ exp @ Lmpd (Lsyl (!! rec_GE r p) anlr) @ !! opsElim r @ exp @ Lmpd (Lsyl (!! rec_GE s p) (Lsyl anr anl)) @
				!! opsElim s @ exp @ Lmpd anrr @ Lmpd (Lsyl anr anlr) @ Lmpd anrl @ Lmpd (Lsyl anl anlr) @
					Lsyl (!! rec_uniq r s) an4l))
		(theorem F rec_GApp ((T L class) (a b set) (bound c r s p set)) #"rec_un T L -> iterEdge a b (rec_G T L) -> rec_app (rec_G T L) a = b"
			'(exp @ sylc rec_appVal anr @ !! iald c @ exp @ Lsyl eqcom @ Lmpd anr @ Lmpd anlr @ Lsyl (!! rec_GFun r s p) anll))
		(theorem F rec_okApp ((T L class) (a b set) (bound r c set)) #"rec_un T L -> rec_ok T L r -> iterEdge a b r -> rec_app r a = b"
			'(exp @ exp @ sylc rec_appVal anr @ !! iald c @ exp @ Lmpd anlr @ Lmpd anr @ Lmpd (Lsyl anr anll) @
				Lsyl (!! rec_uniq1 r) an3l))

		# --The least attempt holding `z`: the meet of the attempts holding it
		(def F local rec_K ((T L class) (z set) (dummy r w p set)) class #"{p | A. r (rec_ok T L r -> E. w iterEdge z w r -> p es. r)}")
		(theorem F rec_KAt ((T L class) (z q set) (bound r w set))
			#"q ec. rec_K T L z <-> A. r (rec_ok T L r -> E. w iterEdge z w r -> q es. r)"
			'(!! mBeta p @ !! aleqd r @ imeq2d @ imeq2d elemEq))
		(theorem F rec_KSub ((T L class) (z set) (bound r w p set)) #"rec_ok T L r -> iterEdge z w r -> p ec. rec_K T L z -> p es. r"
			'(exp @ exp @ Lmpd (Lsyl (!! iex w) anlr) @ Lmpd anll @ Lsyl (!! eal r) @ Lsyl (bi1i rec_KAt) anr))
		(theorem F rec_KEdge ((T L class) (z set) (bound r w a b p set))
			#"rec_ok T L r -> iterEdge z w r -> iterEdge a b (rec_K T L z) -> iterEdge a b r"
			'(exp @ !! eximd p @ anim2d @ exp @ Lsyl (bi2i mMember) @ Lmpd anr @ Lmpd anlr @ Lsyl (!! rec_KSub r w p) anll))
		(theorem F rec_KSet ((T L class) (z set) (bound r w p k set))
			#"rec_ok T L r -> iterEdge z w r -> E. k A. p (p es. k <-> p ec. rec_K T L z)"
			'(exp @ mpi (! separate r k p #"p ec. rec_K T L z") @ !! eximd k @ !! alimd p @
				Lsyl (Lcom12 bitr) @ Lsyl bian1a @ imp @ !! rec_KSub r w p))
		(theorem F rec_KG ((T L class) (z set) (bound r w p set)) #"rec_ok T L r -> iterEdge z w r -> p ec. rec_K T L z -> p ec. rec_G T L"
			'(exp @ exp @ Lsyl (bi2i rec_GAt) @ Lsyl (!! iex r) @ iand anll @ Lmpd anr @ Lmpd anlr @ Lsyl (!! rec_KSub r w p) anll))
		# A pair at `c` of an attempt `r` is in the meet once every attempt holding `z` holds a pair at `c`
		(theorem F rec_KIn ((T L class) (z c u set) (bound r s v u2 p q set))
			#"rec_un T L -> rec_ok T L r -> iterEdge c u r -> A. s (rec_ok T L s -> E. v iterEdge z v s -> E. u2 iterEdge c u2 s) -> iterEdge c u (rec_K T L z)"
			(proof
				(wv #"((((rec_un T L /\ rec_ok T L r) /\ iterEdge c u r) /\ (zOp c u p /\ p ec. r)) /\ rec_ok T L s) /\ iterEdge c u2 s -> u =s u2"
					(Lmpd anr (Lmpd (Lsyl anlr anll) (Lmpd anlr (Lmpd (Lsyl (Lsyl anr anll) anll)
						(Lsyl (!! rec_uniq r s) (Lsyl an3l anll)))))))
				(ps #"((((rec_un T L /\ rec_ok T L r) /\ iterEdge c u r) /\ (zOp c u p /\ p ec. r)) /\ rec_ok T L s) /\ iterEdge c u2 s -> p es. s"
					(Lmpd (mpbird (Lsyl edgeR wv) anr) (!! opsElim q (exp
						(sylc memberFlip (sylc opUnique (Lsyl (Lsyl anl (Lsyl anr anll)) anl) anrl) (Lsyl (bi1i mMember) anrr))))))
				(hh #"((rec_un T L /\ rec_ok T L r) /\ iterEdge c u r) /\ (zOp c u p /\ p ec. r) -> A. s (rec_ok T L s -> E. v iterEdge z v s -> E. u2 iterEdge c u2 s) -> rec_ok T L s -> E. v iterEdge z v s -> p es. s"
					(exp (exp (exp (Lmpd (Lmpd anr (Lmpd anlr (Lsyl (!! eal s) (Lsyl anr anll))))
						(Lsyl (!! opsElim u2 (exp ps)) (iand (Lsyl anl anll) anlr)))))))
				(hm #"((rec_un T L /\ rec_ok T L r) /\ iterEdge c u r) /\ A. s (rec_ok T L s -> E. v iterEdge z v s -> E. u2 iterEdge c u2 s) -> (zOp c u p /\ p ec. r) -> (zOp c u p /\ p ec. rec_K T L z)"
					(exp (iand (Lsyl anl anr) (Lsyl (bi2i rec_KAt) (Lmpd (Lsyl anr anl) (Lsyl (!! rec_alimd s hh) (iand (Lsyl anl anl) anr)))))))
				(exp (exp (exp (Lmpd anlr (!! eximd p hm)))))))
		(theorem F rec_KHas ((T L class) (z set) (bound r w s v u2 p q set)) #"rec_un T L -> rec_ok T L r -> iterEdge z w r -> iterEdge z w (rec_K T L z)"
			'(exp @ exp @ Lmpd (La1i @ !! ax_gen s @ La1i @ !! eex v @ ! put u2 v _ _ @ bi2d edgeR) @ Lmpd anr @ Lmpd anlr @
				Lsyl (!! rec_KIn r s v u2 p q) anll))
		(theorem F rec_KCl ((T L class) (z set) (bound r w a b c u s v u2 p q set))
			#"rec_un T L -> rec_ok T L r -> iterEdge z w r -> iterEdge a b (rec_K T L z) -> iterEdge c a L -> E. u iterEdge c u (rec_K T L z)"
			(proof
				(eab #"(((rec_un T L /\ rec_ok T L r) /\ iterEdge z w r) /\ iterEdge a b (rec_K T L z)) /\ iterEdge c a L -> iterEdge a b r"
					(Lmpd anlr (Lmpd (Lsyl anr anll) (Lsyl (!! rec_KEdge r w a b p) an3lr))))
				(ecu #"(((rec_un T L /\ rec_ok T L r) /\ iterEdge z w r) /\ iterEdge a b (rec_K T L z)) /\ iterEdge c a L -> E. u iterEdge c u r"
					(Lmpd anr (Lsyl (!! eal c) (Lsyl anr (Lmpd eab (Lsyl (!! rec_okE r a b c u) an3lr))))))
				(ce #"(((rec_un T L /\ rec_ok T L r) /\ iterEdge z w r) /\ iterEdge a b (rec_K T L z)) /\ iterEdge c a L -> rec_ok T L s -> E. v iterEdge z v s -> E. u2 iterEdge c u2 s"
					(exp (!! opsElim v (exp (Lmpd (Lsyl anr anll) (Lsyl (!! eal c) (Lsyl anr
						(Lmpd (Lmpd (Lsyl anlr anll) (Lmpd anr (Lsyl (!! rec_KEdge s v a b p) anlr))) (Lsyl (!! rec_okE s a b c u2) anlr)))))))))
				(h #"(((rec_un T L /\ rec_ok T L r) /\ iterEdge z w r) /\ iterEdge a b (rec_K T L z)) /\ iterEdge c a L -> iterEdge c u r -> iterEdge c u (rec_K T L z)"
					(exp (Lmpd (Lsyl (!! iald s ce) anl) (Lmpd anr (Lmpd (Lsyl an3lr anl) (Lsyl (!! rec_KIn r s v u2 p q) (Lsyl an4l anl)))))))
				(exp (exp (exp (exp (Lmpd ecu (!! eximd u h))))))))
		# --A part of the graph closed under the calls is an attempt
		(theorem F rec_edgeSub ((R S class) (a b set) (bound p set)) #"A. p (p ec. R -> p ec. S) -> iterEdge a b R -> iterEdge a b S"
			'(Lsyl (!! exim p) (!! alimi p anim2)))
		(theorem F rec_okAppG ((T L class) (z set) (bound r w c p r1 s1 set))
			#"rec_un T L -> rec_ok T L r -> E. w iterEdge z w r -> rec_app r z = rec_app (rec_G T L) z"
			'(exp @ !! opsElim w @ exp @ mEqTrd (Lmpd anr @ Lmpd anlr @ Lsyl (!! rec_okApp r c) anll)
				(opsSym @ Lmpd (Lmpd anr @ Lsyl (!! rec_GI r p) anlr) @ Lsyl (!! rec_GApp c r1 s1 p) anll)))
		(theorem F rec_subAppG ((T L class) (v z set) (bound w c p r s set))
			#"rec_un T L -> A. p (p ec. v -> p ec. rec_G T L) -> E. w iterEdge z w v -> rec_app v z = rec_app (rec_G T L) z"
			(proof
				(eG #"(rec_un T L /\ A. p (p ec. v -> p ec. rec_G T L)) /\ iterEdge z w v -> iterEdge z w (rec_G T L)"
					(Lmpd anr (Lsyl (!! rec_edgeSub p) anlr)))
				(fv #"(rec_un T L /\ A. p (p ec. v -> p ec. rec_G T L)) /\ iterEdge z w v -> A. c (iterEdge z c v -> c =s w)"
					(!! iald c (exp (Lmpd (Lsyl eG anl) (Lmpd (Lmpd anr (Lsyl (!! rec_edgeSub p) (Lsyl anlr anl)))
						(Lsyl (!! rec_GFun r s p) (Lsyl anll anl)))))))
				(exp (!! opsElim w (exp (mEqTrd (sylc rec_appVal anr fv) (opsSym (Lmpd eG (Lsyl (!! rec_GApp c r s p) anll)))))))))
		(theorem F rec_okSub ((T L class) (bound v x y z w r p c r1 s1 set))
			#"rec_un T L -> A. p (p ec. v -> p ec. rec_G T L) -> A. x A. y (iterEdge x y v -> A. z (iterEdge z x L -> E. w iterEdge z w v)) -> rec_ok T L v"
			(proof
				(hz #"((((rec_un T L /\ A. p (p ec. v -> p ec. rec_G T L)) /\ iterEdge x y v) /\ (rec_ok T L r /\ iterEdge x y r)) /\ A. z (iterEdge z x L -> E. w iterEdge z w v)) /\ iterEdge z x L -> rec_app r z = rec_app v z"
					(mEqTrd
						(Lmpd (Lmpd anr (Lsyl (!! eal z) (Lsyl anr (Lmpd (Lsyl anrr anll) (Lsyl (!! rec_okE r x y z w) (Lsyl anrl anll))))))
							(Lmpd (Lsyl anrl anll) (Lsyl (!! rec_okAppG r w c p r1 s1) (Lsyl an3l anll))))
						(opsSym (Lmpd (Lmpd anr (Lsyl (!! eal z) anlr))
							(Lmpd (Lsyl (Lsyl anr anll) anll) (Lsyl (!! rec_subAppG w c p r1 s1) (Lsyl an3l anll)))))))
				(agree #"((rec_un T L /\ A. p (p ec. v -> p ec. rec_G T L)) /\ iterEdge x y v) /\ (rec_ok T L r /\ iterEdge x y r) -> A. z (iterEdge z x L -> E. w iterEdge z w v) -> A. z (iterEdge z x L -> rec_app r z = rec_app v z)"
					(!! rec_alimd z (exp (exp hz))))
				(val #"((rec_un T L /\ A. p (p ec. v -> p ec. rec_G T L)) /\ iterEdge x y v) /\ A. z (iterEdge z x L -> E. w iterEdge z w v) -> (rec_ok T L r /\ iterEdge x y r) -> y = rec_app T (ws_pr v x)"
					(exp (mEqTrd (Lsyl anl (Lmpd anrr (Lsyl (!! rec_okE r x y z w) anrl)))
						(Lmpd (Lmpd (Lsyl anr anl) (Lsyl agree (iand (Lsyl anl anl) anr)))
							(Lsyl (!! eal x) (Lsyl (!! eal v) (Lsyl (!! eal r) (Lsyl anll (Lsyl anr (Lsyl an3l anl))))))))))
				(hy #"rec_un T L /\ A. p (p ec. v -> p ec. rec_G T L) -> A. y (iterEdge x y v -> A. z (iterEdge z x L -> E. w iterEdge z w v)) -> iterEdge x y v -> y = rec_app T (ws_pr v x) /\ A. z (iterEdge z x L -> E. w iterEdge z w v)"
					(exp (exp (iand
						(Lmpd (Lsyl (!! rec_GE r p) (Lmpd anr (Lsyl (!! rec_edgeSub p) (Lsyl anr anll))))
							(Lsyl (!! opsElim r val) (iand (iand anll anr) (Lmpd anr (Lsyl (!! eal y) anlr)))))
						(Lmpd anr (Lsyl (!! eal y) anlr))))))
				(hx #"rec_un T L /\ A. p (p ec. v -> p ec. rec_G T L) -> A. x A. y (iterEdge x y v -> A. z (iterEdge z x L -> E. w iterEdge z w v)) -> A. y (iterEdge x y v -> y = rec_app T (ws_pr v x) /\ A. z (iterEdge z x L -> E. w iterEdge z w v))"
					(exp (Lmpd (Lsyl (!! eal x) anr) (Lsyl (!! rec_alimd y hy) anl))))
				(exp (!! rec_alimd x hx))))

		# --The union of the least attempts at the points of a set
		(def F rec_has ((T L class) (a set) (dummy r w set)) wff #"E. r E. w (rec_ok T L r /\ iterEdge a w r)")
		(theorem F rec_hasCong ((T L class) (a b set) (bound r w set)) #"a =s b -> (rec_has T L a <-> rec_has T L b)"
			'(!! exeqd r @ !! exeqd w @ aneq2d edgeL))
		(theorem F rec_hasK ((T L class) (i set) (bound r w q B set)) #"rec_has T L i -> E. B A. q (q es. B <-> q ec. rec_K T L i)"
			'(!! eex r @ !! eex w @ imp @ !! rec_KSet r w q B))
		(def F local rec_V ((T L class) (S set) (dummy i p set)) class #"{p | E. i (i es. S /\ p ec. rec_K T L i)}")
		(theorem F rec_VAt ((T L class) (S q set) (bound i set)) #"q ec. rec_V T L S <-> E. i (i es. S /\ q ec. rec_K T L i)"
			'(!! mBeta p @ !! exeqd i @ aneq2d rec_ecEq))
		(theorem F rec_VK ((T L class) (S set) (bound i p set)) #"i es. S -> A. p (p ec. rec_K T L i -> p ec. rec_V T L S)"
			'(!! iald p @ exp @ Lsyl (bi2i rec_VAt) (!! iex i)))
		(theorem F rec_VSub ((T L class) (S set) (bound i p r w set))
			#"A. i (i es. S -> rec_has T L i) -> A. p (p ec. rec_V T L S -> p ec. rec_G T L)"
			'(!! iald p @ Lcom12 @ exp @ Lsyl (!! eex i @ Lmpd anlr @ Lsyl (!! eex r @ !! eex w @ imp @ !! rec_KG r w p) @ Lmpd anll anr)
				(Lsyl exanal (anim1 (bi1i rec_VAt)))))
		(theorem F rec_VClAt ((T L class) (S set) (bound i x y z w r w0 s v u2 p q set))
			#"rec_un T L -> i es. S -> iterEdge x y (rec_K T L i) -> iterEdge z x L -> rec_has T L i -> E. w iterEdge z w (rec_V T L S)"
			(proof
				(g #"((((rec_un T L /\ i es. S) /\ iterEdge x y (rec_K T L i)) /\ iterEdge z x L) /\ (rec_ok T L r /\ iterEdge i w0 r)) -> E. w iterEdge z w (rec_V T L S)"
					(Lmpd (Lmpd anlr (Lmpd (Lsyl anr anll) (Lmpd anrr (Lmpd anrl (Lsyl (!! rec_KCl r w0 x y z w s v u2 p q) an4l)))))
						(!! eximd w (Lsyl (!! rec_edgeSub p) (Lsyl (!! rec_VK i p) an3lr)))))
				(exp (exp (exp (!! opsElim r (!! opsElim w0 (exp g))))))))
		(theorem F rec_VCl ((T L class) (S set) (bound x y z w i p r w0 s v u2 p2 q2 set))
			#"rec_un T L -> A. i (i es. S -> rec_has T L i) -> A. x A. y (iterEdge x y (rec_V T L S) -> A. z (iterEdge z x L -> E. w iterEdge z w (rec_V T L S)))"
			(proof
				(b4 #"((rec_un T L /\ iterEdge z x L) /\ zOp x y p) /\ ((i es. S /\ p ec. rec_K T L i) /\ (i es. S -> rec_has T L i)) -> E. w iterEdge z w (rec_V T L S)"
					(Lmpd (Lmpd (Lsyl anll anr) (Lsyl anr anr))
						(Lmpd (Lsyl anlr anl) (Lmpd (Lsyl (!! iex p) (iand (Lsyl anr anl) (Lsyl anlr anr)))
							(Lmpd (Lsyl anll anr) (Lsyl (!! rec_VClAt i x y z w r w0 s v u2 p2 q2) (Lsyl anll anl)))))))
				(q3 #"(((rec_un T L /\ A. i (i es. S -> rec_has T L i)) /\ iterEdge x y (rec_V T L S)) /\ iterEdge z x L) /\ (zOp x y p /\ p ec. rec_V T L S) -> E. w iterEdge z w (rec_V T L S)"
					(Lmpd (Lsyl exanal (iand (Lsyl (bi1i rec_VAt) anrr) (Lsyl anr (Lsyl anl anll))))
						(Lsyl (!! opsElim i (exp b4)) (iand (iand (Lsyl anl (Lsyl anl anll)) anlr) anrl))))
				(exp (!! iald x (!! iald y (exp (!! iald z (exp (Lmpd (Lsyl anr anl) (!! opsElim p (exp q3)))))))))))
		(theorem F rec_KEq ((T L class) (a b q set) (bound r w set)) #"a =s b -> (q ec. rec_K T L a <-> q ec. rec_K T L b)"
			'(bitr4g rec_KAt rec_KAt (!! aleqd r @ imeq2d @ imeq1d @ !! exeqd w edgeL)))
		(theorem F rec_qAt ((k p set) (K class) (bound q set)) #"A. q (q es. k <-> q ec. K) -> (p es. k <-> p ec. K)"
			'(! get q p _ _ @ bi1d @ bieqd elemEq rec_ecEq))
		(theorem F rec_VSetU ((T L class) (S B U set) (bound i j k p q r w set))
			#"A. i (i es. S -> rec_has T L i) -> A. k (k es. B <-> E. j (j es. S /\ (j es. S /\ A. q (q es. k <-> q ec. rec_K T L j)))) -> A. p (E. k (p es. k /\ k es. B) -> p es. U) -> A. p (p ec. rec_V T L S -> p es. U)"
			(proof
				(hk #"(i es. S /\ p ec. rec_K T L i) /\ (i es. S -> rec_has T L i) -> A. q (q es. k <-> q ec. rec_K T L i) /\ (k es. B <-> E. j (j es. S /\ (j es. S /\ A. q (q es. k <-> q ec. rec_K T L j)))) -> p es. k /\ k es. B"
					(exp (iand (mpbird (Lsyl rec_qAt anrl) (Lsyl anlr anl))
						(mpbird anrr (Lsyl (! put j i _ _ (bi2d (aneqd elemEq (aneqd elemEq (!! aleqd q (bieqd biidd (! rec_KEq _ _ _ _ _ r w)))))))
							(iand (Lsyl anll anl) (iand (Lsyl anll anl) anrl)))))))
				(hi #"(i es. S /\ p ec. rec_K T L i) /\ (i es. S -> rec_has T L i) -> A. k (k es. B <-> E. j (j es. S /\ (j es. S /\ A. q (q es. k <-> q ec. rec_K T L j)))) -> E. k (p es. k /\ k es. B)"
					(exp (Lmpd (Lsyl exanal (iand (Lsyl (!! rec_hasK r w q k) (Lsyl (Lmpd anll anr) anl)) anr)) (Lsyl (!! eximd k hk) anl))))
				(hp #"A. i (i es. S -> rec_has T L i) /\ A. k (k es. B <-> E. j (j es. S /\ (j es. S /\ A. q (q es. k <-> q ec. rec_K T L j)))) -> A. p (E. k (p es. k /\ k es. B) -> p es. U) -> p ec. rec_V T L S -> p es. U"
					(exp (exp (Lmpd (Lmpd (Lsyl anr anll) (Lsyl (!! eex i hi) (Lsyl exanal (iand (Lsyl (bi1i rec_VAt) anr) (Lsyl anl anll)))))
						(Lsyl (!! eal p) anlr)))))
				(exp (!! rec_alimd p hp))))
		(theorem F rec_sepUse ((U set) (V class) (bound v p set)) #"A. p (p ec. V -> p es. U) -> E. v A. p (p es. v <-> p ec. V)"
			'(mpi (! separate U v p #"p ec. V") @ !! eximd v @ !! al2imi p @ Lsyl (Lcom12 bitr) bian1a))
		(theorem F rec_VSet ((T L class) (S set) (bound v i j k p q r w B U set))
			#"A. i (i es. S -> rec_has T L i) -> E. v A. p (p es. v <-> p ec. rec_V T L S)"
			(proof
				(st #"A. q (q es. B <-> q ec. rec_K T L j) -> A. k (j es. S /\ A. q (q es. k <-> q ec. rec_K T L j) -> k =s B)"
					(!! iald k (exp (Lsyl (!! ax_ext q) (Lmpd anl (Lsyl (!! al2imi q bitr4) (Lsyl anr anr)))))))
				(hper #"(j es. S -> rec_has T L j) -> E. B A. k (j es. S /\ A. q (q es. k <-> q ec. rec_K T L j) -> k =s B)"
					(cases (exp (Lsyl (!! eximi B st) (Lsyl (!! rec_hasK r w q B) (Lmpd anl anr))))
						(exp (Lsyl (Lsyl (!! iex B) (!! iald k (exp (sylc absurd anl (Lsyl anl anr))))) anl))))
				(hsj #"A. i (i es. S -> rec_has T L i) -> A. j (j es. S -> rec_has T L j)"
					(!! iald j (! get i j _ _ (bi1d (imeqd elemEq (! rec_hasCong _ _ _ _ r w))))))
				(Lmpd (Lsyl (! ax_rep B j k S #"j es. S /\ A. q (q es. k <-> q ec. rec_K T L j)") (Lsyl (!! alimi j hper) hsj))
					(!! opsElim B (exp (Lmpd (La1i (! ax_un U p k B)) (!! opsElim U (exp
						(Lsyl (!! rec_sepUse v p) (Lmpd anr (Lmpd (Lsyl anr anl) (Lsyl (!! rec_VSetU i j k p q r w) (Lsyl anl anl)))))))))))))
		(theorem F rec_setEq ((v set) (V class) (bound p set)) #"A. p (p es. v <-> p ec. V) -> v = V"
			'(!! alimi p (bitr mMember)))
		(theorem F rec_okV ((T L class) (S set) (bound v x y z w i p r w0 s u u2 p2 q2 c r1 s1 set))
			#"rec_un T L -> A. i (i es. S -> rec_has T L i) -> v = rec_V T L S -> rec_ok T L v"
			'(exp @ exp @ Lmpd (Lmpd (Lmpd anlr @ Lsyl (!! rec_VCl x y z w i p r w0 s u u2 p2 q2) anll)
					(Lsyl (bi2d @ !! aleqd x @ !! aleqd y @ imeqd seq_edgeCong @ !! aleqd z @ imeq2d @ !! exeqd w seq_edgeCong) anr))
				@ Lmpd (Lmpd (Lsyl (!! rec_VSub i p r w) anlr) (Lsyl (!! alimd p @ bi2d @ imeq1d tagElt) anr))
				@ Lsyl (!! rec_okSub v x y z w r p c r1 s1) anll))

		# --One more pair: `v` with `(x, y)` added
		(theorem F rec_insE ((a b x y k v v2 set) (bound p set))
			#"zInsert v k v2 -> zOp x y k -> iterEdge a b v2 -> iterEdge a b v \/ (a =s x /\ b =s y)"
			'(exp @ !! opsElim p @ exp @ Lmpd (mpbid (Lsyl insertAt anll) (Lsyl (bi1i mMember) anrr)) @ eord
				(exp @ orld @ Lsyl (!! iex p) @ iand (Lsyl anrl anl) (Lsyl (bi2i mMember) anr))
				(exp @ orrd @ sylc opInject (Lsyl anrl anl) (mpbid (Lsyl word_opIs (Lsyl anlr anl)) anr))))
		(theorem F rec_insL ((a b k v v2 set) (bound p set)) #"zInsert v k v2 -> iterEdge a b v -> iterEdge a b v2"
			'(!! eximd p @ anim2d @ exp @ Lsyl (bi2i mMember) @ mpbird (Lsyl insertAt anl) @ orld @ Lsyl (bi1i mMember) anr))
		(theorem F rec_insN ((x y k v v2 set) (bound p set)) #"zInsert v k v2 -> zOp x y k -> iterEdge x y v2"
			'(exp @ Lsyl (! put p k _ _ @ exp @ iand (mpbid (Lsyl word_opIs anrl) anl) (mpbird (Lsyl rec_ecEq anl) anrr))
				(iand anr @ Lsyl (bi2i mMember) @ mpbird (Lsyl insertAt anl) @ orrd @ La1i eqid)))
		(theorem F rec_insAt ((c x y k v v2 set) (bound u w set))
			#"zInsert v k v2 -> zOp x y k -> ~ E. w iterEdge x w v -> E. w iterEdge c w v -> rec_app v2 c = rec_app v c"
			'(exp @ exp @ exp @ Lsyl (!! rec_appCong u) @ !! iald u @ ibid
				(exp @ Lmpd (Lmpd anr @ Lmpd an3lr @ Lsyl (!! rec_insE p) an4l) @ eord (exp anr)
					(exp @ sylc absurd (Lsyl (Lsyl anr anll) anl) @ mpbid (Lsyl (!! exeqd w edgeL) anrl) (Lsyl anlr anl)))
				(Lsyl (!! rec_insL p) an3l)))
		(theorem F rec_insAll ((a k v v2 set) (L class) (bound c w set))
			#"zInsert v k v2 -> A. c (iterEdge c a L -> E. w iterEdge c w v) -> A. c (iterEdge c a L -> E. w iterEdge c w v2)"
			'(!! alimd c @ exp @ exp @ Lmpd (Lmpd anr anlr) @ Lsyl (!! eximd w @ !! rec_insL p) anll))
		(theorem F rec_insT ((T L class) (x y k set) (bound a v v2 c w set))
			#"rec_loc T L -> zInsert v k v2 -> zOp x y k -> ~ E. w iterEdge x w v -> A. c (iterEdge c a L -> E. w iterEdge c w v) -> rec_app T (ws_pr v2 a) = rec_app T (ws_pr v a)"
			(proof
				(h #"(((rec_loc T L /\ zInsert v k v2) /\ zOp x y k) /\ ~ E. w iterEdge x w v) -> A. c (iterEdge c a L -> E. w iterEdge c w v) -> iterEdge c a L -> rec_app v2 c = rec_app v c"
					(exp (exp (Lmpd (Lmpd anr (Lsyl (!! eal c) anlr)) (Lmpd (Lsyl anr anll) (Lmpd (Lsyl anlr anll)
						(Lsyl (!! rec_insAt u w) (Lsyl (Lsyl anr anll) anll))))))))
				(exp (exp (exp (exp (Lmpd (Lmpd anr (Lsyl (!! rec_alimd c h) anl))
					(Lsyl (!! eal a) (Lsyl (!! eal v) (Lsyl (!! eal v2) an4l))))))))))
		(theorem F rec_insPt ((T L class) (x y k set) (bound v v2 a b c w set))
			#"rec_ok T L v -> zInsert v k v2 -> zOp x y k -> y = rec_app T (ws_pr v x) -> A. c (iterEdge c x L -> E. w iterEdge c w v) -> iterEdge a b v2 -> b = rec_app T (ws_pr v a) /\ A. c (iterEdge c a L -> E. w iterEdge c w v)"
			'(exp @ exp @ exp @ exp @ exp @ Lmpd (Lmpd anr @ Lmpd (Lsyl (Lsyl anr anll) anl) @ Lsyl (!! rec_insE p) (Lsyl an3lr anl)) @ eord
				(exp @ Lmpd anr @ Lsyl (!! rec_okE v a b c w) (Lsyl (Lsyl an4l anl) anl))
				(exp @ iand
					(mEqTrd (Lsyl (bi2i mSetEq) anrr) @ mEqTrd (Lsyl (Lsyl anlr anl) anl) @
						Lsyl rec_appEqA @ sylc ws_prEq (La1i mEqId) @ Lsyl (bi2i mSetEq) @ Lsyl eqcom anrl)
					(mpbird (Lsyl (!! aleqd c @ imeq1d edgeR) anrl) (Lsyl (Lsyl anr anl) anl)))))
		(theorem F rec_okIns ((T L class) (x y k set) (bound v v2 c w set))
			#"rec_un T L -> rec_ok T L v -> zInsert v k v2 -> zOp x y k -> ~ E. w iterEdge x w v -> y = rec_app T (ws_pr v x) -> A. c (iterEdge c x L -> E. w iterEdge c w v) -> rec_ok T L v2"
			(proof
				(pt #"((((((rec_un T L /\ rec_ok T L v) /\ zInsert v k v2) /\ zOp x y k) /\ ~ E. w iterEdge x w v) /\ y = rec_app T (ws_pr v x)) /\ A. c (iterEdge c x L -> E. w iterEdge c w v)) /\ iterEdge a b v2 -> b = rec_app T (ws_pr v a) /\ A. c (iterEdge c a L -> E. w iterEdge c w v)"
					(Lmpd anr (Lmpd anlr (Lmpd (Lsyl anr anll) (Lmpd (Lsyl anr an4l) (Lmpd (Lsyl anr (Lsyl anl an4l))
						(Lsyl (!! rec_insPt v v2 a b c w) (Lsyl anr (Lsyl anll an4l)))))))))
				(fin #"((((((rec_un T L /\ rec_ok T L v) /\ zInsert v k v2) /\ zOp x y k) /\ ~ E. w iterEdge x w v) /\ y = rec_app T (ws_pr v x)) /\ A. c (iterEdge c x L -> E. w iterEdge c w v)) /\ iterEdge a b v2 -> b = rec_app T (ws_pr v2 a) /\ A. c (iterEdge c a L -> E. w iterEdge c w v2)"
					(iand (mEqTrd (Lsyl anl pt) (opsSym (Lmpd (Lsyl anr pt) (Lmpd an3lr (Lmpd (Lsyl anr an4l) (Lmpd (Lsyl anr (Lsyl anl an4l))
							(Lsyl (!! rec_insT a v v2 c w) (Lsyl anll (Lsyl anr (Lsyl an3l an4l))))))))))
						(Lmpd (Lsyl anr pt) (Lsyl (!! rec_insAll c w) (Lsyl anr (Lsyl anl an4l))))))
				(exp (exp (exp (exp (exp (exp (!! iald a (!! iald b (exp fin)))))))))))

		# --Every point has an attempt, by induction along the calls
		(def F rec_PE ((T L class) (dummy a set)) class #"{a | rec_un T L -> rec_has T L a}")
		(theorem F rec_PEAt ((T L class) (b set)) #"b ec. rec_PE T L <-> (rec_un T L -> rec_has T L b)"
			'(!! mBeta a @ imeq2d @ ! rec_hasCong _ _ _ _ r w))
		(theorem F rec_VHas ((T L class) (S set) (bound z w set))
			#"rec_un T L -> z es. S -> rec_has T L z -> E. w iterEdge z w (rec_V T L S)"
			'(exp @ !! opsElim r @ !! eximd w @ exp @ Lmpd (Lmpd anrr @ Lmpd anrl @ Lsyl (!! rec_KHas r w s v u2 p q) anll)
				(Lsyl (!! rec_edgeSub p) (Lsyl (!! rec_VK z p) anlr))))
		(theorem F rec_exStep ((T L class) (bound x z set))
			#"A. z (iterEdge z x L -> z ec. rec_PE T L) -> x ec. rec_PE T L"
			(proof
				(hs #"((A. z (iterEdge z x L -> z ec. rec_PE T L) /\ rec_un T L) /\ A. z (z es. S <-> iterEdge z x L)) -> A. z (z es. S -> rec_has T L z)"
					(Lmpd (Lmpd anll (Lsyl (!! al2imi z (Lsyl imim1 bi1)) anr))
						(Lsyl (!! alimd z (exp (exp (Lmpd (Lsyl anl anl) (Lsyl (bi1i rec_PEAt) (Lmpd anr anlr)))))) anlr)))
				(cl #"(((A. z (iterEdge z x L -> z ec. rec_PE T L) /\ rec_un T L) /\ A. z (z es. S <-> iterEdge z x L)) /\ v = rec_V T L S) -> A. z (iterEdge z x L -> E. w iterEdge z w v)"
					(Lmpd (Lmpd (Lsyl hs anl) (Lsyl (!! al2imi z (exp (exp (iand (Lmpd anr (Lsyl bi2 anll)) (Lmpd (Lmpd anr (Lsyl bi2 anll)) anlr))))) anlr))
						(Lsyl (!! alimd z (exp (exp (mpbird (Lsyl (!! exeqd w seq_edgeCong) (Lsyl anr anll))
							(Lmpd (Lsyl anr (Lmpd anr anlr)) (Lmpd (Lsyl anl (Lmpd anr anlr)) (Lsyl (!! rec_VHas z w) (Lsyl anl anll))))))))
							(iand (Lsyl anr anll) anr))))
				(okv #"(((A. z (iterEdge z x L -> z ec. rec_PE T L) /\ rec_un T L) /\ A. z (z es. S <-> iterEdge z x L)) /\ v = rec_V T L S) -> rec_ok T L v"
					(Lmpd anr (Lmpd (Lsyl hs anl) (Lsyl (!! rec_okV v a b c w z p r ww B u u2 p2 q2 kk r2 s2) (Lsyl anr anll)))))
				(yes #"(((A. z (iterEdge z x L -> z ec. rec_PE T L) /\ rec_un T L) /\ A. z (z es. S <-> iterEdge z x L)) /\ v = rec_V T L S) /\ E. w iterEdge x w v -> rec_has T L x"
					(Lsyl (!! iex v) (Lmpd anr (Lsyl (!! eximd w (exp Lid)) (Lsyl okv anl)))))
				(fin #"((((((A. z (iterEdge z x L -> z ec. rec_PE T L) /\ rec_un T L) /\ A. z (z es. S <-> iterEdge z x L)) /\ v = rec_V T L S) /\ ~ E. w iterEdge x w v) /\ y0 = rec_app T (ws_pr v x)) /\ zOp x y0 k) /\ zInsert v k v2 -> rec_has T L x"
					(Lsyl (!! iex v2) (Lsyl (!! iex y0) (iand
						(Lmpd (Lsyl cl an4l) (Lmpd (Lsyl anr anll) (Lmpd an3lr (Lmpd anlr (Lmpd anr (Lmpd (Lsyl okv an4l)
							(Lsyl (!! rec_okIns v v2 z w) (Lsyl (Lsyl anr anll) an4l))))))))
						(Lmpd anlr (Lsyl (!! rec_insN p) anr))))))
				(no #"(((A. z (iterEdge z x L -> z ec. rec_PE T L) /\ rec_un T L) /\ A. z (z es. S <-> iterEdge z x L)) /\ v = rec_V T L S) /\ ~ E. w iterEdge x w v -> rec_has T L x"
					(Lmpd (Lsyl (!! eal x) (Lsyl (!! eal v) (Lsyl anlr (Lsyl anr (Lsyl (Lsyl anr anll) anl)))))
						(!! opsElim y0 (exp (Lmpd (La1i (! orderedPairExists x y0 k)) (!! opsElim k (exp (Lmpd (La1i (! insertExists v k v2))
							(!! opsElim v2 (exp fin))))))))))
				(c2 #"(A. z (iterEdge z x L -> z ec. rec_PE T L) /\ rec_un T L) /\ A. z (z es. S <-> iterEdge z x L) -> A. p (p es. v <-> p ec. rec_V T L S) -> rec_has T L x"
					(exp (Lsyl (cases (Lcom12 (exp yes)) (Lcom12 (exp no))) (iand anl (Lsyl rec_setEq anr)))))
				(Lsyl (bi2i rec_PEAt) (exp (Lmpd (Lsyl (!! eal x) (Lsyl anr (Lsyl anr anr)))
					(!! opsElim S (exp (Lmpd (Lsyl (!! rec_VSet v z j kk p q r ww B U) hs) (!! opsElim v c2)))))))))

		# --The recursion theorem
		# The hypotheses: the step is local, gives sets and has a set of calls, and induction along the calls holds
		(def F rec_hyp ((T L class)) wff #"rec_un T L /\ rec_wf L (rec_PE T L)")
		(theorem F rec_hasAll ((T L class) (a set)) #"rec_hyp T L -> rec_has T L a"
			'(Lmpd anl @ Lsyl (bi1i rec_PEAt) @ Lsyl (! get x a _ _ (bi1d rec_ecEq)) @ Lsyl (mpi (!! ax_gen x (!! rec_exStep x z)) Lid) anr))
		(theorem F pub rec_hypNat ((T L N class)) #"rec_core T L -> rec_dec L N -> rec_hyp T L"
			'(exp @ iand (iand (Lsyl (!! rec_wfNat x z) anr) anl) (Lsyl (!! rec_wfNat x z) anr)))
		(theorem F rec_okEr ((T L class) (a y set) (bound r x1 y1 z w set))
			#"rec_ok T L r -> iterEdge a y r -> y = rec_app T (ws_pr r a) /\ A. z (iterEdge z a L -> E. w iterEdge z w r)"
			'(Lsyl (! get y1 y _ _ @ bi1d @ imeqd edgeR @ aneq1d bEqSet1)
				(! get x1 a _ _ @ bi1d @ !! aleqd y1 @ imeqd edgeL @ aneqd
					(Lsyl Teqeq2 @ Lsyl rec_appEqA @ sylc ws_prEq (La1i mEqId) (bi2i mSetEq))
					(!! aleqd z @ imeq1d edgeR))))
		(theorem F pub rec_total ((T L class) (x set) (bound w set)) #"rec_hyp T L -> E. w iterEdge x w (rec_G T L)"
			'(Lsyl (!! eex r @ !! eximi w @ imp @ !! rec_GI r p) rec_hasAll))
		(theorem F pub rec_fun ((T L class) (x y v set)) #"rec_hyp T L -> iterEdge x y (rec_G T L) -> iterEdge x v (rec_G T L) -> y =s v"
			'(Lsyl (!! rec_GFun r s p) anl))
		(theorem F pub rec_eq ((T L F class) (x set) (bound r z set) (hH #"rec_hyp T L")
				(hF #"A. r (A. z (iterEdge z x L -> rec_app r z = rec_app (rec_G T L) z) -> rec_app T (ws_pr r x) = F)"))
			#"rec_app (rec_G T L) x = F"
			(proof
				(un #"rec_un T L" (anl hH))
				(ag #"rec_ok T L r /\ iterEdge x w r -> A. z (iterEdge z x L -> rec_app r z = rec_app (rec_G T L) z)"
					(!! iald z (exp (Lmpd (Lmpd anr (Lsyl (!! eal z) (Lsyl anr (Lmpd anlr (Lsyl (!! rec_okEr r x1 y1 z w1) anll)))))
						(Lmpd anll (La1i (!! rec_okAppG r w1 c p r1 s1 un)))))))
				(val #"rec_ok T L r /\ iterEdge x w r -> rec_app (rec_G T L) x = F"
					(mEqTrd (Lmpd (Lmpd anr (Lsyl (!! rec_GI r p) anl)) (La1i (!! rec_GApp c r1 s1 p un)))
						(mEqTrd (Lsyl anl (Lmpd anr (Lsyl (!! rec_okEr r x1 y1 z w1) anl))) (Lmpd ag (La1i (!! eal r hF))))))
				(!! eex r (!! eex w val) (rec_hasAll hH))))))
