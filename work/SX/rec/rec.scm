# Generic recursion for exported SX functions: the graph of a step, its equation
(define-library (SX rec rec)
	(import (owl toplevel)
		(core file)
		(prefix (only (R2.2-zf.1b core pair) F) R2.2-zf.1b/core/pair:))
	(export F)
	(begin
		(define F (unit "SX/rec/rec"))
		(import-unit F R2.2-zf.1b/core/pair:F)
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
		(theorem F rec_GI ((T L class) (bound r a b p set)) #"rec_ok T L r -> iterEdge a b r -> iterEdge a b (rec_G T L)"
			'(!! eximd p @ anim2d @ exp @ Lsyl (bi2i rec_GAt) @ Lsyl (!! iex r) @ iand anl @ Lsyl (bi1i mMember) anr))
		(theorem F rec_GE ((T L class) (bound r a b p set)) #"iterEdge a b (rec_G T L) -> E. r (rec_ok T L r /\ iterEdge a b r)"
			'(!! eex p @ Lsyl (imp @ !! eximd r @ exp @ iand anrl @ Lsyl (!! iex p) @ iand anl @ Lsyl (bi2i mMember) anrr)
				(anim2 (bi1i rec_GAt))))
		(theorem F rec_GFun ((T L class) (bound a b c r s p set))
			#"rec_un T L -> iterEdge a b (rec_G T L) -> iterEdge a c (rec_G T L) -> b =s c"
			'(exp @ exp @ Lmpd (Lsyl (!! rec_GE r a b p) anlr) @ !! opsElim r @ exp @ Lmpd (Lsyl (!! rec_GE s a c p) (Lsyl anr anl)) @
				!! opsElim s @ exp @ Lmpd anrr @ Lmpd (Lsyl anr anlr) @ Lmpd anrl @ Lmpd (Lsyl anl anlr) @
					Lsyl (!! rec_uniq r s) an4l))
		(theorem F rec_GApp ((T L class) (bound a b c r s p set)) #"rec_un T L -> iterEdge a b (rec_G T L) -> rec_app (rec_G T L) a = b"
			'(exp @ sylc rec_appVal anr @ !! iald c @ exp @ Lsyl eqcom @ Lmpd anr @ Lmpd anlr @ Lsyl (!! rec_GFun a b c r s p) anll))
		(theorem F rec_okApp ((T L class) (bound r a b c set)) #"rec_un T L -> rec_ok T L r -> iterEdge a b r -> rec_app r a = b"
			'(exp @ exp @ sylc rec_appVal anr @ !! iald c @ exp @ Lmpd anlr @ Lmpd anr @ Lmpd (Lsyl anr anll) @
				Lsyl (!! rec_uniq1 r) an3l))

		# --The least attempt holding `z`: the meet of the attempts holding it
		(def F local rec_K ((T L class) (z set) (dummy r w p set)) class #"{p | A. r (rec_ok T L r -> E. w iterEdge z w r -> p es. r)}")
		(theorem F rec_KAt ((T L class) (z q set) (bound r w set))
			#"q ec. rec_K T L z <-> A. r (rec_ok T L r -> E. w iterEdge z w r -> q es. r)"
			'(!! mBeta p @ !! aleqd r @ imeq2d @ imeq2d elemEq))
		(theorem F rec_KSub ((T L class) (bound r z w p set)) #"rec_ok T L r -> iterEdge z w r -> p ec. rec_K T L z -> p es. r"
			'(exp @ exp @ Lmpd (Lsyl (!! iex w) anlr) @ Lmpd anll @ Lsyl (!! eal r) @ Lsyl (bi1i rec_KAt) anr))
		(theorem F rec_KEdge ((T L class) (bound r z w a b p set))
			#"rec_ok T L r -> iterEdge z w r -> iterEdge a b (rec_K T L z) -> iterEdge a b r"
			'(exp @ !! eximd p @ anim2d @ exp @ Lsyl (bi2i mMember) @ Lmpd anr @ Lmpd anlr @ Lsyl (!! rec_KSub r z w p) anll))
		(theorem F rec_KSet ((T L class) (bound r z w p k set))
			#"rec_ok T L r -> iterEdge z w r -> E. k A. p (p es. k <-> p ec. rec_K T L z)"
			'(exp @ mpi (! separate r k p #"p ec. rec_K T L z") @ !! eximd k @ !! alimd p @
				Lsyl (Lcom12 bitr) @ Lsyl bian1a @ imp @ !! rec_KSub r z w p))
		(theorem F rec_KG ((T L class) (bound r z w p set)) #"rec_ok T L r -> iterEdge z w r -> p ec. rec_K T L z -> p ec. rec_G T L"
			'(exp @ exp @ Lsyl (bi2i rec_GAt) @ Lsyl (!! iex r) @ iand anll @ Lmpd anr @ Lmpd anlr @ Lsyl (!! rec_KSub r z w p) anll))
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
		(theorem F rec_KHas ((T L class) (bound r z w s v u2 p q set)) #"rec_un T L -> rec_ok T L r -> iterEdge z w r -> iterEdge z w (rec_K T L z)"
			'(exp @ exp @ Lmpd (La1i @ !! ax_gen s @ La1i @ !! eex v @ ! put u2 v _ _ @ bi2d edgeR) @ Lmpd anr @ Lmpd anlr @
				Lsyl (!! rec_KIn r s v u2 p q) anll))
		(theorem F rec_KCl ((T L class) (bound r z w a b c u s v u2 p q set))
			#"rec_un T L -> rec_ok T L r -> iterEdge z w r -> iterEdge a b (rec_K T L z) -> iterEdge c a L -> E. u iterEdge c u (rec_K T L z)"
			(proof
				(eab #"(((rec_un T L /\ rec_ok T L r) /\ iterEdge z w r) /\ iterEdge a b (rec_K T L z)) /\ iterEdge c a L -> iterEdge a b r"
					(Lmpd anlr (Lmpd (Lsyl anr anll) (Lsyl (!! rec_KEdge r z w a b p) an3lr))))
				(ecu #"(((rec_un T L /\ rec_ok T L r) /\ iterEdge z w r) /\ iterEdge a b (rec_K T L z)) /\ iterEdge c a L -> E. u iterEdge c u r"
					(Lmpd anr (Lsyl (!! eal c) (Lsyl anr (Lmpd eab (Lsyl (!! rec_okE r a b c u) an3lr))))))
				(ce #"(((rec_un T L /\ rec_ok T L r) /\ iterEdge z w r) /\ iterEdge a b (rec_K T L z)) /\ iterEdge c a L -> rec_ok T L s -> E. v iterEdge z v s -> E. u2 iterEdge c u2 s"
					(exp (!! opsElim v (exp (Lmpd (Lsyl anr anll) (Lsyl (!! eal c) (Lsyl anr
						(Lmpd (Lmpd (Lsyl anlr anll) (Lmpd anr (Lsyl (!! rec_KEdge s z v a b p) anlr))) (Lsyl (!! rec_okE s a b c u2) anlr)))))))))
				(h #"(((rec_un T L /\ rec_ok T L r) /\ iterEdge z w r) /\ iterEdge a b (rec_K T L z)) /\ iterEdge c a L -> iterEdge c u r -> iterEdge c u (rec_K T L z)"
					(exp (Lmpd (Lsyl (!! iald s ce) anl) (Lmpd anr (Lmpd (Lsyl an3lr anl) (Lsyl (!! rec_KIn r s v u2 p q) (Lsyl an4l anl)))))))
				(exp (exp (exp (exp (Lmpd ecu (!! eximd u h))))))))))
