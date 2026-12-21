# The per-function layer of the recursion: a step from a body, the call set, a measure; `(bootstrap sx rec gen)` instantiates it
(define-library (bootstrap sx rec fn)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx rec rec) F) bootstrap/sx/rec/rec:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/rec/fn"))
		(import-unit F bootstrap/sx/rec/rec:F)

		# --A class made a set: `A` if it is one, else empty
		(def F rec_st ((A class) (dummy w y set)) class #"{w | E. y (y = A /\ w es. y)}")
		(theorem F rec_stAt ((A class) (w set) (bound y set)) #"w ec. rec_st A <-> E. y (y = A /\ w es. y)"
			'(!! mBeta x @ !! exeqd y @ aneq2d elemEq))
		(theorem F pub rec_stEq ((A B class)) #"A = B -> rec_st A = rec_st B"
			'(!! mAbsCond w @ !! exeqd y @ aneq1d Teqeq2))
		(theorem F pub rec_stId ((A class)) #"ws_isSet A -> rec_st A = A"
			(proof
				(fw #"E. y (y = A /\ w es. y) -> w ec. A" (!! eex y (mpbid (Lsyl bCEval anl) (Lsyl (bi2i mMember) anr))))
				(bw #"a = A /\ w ec. A -> E. y (y = A /\ w es. y)"
					(! put y a _ _ (exp (iand (mpbird (Lsyl bEqSet1 anl) (Lsyl anl anr))
						(mpbird (Lsyl elemEq2 anl) (Lsyl (bi1i mMember) (mpbird (Lsyl bCEval (Lsyl anl anr)) (Lsyl anr anr))))))))
				(!! eex a (!! iald w (ibid (La1i (Lsyl fw (bi1i rec_stAt))) (exp (Lsyl (bi2i rec_stAt) bw)))))))
		(theorem F rec_stZ ((A class)) #"~ ws_isSet A -> rec_st A = mz"
			'(!! mAbsCond w @ ibid (exp (sylc absurd anl (Lsyl (!! eximi y anl) anr))) (exp (sylc absurd anr (La1i eqid)))))
		(theorem F pub rec_stSet ((A class) (bound y set)) #"ws_isSet (rec_st A)"
			'(cases (Lmpd rec_stId (Lcom12 (!! eximd y (bi2d Teqeq2))))
				(Lsyl (mpi (ws_natSet pZeroNat) (!! eximd y (bi2d Teqeq2))) rec_stZ)))
		(theorem F rec_setTr ((A B class) (bound y set)) #"A = rec_st B -> E. y y = A"
			'(mpi (!! rec_stSet y) (!! eximd y (bi2d Teqeq2))))
		(theorem F rec_TEq ((A B C D class)) #"A = rec_st C -> B = rec_st D -> C = D -> A = B"
			'(exp @ exp @ mEqTrd anll (mEqTrd (Lsyl rec_stEq anr) (Lsyl Teqcom anlr))))
		(theorem F rec_TEq1 ((A C D class)) #"A = rec_st C -> C = D -> A = rec_st D"
			'(exp @ mEqTrd anl (Lsyl rec_stEq anr)))

		# --The step of a body `F` at `(r, x)`
		(def F rec_T ((bound r x set) (F (class r x)) (dummy a y set)) class
			#"relationClass a y (E. r E. x (a = ws_pr r x /\ y = F))")
		(theorem F pub rec_TAt ((bound r x set) (F (class r x)) (a b set) (Fab class) (h #"r =s a -> x =s b -> F = Fab"))
			#"rec_app (rec_T r x F) (ws_pr a b) = rec_st Fab"
			(proof
				(rel #"iterEdge u v (rec_T r x F) <-> E. r E. x (u = ws_pr r x /\ v = F)"
					(!! relationAt a1 y1 (exp (!! exeqd r (!! exeqd x (aneqd (Lsyl bEqSet1 anl) (Lsyl bEqSet1 anr)))))))
				(inj #"u = ws_pr a b /\ (u = ws_pr r x /\ v = F) -> r = a /\ x = b"
					(Lsyl ws_prInj (sylc Teqtr3 (Lsyl anl anr) anl)))
				(key #"u = ws_pr a b -> (u = ws_pr r x /\ v = F) -> v = Fab"
					(exp (sylc Teqtr (Lsyl anr anr) (sylc h (Lsyl (bi1i mSetEq) (Lsyl anl inj)) (Lsyl (bi1i mSetEq) (Lsyl anr inj))))))
				(fw #"E. u E. v ((u = ws_pr a b /\ iterEdge u v (rec_T r x F)) /\ w es. v) -> E. v (v = Fab /\ w es. v)"
					(!! eex u (!! eximi v (iand (Lsyl (Lmpd (Lsyl (bi1i rel) anr) (Lsyl (!! opsElim r (!! opsElim x key)) anl)) anl) anr))))
				(inner #"x =s b /\ (r =s a /\ (u = ws_pr a b /\ (v = Fab /\ w es. v))) -> u = ws_pr r x /\ v = F"
					(iand (sylc Teqtr4 (Lsyl anl (Lsyl anr anr))
							(sylc ws_prEq (Lsyl (bi2i mSetEq) (Lsyl anl anr)) (Lsyl (bi2i mSetEq) anl)))
						(sylc Teqtr4 (Lsyl anl (Lsyl anr (Lsyl anr anr))) (sylc h (Lsyl anl anr) anl))))
				(body #"u = ws_pr a b /\ (v = Fab /\ w es. v) -> (u = ws_pr a b /\ iterEdge u v (rec_T r x F)) /\ w es. v"
					(iand (iand anl (Lsyl (bi2i rel) (! put r a _ _ (exp (! put x b _ _ (exp inner)))))) (Lsyl anr anr)))
				(bw #"E. v (v = Fab /\ w es. v) -> E. u E. v ((u = ws_pr a b /\ iterEdge u v (rec_T r x F)) /\ w es. v)"
					(mpi (!! ws_prSetS u) (!! eximd u (Lcom12 (!! eximd v (exp body))))))
				(!! ax_gen w (bitr4 (bitr (!! rec_appAt u v) (ibii fw bw)) (!! rec_stAt v)))))

		# --Calls: the step at a call agrees when the attempts agree there; a class that is no set has no value
		(theorem F rec_appNS ((R S A class)) #"~ ws_isSet A -> rec_app R A = rec_app S A"
			'(!! mAbsCond w @ ibid
				(exp (sylc absurd anl (Lsyl (!! eximi a (!! eex y (Lsyl anl anl))) anr)))
				(exp (sylc absurd anl (Lsyl (!! eximi a (!! eex y (Lsyl anl anl))) anr)))))
		(theorem F pub rec_call ((bound z w set) (G (wff z)) (R S L t class) (x set)
				(h1 #"G -> A. z (iterEdge z x L -> rec_app R z = rec_app S z)") (h2 #"G -> w = t -> iterEdge w x L"))
			#"G -> rec_app R t = rec_app S t"
			(proof
				(inst #"A. z (iterEdge z x L -> rec_app R z = rec_app S z) -> iterEdge w x L -> rec_app R w = rec_app S w"
					(! get z w _ _ (bi1d (imeqd edgeL (Teqeqd (Lsyl rec_appEqA (bi2i mSetEq)) (Lsyl rec_appEqA (bi2i mSetEq)))))))
				(atw #"w = t /\ G -> rec_app R w = rec_app S w" (Lmpd (Lmpd anl (Lsyl h2 anr)) (Lsyl inst (Lsyl h1 anr))))
				(yes #"ws_isSet t -> G -> rec_app R t = rec_app S t"
					(!! eex w (exp (mEqTrd (Lsyl rec_appEqA (Lsyl Teqcom anl)) (mEqTrd atw (Lsyl rec_appEqA anl))))))
				(cases yes (exp (Lsyl rec_appNS anl)))))

		# A conditional, each branch under its condition
		(theorem F pub rec_ifCd ((G p q wff) (A B C D class) (h #"G -> (p <-> q)") (ha #"G /\ q -> A = C") (hb #"G /\ ~ q -> B = D"))
			#"G -> ws_if p A B = ws_if q C D"
			(proof
				(yes #"G /\ q -> ws_if p A B = ws_if q C D"
					(mEqTrd (Lsyl ws_ifT (mpbird (Lsyl h anl) anr)) (mEqTrd ha (Lsyl Teqcom (Lsyl ws_ifT anr)))))
				(no #"G /\ ~ q -> ws_if p A B = ws_if q C D"
					(mEqTrd (Lsyl ws_ifF (mpbird (Lsyl (noteqd h) anl) anr)) (mEqTrd hb (Lsyl Teqcom (Lsyl ws_ifF anr)))))
				(cases (Lcom12 (exp yes)) (Lcom12 (exp no)))))

		# --The call set: `t` added under guard `g` to `S`
		(def F rec_cs ((g wff) (t S class) (dummy z set)) class #"{z | z ec. S \/ (g /\ z = t)}")
		(theorem F pub rec_csAt ((g wff) (t S class) (w set)) #"w ec. rec_cs g t S <-> w ec. S \/ (g /\ w = t)"
			'(!! mBeta z @ oreqd rec_ecEq (aneq2d bEqSet1)))
		(theorem F pub rec_csI1 ((g wff) (t S class) (w set)) #"g -> w = t -> w ec. rec_cs g t S"
			'(exp @ Lsyl (bi2i rec_csAt) orr))
		(theorem F pub rec_csI2 ((g wff) (t S class) (w set)) #"w ec. S -> w ec. rec_cs g t S"
			'(Lsyl (bi2i rec_csAt) orl))
		(theorem F pub rec_csE ((g D wff) (t S class) (w set) (h1 #"g /\ w = t -> D") (h2 #"w ec. S -> D"))
			#"w ec. rec_cs g t S -> D"
			'(Lsyl (eori h2 h1) (bi1i rec_csAt)))
		(theorem F pub rec_mzE ((w set) (D wff)) #"w ec. mz -> D"
			(proof
				(at #"w ec. mz <-> ~ w =s w" (!! mBeta x (noteqd (ibid (La1i (La1i eqid)) (La1i (La1i eqid))))))
				(Lsyl (mpi eqid absurd) (bi1i at))))
		(theorem F pub rec_csEq ((g h wff) (t u S T class)) #"(g <-> h) -> t = u -> S = T -> rec_cs g t S = rec_cs h u T"
			'(exp @ exp @ !! mAbsCond z @ oreqd (Lsyl bCEval anr) (aneqd anll (Lsyl Teqeq2 anlr))))
		(theorem F pub rec_csSet ((g wff) (t S class)) #"ws_isSet S -> ws_isSet (rec_cs g t S)"
			(proof
				(nobi #"~ (g /\ ws_isSet t) /\ a = S -> (i ec. a <-> i ec. rec_cs g t S)"
					(bitr4d (Lsyl bCEval anr) (bitrd (La1i rec_csAt)
						(ibid (eord (La1i Lid) (exp (sylc absurd (Lsyl (con3 (anim2 (!! iex i))) (Lsyl anl anl)) anr))) (La1i orl)))))
				(no #"~ (g /\ ws_isSet t) /\ a = S -> E. b b = rec_cs g t S"
					(Lsyl (! put b a _ _ (exp (mpbird (Lsyl bEqSet1 anl) anr))) (!! iald i nobi)))
				(a2 #"((((g /\ ws_isSet t) /\ a = S) /\ y = t) /\ zInsert a y b) -> (i =s y <-> g /\ i = t)"
					(bitrd (La1i (bicom mSetEq)) (bitr4d (Lsyl Teqeq2 anlr) (Lsyl bian1a (exp (Lsyl an4l anl))))))
				(a1 #"((((g /\ ws_isSet t) /\ a = S) /\ y = t) /\ zInsert a y b) -> (i es. a <-> i ec. S)"
					(bitrd (La1i (bicom mMember)) (Lsyl bCEval (Lsyl anr anll))))
				(ins #"((((g /\ ws_isSet t) /\ a = S) /\ y = t) /\ zInsert a y b) -> b = rec_cs g t S"
					(!! iald i (bitr4d (bitrd (La1i mMember) (bitrd (Lsyl (!! eal i) anr) (oreqd a1 a2))) (La1i rec_csAt))))
				(yes #"(g /\ ws_isSet t) /\ a = S -> E. b b = rec_cs g t S"
					(Lmpd anlr (!! opsElim y (exp (Lmpd (La1i (! insertExists a y b)) (!! eximd b (exp ins)))))))
				(!! eex a (cases (exp yes) (exp no)))))

		# The calls of each `x` form a set when they are the members of a set `K`
		(theorem F pub rec_smallK ((L class) (bound x z s set) (K (class x)) (hL #"iterEdge z x L <-> z ec. K") (hs #"ws_isSet K"))
			#"rec_small L"
			'(!! ax_gen x (!! eximi s (!! iald z (bitrd (La1i (bicom mMember)) (bitr4d bCEval (La1i hL)))) hs)))

		# --Termination from a natural measure `M` that each call decreases
		(def F local rec_PC ((L P class) (dummy x set)) class #"{x | rec_cl L P -> x ec. P}")
		(theorem F rec_PCAt ((L P class) (b set)) #"b ec. rec_PC L P <-> (rec_cl L P -> b ec. P)"
			'(!! mBeta x @ imeq2d rec_ecEq))
		(theorem F rec_wfM ((L P class) (bound x z set) (M (class x)) (Mz (class z))
				(hM #"x =s z -> M = Mz") (hd #"iterEdge z x L -> pNat Mz /\ paLT Mz M"))
			#"rec_wf L P"
			(proof
				(h #"rec_cl L P -> (rec_cl L P /\ iterEdge z x L -> z ec. rec_PC L P) -> iterEdge z x L -> z ec. P"
					(exp (exp (Lmpd anll (Lsyl (bi1i rec_PCAt) (Lmpd (iand anll anr) anlr))))))
				(st #"A. z (rec_cl L P /\ iterEdge z x L -> z ec. rec_PC L P) -> rec_cl L P -> x ec. P"
					(Lcom12 (exp (Lmpd (imp (!! alimd z h)) (Lsyl (!! eal x) anl)))))
				(at #"x ec. rec_PC L P" (!! rec_ind x z (Lsyl hd anr) hM (Lsyl (bi2i rec_PCAt) st)))
				(!! iald x (bi1i rec_PCAt at))))
		(theorem F pub rec_hypM ((T L class) (bound x z set) (M (class x)) (Mz (class z))
				(hM #"x =s z -> M = Mz") (hd #"iterEdge z x L -> pNat Mz /\ paLT Mz M"))
			#"rec_core T L -> rec_hyp T L"
			'(iand (iand (La1i (!! rec_wfM x z hM hd)) Lid) (La1i (!! rec_wfM x z hM hd))))

		# --The predecessor, for fuel
		(def F rec_pd ((N class) (dummy w m set)) class #"{w | E. m ((pNat m /\ ms m = N) /\ w es. m)}")
		(theorem F rec_pdAt ((N class) (w set) (bound m set)) #"w ec. rec_pd N <-> E. m ((pNat m /\ ms m = N) /\ w es. m)"
			'(!! mBeta x @ !! exeqd m @ aneq2d elemEq))
		(theorem F pub rec_pdEq ((A B class)) #"A = B -> rec_pd A = rec_pd B"
			'(!! mAbsCond w @ !! exeqd m @ aneq1d @ aneq2d Teqeq2))
		(theorem F pub rec_pdS ((A class)) #"pNat A -> rec_pd (ms A) = A"
			(proof
				(fw #"pNat A -> E. m ((pNat m /\ ms m = ms A) /\ w es. m) -> w ec. A"
					(!! opsElim m (exp (mpbid (Lsyl bCEval (mpbid (sylc pPeano2 (Lsyl anll anr) anl) (Lsyl anlr anr)))
						(Lsyl (bi2i mMember) anrr)))))
				(bw #"pNat A /\ w ec. A -> E. m ((pNat m /\ ms m = ms A) /\ w es. m)"
					(Lmpd (Lsyl ws_natSet anl) (!! opsElim a (exp (! put m a _ _ (exp
						(iand (iand (mpbird (Lsyl bNatCong (mpbird (Lsyl bEqSet1 anl) (Lsyl anr anr))) (Lsyl anll anr))
								(Lsyl Tsuceq (mpbird (Lsyl bEqSet1 anl) (Lsyl anr anr))))
							(Lsyl (bi1i mMember) (mpbird (Lsyl bCEval (mpbird (Lsyl bEqSet1 anl) (Lsyl anr anr))) (Lsyl anlr anr))))))))))
				(!! iald w (bitrd (La1i (!! rec_pdAt m)) (ibid fw (exp bw))))))
		(theorem F pub rec_pdNz ((A class) (bound x y m set)) #"pNat A -> ~ A = mz -> E. m (pNat m /\ A = ms m)"
			(proof
				(s #"pNat y -> E. m (pNat m /\ ms y = ms m)"
					(! put m y _ _ (exp (iand (mpbird (Lsyl bNatCong (Lsyl (bi2i mSetEq) anl)) anr)
						(Lsyl Tsuceq (Lsyl Teqcom (Lsyl (bi2i mSetEq) anl)))))))
				(!! interpInd x y
					(imeqd (noteqd Teqeq1) (!! exeqd m (aneq2d Teqeq1)))
					(imeqd (noteqd Teqeq1) (!! exeqd m (aneq2d Teqeq1)))
					(imeqd (noteqd Teqeq1) (!! exeqd m (aneq2d Teqeq1)))
					(imeqd (noteqd Teqeq1) (!! exeqd m (aneq2d Teqeq1)))
					(mpi mEqId absurd)
					(exp (exp (Lsyl s anll))))))
		(theorem F pub rec_pdLt ((A class)) #"pNat A -> ~ A = mz -> pNat (rec_pd A) /\ paLT (rec_pd A) A"
			(proof
				(pd #"(pNat A /\ ~ A = mz) /\ (pNat m /\ A = ms m) -> rec_pd A = m"
					(mEqTrd (Lsyl rec_pdEq anrr) (Lsyl rec_pdS anrl)))
				(exp (Lmpd (imp (!! rec_pdNz x y m)) (!! opsElim m (exp (iand (mpbird (Lsyl bNatCong pd) anrl)
					(mpbird (Lsyl word_ltCongL pd) (mpbird (Lsyl ordLtCongR anrr) (Lsyl ordLtSuccSelf anrl))))))))))
		# A call on the predecessor, and on a pair with the predecessor first (fuel), decreases
		(theorem F pub rec_pdDec ((x z set)) #"pNat x /\ ~ x = mz -> z = rec_pd x -> pNat z /\ paLT z x"
			'(exp @ iand (mpbird (Lsyl bNatCong anr) (Lsyl anl (Lsyl (imp rec_pdLt) anl)))
				(mpbird (Lsyl word_ltCongL anr) (Lsyl anr (Lsyl (imp rec_pdLt) anl)))))
		(theorem F pub rec_fuelDec ((A B class) (z set))
			#"pNat A /\ ~ A = mz -> z = ws_pr (rec_pd A) B -> pNat (ws_fst z) /\ paLT (ws_fst z) A"
			(proof
				(fz #"(pNat A /\ ~ A = mz) /\ z = ws_pr (rec_pd A) B -> ws_fst z = rec_pd A" (mEqTrd (Lsyl ws_fstEq anr) (La1i ws_fstPr)))
				(exp (iand (mpbird (Lsyl bNatCong fz) (Lsyl anl (Lsyl (imp rec_pdLt) anl)))
					(mpbird (Lsyl word_ltCongL fz) (Lsyl anr (Lsyl (imp rec_pdLt) anl)))))))

		# --Sethood of values: a function's value is always a set
		(theorem F pub rec_appNSet ((R A class)) #"~ ws_isSet A -> rec_app R A = mz"
			'(!! mAbsCond w @ ibid (exp (sylc absurd anl (Lsyl (!! eximi a (!! eex y (Lsyl anl anl))) anr))) (exp (sylc absurd anr (La1i eqid)))))
		(theorem F pub rec_appSet ((R A B class) (bound y set) (h #"ws_isSet A -> rec_app R A = rec_st B")) #"ws_isSet (rec_app R A)"
			'(cases (Lsyl (!! rec_setTr y) h) (Lsyl (mpi (ws_natSet pZeroNat) (!! eximd y (bi2d Teqeq2))) rec_appNSet)))
		(theorem F pub rec_ifSet ((p wff) (A B class) (bound y set)) #"ws_isSet A -> ws_isSet B -> ws_isSet (ws_if p A B)"
			'(cases
				(exp @ exp @ Lmpd (Lsyl anr anl) (Lsyl (!! eximd y (bi2d Teqeq2)) (Lsyl ws_ifT anll)))
				(exp @ exp @ Lmpd anr (Lsyl (!! eximd y (bi2d Teqeq2)) (Lsyl ws_ifF anll)))))
		(theorem F pub rec_msSet ((A class) (bound a b set)) #"ws_isSet A -> ws_isSet (ms A)"
			'(!! eex a (mpi (!! eximi b mSuccBridge (! successorExists a b)) (Lsyl (!! eximd b (bi2d Teqeq2)) (Lsyl Tsuceq Teqcom)))))
		(theorem F pub rec_mzSet () #"ws_isSet mz" '(ws_natSet pZeroNat))

		# --Results of a fuel loop: done with a value, or failed when the fuel is out
		(def F rec_fail () class #"ws_pr mz mz")
		(def F rec_done ((V class)) class #"ws_pr (ms mz) V")
		(theorem F pub rec_doneNe ((V class)) #"~ rec_done V = rec_fail"
			'(con3 (Lsyl anl ws_prInj) (pPeano1 pZeroNat)))
		(theorem F pub rec_doneInj ((V W class)) #"rec_done V = rec_done W -> V = W" '(Lsyl anr ws_prInj))
		(theorem F pub rec_failSet () #"ws_isSet rec_fail" '(ws_prSet rec_mzSet rec_mzSet))
		(theorem F pub rec_doneSet ((V class)) #"ws_isSet V -> ws_isSet (rec_done V)" '(ws_prSet (!! rec_msSet a b rec_mzSet)))))
