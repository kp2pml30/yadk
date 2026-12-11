# Transpiled once from R3.1.1/stage/R2.2-zf.1b/path/path.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1b path path)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1b run step) F) R3.1.1/stage/R2.2-zf.1b/run/step:))
	(export F)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1b/path/path"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/run/step:F)
		# The edge relation of `ws_step` between set states
		(def F ws_edge ((M B class) (dummy x y set)) class #"relationClass x y (ws_step M B x y)")
		# `K` genuine edges lead from `S` to `T`; terminal states have no edge, so there is no stutter
		(def F ws_steps ((M B K S T class) (dummy k s t set)) wff
			#"E. s E. t E. k (s = S /\ t = T /\ k = K /\ finiteNat k /\ foldVal s (ws_edge M B) k t)")
		(def F ws_reach ((M B S T class) (dummy k set)) wff #"E. k ws_steps M B k S T")
		# `K` applications of the total `ws_next` (terminal states map to themselves)
		(def F ws_nextRel ((M B class) (dummy x y set)) class #"relationClass x y (y = ws_next M B x)")
		(def F ws_iter ((M B K S T class) (dummy k s t set)) wff
			#"E. s E. t E. k (s = S /\ t = T /\ k = K /\ finiteNat k /\ foldVal s (ws_nextRel M B) k t)")
		(theorem F ws_stepCong ((M B A A2 C C2 class))
			#"A = A2 -> C = C2 -> (ws_step M B A C <-> ws_step M B A2 C2)"
			'(exp @ aneqd (Lsyl ws_liveCong anl) (Teqeqd anr (Lsyl ws_nextCong anl))))
		(theorem F ws_edgeAt ((M B class) (x y set)) #"iterEdge x y (ws_edge M B) <-> ws_step M B x y"
			(fresh '(relationAt @ exp @ sylc ws_stepCong (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))))
		(theorem F ws_nextAt ((M B class) (x y set)) #"iterEdge x y (ws_nextRel M B) <-> y = ws_next M B x"
			(fresh
				'(relationAt @ exp @ Teqeqd (Lsyl (bi2i mSetEq) anr)
					(Lsyl ws_nextCong (Lsyl (bi2i mSetEq) anl)))))
		(theorem F ws_edgeI ((M B A C class) (t c set))
			#"ws_step M B A C -> t = A -> c = C -> iterEdge t c (ws_edge M B)"
			'(exp @ exp @ Lsyl (bi2i ws_edgeAt) @ mpbid
				(sylc ws_stepCong (Lsyl Teqcom anlr) (Lsyl Teqcom anr)) anll))
		(theorem F ws_nextI ((M B A class) (t c set))
			#"t = A -> c = ws_next M B A -> iterEdge t c (ws_nextRel M B)"
			'(exp @ Lsyl (bi2i ws_nextAt) @ mEqTrd anr (Lsyl ws_nextCong (Lsyl Teqcom anl))))
		(theorem F ws_edgeUnique ((M B class)) #"rightUnique (ws_edge M B)"
			(fresh
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi1i mSetEq) @ sylc Teqtr4
					(Lsyl anr (Lsyl (bi1i ws_edgeAt) anl)) (Lsyl anr (Lsyl (bi1i ws_edgeAt) anr)))))
		(theorem F ws_nextUnique ((M B class)) #"rightUnique (ws_nextRel M B)"
			(fresh
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ exp @ Lsyl (bi1i mSetEq) @ sylc Teqtr4
					(Lsyl (bi1i ws_nextAt) anl) (Lsyl (bi1i ws_nextAt) anr))))
		(theorem F ws_monoAt ((M B class) (z n v set) (bound a b set))
			#"iterEdge n v (relationClass a b (foldVal z (ws_nextRel M B) a b)) <-> foldVal z (ws_nextRel M B) n v"
			(fresh '(relationAt @ exp @ bitrd (Lsyl foldL anl) (Lsyl foldR anr))))
		(theorem F ws_monoStable ((M B class) (z set) (bound a b set))
			#"foldStable z (ws_edge M B) (relationClass a b (foldVal z (ws_nextRel M B) a b))"
			(fresh
				'(iani (!! ax_gen e @ Lsyl (bi2i ws_monoAt) foldZero)
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl (bi2i ws_monoAt)
						@ Lmpd (Lsyl (bi2i ws_nextAt) @ Lsyl anr @ Lsyl (bi1i ws_edgeAt) anr) @ sylc foldSucc
						(Lsyl (bi1i ws_monoAt) anll) anlr))))
		(theorem F ws_foldMono ((M B class) (z n v set))
			#"foldVal z (ws_edge M B) n v -> foldVal z (ws_nextRel M B) n v"
			(fresh '(Lsyl (bi1i ws_monoAt) (ax_mp ws_monoStable foldInduction))))
		(theorem F ws_foldBaseEq ((a b set) (R class) (n v set))
			#"a =s b -> (foldVal a R n v <-> foldVal b R n v)"
			(fresh
				'(!! exeqd C @ aneq2d @ !! aleqd I @ imeq1d @ aneq1d @ !! aleqd e @ imeq2d @ imeqd cellR cellR)))
		(theorem F ws_runE
			((R K S T class) (G Q wff) (bound s t k set)
				(h #"G /\ (s = S /\ t = T /\ k = K /\ finiteNat k /\ foldVal s R k t) -> Q"))
			#"G -> E. s E. t E. k (s = S /\ t = T /\ k = K /\ finiteNat k /\ foldVal s R k t) -> Q"
			'(Lcom12 @ !! eex s @ !! eex t @ !! eex k @ Lcom12 @ exp h))
		(theorem F ws_runI
			((R K S T class) (bound s t k set) (G (wff s t k))
				(h #"G -> s = S /\ t = T /\ k = K /\ finiteNat k /\ foldVal s R k t"))
			#"G -> E. s E. t E. k (s = S /\ t = T /\ k = K /\ finiteNat k /\ foldVal s R k t)"
			'(Lsyl (!! iex s) @ Lsyl (!! iex t) @ Lsyl (!! iex k) h))
		(theorem F ws_stepsRunEq
			((R K S T K2 S2 T2 class) (G wff) (bound s t k set) (hK #"G -> K = K2") (hS #"G -> S = S2")
				(hT #"G -> T = T2"))
			#"G -> (E. s E. t E. k (s = S /\ t = T /\ k = K /\ finiteNat k /\ foldVal s R k t) <-> E. s E. t E. k (s = S2 /\ t = T2 /\ k = K2 /\ finiteNat k /\ foldVal s R k t))"
			'(!! exeqd s @ !! exeqd t @ !! exeqd k @ aneq1d @ aneq1d @ aneqd
				(aneqd (Lsyl Teqeq2 hS) (Lsyl Teqeq2 hT)) (Lsyl Teqeq2 hK)))
		(theorem F ws_reachE ((M B S T class) (G Q wff) (bound k set) (h #"G /\ ws_steps M B k S T -> Q"))
			#"G -> ws_reach M B S T -> Q"
			'(Lcom12 @ !! eex k @ Lcom12 @ exp h))
		(theorem F ws_reachCong ((M B S T S2 T2 class) (G wff) (hS #"G -> S = S2") (hT #"G -> T = T2"))
			#"G -> (ws_reach M B S T <-> ws_reach M B S2 T2)"
			(fresh '(!! exeqd k @ ws_stepsRunEq (La1i mEqId) hS hT)))
		(theorem F ws_reflBody ((R S class) (bound s t k set))
			#"s = S /\ t =s s /\ zEmpty k -> s = S /\ t = S /\ k = mz /\ finiteNat k /\ foldVal s R k t"
			'(iand
				(iand (iand (iand anll (mEqTrd (Lsyl (bi2i mSetEq) anlr) anll)) (Lsyl mZeroBridge anr))
					(Lsyl finiteZero anr)) (mpbid (Lsyl foldR (Lsyl eqcom anlr)) (Lsyl foldZero anr))))
		(theorem F ws_runNextE
			((R K S A C class) (G wff) (bound s t k c m set) (hE #"G -> t = A -> c = C -> iterEdge t c R"))
			#"G /\ (s = S /\ t = A /\ k = K /\ finiteNat k /\ foldVal s R k t) /\ c = C /\ zSucc k m -> s = S /\ c = C /\ m = ms K /\ finiteNat m /\ foldVal s R m c"
			'(iand
				(iand
					(iand (iand (Lsyl an4l (Lsyl anr anll)) anlr)
						(mEqTrd (Lsyl mSuccBridge anr) (Lsyl Tsuceq (Lsyl anllr (Lsyl anr anll)))))
					(sylc finiteStep (Lsyl anlr (Lsyl anr anll)) anr))
				(Lmpd (Lmpd anlr (Lmpd (Lsyl an3lr (Lsyl anr anll)) (Lsyl hE (Lsyl anl anll))))
					(sylc foldSucc (Lsyl anr (Lsyl anr anll)) anr))))
		(theorem F ws_foldUnique ((R S K A C class) (bound s1 t1 k1 s2 t2 k2 set) (hR #"rightUnique R"))
			#"s1 = S /\ t1 = A /\ k1 = K /\ finiteNat k1 /\ foldVal s1 R k1 t1 -> s2 = S /\ t2 = C /\ k2 = K /\ finiteNat k2 /\ foldVal s2 R k2 t2 -> A = C"
			'(exp @ mEqTrd (Lsyl Teqcom (Lsyl an3lr anl)) @ mEqTrd
				(Lsyl (bi2i mSetEq) @ Lmpd
					(mpbird
						(Lsyl ws_foldBaseEq @ Lsyl (bi1i mSetEq) @ sylc Teqtr4 (Lsyl an4l anl) (Lsyl an4l anr))
						@ mpbird
						(Lsyl foldL @ Lsyl (bi1i mSetEq) @ sylc Teqtr4 (Lsyl anllr anl) (Lsyl anllr anr))
						(Lsyl anr anr)) @ sylc (ax_mp hR foldFunction) (Lsyl anlr anl) (Lsyl anr anl))
				(Lsyl an3lr anr)))
		(theorem F pub ws_stepsRefl ((M B S class)) #"ws_isSet S -> ws_steps M B mz S S"
			(fresh
				'(!! eex s @ !! opsUse t (La1i ax_6) @ !! opsUse k (La1i emptySet) @ !! ws_runI s t k
					ws_reflBody)))
		(theorem F pub ws_stepsNext ((M B K S A C class))
			#"ws_steps M B K S A -> ws_step M B A C -> ws_isSet C -> ws_steps M B (ms K) S C"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl anl anl) @ !! ws_runE s t k @ !! opsUse c (Lsyl anr anl) @ !! opsUse
					m (La1i successorExists) @ !! ws_runI s c m @ ws_runNextE @ Lsyl ws_edgeI (Lsyl anr anl))))
		(theorem F pub ws_stepsNat ((M B K S T class)) #"ws_steps M B K S T -> pNat K"
			(fresh '(Lmpd Lid @ !! ws_runE s t k @ Lsyl (!! iex k) @ iand (Lsyl anlr anr) (Lsyl anllr anr))))
		(theorem F pub ws_stepsUnique ((M B K S A C class))
			#"ws_steps M B K S A -> ws_steps M B K S C -> A = C"
			(fresh
				'(exp @ Lmpd anl @ !! ws_runE s1 t1 k1 @ Lmpd (Lsyl anr anl) @ !! ws_runE s2 t2 k2 @ sylc
					(ws_foldUnique ws_edgeUnique) (Lsyl anr anl) anr)))
		(theorem F pub ws_stepsReach ((M B K S T class)) #"ws_steps M B K S T -> ws_reach M B S T"
			(fresh
				'(Lmpd Lid @ !! ws_runE s t k @ Lsyl (!! iex k) @ mpbid
					(ws_stepsRunEq (Lsyl Teqcom (Lsyl anllr anr)) (La1i mEqId) (La1i mEqId)) anl)))
		(theorem F pub ws_reachRefl ((M B S class)) #"ws_isSet S -> ws_reach M B S S"
			'(Lsyl ws_stepsReach ws_stepsRefl))
		(theorem F pub ws_reachNext ((M B S A C class))
			#"ws_reach M B S A -> ws_step M B A C -> ws_isSet C -> ws_reach M B S C"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl anl anl) @ !! ws_reachE k @ Lsyl ws_stepsReach @ Lmpd (Lsyl anr anl)
					@ sylc ws_stepsNext anr (Lsyl anlr anl))))
		# Paths of length `x` from any `y` extend reachability from `S`
		(def F local ws_transP ((M B S class) (dummy c x y set)) class
			#"{x | A. y A. c (foldVal y (ws_edge M B) x c -> ws_reach M B S y -> ws_reach M B S c)}")
		(theorem F ws_transAt ((M B S class) (n set) (bound y c set))
			#"n ec. ws_transP M B S <-> A. y A. c (foldVal y (ws_edge M B) n c -> ws_reach M B S y -> ws_reach M B S c)"
			(fresh '(!! foldBeta x @ !! aleqd y @ !! aleqd c @ imeq1d foldL)))
		(theorem F ws_transGet ((M B S class) (n set) (bound y c set))
			#"n ec. ws_transP M B S -> foldVal y (ws_edge M B) n c -> ws_reach M B S y -> ws_reach M B S c"
			'(Lsyl (!! eal c) @ Lsyl (!! eal y) @ bi1i ws_transAt))
		(theorem F ws_transBase ((M B S class) (bound e set)) #"zEmpty e -> e ec. ws_transP M B S"
			(fresh
				'(Lsyl (bi2i ws_transAt) @ !! iald y @ !! iald c @ exp @ exp @ mpbid
					(ws_reachCong (La1i mEqId)
						(Lsyl (bi2i mSetEq) @ Lsyl eqcom @ mpbid (Lsyl foldZeroEq anll) anlr)) anr)))
		(theorem F ws_transStep ((M B S class) (bound a b set))
			#"a ec. ws_transP M B S -> zSucc a b -> b ec. ws_transP M B S"
			(fresh
				'(exp @ Lsyl (bi2i ws_transAt) @ !! iald y @ !! iald c @ exp @ exp @ !! opsUse v
					(mpbid (Lsyl foldSuccEq (Lsyl anr anll)) anlr) @ Lmpd (La1i ws_setSet) @ sylc ws_reachNext
					(Lmpd anlr (sylc ws_transGet (Lsyl anl an3l) anrl)) (Lsyl (bi1i ws_edgeAt) anrr))))
		(theorem F ws_transInd ((M B S class)) #"zIndC (ws_transP M B S)"
			(fresh '(iani (!! ax_gen e ws_transBase) (!! ax_gen a @ !! ax_gen b ws_transStep))))
		(theorem F pub ws_reachTrans ((M B S A C class))
			#"ws_reach M B S A -> ws_reach M B A C -> ws_reach M B S C"
			(fresh
				'(exp @ Lmpd anr @ !! ws_reachE j @ Lmpd anr @ !! ws_runE s t k @ mpbid
					(ws_reachCong (La1i mEqId) (Lsyl an3lr anr)) @ Lmpd
					(mpbid (ws_reachCong (La1i mEqId) (Lsyl Teqcom (Lsyl an4l anr))) (Lsyl anl anll)) @ sylc
					ws_transGet (Lsyl (ax_mp ws_transInd finiteInduction) (Lsyl anlr anr)) (Lsyl anr anr))))
		(theorem F ws_reachSetL ((M B A C class)) #"ws_reach M B A C -> ws_isSet A"
			(fresh
				'(Lmpd Lid @ !! ws_reachE j @ Lmpd anr @ !! ws_runE s t k @ Lsyl (!! iex s) @ Lsyl an4l anr)))
		(theorem F pub ws_reachPrefix ((M B S A C class))
			#"ws_isSet S -> ws_step M B S A -> ws_reach M B A C -> ws_reach M B S C"
			'(exp @ exp @ sylc ws_reachTrans
				(Lmpd (Lsyl ws_reachSetL anr) @ sylc ws_reachNext (Lsyl ws_reachRefl anll) anlr) anr))
		(theorem F pub ws_iterZero ((M B S class)) #"ws_isSet S -> ws_iter M B mz S S"
			(fresh
				'(!! eex s @ !! opsUse t (La1i ax_6) @ !! opsUse k (La1i emptySet) @ !! ws_runI s t k
					ws_reflBody)))
		(theorem F pub ws_iterSucc ((M B K S A class))
			#"ws_iter M B K S A -> ws_isSet (ws_next M B A) -> ws_iter M B (ms K) S (ws_next M B A)"
			(fresh
				'(exp @ Lmpd anl @ !! ws_runE s t k @ !! opsUse c (Lsyl anr anl) @ !! opsUse m
					(La1i successorExists) @ !! ws_runI s c m @ ws_runNextE @ La1i ws_nextI)))
		(theorem F pub ws_iterUnique ((M B K S A C class)) #"ws_iter M B K S A -> ws_iter M B K S C -> A = C"
			(fresh
				'(exp @ Lmpd anl @ !! ws_runE s1 t1 k1 @ Lmpd (Lsyl anr anl) @ !! ws_runE s2 t2 k2 @ sylc
					(ws_foldUnique ws_nextUnique) (Lsyl anr anl) anr)))
		(theorem F pub ws_stepsIter ((M B K S T class)) #"ws_steps M B K S T -> ws_iter M B K S T"
			(fresh '(eximi @ eximi @ eximi @ iand anl (Lsyl ws_foldMono anr))))))
