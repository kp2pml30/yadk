# Transpiled once from R3.1.3/fg/bnd.mm1 at 53d8059; this is the source
(define-library (frontend wasm module bnd)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module top) F) frontend/wasm/module/top:)
		(rename (only (frontend wasm tactic rules) top-cc) (top-cc ws-cc))
		(only (model yair irTyping) irt-app irt-expn irt-pj))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/bnd"))
		(import-unit F frontend/wasm/module/top:F)
		# Code `d` is `c` itself or a successor of a code in `u`
		(def F local fgn_nx ((u v set) (dummy c d set)) wff
			#"A. d (d es. v <-> d es. u \/ E. c (c es. u /\ fe_succ c d))")
		(def F local fgn_R ((dummy a b set)) class #"relationClass a b (fgn_nx a b)")
		# `c` lies in some finite stage of the closure from the root bound `z`
		(def F local fgn_q ((z c set) (dummy n v set)) wff
			#"E. n E. v (finiteNat n /\ foldVal z fgn_R n v /\ c es. v)")
		# Bounds: replacement, one set, a set itself, weakening, union
		(theorem F fgn_rep ((bound x y z set) (a set) (F (class y)) (h #"ir_isSet F"))
			#"E. x A. z (E. y (y es. a /\ z = F) -> z es. x)"
			'(!! eximi x (!! alimi z Lbi2)
				(ax_mp
					(!! ax_gen y
						(!! eximi x (!! iald z (exp (Lsyl (bi1i mSetEq) (sylc Teqtr4 anr anl))))
							(!! sv_isE x h))) (!! ax_rep x y z))))
		(theorem F fgn_one ((A class) (bound x z set) (h #"ir_isSet A")) #"E. x A. z (z = A -> z es. x)"
			'(ax_mp (!! sv_isE a h)
				(!! eex a @ mpi (! pairExists a a x) @ !! eximd x @ exp @ !! iald z @ exp @ mpbird
					(Lsyl upAt anlr) (Lsyl orl (Lsyl (bi1i mSetEq) (sylc Teqtr4 anr anll))))))
		(theorem F fgn_self ((u set) (bound x z set)) #"E. x A. z (z es. u -> z es. x)"
			'(! put1 x u _ (!! iald z (Lsyl ax_9 eqcom))))
		(theorem F fgn_wk ((bound x z set) (p q (wff z)) (h #"p -> q") (b #"E. x A. z (q -> z es. x)"))
			#"E. x A. z (p -> z es. x)"
			'(!! eximi x (!! alimi z (imim1i h)) b))
		(theorem F fgn_wkC ((bound x z set) (p q (wff z)))
			#"A. z (p -> q) -> E. x A. z (q -> z es. x) -> E. x A. z (p -> z es. x)"
			'(!! eximd x (!! al2imi z imim1)))
		(theorem F fgn_join
			((bound x u v z set) (p q (wff z)) (h1 #"E. u A. z (p -> z es. u)")
				(h2 #"E. v A. z (q -> z es. v)"))
			#"E. x A. z (p \/ q -> z es. x)"
			'(ax_mp h2 @ ax_mp h1 @ !! eex u @ Lcom12 @ !! eex v @ exp @ !! opsUse w
				(La1i (! pairExists u v w)) @ mpi (! ax_un x y t w) @ !! eximd x @ exp @ Lmpd
				(Lsyl (bi2i alan) (iand (Lsyl anr anll) (Lsyl anl anll))) @ Lsyl
				(!! alimd z @ exp @ eord
					(exp @ Lmpd (Lsyl upLeft an3l)
						(Lmpd (Lmpd anr (Lsyl anl anlr)) (Lsyl fgl_fUnAt anllr)))
					(exp @ Lmpd (Lsyl upRight an3l)
						(Lmpd (Lmpd anr (Lsyl anr anlr)) (Lsyl fgl_fUnAt anllr)))) (iand anlr anr)))
		(theorem F fgn_sep ((bound x z set) (a set) (p (wff z)))
			#"A. z (p -> z es. a) -> E. x A. z (z es. x <-> p)"
			'(mpi (! separate a x z p) (!! eximd x (!! al2imi z (Lsyl (Lcom12 bitr) bian1a)))))
		# One step: the successors of the codes in a set form a set
		(theorem F fgn_succG ((c d set))
			#"fe_succ c d -> ((d = fe_set (fe_rest c) \/ d = fe_set (ws_snd (fe_imm c))) \/ d = fe_set (fe_brCode (fe_imm c) (fe_rest c))) \/ d = fe_set (fe_brCode (ws_pred (fe_imm c)) mz)"
			'(ax_mp anr (ax_mp (ax_mp anr (ax_mp (ax_mp anr (ax_mp Lid orim)) orim)) orim)))
		(theorem F fgn_succE ((u set) (bound c d set))
			#"E. c (c es. u /\ fe_succ c d) -> ((E. c (c es. u /\ d = fe_set (fe_rest c)) \/ E. c (c es. u /\ d = fe_set (ws_snd (fe_imm c)))) \/ E. c (c es. u /\ d = fe_set (fe_brCode (fe_imm c) (fe_rest c)))) \/ E. c (c es. u /\ d = fe_set (fe_brCode (ws_pred (fe_imm c)) mz))"
			'(Lsyl (Lsyl (ax_mp (Lsyl (ax_mp (bi1i exor) orim1) (bi1i exor)) orim1) (bi1i exor)) @ !! eximi c
				@ Lmpd (Lsyl fgn_succG anr) @ eord
				(eord
					(eord (exp @ Lsyl orl @ Lsyl orl @ Lsyl orl (iand anll anr))
						(exp @ Lsyl orl @ Lsyl orl @ Lsyl orr (iand anll anr)))
					(exp @ Lsyl orl @ Lsyl orr (iand anll anr))) (exp @ Lsyl orr (iand anll anr))))
		(theorem F fgn_succB ((u set) (bound x c d set))
			#"E. x A. d (d es. u \/ E. c (c es. u /\ fe_succ c d) -> d es. x)"
			'(fgn_wk (ax_mp fgn_succE orim2)
				(!! fgn_join _ aux1 _ _ fgn_self
					(!! fgn_join aux2 aux3 aux8 _
						(fgn_join (!! fgn_join aux4 aux5 aux6 _ (fgn_rep fev_setS) (fgn_rep fev_setS)) (!! fgn_rep aux7 _ _ fev_setS))
						(fgn_rep fev_setS)))))
		(theorem F fgn_stepEx ((u set) (bound w set)) #"E. w fgn_nx u w"
			'(ax_mp (!! fgn_succB _ aux1 aux2) (!! eex aux3 fgn_sep)))
		(theorem F fgn_edge ((u w set)) #"iterEdge u w fgn_R <-> fgn_nx u w"
			'(!! relationAt aux2 aux1 @ exp @ !! aleqd d @ bieqd (Lsyl elemEq2 anr)
				(oreqd (Lsyl elemEq2 anl) (!! exeqd c @ aneq1d @ Lsyl elemEq2 anl))))
		(theorem F fgn_uniq () #"rightUnique fgn_R"
			(with-dummies (aux1)
				'(!! ax_gen x @ !! ax_gen u @ !! ax_gen v @ exp @ Lsyl (!! ax_ext d) @ !! iald d @ sylc bitr4
					(Lsyl eal (Lsyl (bi1i fgn_edge) anl)) (Lsyl eal (Lsyl (bi1i fgn_edge) anr)))))
		(theorem F fgn_total () #"totalEdge fgn_R"
			'(!! ax_gen v (mpbir (!! exeqi w fgn_edge) fgn_stepEx)))
		# Stages: at most one per index, all in the closure set
		(theorem F fgn_fn ((z set) (bound n x v set))
			#"E. x A. v (finiteNat n /\ foldVal z fgn_R n v -> v =s x)"
			'(cases
				(Lmpd (ax_mp fgn_total foldTotal) @ !! eximd x @ exp @ !! iald v @ exp @ Lmpd anlr
					(Lmpd (Lsyl anr anr) (Lsyl (ax_mp fgn_uniq foldFunction) anll)))
				(mpi (! ax_6 x n) (!! eximd x (a1d (!! iald v (syl5 anl absurd)))))))
		(theorem F fgn_phN ((z O v set) (bound n k set))
			#"n =s k -> (n es. O /\ (finiteNat n /\ foldVal z fgn_R n v) <-> k es. O /\ (finiteNat k /\ foldVal z fgn_R k v))"
			'(aneqd elemEq (aneqd opsFiniteEq foldL)))
		(theorem F fgn_phV ((z O n set) (bound v m set))
			#"v =s m -> (n es. O /\ (finiteNat n /\ foldVal z fgn_R n v) <-> n es. O /\ (finiteNat n /\ foldVal z fgn_R n m))"
			'(aneq2d (aneq2d foldR)))
		(theorem F fgn_qCong ((z set) (bound a b set)) #"a =s b -> (fgn_q z a <-> fgn_q z b)"
			'(!! exeqd n @ !! exeqd v @ aneq2d elemEq))
		(theorem F fgn_qRoot ((z set) (bound d set)) #"d es. z -> fgn_q z d"
			'(mpi (!! emptySet n) @ Lcom12 @ !! eex n @ exp @ !! opsUse v (La1i (! ax_6 v z)) @ Lsyl
				(!! iex n) @ Lsyl (!! iex v) @ iand
				(iand (Lsyl finiteZero anll) (mpbird (Lsyl foldR anr) (Lsyl foldZero anll)))
				(mpbird (Lsyl elemEq2 anr) anlr)))
		(theorem F fgn_qSucc ((z set) (bound c d set)) #"fgn_q z c -> fe_succ c d -> fgn_q z d"
			'(!! eex n @ !! eex v @ exp @ !! opsUse m (La1i (! successorExists n m)) @ !! opsUse w
				(La1i fgn_stepEx) @ Lsyl (!! iex m) @ Lsyl (!! iex w) @ iand
				(iand (sylc finiteStep (Lsyl anll an3l) anlr)
					(Lmpd (Lsyl (bi2i fgn_edge) anr) (sylc foldSucc (Lsyl anlr an3l) anlr)))
				(mpbird (Lsyl eal anr) (Lsyl orr (Lsyl (!! iex c) (iand (Lsyl anr an3l) anllr))))))
		(theorem F fgn_sAt ((z X set) (bound a d set))
			#"A. a (a es. X <-> fgn_q z a) -> (d es. X <-> fgn_q z d)"
			'(! get a d _ _ (bi1d (bieqd elemEq fgn_qCong))))
		(theorem F fgn_inW ((z O Y W set) (bound c n2 v2 y t set))
			#"zOmega O -> A. v2 (v2 es. Y <-> E. n2 (n2 es. O /\ (finiteNat n2 /\ foldVal z fgn_R n2 v2))) -> A. y (E. t (y es. t /\ t es. Y) -> y es. W) -> fgn_q z c -> c es. W"
			'(exp @ exp @ !! opsElim n @ !! opsElim v @ exp @ Lmpd
				(mpbird (Lsyl (! get v2 v _ _ (bi1d (bieqd elemEq (!! exeqd n2 fgn_phV)))) anllr)
					(Lsyl (! put n2 n _ _ (bi2d fgn_phN))
						(iand (mpbird (Lsyl omegaFinite an3l) (Lsyl anll anr)) (Lsyl anl anr))))
				(Lmpd (Lsyl anr anr) (Lsyl fgl_fUnAt anlr))))
		(theorem F fgn_closedQ ((M class) (z X set) (bound a d set))
			#"A. d (fe_root M d -> d es. z) -> A. a (a es. X <-> fgn_q z a) -> fe_closed M X"
			'(exp @ iand
				(Lmpd anl
					(Lsyl
						(!! alimd d @ exp @ exp @ mpbird (Lsyl fgn_sAt anll) (Lsyl fgn_qRoot (Lmpd anr anlr)))
						anr))
				(Lsyl
					(!! iald c @ !! iald d @ exp @ exp @ mpbird (Lsyl fgn_sAt anll)
						(sylc fgn_qSucc (mpbid (Lsyl fgn_sAt anll) anlr) anr)) anr)))
		(theorem F fgn_closedEx ((M class) (z set) (bound x d set))
			#"A. d (fe_root M d -> d es. z) -> E. x fe_closed M x"
			'(!! opsUse O (La1i omegaExists) @ !! opsUse Y
				(La1i (ax_mp (!! ax_gen n2 (! fgn_fn z n2 Y v2)) (! ax_rep Y n2 v2 O _))) @ !! opsUse W
				(La1i (! ax_un W y t Y)) @ Lmpd
				(Lsyl fgn_sep (!! iald a (Lmpd anr (Lmpd anlr (Lsyl fgn_inW anllr))))) @ !! eximd x
				(Lsyl fgn_closedQ an3l)))
		# Roots: the constants and the function bodies, indexed inside the transitive hull of the function table
		(theorem F fgn_fstIn ((i b p q U V set) (bound y t set))
			#"zOp i b p -> A. y (E. t (y es. t /\ t es. q) -> y es. U) -> A. y (E. t (y es. t /\ t es. U) -> y es. V) -> p es. q -> i es. V"
			'(!! eex s @ !! eex w @ exp @ exp @ exp @ Lmpd
				(Lmpd anr @ Lmpd (Lsyl upLeft (Lsyl anr an3l)) @ Lsyl fgl_fUnAt anllr) @ Lmpd
				(Lsyl upLeft (Lsyl anll an3l)) @ Lsyl fgl_fUnAt anlr))
		(theorem F fgn_idxIn ((S class) (s U V set) (bound i b y t set))
			#"s = S -> A. y (E. t (y es. t /\ t es. s) -> y es. U) -> A. y (E. t (y es. t /\ t es. U) -> y es. V) -> E. b bytes_at S i b -> i es. V"
			'(exp @ exp @ !! opsElim b @ !! opsElim p @ exp @ Lmpd
				(Lsyl (bi1i mMember) (mpbird (Lsyl bCEval an3l) (Lsyl anr anr)))
				(Lmpd anlr (Lmpd anllr (Lsyl fgn_fstIn (Lsyl anl anr))))))
		(theorem F fgn_atNone ((S class) (bound i b set)) #"~ E. b bytes_at S i b -> ws_at S i = mz"
			'(Lsyl (bi2i (!! df_cleq x)) @ !! iald x @ binthd
				(ax_mp
					(Lsyl (!! eex j (!! eximi b (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) anll)) anlr)))
						(bi1i (!! ws_atAt j b))) con3) (La1i mNoBits)))
		(theorem F fgn_bodyCong ((X Y class)) #"X = Y -> fe_set (ws_body X) = fe_set (ws_body Y)"
			(mm1-proof (mm1-with-dummies (aux1) (ws-cc '(fe_set (ws_body X)) 'X))))
		(theorem F fgn_rootQ ((M class) (V set) (bound x d i set))
			#"E. x A. d (((d = fe_cInvoke \/ d = mz) \/ d = fe_cRet) \/ (E. i (i es. V /\ d = fe_set (ws_body (fe_fn M i))) \/ d = fe_set (ws_body mz)) -> d es. x)"
			'(fgn_join (!! fgn_join aux1 aux2 aux5 _ (!! fgn_join _ aux3 aux4 _ (fgn_one fev_cInvS) (fgn_one fev_mzS)) (fgn_one fev_cRetS))
				(!! fgn_join aux6 aux7 aux8 _ (fgn_rep fev_setS) (fgn_one fev_setS))))
		(theorem F fgn_rootB ((M class) (bound r d set))
			#"ws_isSet (ws_funcs M) -> E. r A. d (fe_root M d -> d es. r)"
			'(!! eex s @ !! opsUse U (La1i (! ax_un U y t s)) @ !! opsUse V (La1i (! ax_un V y t U)) @
				Lmpd (La1i (! fgn_rootQ M V r d i)) @ Lsyl fgn_wkC @ !! iald d @ orim2d @ syl6
				(Lsyl (ax_mp (bi1i exbi) orim2) (bi1i exor)) @ !! eximd i @ exp @ casesd
				(exp @ Lsyl orl @ iand (Lmpd anr (Lmpd anllr (Lmpd an3lr (Lsyl (!! fgn_idxIn _ aux1) an4l))))
					(Lsyl anr anl))
				(exp @ Lsyl orr @ mEqTrd (Lsyl anr anl) (Lsyl fgn_bodyCong (Lsyl fgn_atNone anr)))))
		(theorem F fgn_bndFun ((M class)) #"ws_isSet (ws_funcs M) -> fg_bnd M"
			'(Lsyl (!! eex aux2 (!! fgn_closedEx aux1 aux3)) fgn_rootB))
		# The reachable code lists of a module whose function table is a set form a set
		(theorem F pub fg_bndSet ((M class)) #"ws_isSet M -> fg_bnd M"
			'(Lsyl fgn_bndFun fgl_fFstSet))
		# `fg_bnd` holds for every valid module (its function table is a finite sequence, so a set)
		(theorem F pub fg_bndAll ((M class)) #"ws_valid M -> fg_bnd M"
			(with-dummies (aux1 aux2 aux3) '(Lsyl fgn_bndFun (Lsyl (eex ws_seqSet) anlr))))
		# `fe_simGen` without the `fg_bnd` hypothesis
		(theorem F pub fe_simGen2 ((M B D Args class) (c w set))
			#"ws_valid M -> fg_deep M D -> fg_room M B D -> fg_stk (ws_params (fe_fn M mz)) Args -> fe_world word_V (fe_prog M) B w -> fe_mentry M Args c w -> fe_simAll word_V M (fe_prog M) B Args c"
			(mm1-proof
				(let* ((p (lambda (i) (irt-pj 6 i))))
					(refine
						(irt-expn 6
							(irt-app 'fe_simGen (p 1) (p 2) (p 3) (list 'Lsyl 'fg_bndAll (p 1)) (p 4) (p 5)
								(p 6)))))))))
