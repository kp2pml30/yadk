# What a good body is, by the last rule of `lpg_rule`
(define-library (frontend lisp push rules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source once) grows)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push good) rule)
		(prefix (only (frontend lisp push sim) F) frontend/lisp/push/sim:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/rules"))
		(import-unit F frontend/lisp/push/sim:F)
		(def F local lpqStep ((P M class) (i y set) (dummy a b c e f g h j k l m n o p q r s t x set)) wff rule)
		(theorem F lpqStepC ((P M class) (i y j x set)) #"i = j /\ y = x -> (lpqStep P M i y <-> lpqStep P M j x)" (proof (by congr)))
		(theorem F lpqAt ((P M class) (i y set)) #"iterEdge i y (lpg_rule P M) <-> lpqStep P M i y"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8 d9 e1 e2 e3 e4 e5 e6 e7 e8 e9 f1)
				`(!! relationAt i1 y1 @ exp @ Lsyl lpqStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F lpqOpC ((M S T E D G H F O class)) #"S = T /\ (E = D /\ (G = H /\ F = O)) -> (lpg_op M S E G F <-> lpg_op M T D H O)" (proof (by congr)))
		(theorem F lpqGroupC ((M S T R Q D E class)) #"S = T /\ (R = Q /\ D = E) -> (lpg_group M S R D <-> lpg_group M T Q E)" (proof (by congr)))
		(theorem F lpqOrderC ((L K N M R S class)) #"L = K /\ (N = M /\ R = S) -> (lpg_order L N R <-> lpg_order K M S)" (proof (by congr)))
		(theorem F lpqSavesC ((G H K I L M A B N O R S class))
			#"G = H /\ (K = I /\ (L = M /\ (A = B /\ (N = O /\ R = S)))) -> (lpg_saves G K L A N R <-> lpg_saves H I M B O S)" (proof (by congr)))
		(theorem F lpqMsC ((A B class)) #"A = B -> (xSet (ms A) <-> xSet (ms B))" (proof (by congr)))
		(theorem F lpqMsSet ((N class) (hn #"xSet N")) #"xSet (ms N)"
			'(ax_mp tru (!! opsUse n1 (La1i hn) (mpbid (Lsyl lpqMsC anr) (La1i smMsSet)))))
		(theorem F lpqBlockC ((P A B T U J K class)) #"A = B /\ (T = U /\ J = K) -> (lpg_block P A T J <-> lpg_block P B U K)" (proof (by congr)))
		(define contents '(lpg_op lpg_group lpg_order lpg_saves lpg_block lpg_rest (sets lpqMsSet) (same lpqOpC lpqGroupC lpqOrderC lpqSavesC lpqBlockC)))
		(theorem F lpqMore ((P M class) (r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lpqStep P M r y -> lpqStep P M s y"
			`(:steps (by decide ,@contents)))
		(theorem F lpqMono ((P M class)) #"sx_mono (lpg_rule P M)" (grows 'lpqAt 'lpqMore))
		(theorem F lpqInv ((P M X class) (Q wff) (bound i u y set)
				(h #"(A. u (u es. i -> u ec. sxuOf (lpg_rule P M)) /\ lpqStep P M i y) /\ y = X -> Q"))
			#"sx_ind (lpg_rule P M) X -> Q"
			'(!! sxuInv y i u lpqMono (Lsyl h (anim1 (anim2 (bi1i lpqAt))))))

		# -- The 10 rules of an expression
		(def F local lpqOp ((M E S G K F J class) (dummy o set)) wff #"E. o (J = yb_let F o (ll_return K F) /\ lpg_op M S E G o)")
		(def F local lpqCall ((P M E S G K F J class) (dummy a set)) wff #"E. a (E = lm_call a /\ lpg_spine P M a S G K F mz J)")
		(def F local lpqIf ((P M E S G K F J class) (dummy a b c o l h set)) wff
			(flat #"E. a E. b E. c E. o E. l E. h ((E = lm_if a b c /\ J = yb_let F o (lpg_choose F (ms F) l h)) /\
				(lpg_op M S a G o /\ (lpg_expr P M b S G K (ms (ms F)) l /\ lpg_expr P M c S G K (ms (ms F)) h)))"))
		(def F local lpqIfFrame ((P M E S G K F J class) (dummy a b c n l h m set)) wff
			(flat #"E. a E. b E. c E. n E. l E. h E. m ((E = lm_if a b c /\ J = yb_let F (ll_frame n (yb_set (yb_set mz u1 G) u2 K)) m) /\
				(lpg_expr P M a S G F (ms F) m /\ (lpg_block P n (lpg_rest (Tb1 u1)) (lpg_choose mz (Tb1 u1) l h) /\
					(lpg_expr P M b S u1 u2 u4 l /\ lpg_expr P M c S u1 u2 u4 h))))"))
		(def F local lpqSeq ((P M E S G K F J class) (dummy a b o l set)) wff
			(flat #"E. a E. b E. o E. l ((E = lm_seq a b /\ J = yb_let F o l) /\ (lpg_op M S a G o /\ lpg_expr P M b S G K (ms F) l))"))
		(def F local lpqSeqFrame ((P M E S G K F J class) (dummy a b n l m set)) wff
			(flat #"E. a E. b E. n E. l E. m ((E = lm_seq a b /\ J = yb_let F (ll_frame n (yb_set (yb_set mz u1 G) u2 K)) m) /\
				(lpg_expr P M a S G F (ms F) m /\ (lpg_block P n (lpg_rest (Tb1 u1)) l /\ lpg_expr P M b S u1 u2 (Tb1 u1) l)))"))
		(def F local lpqRec ((P M E S G K F J class) (dummy r t a l set)) wff
			(flat #"E. r E. t E. a E. l ((E = lm_rec t a /\ J = yb_let F (ll_rec r G) l) /\ (lpg_group M S r t /\ lpg_expr P M a (lpr_group r t S) F K (ms F) l))"))
		(def F local lpqLet ((P M E S G K F J class) (dummy n a b o l set)) wff
			(flat #"E. n E. a E. b E. o E. l ((E = lt_let n a b /\ J = yb_let F o (yb_let (ms F) (ll_bind G F) l)) /\
				(lpg_op M S a G o /\ lpg_expr P M b (lpr_args (lm_qArg n lm_qEnd) S) (ms F) K (ms (ms F)) l))"))
		(def F local lpqLetFrame ((P M E S G K F J class) (dummy x a b n l m set)) wff
			(flat #"E. x E. a E. b E. n E. l E. m ((E = lt_let x a b /\ J = yb_let F (ll_frame n (yb_set (yb_set mz u1 G) u2 K)) m) /\
				(lpg_expr P M a S G F (ms F) m /\ (lpg_block P n (lpg_rest (Tb1 u1)) (yb_let (Tb1 u1) (ll_bind u1 mz) l) /\
					lpg_expr P M b (lpr_args (lm_qArg x lm_qEnd) S) (Tb1 u1) u2 u4 l)))"))
		(def F local lpqCut ((P M E S G K F J class) (dummy n l set)) wff
			(flat #"E. n E. l (J = yb_let F (ll_frame n (yb_set (yb_set mz u1 G) u2 K)) (yb_let (ms F) (ll_const lm_nil) (ll_return F (ms F))) /\
				(lpg_block P n (lpg_rest (Tb1 u1)) l /\ lpg_expr P M E S u1 u2 (Tb1 u1) l))"))
		(define (last-step form out)
			(str "(A. u (u es. i -> u ec. sxuOf (lpg_rule P M)) /\\ lpqStep P M i z) /\\ z = " form " -> " out))
		(define expr
			(str "lpqOp M e s g k f j \\/ lpqCall P M e s g k f j \\/ lpqIf P M e s g k f j \\/ lpqIfFrame P M e s g k f j \\/ lpqSeq P M e s g k f j \\/ lpqSeqFrame P M e s g k f j \\/ "
				"lpqRec P M e s g k f j \\/ lpqLet P M e s g k f j \\/ lpqLetFrame P M e s g k f j \\/ lpqCut P M e s g k f j"))
		(theorem F lpqExprStep ((P M class) (e s g k f j i z set) (bound u set)) (last-step "lpg_isE e s g k f j" expr)
			`(:steps (by decide ,@contents)))
		(theorem F lpqExpr ((P M class) (e s g k f j set)) (str "lpg_expr P M e s g k f j -> " expr) '(!! lpqInv i u z lpqExprStep))

		# -- The 3 rules of a spine
		(def F local lpqEnd ((E K L J class) (dummy h r set)) wff #"E. h E. r ((E = lm_end /\ J = ll_apply h r K) /\ lpg_order L mz (pr h r))")
		(def F local lpqArg ((P M E S G K F L J class) (dummy a b o m set)) wff
			(flat #"E. a E. b E. o E. m ((E = lm_arg a b /\ J = yb_let F o m) /\ (lpg_op M S a G o /\ lpg_spine P M b S G K (ms F) (pr L F) m))"))
		(def F local lpqArgFrame ((P M E S G K F L J class) (dummy a b h m n p q r set)) wff
			(flat #"E. a E. b E. h E. m E. n E. p E. q E. r ((E = lm_arg a b /\ J = yb_let F (ll_frame n p) m) /\
				(lpg_expr P M a S G F (ms F) m /\ (lpg_saves G K L p q r /\ (lpg_block P n (lpg_rest q) h /\ lpg_spine P M b S u1 u2 q (pr r mz) h))))"))
		(define spine "lpqEnd e k l j \\/ lpqArg P M e s g k f l j \\/ lpqArgFrame P M e s g k f l j")
		(theorem F lpqSpineStep ((P M class) (e s g k f l j i z set) (bound u set)) (last-step "lpg_isA e s g k f l j" spine)
			`(:steps (by decide ,@contents)))
		(theorem F lpqSpine ((P M class) (e s g k f l j set)) (str "lpg_spine P M e s g k f l j -> " spine) '(!! lpqInv i u z lpqSpineStep))))
