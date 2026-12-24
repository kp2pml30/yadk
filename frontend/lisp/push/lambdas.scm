# The code of `(lambda P B)`: 1 block more than the code of B, and its closure
(define-library (frontend lisp push lambdas)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push opens) F) frontend/lisp/push/opens:)
		(prefix (only (frontend lisp push joins) F) frontend/lisp/push/joins:)
		(prefix (only (frontend lisp push means) F) frontend/lisp/push/means:))
	(export F know)
	(begin
		(define F (unit "frontend/lisp/push/lambdas"))
		(import-unit F frontend/lisp/push/opens:F)
		(import-unit F frontend/lisp/push/joins:F)
		(import-unit F frontend/lisp/push/means:F)
		(def F local lclOf ((A P B class)) class #"sx_ldPair A (sx_ldPair P (sx_ldPair B sx_ldNil))")
		(def F local lclInner ((B L S N class)) class #"lps_code sx_lmExpr B (sx_Cons L S) sx_Z (sx_B1 sx_Z) (sx_B0 (sx_B1 sx_Z)) (nat_inc N)")
		(def F local lclParts3 ((A P B class)) wff #"sx_isLDatum A /\ (sx_isLDatum P /\ sx_isLDatum B)")
		(def F local lclKnow ((A P B L S G K F N T C class)) wff
			#"(lpcTyped (lclOf A P B) S G K F N /\ lclParts3 A P B) /\ ((lps_way sx_lmExpr A = sx_lyLambda /\ (lps_word A = sx_lwLambda /\ lps_names (lps_params P) sx_Nil = sx_Some L)) /\ lps_code sx_lmExpr (lclOf A P B) S G K F N = sx_lCode T C)")
		# the facts of `lclKnow`, from a proof P of it
		(define (know x p)
			(case x
				((a) (fst (snd (fst p)))) ((p) (fst (snd (snd (fst p))))) ((b) (snd (snd (snd (fst p))))) ((parts) (snd (fst p))) ((typed) (fst (fst p)))
				((way) (fst (fst (snd p)))) ((word) (fst (snd (fst (snd p))))) ((names) (snd (snd (fst (snd p))))) ((code) (snd (snd p)))
				(else (field x (fst (fst p))))))

		# -- The datum
		(theorem F lclShape ((A P B W class)) #"lclParts3 A P B /\ lpd_datum A = W -> lpd_datum (lclOf A P B) = lt_l3 W (lpd_datum P) (lpd_datum B)"
			(let* ((a (fst 'anl)) (p (fst (snd 'anl))) (b (snd (snd 'anl))) (nil '(La1i sx_isLDatum_ldNil)) (bs (mp* 'sx_isLDatum_ldPair b nil)))
				(tr (mp* 'lpd_datumPair a (mp* 'sx_isLDatum_ldPair p bs))
					(mp* 'lpnPairC 'anr
						(tr (mp* 'lpd_datumPair p bs) (mp* 'lpnPairC refl (tr (mp* 'lpd_datumPair b nil) (mp* 'lpnPairC refl '(La1i lpd_datumNil)))))))))
		(theorem F lclDatum ((A P B class)) #"lclParts3 A P B /\ lps_word A = sx_lwLambda -> lpd_datum (lclOf A P B) = lt_l3 lt_lambda (lpd_datum P) (lpd_datum B)"
			`(Lsyl lclShape (iand anl (mpbid ,(fst (fst (snd `(Lsyl lpn_word ,(fst 'anl))))) anr))))

		# -- The types, and the code from that of the body
		(theorem F lclNamesTy ((P L class)) #"sx_isLDatum P /\ lps_names (lps_params P) sx_Nil = sx_Some L -> lpn_isFrame L"
			'(Lsyl lcoNames (anim1 lps_paramsTy)))
		(theorem F lclTyped ((A P B L S G K F N T C class)) #"lclKnow A P B L S G K F N T C -> lpcTyped B (sx_Cons L S) sx_Z (sx_B1 sx_Z) (sx_B0 (sx_B1 sx_Z)) (nat_inc N)"
			(let ((one '(ax_mp sx_isNat_Z sx_isNat_B1)))
				(typed (know 'b 'Lid)
					(mp* 'sx_isList_Cons `(Lsyl sx_isList_el (Lsyl lclNamesTy (iand ,(know 'p 'Lid) ,(know 'names 'Lid)))) (know 'scope 'Lid))
					'(La1i sx_isNat_Z) `(La1i ,one) `(La1i (ax_mp ljNotZ (ax_mp ,one sx_isNat_B0))) `(Lsyl nat_incTy ,(know 'n 'Lid)))))
		(def F local lclCode ((P G K F N T C Y class)) wff
			#"(Y = sx_lCode (sx_arg1 Y) (sx_arg2 Y) /\ (sx_isLTerm (sx_arg1 Y) /\ sx_isList sxt_LBlock (sx_arg2 Y))) /\ (T = sx_ltLet F (sx_loClosure (lps_count P) N G) (sx_ltReturn K F) /\ C = sx_Cons (sx_lbBody N (sx_arg1 Y)) (list_append (sx_arg2 Y) sx_Nil))")
		(theorem F lclCodeOf ((A P B L S G K F N T C class)) #"lclKnow A P B L S G K F N T C -> lclCode P G K F N T C (lclInner B L S N)"
			(let* ((set (λ (x) `(Lsyl sx_indSet ,(know x 'Lid)))) (l `(Lsyl sx_indSet (Lsyl lclNamesTy (iand ,(know 'p 'Lid) ,(know 'names 'Lid)))))
					(eq (apply mp*
							(append (list 'lpq_lambda '(La1i sx_lmExpr_set) (set 'a) (set 'p) (set 'b) l) (map set '(scope g k f n))
								(list `(Lsyl sx_isLDatumSized ,(know 'datum 'Lid)) (know 'way 'Lid) (know 'names 'Lid)))))
					(split `(Lsyl lpvClosure ,(tr (sym eq) (know 'code 'Lid)))) (is (snd split))
					(inner (apply mp* (ilist 'lps_codeTy '(La1i sx_isLMode_lmExpr) (map (λ (x) (field x '(Lsyl lclTyped Lid))) '(datum scope g k f n))))))
				`(iand (Lsyl lpvCode (iand ,inner ,(fst (fst split))))
					(iand ,(tr (fst is) (mp* 'sx_ltLet_eq refl refl '(La1i sx_arg1Node)))
						,(tr (snd is) (mp* 'sx_Cons_eq refl (mp* 'list_appendEq refl '(La1i sx_arg2Node))))))))

		# -- The numbers of the blocks
		(theorem F lclNums ((N M A P B X class))
			#"((pNat N /\ (pNat A /\ (pNat P /\ pNat B))) /\ (M = ms N /\ X = pAdd u2 (pAdd A (pAdd u2 (pAdd P (pAdd u2 (pAdd B u1))))))) -> (~ paLT M N /\ ~ paLT (pAdd N X) (pAdd M B)) /\ (paLT N (pAdd N X) /\ paLT N M)"
			(proof (by lia :cert ((((0 -1)) ((0 1) (1 -1))) (((1 -1)) ((0 -1)))))))
		(theorem F lclSize ((A P B class))
			#"lclParts3 A P B -> natv (lps_size (lclOf A P B)) = pAdd u2 (pAdd (natv (lps_size A)) (pAdd u2 (pAdd (natv (lps_size P)) (pAdd u2 (pAdd (natv (lps_size B)) u1)))))"
			(let* ((nil '(La1i sx_isLDatum_ldNil)) (bs (mp* 'sx_isLDatum_ldPair (snd (snd 'Lid)) nil)) (more (λ (p) `(Taddeq2d (Taddeq2d ,p)))))
				(tr `(Lsyl ljPair (iand ,(fst 'Lid) ,(mp* 'sx_isLDatum_ldPair (fst (snd 'Lid)) bs)))
					(more (tr `(Lsyl ljPair (iand ,(fst (snd 'Lid)) ,bs)) (more (tr `(Lsyl ljPair (iand ,(snd (snd 'Lid)) ,nil)) (more '(La1i ljNil)))))))))
		(theorem F lclRange ((A P B L S G K F N T C class))
			#"lclKnow A P B L S G K F N T C -> ljSub B (nat_inc N) (lclOf A P B) N /\ (lpc_in (lclOf A P B) N (natv N) /\ ~ lpc_in B (nat_inc N) (natv N))"
			(let* ((n (know 'n 'Lid)) (size (λ (x) `(Lsyl natvNat (Lsyl lps_sizeTy ,(know x 'Lid))))) (nat `(Lsyl natvNat ,n))
					(nums `(Lsyl lclNums (iand (iand ,nat (iand ,(size 'a) (iand ,(size 'p) ,(size 'b)))) (iand (Lsyl sxa_incV ,n) (Lsyl lclSize ,(know 'parts 'Lid)))))))
				`(iand
					(Lsyl (!! ljSubOf b1) (iand (iand (iand ,(know 'b 'Lid) (Lsyl nat_incTy ,n)) (iand ,(know 'datum 'Lid) ,n)) ,(fst nums)))
					(iand (iand ,nat (iand (Lsyl ordIrrefl ,nat) ,(fst (snd nums))))
						(Lmpd ,(snd (snd nums)) (La1i (ax_mp ,(fst '(Lsyl anr Lid)) con2)))))))

		# -- The new block
		(theorem F lclOpStep ((M class) (s q e g n b x set)) #"lpr_only M b (lpr_lambda n q e s) /\ x = ll_closure n b g -> lpg_op M s (lm_lam q e) g x"
			'(:steps (by decide lpr_only (same lpiOnlyC))))
		(define F (fold (over-classes '(M)) F (list (list 'lclOpStep '(s q e g n b x) #"lpr_only M b (lpr_lambda n q e s) /\ x = ll_closure n b g -> lpg_op M s (lm_lam q e) g x"))))
		(def F local lclW ((P Q E Z class)) class #"lpr_lambda (lpd_count (lps_count P)) Q E Z")
		(theorem F lclWSet ((P class) (q e z set)) #"xSet (lclW P q e z)" '(xSetP lpnCountSet (xSetP xSetS (xSetP xSetS xSetS))))
		(def F local lclU ((W N P Q E Z class)) class #"lt_add W (pr (natv N) (lclW P Q E Z))")
		(theorem F lclExprC ((P M E S G K F H I O J class)) #"G = H /\ (K = I /\ F = O) -> (lpg_expr P M E S G K F J <-> lpg_expr P M E S H I O J)" (proof (by congr)))
		(def F local lclBodyRuns ((W B L S N E Q Z class)) wff
			#"lcoWith W B (sx_Cons L S) sx_Z (sx_B1 sx_Z) (sx_B0 (sx_B1 sx_Z)) (nat_inc N) (sx_arg1 (lclInner B L S N)) (sx_arg2 (lclInner B L S N)) E (lpr_args Q Z)")
		# the names L of the parameters P, which are Q in the machine and R in a frame, and O the names in the text
		(def F local lclFrame ((P L Q R O class)) wff #"lpg_takes Q (lpd_count (lps_count P)) R /\ lcoFrames L R O")
		(def F local lclGiven ((A P B L S G K F N T C W Q R O E Z class)) wff
			#"lclKnow A P B L S G K F N T C /\ (lclFrame P L Q R O /\ lclBodyRuns W B L S N E R Z)")
		(theorem F lclWithin ((A P B L S G K F N T C class) (w q r t e z set)) #"lclGiven A P B L S G K F N T C w q r t e z -> lpc_within (lclU w N P q e z) (lclOf A P B) N"
			`(Lsyl (!! ljWithinPart b1 w1 sxd_natvSet lclWSet)
				(iand (iand ,(fst '(Lsyl lclRange anl)) ,(fst (snd '(Lsyl lclRange anl)))) ,(fst (snd 'anr)))))
		(define code '(Lsyl lclCodeOf (Lsyl anl anl)))
		(theorem F lclTerm ((A P B L S G K F N T C class))
			#"lclKnow A P B L S G K F N T C -> lpd_term T = yb_let (natv F) (lpd_op (sx_loClosure (lps_count P) N G)) (ll_return (natv K) (natv F))"
			(let ((x (λ (x) (know x 'Lid))))
				(tr `(Lsyl lpaTermC ,(fst (snd '(Lsyl lclCodeOf Lid))))
					(tr (mp* 'lpd_termLet (x 'f) (mp* 'sx_isLOp_loClosure `(Lsyl lps_countTy ,(x 'p)) (x 'n) (x 'g)) (mp* 'sx_isLTerm_ltReturn (x 'k) (x 'f)))
						`(Lsyl lpaLetC ,(mp* 'lpd_termReturn (x 'k) (x 'f)))))))
		# the blocks of the program: the body's own and its block
		(theorem F lclBlocks ((A P B L S G K F N T C class) (p set))
			#"lclKnow A P B L S G K F N T C /\ ljIn C p -> ljIn (sx_arg2 (lclInner B L S N)) p /\ lpg_block p (natv N) lpd_body (lpd_term (sx_arg1 (lclInner B L S N)))"
			(let* ((code '(Lsyl lclCodeOf anl)) (typed (snd (fst code))) (nil '(La1i sx_isList_Nil)) (n (know 'n 'anl))
					(all `(mpbid (Lsyl (!! ljInCons x1 b1) (iand ,(mp* 'sx_isLBlock_lbBody n (fst typed)) ,(mp* 'list_appendTy (snd typed) nil '(La1i sxt_LBlockSized))))
							(mpbid (Lsyl ljBlocksC ,(snd (snd code))) anr))))
				`(iand ,(fst `(Lsyl (!! ljInAppend u3 v3 x3 l3) (iand (iand ,(snd typed) ,nil) ,(fst all)))) (iand (Lsyl natvNat ,n) (sylc xElL (La1i lpd_blockBody) ,(snd all))))))
		# what this block does in a program that has it, for any code with a lambda
		(def F local lclTakes ((P L S Q R O class)) wff #"lclFrame P L Q R O /\ lpn_isScope S")
		(def F local lclPlaced ((M P W B L S N Z class)) wff
			#"((lpc_agrees M W B (nat_inc N) /\ ljIn (sx_arg2 (lclInner B L S N)) P) /\ lpg_block P (natv N) lpd_body (lpd_term (sx_arg1 (lclInner B L S N)))) /\ lpn_scope M S Z")
		(theorem F lclBlockRun ((P B L S N class) (bound m p set) (w q r t e z set))
			#"(lclTakes P L S q r t /\ lclBodyRuns w B L S N e r z) /\ lclPlaced m p w B L S N z -> lpc_lambdas p m w /\ ljBody p m (natv N) (lclW P q e z)"
			(let* ((frame (fst 'anl)) (blocks (fst 'anr))
					(scope `(Lmpd ,(snd 'anr) (Lsyl lcoScopesAt ,(snd `(Lsyl lcoFramesAt (iand ,(snd (fst frame)) ,(snd frame)))))))
					(run `(Lmpd (Lsyl ljHereIn (iand ,(fst blocks) ,scope)) (Lsyl (!! lcoRunsAt m p) ,(snd (snd 'anl))))))
				`(iand ,(fst run)
					(Lsyl (ljBodyIn lpnCountSet xSetS xSetS xSetS xSetS sxd_trSet)
						(iand (iand ,refl ,(fst (fst frame))) (iand ,(snd blocks) (mpbid (La1i (ax_mp (iani natv_Z (iani ljOne ljTwo)) lclExprC)) ,(snd run))))))))
		(theorem F lclRun ((A P B L S G K F N T C class) (bound m p set) (w q r t e z set))
			#"lclGiven A P B L S G K F N T C w q r t e z -> lcoRun m p (lclU w N P q e z) (lclOf A P B) S G K F N T C (lm_lam q e) z"
			(let* ((h '(Lsyl anl anl)) (runs '(Lsyl anr (Lsyl anr anl))) (frame (fst '(Lsyl anr anl))) (here '(Lsyl ljHere anr))
					(part `(Lsyl (!! ljPartAdd b1 w1 sxd_natvSet lclWSet) (iand (Lsyl lclRange ,h) (iand ,(fst runs) ,(fst (fst here))))))
					(blocks `(Lsyl lclBlocks (iand ,h ,(snd (fst here)))))
					(made `(Lsyl (!! lclBlockRun m p)
							(iand (iand (iand ,frame ,(know 'scope h)) ,runs) (iand (iand (iand ,(fst part) ,(fst blocks)) ,(snd blocks)) ,(snd here)))))
					(op `(Lsyl (lclOpStepAt xSetS xSetS xSetS sxd_natvSet lpnCountSet sxd_natvSet lpnOpSet) (iand ,(snd part) (La1i lpd_opClosure)))))
				`(exp (iand (Lsyl (!! ljLambdasAdd b1 v1 sxd_natvSet lclWSet) (iand ,(fst made) (iand ,(snd part) ,(snd made))))
					(mpbird (Lsyl lpaExprC (Lsyl lclTerm ,h)) (Lsyl (lpbOpAt ,(tset '(2 q . e)) xSetS sxd_natvSet sxd_natvSet sxd_natvSet lpnOpSet) ,op))))))

		# -- The case
		(theorem F lclMeansBy ((A P B L S class) (q r t e set))
			#"((lclParts3 A P B /\ lps_word A = sx_lwLambda) /\ lpn_isScope S) /\ ((lt_params (lpd_datum P) q t /\ lcoFrames L r t) /\ lcoMeans B (sx_Cons L S) e) -> lcoMeans (lclOf A P B) S (lm_lam q e)"
			`(!! iald c1 (exp (Lsyl (lpmLamAt xSetS sxd_trSet xSetS xSetS sxd_trSet xSetS sxd_trSet)
				(iand (iand ,(fst (fst (snd 'anl))) (Lsyl lclDatum ,(fst (fst 'anl))))
					(Lsyl (lcoMeansAt (lnBothSet xSetS xSetS)) (iand ,(snd (snd 'anl))
						(Lmpd anr (Lsyl lcoBindsAt ,(fst `(Lsyl lcoFramesAt (iand ,(snd (fst (snd 'anl))) ,(snd (fst 'anl))))))))))))))
		(theorem F lclMeans ((A P B L S G K F N T C class) (q r t e set))
			#"lclKnow A P B L S G K F N T C /\ ((lt_params (lpd_datum P) q t /\ lcoFrames L r t) /\ lcoMeans B (sx_Cons L S) e) -> lcoMeans (lclOf A P B) S (lm_lam q e)"
			`(Lsyl lclMeansBy (anim1 (iand (iand ,(know 'parts 'Lid) ,(know 'word 'Lid)) ,(know 'scope 'Lid)))))
		(def F local lclAll ((B L S N E class)) wff
			#"lcoAll B (sx_Cons L S) sx_Z (sx_B1 sx_Z) (sx_B0 (sx_B1 sx_Z)) (nat_inc N) (sx_arg1 (lclInner B L S N)) (sx_arg2 (lclInner B L S N)) E")
		(theorem F lclAllOf ((A P B L S G K F N T C class) (q r t e set) (bound z set))
			#"lclKnow A P B L S G K F N T C /\ (lclFrame P L q r t /\ lclAll B L S N e) -> lcoAll (lclOf A P B) S G K F N T C (lm_lam q e)"
			`(!! iald z
				,(open `(Lsyl (lcoAllAt (xSetP (xSetP (xSetN pZeroNat) xSetS) xSetS)) ,(snd 'anr))
					(list '(w1)
						(let ((know `(iand ,(fst 'anl) (iand ,(fst (snd 'anl)) anr))))
							`(Lsyl (lcoDoesIn (lnAddSet xSetS (xSetP sxd_natvSet lclWSet)))
								(iand (Lsyl lclWithin ,know) (!! iald m1 (!! iald p1 (Lsyl (!! lclRun m1 p1) ,know))))))))))
		(theorem F lclLambda ((A P B L S G K F N T C class))
			#"lclKnow A P B L S G K F N T C /\ lpc_good B -> lpc_expr (lclOf A P B) S G K F N T C"
			(let ((ih `(Lsyl lcoExpr (iand (Lsyl lclTyped anl) (iand anr (Lsyl anl (Lsyl anl (Lsyl lclCodeOf anl)))))))
					(q (at 2 1)) (e 'anr))
				(open `(Lsyl (!! lcoParams q1 t1 r1) (iand ,(know 'p 'anl) ,(know 'names 'anl)))
					(list '(q1 t1 r1)
						(open `(Lsyl (!! lcoExprOut e1) ,(down ih))
							(list '(e1)
								`(Lsyl (lcoExprIn ,(tset '(2 q1 . e1)))
									(iand (Lsyl lclMeans (iand ,(fst (up 2)) (iand (iand ,(fst (fst q)) ,(snd q)) ,(fst e))))
										(Lsyl (!! lclAllOf z1) (iand ,(fst (up 2)) (iand (iand ,(snd (fst q)) ,(snd q)) ,(snd e))))))))))))))
