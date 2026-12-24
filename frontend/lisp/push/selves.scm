# A definition whose value is a lambda: it goes to those of the forms behind it, and the first one of a group binds all their names
(define-library (frontend lisp push selves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push ifs) size)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push defined) F) frontend/lisp/push/defined:)
		(prefix (only (frontend lisp push cases) F) frontend/lisp/push/cases:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/selves"))
		(import-unit F frontend/lisp/push/defined:F)
		(import-unit F frontend/lisp/push/cases:F)
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(define (under h p) `(Lsyl ,p ,h))
		(define nil '(La1i sx_isList_Nil))
		(define nil-datum '(La1i sx_isLDatum_ldNil))
		(define name-set `(xSetP ,(tset 10) sxd_spSet))
		(define put-set '(smSetSet xSetS (xSetP xSetS (xSetP xSetS xSetS))))
		(define pair-set (tset '(2 (2 n 2 a 0 . 0) . d)))

		# -- The first lambda of a term that makes a group
		(define (other a yes p) `(sylc absurd (La1i ,(sx-sym-ne a yes)) ,(tr (sym '(La1i sx_headNode)) p)))
		(theorem F lcdOpTy ((L G class)) #"sx_isLOp (sx_loRec L G) -> sx_isList sxt_LLam L"
			(let ((no (λ (a p) (other 'loRec a p))))
				(cases* '(Lsyl sx_isLOpInv Lid)
					(cases* 'anr
						(cases* 'anr
							(cases* 'anr
								(cases* 'anr (no 'loConst (fst 'anr)) (no 'loVar (fst 'anr)))
								(no 'loClosure (fst 'anr)))
							`(mpbid (La1i (ax_mp sx_arg1Node sx_indCong)) ,(fst (snd 'anr))))
						(no 'loFrame (fst 'anr)))
					(no 'loIsFalse (fst 'anr)))))
		(theorem F lcdTermTy ((F O V class)) #"sx_isLTerm (sx_ltLet F O V) -> sx_isLOp O /\ sx_isLTerm V"
			(let ((no (λ (a p) (other 'ltLet a p))))
				(cases* '(Lsyl sx_isLTermInv Lid)
					(cases* 'anr
						(cases* 'anr
							`(iand (mpbid (La1i (ax_mp sx_arg2Node sx_indCong)) ,(fst (snd (snd 'anr)))) (mpbid (La1i (ax_mp sx_arg3Node sx_indCong)) ,(snd (snd (snd 'anr)))))
							(no 'ltBranch (fst 'anr)))
						(no 'ltReturn (fst 'anr)))
					(no 'ltApply (fst 'anr)))))

		# -- The datum
		(def F local lcdOf ((A W H P B R class)) class #"lchOf A W (lclOf H P B) R")
		(def F local lcdParts ((A W H P B R class)) wff #"lchParts A W (lclOf H P B) R /\ lclParts3 H P B")
		(define (part x p)
			(let ((outer (fst p)) (lambda-parts (snd p)))
				(case x
					((a) (fst (fst outer))) ((w) (fst (snd (fst outer)))) ((lam) (snd (snd (fst outer)))) ((r) (snd outer))
					((h) (fst lambda-parts)) ((p) (fst (snd lambda-parts))) (else (snd (snd lambda-parts))))))
		(define (form-ty p) (mp* 'sx_isLDatum_ldPair (fst p) (mp* 'sx_isLDatum_ldPair (fst (snd p)) (mp* 'sx_isLDatum_ldPair (snd (snd p)) nil-datum))))
		(theorem F lcdSize ((A W H P B R class))
			(str #"lcdParts A W H P B R -> natv (lps_size (lcdOf A W H P B R)) = "
				#"pAdd u2 (pAdd (pAdd u2 (pAdd (natv (lps_size A)) (pAdd u2 (pAdd (natv (lps_size (sx_ldSym W))) (pAdd u2 (pAdd (natv (lps_size (lclOf H P B))) u1)))))) (natv (lps_size R)))")
			(let ((parts '(Lsyl lchParts3 anl)))
				(tr `(Lsyl ljPair (iand ,(form-ty parts) ,(part 'r 'Lid))) `(Taddeqd ,refl (Taddeqd (Lsyl lclSize ,parts) ,refl)))))
		(theorem F lcdNums ((N M A X H P B R Y D C class))
			(str #"(((pNat N /\ (pNat A /\ pNat X)) /\ ((pNat H /\ pNat P) /\ (pNat B /\ pNat R))) /\ ((M = ms N /\ D = pAdd u2 (pAdd B (pAdd u2 (pAdd R u1)))) /\ "
				#"(C = pAdd u2 (pAdd H (pAdd u2 (pAdd P (pAdd u2 (pAdd B u1))))) /\ Y = pAdd u2 (pAdd (pAdd u2 (pAdd A (pAdd u2 (pAdd X (pAdd u2 (pAdd C u1)))))) R)))) -> "
				#"(~ paLT M N /\ ~ paLT (pAdd N Y) (pAdd M D)) /\ (paLT N (pAdd N Y) /\ paLT N M)")
			(proof (by lia :cert ((((0 -1)) ((0 1) (1 1) (3 -1) (2 -1))) (((2 -1) (3 -1)) ((0 -1)))))))
		(theorem F lcdRange ((D N A W H P B R class))
			#"((sx_isLDatum D /\ sx_isNat N) /\ lcdParts A W H P B R) /\ D = lcdOf A W H P B R -> ljSub (lciArms B R) (nat_inc N) D N /\ (lpc_in D N (natv N) /\ ~ lpc_in (lciArms B R) (nat_inc N) (natv N))"
			(let* ((n (snd (fst 'anl))) (nat `(Lsyl natvNat ,n)) (parts (snd 'anl)) (get (λ (x) (part x parts))) (arms `(iand ,(get 'b) ,(get 'r)))
					(nums `(Lsyl lcdNums (iand
								(iand (iand ,nat (iand ,(size (get 'a)) ,(size (mp* 'sx_isLDatum_ldSym (get 'w))))) (iand (iand ,(size (get 'h)) ,(size (get 'p))) (iand ,(size (get 'b)) ,(size (get 'r)))))
								(iand (iand (Lsyl sxa_incV ,n) (Lsyl lciArmsSize ,arms))
									(iand (Lsyl lclSize ,(snd parts)) ,(tr `(Lsyl natvEq ,(mp* 'lps_sizeEq 'anr)) `(Lsyl lcdSize ,parts))))))))
				`(iand
					(Lsyl (!! ljSubOf b1) (iand (iand (iand (Lsyl lciArmsTy ,arms) (Lsyl nat_incTy ,n)) (iand ,(fst (fst 'anl)) ,n)) ,(fst nums)))
					(iand (iand ,nat (iand (Lsyl ordIrrefl ,nat) ,(fst (snd nums)))) (Lmpd ,(snd (snd nums)) (La1i (ax_mp ,(fst '(Lsyl anr Lid)) con2)))))))

		# -- The code: X is that of the forms behind, whose lambdas are L and whose own code is V
		(def F local lcdRest ((B R S G K F N class)) class #"lps_code (sx_lmForms sx_True) R S G K F (lcfFrom B N)")
		(def F local lcdKnow ((D A W H P B R Q S G K F N T C class)) wff
			(str #"((lpcTyped D S G K F N /\ lcdParts A W H P B R) /\ (D = lcdOf A W H P B R /\ lps_names (lps_params P) sx_Nil = sx_Some Q)) /\ "
				#"lps_joined (lps_count P) N (lclInner B Q S N) (lcdRest B R S G K F N) = sx_lCode T C"))
		(define (know x p)
			(case x
				((typed) (fst (fst (fst p)))) ((parts) (snd (fst (fst p)))) ((is) (fst (snd (fst p)))) ((names) (snd (snd (fst p)))) ((code) (snd p))
				((a w lam r h p b) (part x (snd (fst (fst p))))) (else (field x (fst (fst (fst p)))))))
		(define (is x) (know x 'Lid))
		(define one '(ax_mp sx_isNat_Z sx_isNat_B1))
		(define two `(ax_mp ljNotZ (ax_mp ,one sx_isNat_B0)))
		(theorem F lcdNamesTy ((D A W H P B R Q S G K F N T C class)) #"lcdKnow D A W H P B R Q S G K F N T C -> lpn_isFrame Q" `(Lsyl lclNamesTy (iand ,(is 'p) ,(is 'names))))
		(theorem F lcdBodyTyped ((D A W H P B R Q S G K F N T C class))
			#"lcdKnow D A W H P B R Q S G K F N T C -> lpcTyped B (sx_Cons Q S) sx_Z (sx_B1 sx_Z) (sx_B0 (sx_B1 sx_Z)) (nat_inc N)"
			(typed (is 'b) (mp* 'sx_isList_Cons '(Lsyl sx_isList_el lcdNamesTy) (is 'scope)) '(La1i sx_isNat_Z) `(La1i ,one) `(La1i ,two) `(Lsyl nat_incTy ,(is 'n))))
		(theorem F lcdRestTyped ((D A W H P B R Q S G K F N T C class)) #"lcdKnow D A W H P B R Q S G K F N T C -> lpcTyped R S G K F (lcfFrom B N)"
			(typed (is 'r) (is 'scope) (is 'g) (is 'k) (is 'f) `(Lsyl lcfFromTy (iand ,(is 'b) ,(is 'n)))))
		(def F local lcdLams ((P N L class)) class #"sx_Cons (sx_lLam (lps_count P) N) L")
		(def F local lcdFirst ((Y class)) wff #"Y = sx_lCode (sx_arg1 Y) (sx_arg2 Y) /\ (sx_isLTerm (sx_arg1 Y) /\ sx_isList sxt_LBlock (sx_arg2 Y))")
		(theorem F lcdFirsts ((D A W H P B R Q S G K F N T C class))
			#"lcdKnow D A W H P B R Q S G K F N T C -> lcdFirst (lclInner B Q S N) /\ lcdFirst (lcdRest B R S G K F N)"
			(let* ((tys (λ (lemma) (map (λ (x) (field x lemma)) '(datum scope g k f n)))) (split `(Lsyl lpvJoined ,(is 'code))))
				`(iand (Lsyl lpvCode (iand ,(apply mp* (ilist 'lps_codeTy '(La1i sx_isLMode_lmExpr) (tys 'lcdBodyTyped))) ,(fst (fst split))))
					(Lsyl lpvCode (iand ,(apply mp* (ilist 'lps_codeTy '(La1i (ax_mp sx_isBool_True sx_isLMode_lmForms)) (tys 'lcdRestTyped))) ,(fst (snd (fst split))))))))
		(def F local lcdWhole ((D A W H P B R Q S G K F N T C L V class)) wff
			#"lcdKnow D A W H P B R Q S G K F N T C /\ sx_arg1 (lcdRest B R S G K F N) = sx_ltLet F (sx_loRec L G) V")
		(def F local lcdCode ((P G F N T C L V Y X class)) wff
			(str #"(sx_isList sxt_LLam L /\ sx_isLTerm V) /\ "
				#"(T = sx_ltLet F (sx_loRec (lcdLams P N L) G) V /\ C = sx_Cons (sx_lbBody N (sx_arg1 Y)) (list_append (sx_arg2 Y) (sx_arg2 X)))"))
		(theorem F lcdCodeOf ((D A W H P B R Q S G K F N T C L V class))
			#"lcdWhole D A W H P B R Q S G K F N T C L V -> lcdCode P G F N T C L V (lclInner B Q S N) (lcdRest B R S G K F N)"
			(let* ((split `(Lsyl lpvJoined ,(know 'code 'anl))) (op (tr '(Lsyl sxx_arg2Eq anr) '(La1i sx_arg2Node)))
					(ty `(Lsyl lcdTermTy (mpbid (Lsyl sx_indCong anr) ,(fst (snd (snd '(Lsyl lcdFirsts anl))))))))
				`(iand (iand (Lsyl lcdOpTy ,(fst ty)) ,(snd ty))
					(iand
						,(tr (fst (snd split))
							(mp* 'sx_ltLet_eq (tr '(Lsyl sxx_arg1Eq anr) '(La1i sx_arg1Node))
								(mp* 'sx_loRec_eq (mp* 'sx_Cons_eq refl (tr `(Lsyl sxx_arg1Eq ,op) '(La1i sx_arg1Node))) (tr `(Lsyl sxx_arg2Eq ,op) '(La1i sx_arg2Node)))
								(tr '(Lsyl sxx_arg3Eq anr) '(La1i sx_arg3Node))))
						,(snd (snd split))))))

		# -- 1 scope, 1 program: W is the first name, J are the others, V the lambdas in B and U those of R
		(def F local lcdGiven ((D A W H P B R Q S G K F N T C L V J X Y O E M I Z Q1 U class)) wff
			(str #"(lcdWhole D A W H P B R Q S G K F N T C L V /\ lclTakes P Q S X Y O) /\ "
				#"(lclBodyRuns Q1 B Q S N E Y Z /\ lcoJoinWith U J R S K F (lcfFrom B N) L V (sx_arg2 (lcdRest B R S G K F N)) M I Z)"))
		(define given "lcdGiven D A W H P B R Q S G K F N T C L V J q y o e t x z v u")
		(define at-given '(Lsyl anl (Lsyl anl anl)))
		(define range `(Lsyl lcdRange (iand (iand (iand ,(know 'datum at-given) ,(know 'n at-given)) ,(know 'parts at-given)) ,(know 'is at-given))))
		(define split `(Lsyl lcuArmsSplit (iand (iand ,(know 'b at-given) ,(know 'r at-given)) ,(know 'n at-given))))
		(define within `(iand ,(fst (fst 'anr)) ,(fst (fst (snd 'anr)))))
		(define both-within `(Lsyl (!! ljTwoWithin b1 w1) (iand ,split ,within)))
		(theorem F lcdWithin ((D A W H P B R Q S G K F N T C L V J class) (q y o e t x z v u set)) (str given " -> lpc_within (lcuU v u N P q e z) D N")
			`(Lsyl (!! ljWithinPart b1 w1 sxd_natvSet lclWSet) (iand (iand ,(fst range) ,(fst (snd range))) ,both-within)))
		(theorem F lcdAgrees ((M D A W H P B R Q S G K F N T C L V J class) (q y o e t x z v u set))
			(str given #" /\ lpc_agrees M (lcuU v u N P q e z) D N -> (lpc_agrees M v B (nat_inc N) /\ lpc_agrees M u R (lcfFrom B N)) /\ lpr_only M (natv N) (lclW P q e z)")
			(let ((part `(Lsyl (!! ljPartAdd b1 w1 sxd_natvSet lclWSet) (iand ,(down range) (iand ,(down both-within) anr)))))
				`(iand (Lsyl (!! ljTwoAgrees b1 w1) (iand (iand ,(down split) ,(down within)) ,(fst part))) ,(snd part))))
		(theorem F lcdLamTy ((P N class)) #"sx_isLDatum P /\ sx_isNat N -> sx_isLLam (sx_lLam (lps_count P) N)" (mp* 'sx_isLLam_lLam '(Lsyl lps_countTy anl) 'anr))
		(theorem F lcdHas ((D A W H P B R Q S G K F N T C L V J class) (bound m set) (q y o e t x z v u set))
			(str given #" /\ lckNew W J -> lcoHas (lcuU v u N P q e z) (sx_Cons W J) D N (lcdLams P N L) (yb_set t (lpn_name W) (pr q e)) z")
			(let* ((parts `(Lsyl lcdAgrees (iand ,(fst 'anl) anr))) (whole '(Lsyl anl (Lsyl anl (Lsyl anl anl)))) (know-at (fst whole))
					(lam `(Lsyl lcdLamTy (iand ,(know 'p know-at) ,(know 'n know-at)))))
				`(!! iald m (exp (mpbird
					(Lsyl lcuGroupC ,(mp* 'lpd_lamsCons lam (fst (fst `(Lsyl lcdCodeOf ,whole)))))
					(Lsyl (lckGroupConsAt lpnCountSet sxd_natvSet xSetS xSetS)
						(iand (iand ,(snd 'anl) (Lmpd ,(snd (fst parts)) (Lsyl (!! lcoHasAt m) ,(snd (fst (snd (snd (fst 'anl)))))))) ,(snd parts))))))))
		(theorem F lcdRuns ((D A W H P B R Q S G K F N T C L V J class) (bound m p set) (q y o e t x z v u set))
			(str given #" -> lcoRuns (lcuU v u N P q e z) D S F K (nat_inc F) N V C x z")
			(let* ((whole '(Lsyl anl (Lsyl anl anl))) (h (fst whole)) (firsts `(Lsyl lcdFirsts ,h)) (here '(Lsyl ljHere anr)) (parts `(Lsyl lcdAgrees (iand anl ,(fst (fst here)))))
					(y (snd (fst firsts))) (r (snd (snd firsts)))
					(blocks `(mpbid (Lsyl (!! ljInCons x4 b4) (iand ,(mp* 'sx_isLBlock_lbBody (know 'n h) (fst y)) ,(mp* 'list_appendTy (snd y) (snd r) '(La1i sxt_LBlockSized))))
							(mpbid (Lsyl ljBlocksC ,(snd (snd `(Lsyl lcdCodeOf ,whole)))) ,(snd (fst here)))))
					(two `(Lsyl (!! ljInAppend u3 v3 x3 l3) (iand (iand ,(snd y) ,(snd r)) ,(fst blocks))))
					(made `(Lsyl (!! lclBlockRun m p)
							(iand (iand ,(snd (fst 'anl)) ,(fst (snd 'anl)))
								(iand (iand (iand ,(fst (fst parts)) ,(fst two)) (iand (Lsyl natvNat ,(know 'n h)) (sylc xElL (La1i lpd_blockBody) ,(snd blocks)))) ,(snd here)))))
					(rest `(Lmpd (Lsyl ljHereIn (iand (iand ,(snd (fst parts)) ,(snd two)) ,(snd here))) (Lsyl (!! lcoRunsAt m p) ,(snd (snd (snd 'anl)))))))
				`(!! iald m (!! iald p (exp (iand
					(Lsyl (!! ljLambdasAdd b1 v1 sxd_natvSet lclWSet)
						(iand (Lsyl (!! ljLambdasBoth b1 v1) (iand ,(fst made) ,(fst rest))) (iand ,(snd parts) ,(snd made))))
					,(snd rest)))))))
		(theorem F lcdAllOf ((D A W H P B R Q S G K F N T C L V J class) (q y o e t x set) (bound z set))
			(str #"((lcdWhole D A W H P B R Q S G K F N T C L V /\ lclTakes P Q S q y o) /\ lckNew W J) /\ (lclAll B Q S N e /\ "
				#"lcoJoinAll J R S K F (lcfFrom B N) L V (sx_arg2 (lcdRest B R S G K F N)) t x) -> "
				#"lcoJoinAll (sx_Cons W J) D S K F N (lcdLams P N L) V C (yb_set t (lpn_name W) (pr q e)) x")
			`(!! iald z
				,(open `(Lsyl (lcoAllAt (xSetP (xSetP (xSetN pZeroNat) xSetS) xSetS)) ,(fst 'anr))
					(list '(v1)
						(open `(Lsyl lcoJoinAllSet ,(down (snd 'anr)))
							(list '(u1)
								(let ((given `(iand ,(fst (fst (up 2))) (iand ,(at 2 1) anr))))
									`(Lsyl (lcoJoinDoesIn (lnAddSet (lnBothSet xSetS xSetS) (xSetP sxd_natvSet lclWSet)))
										(iand (iand (Lsyl lcdWithin ,given) (Lsyl (!! lcdHas m1) (iand ,given ,(snd (fst (up 2)))))) (Lsyl (!! lcdRuns m1 p1) ,given))))))))))

		# -- What the forms define: N is the name W, and Y the datum of its lambda
		(def F local lcdDefines ((A H P B class)) wff #"lps_define__p A = sx_True /\ (lps_lambda__p (lclOf H P B) = sx_True /\ lps_word H = sx_lwLambda)")
		(def F local lcdNamed ((N W Y H P B class)) wff #"N = lpn_name W /\ Y = lpd_datum (lclOf H P B)")
		(theorem F lcdFormC ((N A B D class)) #"A = B -> lm_pair (lt_l3 lt_define N A) D = lm_pair (lt_l3 lt_define N B) D" (proof (by congr)))
		(def F local lcdSaid ((A W H P B R N Y class)) wff #"(lcdParts A W H P B R /\ lcdDefines A H P B) /\ lcdNamed N W Y H P B")
		(theorem F lcdGroup ((A W H P B R class) (n a d g set))
			#"lcdSaid A W H P B R n a /\ lt_group (lpd_datum R) d g -> lt_group (lpd_datum (lcdOf A W H P B R)) (lm_pair (lp_two n a) d) g"
			(let* ((h 'anl) (parts (fst (fst h))) (def (snd (fst h))) (named (snd h)))
				`(Lsyl (lctMoreAt xSetS xSetS sxd_trSet xSetS xSetS sxd_trSet)
					(iand
						(iand
							(mpbird (Lsyl lctLambdaC ,(snd named)) (mpbid ,(snd `(Lsyl lpn_defines ,(part 'lam parts))) ,(fst (snd def))))
							,(tr `(Lsyl lchDatum (iand (iand ,(fst parts) ,(fst def)) ,(fst named))) `(Lsyl lcdFormC ,(sym (snd named)))))
						anr))))
		(theorem F lcdLaters ((A W H P B R Q S class) (n a q y o e d g t x set))
			(str #"((lcdSaid A W H P B R n a /\ lpn_isScope S) /\ (lt_free n /\ ~ n e. lt_names t)) /\ "
				#"((((lt_params (lpd_datum P) q o /\ lcoFrames Q y o) /\ lcoMeans B (sx_Cons Q S) e)) /\ lcoLaters S d g t x) -> "
				#"lcoLaters S (lm_pair (lp_two n a) d) g (yb_set t n (pr q e)) x")
			(let* ((h '(Lsyl anl anl)) (said (fst (fst h))) (later '(Lmpd anr (Lsyl lcoLatersSet (Lsyl anr (Lsyl anr anl)))))
					(means `(Lsyl lclMeansBy (iand (iand (iand ,(snd (fst (fst said))) ,(snd (snd (snd (fst said))))) ,(snd (fst h))) ,(fst '(Lsyl anr anl))))))
				`(!! iald c1 (exp (iand
					(Lsyl (lcuDefAt xSetS xSetS xSetS xSetS xSetS xSetS xSetS ,pair-set ,put-set)
						(iand (iand ,(snd h) (iand ,refl ,refl))
							(iand (mpbird (Lsyl lctExprC (iand ,refl (iand ,(snd (snd said)) ,refl))) (Lmpd anr (Lsyl lcoMeansSet ,means)))
								,(fst later))))
					,(snd later))))))
		(def F local lcdWord ((X W class)) wff #"sx_isList sxt_Nat W /\ X = lpn_name W")
		(def F local lcdHasWord ((X class) (dummy w set)) wff #"E. w lcdWord X w")
		(theorem F lcdWordC ((X W V class)) #"W = V -> (lcdWord X W <-> lcdWord X V)" (proof (by congr)))
		(theorem F lcdWordIn ((X W class)) #"lcdWord X W -> lcdHasWord X"
			`(!! opsUse w1 ,(is-set '(Lsyl anl Lid)) ,(ex '(w1) '(mpbird (Lsyl lcdWordC anr) anl))))
		(def F local lcdKeyAt ((T class) (b set)) wff #"b ec. lt_names T -> lcdHasWord b")
		(theorem F lcdHasWordC ((X Y class)) #"X = Y -> (lcdHasWord X <-> lcdHasWord Y)" (proof (by congr)))
		(theorem F lcdKeyC ((T class) (b c set)) #"b = c -> (lcdKeyAt T b <-> lcdKeyAt T c)"
			(let ((to (λ (eq) `(exp (Lsyl sx_elAt (sylc xElL ,eq (Lsyl sx_elOf anr)))))))
				`(imeqd (ibid ,(to 'anl) ,(to (sym 'anl))) lcdHasWordC)))
		(def F local lcdKeysAll ((T class) (dummy b set)) wff #"A. b lcdKeyAt T b")
		(theorem F lcdKeysAt ((T class) (b set)) #"lcdKeysAll T -> lcdKeyAt T b" (use-all '(b1) '(b) 'lcdKeyC))
		(theorem F lcdKeysOut ((H T class)) #"lpc_keys H T -> lpn_keys H T /\ lcdKeysAll T" 'Lid)
		(theorem F lcdKeysIn ((H T class)) #"lpn_keys H T /\ lcdKeysAll T -> lpc_keys H T" 'Lid)
		(theorem F lcdPutC ((L T N M V class)) #"N = M -> (lpn_keys L (yb_set T N V) <-> lpn_keys L (yb_set T M V))" (proof (by congr)))
		(theorem F lcdKeys ((W J class) (n q e t set) (bound b set))
			#"(lckNew W J /\ n = lpn_name W) /\ lpc_keys J t -> lpc_keys (sx_Cons W J) (yb_set t n (pr q e))"
			(let ((keys '(Lsyl lcdKeysOut anr)))
				`(Lsyl lcdKeysIn (iand
					(mpbird (Lsyl lcdPutC ,(snd 'anl)) (Lsyl (!! lckKeysCons w1 (xSetP xSetS xSetS)) (iand ,(fst 'anl) ,(fst keys))))
					(!! iald b (exp ,(cases* '(mpbid (La1i (lckNamesPut xSetS xSetS (xSetP xSetS xSetS))) (Lsyl sx_elOf anr))
						`(Lmpd (Lsyl sx_elAt anr) (Lsyl lcdKeysAt ,(downs 2 (snd keys))))
						`(Lsyl lcdWordIn (iand ,(downs 2 (fst (fst 'anl))) ,(tr 'anr (downs 2 (snd 'anl))))))))))))

		# -- All that a code of forms with a lambda at their start has: the group Q of the names I, whose lambdas are L
		(def F local lcdJoin ((I D S G K F N T C L V Q J R E class)) wff
			#"(T = sx_ltLet F (sx_loRec L G) V /\ (sx_isList sxt_LLam L /\ sx_isLTerm V)) /\ (lcoJoinOf I D S K F N L V C Q J R E /\ ~ Q = lm_nil)")
		(def F local lcdJoins ((I D S G K F N T C class) (dummy l v q j r e set)) wff #"E. l E. v E. q E. j E. r E. e lcdJoin I D S G K F N T C l v q j r e")
		(theorem F lcdJoinC ((I D S G K F N T C L V Q J R E I1 L1 V1 Q1 J1 R1 E1 class))
			#"I = I1 /\ (L = L1 /\ (V = V1 /\ (Q = Q1 /\ (J = J1 /\ (R = R1 /\ E = E1))))) -> (lcdJoin I D S G K F N T C L V Q J R E <-> lcdJoin I1 D S G K F N T C L1 V1 Q1 J1 R1 E1)"
			(proof (by congr)))
		(theorem F lcdJoinsBack ((I D S G K F N T C class) (bound l v q j r e set)) #"E. l E. v E. q E. j E. r E. e lcdJoin I D S G K F N T C l v q j r e -> lcdJoins I D S G K F N T C" 'Lid)
		(theorem F lcdJoinsOut ((I D S G K F N T C class) (bound l v q j r e set)) #"lcdJoins I D S G K F N T C -> E. l E. v E. q E. j E. r E. e lcdJoin I D S G K F N T C l v q j r e" 'Lid)
		(theorem F lcdJoinsIn ((I M D S G K F N T C L V Q J R E class) (hv #"xSet V") (hq #"xSet Q") (hj #"xSet J") (hr #"xSet R") (he #"xSet E"))
			#"I = M /\ lcdJoin M D S G K F N T C L V Q J R E -> lcdJoins I D S G K F N T C"
			(gets 0 `((l1 ,(is-set (fst (snd (fst 'anr))))) (v1 (La1i hv)) (q1 (La1i hq)) (j1 (La1i hj)) (r1 (La1i hr)) (e1 (La1i he)))
				`(Lsyl (!! lcdJoinsBack l1 v1 q1 j1 r1 e1)
					,(ex '(l1 v1 q1 j1 r1 e1)
						`(mpbird (Lsyl lcdJoinC (iand ,(fst (up 6)) (iand ,(at 6 1) (iand ,(at 6 2) (iand ,(at 6 3) (iand ,(at 6 4) (iand ,(at 6 5) ,(at 6 6)))))))) ,(snd (up 6)))))))
		(theorem F lcdAllC ((H D S K F N L V C T X Y P E class)) #"X = Y -> (lcoJoinAll H D S K F N L V C (yb_set T X P) E <-> lcoJoinAll H D S K F N L V C (yb_set T Y P) E)" (proof (by congr)))
		(define some #"p = lm_pair n d -> ~ p = lm_nil")
		(theorem F lcdNoBoth ((p n d set)) #"p = lm_pair n d /\ p = lm_nil -> ~ p = lm_nil" (proof (by decide)))
		(theorem F lcdSome ((p n d set)) some '(Lsyl inot (exp lcdNoBoth)))
		(define F (fold (over-classes '()) F (list (list 'lcdSome '(p n d) some))))
		(theorem F lcdOfC ((I A D S K F N L V C Q J R E class)) #"D = A -> (lcoJoinOf I D S K F N L V C Q J R E <-> lcoJoinOf I A S K F N L V C Q J R E)" (proof (by congr)))
		(theorem F lcdGroupC ((A D Q J class)) #"D = A -> (lt_group (lpd_datum D) Q J <-> lt_group (lpd_datum A) Q J)" (proof (by congr)))
		(def F local lcdBehind ((D A W H P B R Q S G K F N T C I J Z class)) wff
			(str #"((lcdKnow D A W H P B R Q S G K F N T C /\ lcdDefines A H P B) /\ (lpc_good B /\ lpc_good R)) /\ "
				#"((I = sx_Cons W J /\ (lckNew W J /\ lwnOut W J)) /\ ((lpn_isScope Z /\ lps_new__p W Z sx_Nil = sx_True) /\ lps_defined R Z sx_Nil = sx_Some J))"))
		(theorem F lcdFreeC ((N M T class)) #"N = M -> (lt_free N /\ ~ N e. lt_names T <-> lt_free M /\ ~ M e. lt_names T)" (proof (by congr)))
		(theorem F lcdJoined ((D A W H P B R Q S G K F N T C I J Z class)) #"lcdBehind D A W H P B R Q S G K F N T C I J Z -> lcdJoins I D S G K F N T C"
			(let* ((h (fst (fst 'anl))) (firsts `(Lsyl lcdFirsts ,h)) (names (fst 'anr)) (more (snd 'anr)) (scope (know 'scope h)))
				(open `(Lsyl (!! lcoInOut l1 v1) (Lsyl lcoJoined (iand (Lsyl lcdRestTyped ,h)
							(iand ,(snd (snd 'anl)) (iand (iand ,(fst (fst more)) ,(snd more)) ,(fst (snd firsts)))))))
					(list '(l1 v1)
						(open `(Lsyl (!! lcoJoinOut d1 g1 t1 x1) ,(snd 'anr))
							(list '(d1 g1 t1 x1)
								(open `(Lsyl (!! lcoParams q1 o1 y1) ,(downs 2 `(iand ,(know 'p h) ,(know 'names h))))
									(list '(q1 o1 y1)
										(open `(Lsyl (!! lcoExprOut e1) ,(downs 3 `(Lsyl lcoExpr (iand (Lsyl lcdBodyTyped ,h) (iand ,(fst (snd 'anl)) ,(fst (fst firsts)))))))
											(list '(e1)
												(gets 0 `((n1 (La1i ,name-set)) (a1 (La1i sxd_trSet)))
													(let* ((g (up 6)) (of (λ (p) `(Lsyl ,p ,g))) (whole `(iand ,(of h) ,(fst (at 6 1)))) (code `(Lsyl lcdCodeOf ,whole))
															(join (at 6 2)) (params (at 6 3)) (e (at 6 4)) (n (at 6 5)) (a (at 6 6))
															(said `(iand (iand ,(of (know 'parts h)) ,(of (snd (fst 'anl)))) (iand ,n ,a)))
															(new (of (fst (snd names)))) (keys (snd (fst (fst join))))
															(free `(mpbird (Lsyl lcdFreeC ,n)
																	(iand ,(of (fst (fst `(Lsyl lpn_new (iand (iand ,(know 'w h) (iand ,(fst (fst more)) ,nil)) ,(snd (fst more)))))))
																		(Lsyl lcuNew (iand (iand ,new ,(of (snd (snd names)))) ,(fst `(Lsyl lcdKeysOut ,keys)))))))
															(put `(yb_set t1 n1 (pr q1 e1))))
														`(Lsyl (lcdJoinsIn xSetS ,(tset '(2 (2 n1 2 a1 0 . 0) . d1)) xSetS (smSetSet xSetS (xSetP xSetS (xSetP xSetS xSetS))) xSetS)
															(iand ,(of (fst names))
																(iand
																	(iand ,(fst (snd code)) (iand ,(mp* 'sx_isList_Cons `(Lsyl sx_isLLam_el (Lsyl lcdLamTy (iand ,(of (know 'p h)) ,(of (know 'n h))))) (fst (fst code))) ,(snd (fst code))))
																	(iand
																		(iand
																			(iand
																				(iand
																					(mpbird (Lsyl lcdGroupC ,(of (know 'is h))) (Lsyl lcdGroup (iand ,said ,(fst (fst (fst join))))))
																					(Lsyl (!! lcdKeys b1) (iand (iand ,new ,n) ,keys)))
																				(Lsyl lcdLaters
																					(iand (iand (iand ,said ,(of scope)) ,free)
																						(iand (iand (iand ,(fst (fst params)) ,(snd params)) ,(fst e)) ,(snd (fst join))))))
																			(mpbird (Lsyl lcdAllC ,n)
																				(Lsyl (!! lcdAllOf z1)
																					(iand (iand (iand ,whole (iand (iand ,(snd (fst params)) ,(snd params)) ,(of scope))) ,new) (iand ,(snd e) ,(snd join))))))
																		(La1i (ax_mp mEqId (lcdSomeAt ,(tset '(2 (2 n1 2 a1 0 . 0) . d1)) ,(tset '(2 n1 2 a1 0 . 0)) xSetS)))))))))))))))))))

		# -- Behind a group that is still open
		(def F local lcdCase ((M I D A W H P B R Q S G K F N T C class)) wff
			(str #"(lpcTyped D S G K F N /\ (lcdParts A W H P B R /\ D = lcdOf A W H P B R)) /\ ((lcdDefines A H P B /\ lps_names (lps_params P) sx_Nil = sx_Some Q) /\ "
				#"((lps_way M (lclOf A (sx_ldSym W) (lclOf H P B)) = sx_lyNamed I /\ lps_code M D S G K F N = sx_lCode T C) /\ (lpc_good B /\ lpc_good R)))"))
		(theorem F lcdJoinedAt ((D A W H P B R Q S G K F N T C I Z class))
			(str #"((lcdKnow D A W H P B R Q S G K F N T C /\ lcdDefines A H P B) /\ (lpc_good B /\ lpc_good R)) /\ (lpn_isScope Z /\ lps_defined D Z sx_Nil = sx_Some I) -> "
				#"lcdJoins I D S G K F N T C")
			(let* ((h (fst (fst 'anl))) (parts (know 'parts h)) (def (snd (fst 'anl))))
				(open `(Lsyl (!! lvdSplitsOut k1) (Lsyl lvdSplitOf
						(iand (iand ,(fst parts) ,(fst 'anr))
							(iand (iand ,(fst def) ,(fst (snd def))) ,(tr (mp* 'lps_definedEq (sym (know 'is h)) refl refl) (snd 'anr))))))
					(list '(k1)
						(let ((names (fst 'anr)) (more (snd 'anr)))
							`(Lsyl lcdJoined (iand ,(down 'anl)
								(iand (iand ,(fst names) (iand (iand ,(down (know 'w h)) ,(fst (snd names))) ,(snd (snd names))))
									(iand (iand ,(down (fst 'anr)) ,(fst more)) ,(snd more))))))))))
		(theorem F lcdIn ((I D S G K F N T C class)) #"lcdJoins I D S G K F N T C -> lpc_formsIn I D S G K F N T C"
			(open '(Lsyl (!! lcdJoinsOut l1 v1 q1 j1 r1 e1) Lid)
				(list '(l1 v1 q1 j1 r1 e1)
					`(Lsyl lcoInIn (iand (La1i (iani xSetS xSetS)) (iand ,(fst (fst 'anr)) (Lsyl (lcoJoinIn xSetS xSetS xSetS xSetS) ,(fst (snd 'anr)))))))))

		# -- At the start of a group
		(def F local lcdMeets ((C T class) (dummy b set)) wff #"E. b (b ec. lt_taken C /\ b ec. lt_names T)")
		(theorem F lcdMeetsOut ((C T class) (bound b set)) #"lcdMeets C T -> E. b (b ec. lt_taken C /\ b ec. lt_names T)" 'Lid)
		(theorem F lcdApartOf ((C T class)) #"~ lcdMeets C T -> lctApart C T" 'Lid)
		(theorem F lcdApart ((S I T class) (c set)) #"((lpn_isScope S /\ lvdAway S I) /\ lpc_keys I T) /\ lpn_binds S c -> lctApart c T"
			(let ((keys `(Lsyl lcdKeysOut ,(snd (fst 'anl)))) (never (λ (p q) `(sylc absurd ,p ,q))))
				`(Lsyl lcdApartOf (mtd (La1i ,(sx-sym-ne 'None 'Some)) (exp
					,(open '(Lsyl (!! lcdMeetsOut b1) anr)
						(list '(b1)
							(open `(Lmpd ,(snd 'anr) (Lsyl lcdKeysAt ,(down (snd keys))))
								(list '(w1)
									(let* ((word (fst 'anr)) (typed `(iand ,(down word) (iand ,(downs 3 (fst (fst (fst 'anl)))) ,nil))))
										(cases* `(Lsyl lvdAwayAt (iand ,(downs 2 (snd (fst (fst 'anl)))) ,word))
											(never `(mpbid (Lmpd ,(down word) (Lsyl lckKeysOf ,(downs 3 (fst keys)))) anr) `(sylc xElL ,(down (snd 'anr)) (Lsyl sx_elOf ,(downs 2 (snd 'anr)))))
											(never
												`(Lsyl lchUntaken
													(iand
														(iand (iand ,typed (Lsyl lvdNewOut (iand ,typed (iand anr (Lsyl lwnOutNil ,(down word)))))) ,(down (snd 'anr)))
														,(downs 3 (snd 'anl))))
												`(Lsyl sx_elOf ,(downs 2 (fst 'anr)))))))))))))))
		(def F local lcdOut ((I D S G K F N T C L V Q J R E class)) wff
			#"((lpcTyped D S G K F N /\ lpn_isFrame I) /\ lvdAway S I) /\ lcdJoin I D (sx_Cons I S) G K F N T C L V Q J R E")
		(define out-typed (fst 'anl))
		(define out-join (fst (snd 'anr)))
		(define out-keys (snd (fst (fst out-join))))
		(theorem F lcdTops ((I D S G K F N T C class) (l v q j r e set)) #"lcdOut I D S G K F N T C l v q j r e -> lcoTops D S (lm_rec r e)"
			(let* ((of (λ (p) (down p))) (scope (of (field 'scope (fst out-typed)))) (keys `(Lsyl lcdKeysOut ,(of out-keys)))
					(later `(Lsyl (lcoLatersAt (lnBothSet xSetS (lnNamesAll xSetS)))
							(iand ,(of (snd (fst out-join))) (Lsyl lpn_groupBinds (iand (iand ,scope ,(of (snd out-typed))) (iand ,(fst keys) anr)))))))
				`(!! iald c1 (exp (Lsyl (lctGroupAt xSetS sxd_trSet xSetS xSetS xSetS xSetS)
					(iand
						(iand (iand ,(of (fst (fst (fst out-join)))) ,(of (snd (snd 'anr))))
							(iand ,(fst later) (Lsyl lcdApart (iand (iand (iand ,scope ,(of (snd 'anl))) ,(of out-keys)) anr))))
						,(snd later)))))))
		(def F local lcdScope ((L R Z class)) class #"lpr_group (lpd_lams L) R Z")
		(theorem F lcdScopeSet ((L class) (r z set)) #"xSet (lcdScope L r z)" '(xSetP (xSetP (xSetN tu1) (xSetP lcrLamsSet xSetS)) xSetS))
		(theorem F lcdTerm ((F L G V T class)) #"((sx_isNat F /\ sx_isNat G) /\ (sx_isList sxt_LLam L /\ sx_isLTerm V)) /\ T = sx_ltLet F (sx_loRec L G) V -> lpd_term T = yb_let (natv F) (lpd_op (sx_loRec L G)) (lpd_term V)"
			(tr '(Lsyl lpaTermC anr) (mp* 'lpd_termLet (fst (fst 'anl)) (mp* 'sx_isLOp_loRec (fst (snd 'anl)) (snd (fst 'anl))) (snd (snd 'anl)))))
		(theorem F lcdRun ((I D S G K F N T C class) (bound m p set) (l v q j r e z u set))
			(str #"lcdOut I D S G K F N T C l v q j r e /\ lcoJoinWith u I D (sx_Cons I S) K F N l v C r e (lcdScope l r z) -> "
				#"lcoRun m p u D S G K F N T C (lm_rec r e) z")
			(let* ((h '(Lsyl anl anl)) (typed (under h out-typed)) (join (under h 'anr)) (here '(Lsyl ljHere anr)) (runs '(Lsyl anr anl))
					(get (λ (x) (field x (fst typed))))
					(group `(Lmpd ,(fst (fst here)) (Lsyl (!! lcoHasAt m) ,(snd (fst runs)))))
					(scope `(Lsyl (lcrGroupScope lcrLamsSet) (iand (iand ,(get 'scope) ,(snd typed)) (iand (iand ,(fst `(Lsyl lcdKeysOut ,(under h out-keys))) ,group) ,(snd here)))))
					(run `(Lmpd (Lsyl ljHereIn (iand ,(fst here) ,scope)) (Lsyl (!! lcoRunsAt m p) ,(snd runs)))))
				`(exp (iand ,(fst run)
					(mpbird (Lsyl lpaExprC ,(tr `(Lsyl lcdTerm (iand (iand (iand ,(get 'f) ,(get 'g)) ,(snd (fst join))) ,(fst (fst join)))) '(La1i (ax_mp lpd_opRec lcrLetC))))
						(Lsyl (lpbRecAt xSetS xSetS sxd_natvSet sxd_natvSet sxd_natvSet lcrLamsSet xSetS sxd_natvSet sxd_trSet)
							(iand (iand (Lsyl lcrGroup ,group) (Lsyl sxa_incV ,(get 'f))) ,(snd run))))))))
		(theorem F lcdOutAll ((I D S G K F N T C class) (l v q j r e set) (bound z set)) #"lcdOut I D S G K F N T C l v q j r e -> lcoAll D S G K F N T C (lm_rec r e)"
			`(!! iald z
				,(open `(Lsyl (lcoJoinAllAt lcdScopeSet) ,(snd out-join))
					(list '(u1) `(Lsyl (lcoDoesIn xSetS) (iand ,(fst (fst 'anr)) (!! iald m1 (!! iald p1 (Lsyl (!! lcdRun m1 p1) Lid)))))))))
		(theorem F lcdForms ((I D S G K F N T C class))
			#"((lpcTyped D S G K F N /\ lpn_isFrame I) /\ lvdAway S I) /\ lcdJoins I D (sx_Cons I S) G K F N T C -> lpc_forms D S G K F N T C"
			(open '(Lsyl (!! lcdJoinsOut l1 v1 q1 j1 r1 e1) anr)
				(list '(l1 v1 q1 j1 r1 e1)
					`(Lsyl (lcoFormsIn ,(tset '(3 r1 . e1))) (iand (Lsyl lcdTops (anim1 anl)) (Lsyl (!! lcdOutAll z1) (anim1 anl)))))))

		# -- The 2 cases
		(define c-typed (fst 'anl))
		(define c-parts (fst (snd 'anl)))
		(define c-names (snd (fst 'anr)))
		(define c-good (snd (snd 'anr)))
		(define c-is (snd (snd 'anl)))
		(define (c-of p) `(Lsyl ,p anl))
		# what `lcdJoinedAt` asks of the code, by the equation NAME for the set MODE, where MORE has a set and an equation of its own; the
		# code is in the scope of SCOPE
		(define (known name mode more scope)
			(let* ((parts (c-of c-parts)) (get (λ (x) (part x parts))) (names (c-of c-names)) (is (c-of c-is)) (ty (λ (x) (field x (c-of c-typed)))))
				`(iand
					(iand
						(iand
							(iand (iand ,(typed (ty 'datum) scope (ty 'g) (ty 'k) (ty 'f) (ty 'n)) ,parts) (iand ,is ,names))
							,(tr
								(sym (tr (mp* 'lps_codeEq refl is refl refl refl refl refl)
										(apply mp* (append (list name `(La1i ,mode))
												(map (λ (p) (is-set p)) (append (list (get 'a) (mp* 'sx_isLDatum_ldSym (get 'w)) (get 'h) (get 'p) (get 'b) (get 'r)) (map car more)))
												(list `(Lsyl sx_indSet (Lsyl lclNamesTy (iand ,(get 'p) ,names))))
												(map (λ (x) (is-set (ty x))) '(scope g k f n))
												(list `(Lsyl sx_isLDatumSized (mpbid (Lsyl sx_indCong ,is) ,(ty 'datum))) (c-of (fst (fst (snd 'anr)))))
												(map cdr more) (list names)))))
								(c-of (snd (fst (snd 'anr))))))
						,(c-of (fst (fst 'anr))))
					,(c-of c-good))))
		(theorem F lcdNamedIn ((D A W H P B R Q S G K F N T C I Z class))
			#"lcdCase (sx_lmForms sx_True) sx_True D A W H P B R Q S G K F N T C /\ (lpn_isScope Z /\ lps_defined D Z sx_Nil = sx_Some I) -> lpc_formsIn I D S G K F N T C"
			`(Lsyl lcdIn (Lsyl lcdJoinedAt (iand ,(known 'lpq_namedIn '(ax_mp sx_True_set sx_lmForms_set) '() (field 'scope (c-of c-typed))) anr))))
		(theorem F lcdNamedOut ((D A W H P B R Q S G K F N T C I class))
			#"lcdCase (sx_lmForms sx_False) sx_False D A W H P B R Q S G K F N T C /\ lps_defined D S sx_Nil = sx_Some I -> lpc_forms D S G K F N T C"
			(let* ((scope (field 'scope (c-of c-typed))) (asks `(iand (iand ,(field 'datum (c-of c-typed)) ,scope) anr)) (frame `(Lsyl lcoDefined ,asks)))
				`(Lsyl lcdForms
					(iand (iand (iand ,(c-of c-typed) ,frame) (Lsyl lvdAwayOf ,asks))
						(Lsyl lcdJoinedAt
							(iand
								,(known 'lpq_named '(ax_mp sx_False_set sx_lmForms_set) (list (cons frame (tr (mp* 'lps_definedEq (sym (c-of c-is)) refl refl) 'anr)))
									(mp* 'sx_isList_Cons `(Lsyl sx_isList_el ,frame) scope))
								(iand ,scope anr)))))))))
