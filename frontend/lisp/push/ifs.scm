# The code of `(if E B C)`: a branch on a value, that of 1 op or the one that a frame waits for
(define-library (frontend lisp push ifs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat sxb-natv)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push frames) F) frontend/lisp/push/frames:))
	(export F size split-by)
	(begin
		(define F (unit "frontend/lisp/push/ifs"))
		(import-unit F frontend/lisp/push/frames:F)
		(define (nat-ty n) `(La1i ,(sxb-isnat n)))

		# -- The 2 arms, B from the block O on and C behind it, and the branch on X, which gives Y a name
		(def F local lciArms ((B C class)) class #"sx_ldPair B (sx_ldPair C sx_ldNil)")
		(def F local lciNext ((B O class)) class #"nat_add O (lps_size B)")
		(def F local lciArm ((B S G K F O class)) class #"lps_code sx_lmExpr B S G K F O")
		(def F local lciNo ((B C S G K F O class)) class #"lciArm C S G K F (lciNext B O)")
		(def F local lciTwo ((B C S G K F O X Y T D class)) wff
			(str #"((sx_isLDatum B /\ sx_isLDatum C) /\ (lpn_isScope S /\ ((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat O)))) /\ "
				#"((sx_isNat X /\ sx_isNat Y) /\ lps_branch X Y (lciArm B S G K F O) (lciNo B C S G K F O) = sx_lCode T D)"))
		(define (two x p)
			(let ((names (snd (snd (fst p)))))
				(case x
					((b) (fst (fst (fst p)))) ((c) (snd (fst (fst p)))) ((x) (fst (fst (snd p)))) ((y) (snd (fst (snd p)))) ((code) (snd (snd p)))
					((scope) (fst (snd (fst p)))) ((g) (fst (fst names))) ((k) (snd (fst names))) ((f) (fst (snd names))) (else (snd (snd names))))))
		(theorem F lciYesTyped ((B C S G K F O X Y T D class)) #"lciTwo B C S G K F O X Y T D -> lpcTyped B S G K F O"
			(let ((is (λ (x) (two x 'Lid)))) (typed (is 'b) (is 'scope) (is 'g) (is 'k) (is 'f) (is 'n))))
		(theorem F lciNextTy ((B O class)) #"sx_isLDatum B /\ sx_isNat O -> sx_isNat (lciNext B O)" (mp* 'nat_addTy 'anr '(Lsyl lps_sizeTy anl)))
		(theorem F lciNoTyped ((B C S G K F O X Y T D class)) #"lciTwo B C S G K F O X Y T D -> lpcTyped C S G K F (lciNext B O)"
			(let ((is (λ (x) (two x 'Lid)))) (typed (is 'c) (is 'scope) (is 'g) (is 'k) (is 'f) `(Lsyl lciNextTy (iand ,(is 'b) ,(is 'n))))))
		(theorem F lciCodeTy ((D S G K F N class)) #"lpcTyped D S G K F N -> sx_isLCode (lciArm D S G K F N)"
			(apply mp* (ilist 'lps_codeTy '(La1i sx_isLMode_lmExpr) (map (λ (x) (field x 'Lid)) '(datum scope g k f n)))))
		(def F local lciCode ((X Y T D L R class)) wff
			(str #"(L = sx_lCode (sx_arg1 L) (sx_arg2 L) /\ (sx_isLTerm (sx_arg1 L) /\ sx_isList sxt_LBlock (sx_arg2 L))) /\ "
				#"((R = sx_lCode (sx_arg1 R) (sx_arg2 R) /\ (sx_isLTerm (sx_arg1 R) /\ sx_isList sxt_LBlock (sx_arg2 R))) /\ "
				#"(T = sx_ltLet Y (sx_loIsFalse X) (sx_ltBranch Y (sx_arg1 R) (sx_arg1 L)) /\ D = list_append (sx_arg2 L) (sx_arg2 R)))"))
		(theorem F lciCodeOf ((B C S G K F O X Y T D class)) #"lciTwo B C S G K F O X Y T D -> lciCode X Y T D (lciArm B S G K F O) (lciNo B C S G K F O)"
			(let ((split `(Lsyl lpvBranch ,(two 'code 'Lid))))
				`(iand (Lsyl lpvCode (iand (Lsyl lciCodeTy lciYesTyped) ,(fst (fst split))))
					(iand (Lsyl lpvCode (iand (Lsyl lciCodeTy lciNoTyped) ,(snd (fst split)))) ,(snd split)))))
		(theorem F lciBranchTy ((B C S G K F O X Y T D class)) #"lciTwo B C S G K F O X Y T D -> sx_isLCode (lps_branch X Y (lciArm B S G K F O) (lciNo B C S G K F O))"
			(mp* 'lps_branchTy (two 'x 'Lid) (two 'y 'Lid) '(Lsyl lciCodeTy lciYesTyped) '(Lsyl lciCodeTy lciNoTyped)))
		(theorem F lciTerm ((B C S G K F O X Y T D class))
			#"lciTwo B C S G K F O X Y T D -> lpd_term T = lpg_choose (natv X) (natv Y) (lpd_term (sx_arg1 (lciArm B S G K F O))) (lpd_term (sx_arg1 (lciNo B C S G K F O)))"
			(let* ((x (two 'x 'Lid)) (y (two 'y 'Lid)) (code 'lciCodeOf) (yes (fst (snd (fst code)))) (no (fst (snd (fst (snd code))))))
				(tr `(Lsyl lpaTermC ,(fst (snd (snd code))))
					(tr (mp* 'lpd_termLet y `(Lsyl sx_isLOp_loIsFalse ,x) (mp* 'sx_isLTerm_ltBranch y no yes))
						(tr '(La1i (ax_mp lpd_opIsFalse lcfLetC)) `(Lsyl lpaLetC ,(mp* 'lpd_termBranch y no yes)))))))
		(theorem F lciArmsSize ((B C class)) #"sx_isLDatum B /\ sx_isLDatum C -> natv (lps_size (lciArms B C)) = pAdd u2 (pAdd (natv (lps_size B)) (pAdd u2 (pAdd (natv (lps_size C)) u1)))"
			(let ((nil '(La1i sx_isLDatum_ldNil)))
				(tr `(Lsyl ljPair (iand anl ,(mp* 'sx_isLDatum_ldPair 'anr nil)))
					`(Taddeqd ,refl (Taddeqd ,refl ,(tr `(Lsyl ljPair (iand anr ,nil)) `(Taddeqd ,refl (Taddeqd ,refl (La1i ljNil)))))))))
		(theorem F lciArmsTy ((B C class)) #"sx_isLDatum B /\ sx_isLDatum C -> sx_isLDatum (lciArms B C)"
			(mp* 'sx_isLDatum_ldPair 'anl (mp* 'sx_isLDatum_ldPair 'anr '(La1i sx_isLDatum_ldNil))))
		(theorem F lciArmsNums ((O P B C X class))
			#"((pNat O /\ (pNat B /\ pNat C)) /\ (P = pAdd O B /\ X = pAdd u2 (pAdd B (pAdd u2 (pAdd C u1))))) -> ((~ paLT O O /\ ~ paLT (pAdd O X) (pAdd O B)) /\ (~ paLT P O /\ ~ paLT (pAdd O X) (pAdd P C))) /\ ~ paLT P (pAdd O B)"
			(proof (by lia :cert (((#false ((1 -1))) (((0 -1)) ((0 1) (1 -1)))) ((0 -1))))))
		(define (size p) `(Lsyl natvNat (Lsyl lps_sizeTy ,p)))
		# of the types A, B and D of 2 parts and a whole, and of the 5 facts of NUMS
		(define (split-by nums a b d)
			`(iand (iand (Lsyl (!! ljSubOf b1) (iand (iand ,a ,d) ,(fst (fst nums)))) (Lsyl (!! ljSubOf b1) (iand (iand ,b ,d) ,(snd (fst nums)))))
				(Lsyl (!! ljApartOf b1) (iand (iand ,a ,b) ,(snd nums)))))
		(theorem F lciArmsSplit ((B C O class)) #"(sx_isLDatum B /\ sx_isLDatum C) /\ sx_isNat O -> ljSplit (lciArms B C) O B O C (lciNext B O)"
			(let ((b (fst 'anl)) (c (snd 'anl)) (o 'anr))
				(split-by
					`(Lsyl lciArmsNums (iand (iand (Lsyl natvNat ,o) (iand ,(size b) ,(size c))) (iand ,(mp* 'sxa_addV o `(Lsyl lps_sizeTy ,b)) (Lsyl lciArmsSize anl))))
					`(iand ,b ,o) `(iand ,c (Lsyl lciNextTy (iand ,b ,o))) `(iand (Lsyl lciArmsTy anl) ,o))))
		(define (arm-with u d n t e) (str "lcoWith " u " " d " S G K F " n " (sx_arg1 (" t ")) (sx_arg2 (" t ")) " e " Z"))
		(def F local lciRuns ((B C S G K F O E H Z V W class)) wff
			(str (arm-with "V" "B" "O" "lciArm B S G K F O" "E") " /\\ " (arm-with "W" "C" "(lciNext B O)" "lciNo B C S G K F O" "H")))
		(define arms-split `(Lsyl lciArmsSplit (iand ,(fst (fst 'anl)) ,(two 'n 'anl))))
		(define arms-within `(iand ,(fst (fst 'anr)) ,(fst (snd 'anr))))
		(theorem F lciWithin ((B C S G K F O X Y T D E H Z V W class))
			#"lciTwo B C S G K F O X Y T D /\ lciRuns B C S G K F O E H Z V W -> lpc_within (lt_both V W) (lciArms B C) O"
			`(Lsyl (!! ljTwoWithin b1 w1) (iand ,arms-split ,arms-within)))
		(theorem F lciRun ((B C S G K F O X Y T D class) (bound m p set) (e h z v w set))
			(str #"lciTwo B C S G K F O X Y T D /\ lciRuns B C S G K F O e h z v w -> lpc_here p m (lt_both v w) (lciArms B C) O D S z -> lpc_lambdas p m (lt_both v w) /\ "
				#"(lpg_expr p m e z (natv G) (natv K) (natv F) (lpd_term (sx_arg1 (lciArm B S G K F O))) /\ lpg_expr p m h z (natv G) (natv K) (natv F) (lpd_term (sx_arg1 (lciNo B C S G K F O))))")
			(let* ((code '(Lsyl lciCodeOf (Lsyl anl anl))) (here '(Lsyl ljHere anr))
					(agrees `(Lsyl (!! ljTwoAgrees b1 w1) (iand (iand ,(down arms-split) ,(down arms-within)) ,(fst (fst here)))))
					(blocks `(Lsyl (!! ljInAppend u3 v3 x3 l3) (iand (iand ,(snd (snd (fst code))) ,(snd (snd (fst (snd code)))))
								(mpbid (Lsyl ljBlocksC ,(snd (snd (snd code)))) ,(snd (fst here))))))
					(run (λ (part) `(Lmpd (Lsyl ljHereIn (iand (iand ,(part agrees) ,(part blocks)) ,(snd here))) (Lsyl (!! lcoRunsAt m p) ,(snd (part '(Lsyl anr anl))))))))
				`(exp (iand (Lsyl (!! ljLambdasBoth b1 v1) (iand ,(fst (run fst)) ,(fst (run snd)))) (iand ,(snd (run fst)) ,(snd (run snd)))))))
		(theorem F lciGood ((B C S G K F O X Y T D class))
			(str #"lciTwo B C S G K F O X Y T D /\ (lpc_good B /\ lpc_good C) -> lpc_expr B S G K F O (sx_arg1 (lciArm B S G K F O)) (sx_arg2 (lciArm B S G K F O)) /\ "
				#"lpc_expr C S G K F (lciNext B O) (sx_arg1 (lciNo B C S G K F O)) (sx_arg2 (lciNo B C S G K F O))")
			(let ((code '(Lsyl lciCodeOf anl)))
				`(iand (Lsyl lcoExpr (iand (Lsyl lciYesTyped anl) (iand ,(fst 'anr) ,(fst (fst code)))))
					(Lsyl lcoExpr (iand (Lsyl lciNoTyped anl) (iand ,(snd 'anr) ,(fst (fst (snd code)))))))))

		# -- The datum
		(def F local lciOf ((A E B C class)) class #"sx_ldPair A (sx_ldPair E (lciArms B C))")
		(def F local lciKnow ((V A E B C S G K F N T D class)) wff
			(str #"(lpcTyped (lciOf A E B C) S G K F N /\ ((sx_isLDatum A /\ sx_isLDatum E) /\ (sx_isLDatum B /\ sx_isLDatum C))) /\ "
				#"(((lps_way sx_lmExpr A = sx_lyIf /\ lps_word A = sx_lwIf) /\ lps_simple__p E = V) /\ lps_code sx_lmExpr (lciOf A E B C) S G K F N = sx_lCode T D)"))
		(define (know x p)
			(let ((parts (snd (fst p))) (way (fst (snd p))))
				(case x
					((a) (fst (fst parts))) ((e) (snd (fst parts))) ((b) (fst (snd parts))) ((c) (snd (snd parts))) ((arms) (snd parts))
					((way) (fst (fst way))) ((word) (snd (fst way))) ((simple) (snd way)) ((code) (snd (snd p)))
					(else (field x (fst (fst p)))))))
		(define (is x) (know x 'Lid))
		(define (is-set x) `(Lsyl sx_indSet ,(is x)))
		(def F local lciMeant ((S E B C O Q R class)) wff #"lcoMeans E S O /\ (lcoMeans B S Q /\ lcoMeans C S R)")
		(theorem F lciMeans ((V A E B C S G K F N T D class) (o q r set))
			#"lciKnow V A E B C S G K F N T D /\ lciMeant S E B C o q r -> lcoMeans (lciOf A E B C) S (lm_if o q r)"
			(let* ((k (λ (x) (know x '(Lsyl anl anl)))) (nil '(La1i sx_isLDatum_ldNil)) (one (mp* 'sx_isLDatum_ldPair (k 'c) nil))
					(means (λ (p) `(Lmpd anr (Lsyl lcoMeansSet ,p)))) (known '(Lsyl anr anl))
					(shape (tr (mp* 'lpd_datumPair (k 'a) (mp* 'sx_isLDatum_ldPair (k 'e) `(Lsyl lciArmsTy ,(k 'arms))))
							(mp* 'lpnPairC `(mpbid ,(snd (fst (snd `(Lsyl lpn_word ,(k 'a))))) ,(k 'word))
								(tr (mp* 'lpd_datumPair (k 'e) `(Lsyl lciArmsTy ,(k 'arms)))
									(mp* 'lpnPairC refl
										(tr (mp* 'lpd_datumPair (k 'b) one)
											(mp* 'lpnPairC refl (tr (mp* 'lpd_datumPair (k 'c) nil) (mp* 'lpnPairC refl '(La1i lpd_datumNil)))))))))))
				`(!! iald c1 (exp (Lsyl (lpmIfAt xSetS sxd_trSet sxd_trSet sxd_trSet xSetS xSetS xSetS sxd_trSet)
					(iand ,shape (iand ,(means (fst known)) (iand ,(means (fst (snd known))) ,(means (snd (snd known)))))))))))
		(theorem F lciNotLam ((Q wff) (o q r set)) #"lt_isLam (lm_if o q r) -> Q" (proof (by decide)))
		(theorem F lciNums ((N M O A E X Y class))
			#"((pNat N /\ (pNat A /\ (pNat E /\ pNat X))) /\ ((M = ms N /\ O = ms (pAdd N E)) /\ Y = pAdd u2 (pAdd A (pAdd u2 (pAdd E X))))) -> ((~ paLT M N /\ ~ paLT (pAdd N Y) (pAdd M E)) /\ (~ paLT O N /\ ~ paLT (pAdd N Y) (pAdd O X))) /\ ~ paLT O (pAdd M E)"
			(proof (by lia :cert (((((0 -1)) ((0 1) (2 -1))) (((1 -1)) ((2 -1) (1 1)))) ((0 1) (1 -1))))))
		(theorem F lciSplit ((V A E B C S G K F N T D class)) #"lciKnow V A E B C S G K F N T D -> ljSplit (lciOf A E B C) N E (nat_inc N) (lciArms B C) (lcfFrom E N)"
			(let* ((n (is 'n)) (arms `(Lsyl lciArmsTy ,(is 'arms))) (size-ty `(Lsyl lps_sizeTy ,(is 'e))))
				(split-by
					`(Lsyl lciNums (iand (iand (Lsyl natvNat ,n) (iand ,(size (is 'a)) (iand ,(size (is 'e)) ,(size arms))))
						(iand (iand (Lsyl sxa_incV ,n) ,(tr `(Lsyl sxa_incV ,(mp* 'nat_addTy n size-ty)) `(Lsyl Tsuceq ,(mp* 'sxa_addV n size-ty))))
							,(tr `(Lsyl ljPair (iand ,(is 'a) ,(mp* 'sx_isLDatum_ldPair (is 'e) arms))) `(Taddeqd ,refl (Taddeqd ,refl (Lsyl ljPair (iand ,(is 'e) ,arms))))))))
					`(iand ,(is 'e) (Lsyl nat_incTy ,n)) `(iand ,arms (Lsyl lcfFromTy (iand ,(is 'e) ,n))) `(iand ,(is 'datum) ,n))))

		# -- The value of 1 op
		(def F local lciFree ((F class)) class (str "nat_add (" (sxb-lit 2) ") F"))
		(theorem F lciFreeTy ((F class)) #"sx_isNat F -> sx_isNat (lciFree F)" (mp* 'nat_addTy (nat-ty 2) 'Lid))
		(theorem F lciAdd2 ((M N class)) #"M = Tb0 (Tb1 mz) /\ pNat N -> pAdd M N = ms (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F lciFreeV ((F class)) #"sx_isNat F -> natv (lciFree F) = ms (natv (nat_inc F))"
			(tr (tr (mp* 'sxa_addV (nat-ty 2) 'Lid) `(Lsyl lciAdd2 (iand ,(sxb-natv 2) natvNat))) `(Lsyl Tsuceq ,(sym 'sxa_incV))))
		(def F local lciOpArms ((E B C S G K F N class)) class
			#"lps_branch F (nat_inc F) (lciArm B S G K (lciFree F) (lcfFrom E N)) (lciNo B C S G K (lciFree F) (lcfFrom E N))")
		(define op-know "lciKnow sx_True A E B C S G K F N T D")
		(define op-two "lciTwo B C S G K (lciFree F) (lcfFrom E N) F (nat_inc F) (sx_arg1 (lciOpArms E B C S G K F N)) D")
		(theorem F lciOpCode ((A E B C S G K F N T D class))
			(str op-know #" -> (lps_simple E S G = sx_Some (sx_arg1 (lps_simple E S G)) /\ sx_isLOp (sx_arg1 (lps_simple E S G))) /\ "
				"(" op-two #" /\ lpd_term T = yb_let (natv F) (lpd_op (sx_arg1 (lps_simple E S G))) (lpd_term (sx_arg1 (lciOpArms E B C S G K F N))))")
			(let* ((eq (apply mp* (append (list 'lpq_ifOp '(La1i sx_lmExpr_set)) (append (map is-set '(a e b c scope g k f n)) (list `(Lsyl sx_isLDatumSized ,(is 'datum)) (is 'way) (is 'simple))))))
					(split `(Lsyl lpvLet ,(tr (sym eq) (is 'code)))) (inc `(Lsyl nat_incTy ,(is 'f))) (from `(Lsyl lcfFromTy (iand ,(is 'e) ,(is 'n))))
					(some `(Lsyl lpvSome (iand ,(mp* 'lps_simpleTy (is 'e) (is 'scope) (is 'g)) ,(fst (fst split)))))
					(op `(Lsyl sx_isLOp_elE ,(snd some))) (free `(Lsyl lciFreeTy ,(is 'f)))
					(code-ty (λ (d n) `(Lsyl lciCodeTy ,(typed d (is 'scope) (is 'g) (is 'k) free n))))
					(arms-ty (mp* 'lps_branchTy (is 'f) inc (code-ty (is 'b) from) (code-ty (is 'c) `(Lsyl lciNextTy (iand ,(is 'b) ,from)))))
					(arms `(Lsyl lpvCode (iand ,arms-ty ,(snd (fst split))))))
				`(iand (iand ,(fst some) ,op)
					(iand
						(iand
							(iand ,(is 'arms) (iand ,(is 'scope) (iand (iand ,(is 'g) ,(is 'k)) (iand ,free ,from))))
							(iand (iand ,(is 'f) ,inc) ,(tr (fst arms) (mp* 'sx_lCode_eq refl (sym (snd (snd split)))))))
						,(tr `(Lsyl lpaTermC ,(fst (snd split))) (mp* 'lpd_termLet (is 'f) op (fst (snd arms))))))))
		(define op-runs "lciRuns B C S G K (lciFree F) (lcfFrom E N)")
		(define op-given (str "(" op-know #" /\ lpaAll S G (sx_arg1 (lps_simple E S G)) o) /\ " op-runs " q r z v w"))
		(define op-arms `(iand ,(fst (snd `(Lsyl lciOpCode ,(fst 'anl)))) anr))
		(theorem F lciOpWithin ((A E B C S G K F N T D class) (o q r z v w set)) (str op-given " -> lpc_within (lt_both v w) (lciOf A E B C) N")
			`(Lsyl (!! ljWithinSub b1 w1) (iand (Lsyl lciWithin ,op-arms) ,(snd (fst `(Lsyl lciSplit ,(fst 'anl)))))))
		(theorem F lciOpRun ((A E B C S G K F N T D class) (bound m p set) (o q r z v w set))
			(str op-given " -> lcoRun m p (lt_both v w) (lciOf A E B C) S G K F N T D (lm_if o q r) z")
			(let* ((h '(Lsyl anl (Lsyl anl anl))) (code `(Lsyl lciOpCode ,h)) (here '(Lsyl ljHere anr)) (arms (down op-arms)) (f `(Lsyl sxa_incV ,(know 'f h)))
					(agrees `(Lsyl (!! ljAgreesSub b1 w1) (iand ,(fst (fst here)) ,(snd (fst `(Lsyl lciSplit ,h))))))
					(run `(Lmpd (Lsyl ljHereIn (iand (iand ,agrees ,(snd (fst here))) ,(snd here))) (Lsyl (!! lciRun m p) ,arms)))
					(free `(Lsyl lciFreeV ,(know 'f h))))
				`(exp (iand ,(fst run)
					(mpbird (Lsyl lpaExprC ,(tr (snd (snd code)) `(Lsyl lpaLetC (Lsyl lciTerm ,(fst arms)))))
						(Lsyl (lpbIfAt xSetS xSetS xSetS xSetS sxd_natvSet sxd_natvSet sxd_natvSet lpnOpSet sxd_natvSet sxd_natvSet sxd_trSet sxd_trSet)
							(iand (iand (Lmpd ,(snd here) (Lsyl lpaAllAt (Lsyl anr (Lsyl anl anl)))) (iand ,f ,free)) ,(snd run))))))))
		# what each arm does for all scopes, behind 1 op (WAY) or in a block
		(define (arm-all way d e no)
			(let* ((g (if way "G K (lciFree F)" (str "(" (sxb-lit 1) ") (" (sxb-lit 2) ") (" (sxb-lit 4) ")"))) (o "(lcfFrom E N)")
					(t (if no (str "lciNo B C S " g " " o) (str "lciArm B S " g " " o))))
				(str "lcoAll " d " S " g " " (if no (str "(lciNext B " o ")") o) " (sx_arg1 (" t ")) (sx_arg2 (" t ")) " e)))
		(define (arms-alls way) (str (arm-all way "B" "q" #false) " /\\ " (arm-all way "C" "r" #true)))
		(theorem F lciOpAll ((A E B C S G K F N T D class) (o q r set) (bound z set))
			(str "(" op-know #" /\ lpaAll S G (sx_arg1 (lps_simple E S G)) o) /\ (" (arms-alls #true) ") -> lcoAll (lciOf A E B C) S G K F N T D (lm_if o q r)")
			`(!! iald z
				,(open `(Lsyl lcoAllSet ,(fst 'anr))
					(list '(v1)
						(open `(Lsyl lcoAllSet ,(down (snd 'anr)))
							(list '(w1)
								(let ((given `(iand ,(fst (up 2)) (iand ,(at 2 1) anr))))
									`(Lsyl (lcoDoesIn (lnBothSet xSetS xSetS))
										(iand (Lsyl lciOpWithin ,given) (!! iald m1 (!! iald p1 (Lsyl (!! lciOpRun m1 p1) ,given))))))))))))
		(theorem F lciOp ((A E B C S G K F N T D class)) (str op-know #" /\ (lpc_good B /\ lpc_good C) -> lpc_expr (lciOf A E B C) S G K F N T D")
			(let* ((code '(Lsyl lciOpCode anl)) (arms `(Lsyl lciGood (iand ,(fst (snd code)) anr)))
					(simple `(Lsyl (!! lpaSimple o1) (iand (iand (iand ,(know 'e 'anl) ,(know 'scope 'anl)) ,(know 'g 'anl)) (iand ,(know 'simple 'anl) ,(fst (fst code))))))
					(h (fst (up 3))) (o (at 3 1)) (q (at 3 2)) (r 'anr))
				(open simple
					(list '(o1)
						(open `(Lsyl (!! lcoExprOut q1) ,(down (fst arms)))
							(list '(q1)
								(open `(Lsyl (!! lcoExprOut r1) ,(downs 2 (snd arms)))
									(list '(r1)
										`(Lsyl (lcoExprIn ,(tset '(4 o1 q1 . r1)))
											(iand
												(iand (Lsyl lciMeans (iand ,h (iand (Lsyl lcvMeansOf ,(fst o)) (iand ,(fst (fst q)) ,(fst (fst r)))))) (La1i lciNotLam))
												(Lsyl (!! lciOpAll z1) (iand (iand ,h ,(snd o)) (iand ,(snd q) ,(snd r))))))))))))))

		# -- The value that a frame waits for
		(define block-names (str "(" (sxb-lit 1) ") (" (sxb-lit 2) ") (" (sxb-lit 4) ")"))
		(def F local lciBlockArms ((E B C S N class)) class
			(str "lps_branch sx_Z (" (sxb-lit 3) ") (lciArm B S " block-names " (lcfFrom E N)) (lciNo B C S " block-names " (lcfFrom E N))"))
		(define frame-know "lciKnow sx_False A E B C S G K F N T D")
		(theorem F lciFirstTyped ((V A E B C S G K F N T D class)) #"lciKnow V A E B C S G K F N T D -> lpcTyped E S G F (nat_inc F) (nat_inc N)"
			(typed (is 'e) (is 'scope) (is 'g) (is 'f) `(Lsyl nat_incTy ,(is 'f)) `(Lsyl nat_incTy ,(is 'n))))
		(theorem F lciFrameCode ((A E B C S G K F N T D class))
			(str frame-know " -> lcfCode G K F N sx_Nil T D (lcfInner E S G F N) (lciBlockArms E B C S N) /\\ "
				"lciTwo B C S " block-names " (lcfFrom E N) sx_Z (" (sxb-lit 3) ") (sx_arg1 (lciBlockArms E B C S N)) (sx_arg2 (lciBlockArms E B C S N))")
			(let* ((eq (apply mp* (append (list 'lpq_ifThen '(La1i sx_lmExpr_set)) (append (map is-set '(a e b c scope g k f n)) (list `(Lsyl sx_isLDatumSized ,(is 'datum)) (is 'way) (is 'simple))))))
					(split `(Lsyl lpvThen ,(tr (sym eq) (is 'code)))) (from `(Lsyl lcfFromTy (iand ,(is 'e) ,(is 'n))))
					(code-ty (λ (d n) `(Lsyl lciCodeTy ,(typed d (is 'scope) (nat-ty 1) (nat-ty 2) (nat-ty 4) n))))
					(arms-ty (mp* 'lps_branchTy (nat-ty 0) (nat-ty 3) (code-ty (is 'b) from) (code-ty (is 'c) `(Lsyl lciNextTy (iand ,(is 'b) ,from)))))
					(arms `(Lsyl lpvCode (iand ,arms-ty ,(snd (fst split))))))
				`(iand
					(iand (Lsyl lpvCode (iand (Lsyl lciCodeTy lciFirstTyped) ,(fst (fst split)))) (iand ,arms ,(snd split)))
					(iand
						(iand ,(is 'arms) (iand ,(is 'scope) (iand (iand ,(nat-ty 1) ,(nat-ty 2)) (iand ,(nat-ty 4) ,from))))
						(iand (iand ,(nat-ty 0) ,(nat-ty 3)) ,(fst arms))))))
		(define frame-first "S G F (nat_inc F) (nat_inc N) (sx_arg1 (lcfInner E S G F N)) (sx_arg2 (lcfInner E S G F N))")
		(define frame-given (str frame-know #" /\ (lcoWith u E " frame-first " o z /\\ lciRuns B C S " block-names " (lcfFrom E N) q r z v w)"))
		(define frame-arms `(iand ,(snd '(Lsyl lciFrameCode anl)) ,(snd 'anr)))
		(define frame-within `(iand ,(fst (fst 'anr)) (Lsyl lciWithin ,frame-arms)))
		(theorem F lciFrameWithin ((A E B C S G K F N T D class) (o q r z u v w set)) (str frame-given " -> lpc_within (lt_both u (lt_both v w)) (lciOf A E B C) N")
			`(Lsyl (!! ljTwoWithin b1 w1) (iand (Lsyl lciSplit anl) ,frame-within)))
		(theorem F lciNamesC ((P M E S G K F J H I L class)) #"G = H /\ (K = I /\ F = L) -> (lpg_expr P M E S G K F J <-> lpg_expr P M E S H I L J)" (proof (by congr)))
		(theorem F lciBlockC ((N P Q J K R class)) #"P = Q /\ J = K -> (pr N (pr P J) e. R <-> pr N (pr Q K) e. R)" (proof (by congr)))
		(theorem F lciChooseC ((X Y V W J K class)) #"X = V /\ Y = W -> lpg_choose X Y J K = lpg_choose V W J K" (proof (by congr)))
		(theorem F lciFrameRun ((A E B C S G K F N T D class) (bound m p set) (o q r z u v w set))
			(str frame-given " -> lcoRun m p (lt_both u (lt_both v w)) (lciOf A E B C) S G K F N T D (lm_if o q r) z")
			(let* ((h '(Lsyl anl anl)) (k (λ (x) (know x h))) (codes `(Lsyl lciFrameCode ,h)) (code (fst codes)) (here '(Lsyl ljHere anr)) (arms (down frame-arms))
					(y (snd (snd (fst code)))) (z (snd (snd (fst (snd code))))) (nil '(La1i sx_isList_Nil))
					(agrees `(Lsyl (!! ljTwoAgrees b1 w1) (iand (iand (Lsyl lciSplit ,h) ,(down frame-within)) ,(fst (fst here)))))
					(block (mp* 'sx_isLBlock_lbRest (k 'n) nil (fst (snd (fst (snd code))))))
					(blocks `(mpbid (Lsyl (!! ljInCons x4 b4) (iand ,block ,(mp* 'list_appendTy y z '(La1i sxt_LBlockSized)))) (mpbid (Lsyl ljBlocksC ,(snd (snd (snd code)))) ,(snd (fst here)))))
					(parts `(Lsyl (!! ljInAppend u3 v3 x3 l3) (iand (iand ,y ,z) ,(fst blocks))))
					(first `(Lmpd (Lsyl ljHereIn (iand (iand ,(fst agrees) ,(fst parts)) ,(snd here))) (Lsyl (!! lcoRunsAt m p) ,(snd (fst '(Lsyl anr anl))))))
					(both `(Lmpd (Lsyl ljHereIn (iand (iand ,(snd agrees) ,(snd parts)) ,(snd here))) (Lsyl (!! lciRun m p) ,arms)))
					(names `(La1i (ax_mp tru (iand (La1i ljOne) (iand (La1i ljTwo) ,(sxb-natv 4)))))) (arm (λ (p) `(mpbid (Lsyl lciNamesC ,names) ,p)))
					(term (tr `(Lsyl lpaTermC ,(fst (snd (snd code)))) `(Lsyl lcfFrameTerm (iand (iand (iand ,(k 'g) ,(k 'k)) (iand ,(k 'f) ,(k 'n))) (iand ,nil ,(fst (snd (fst code)))))))))
				`(exp (iand (Lsyl (!! ljLambdasBoth b1 v1) (iand ,(fst first) ,(fst both)))
					(mpbird (Lsyl lpaExprC ,term)
						(Lsyl (lpbIfFrameAt xSetS xSetS xSetS xSetS sxd_natvSet sxd_natvSet sxd_natvSet sxd_natvSet sxd_trSet sxd_trSet sxd_trSet sxd_natvSet (ax_mp sxd_spSet sxd_from1Set))
							(iand
								(iand
									(mpbid
										(Lsyl lciBlockC (iand ,(tr '(La1i lcsTypedNone) '(La1i (ax_mp lcsFreeNone lcsRestC)))
											,(tr `(Lsyl lciTerm ,(fst arms)) `(Lsyl lciChooseC (iand (La1i natv_Z) ,(sxb-natv 3))))))
										(sylc xElL (La1i lpd_blockRest) ,(snd blocks)))
									(iand (Lsyl sxa_incV ,(k 'f)) ,(tr `(Lsyl lcsFrameOf (iand (iand ,(k 'g) ,(k 'k)) ,nil)) '(La1i lcsFrameNone))))
								(iand ,(snd first) (iand ,(arm (fst (snd both))) ,(arm (snd (snd both))))))))))))
		(theorem F lciFrameAll ((A E B C S G K F N T D class) (o q r set) (bound z set))
			(str "(" frame-know " /\\ lcoAll E " frame-first " o) /\\ (" (arms-alls #false) ") -> lcoAll (lciOf A E B C) S G K F N T D (lm_if o q r)")
			`(!! iald z
				,(open `(Lsyl lcoAllSet ,(snd 'anl))
					(list '(u1)
						(open `(Lsyl lcoAllSet ,(down (fst 'anr)))
							(list '(v1)
								(open `(Lsyl lcoAllSet ,(downs 2 (snd 'anr)))
									(list '(w1)
										(let ((given `(iand ,(fst (fst (up 3))) (iand ,(at 3 1) (iand ,(at 3 2) anr)))))
											`(Lsyl (lcoDoesIn (lnBothSet xSetS (lnBothSet xSetS xSetS)))
												(iand (Lsyl lciFrameWithin ,given) (!! iald m1 (!! iald p1 (Lsyl (!! lciFrameRun m1 p1) ,given))))))))))))))
		(theorem F lciFrame ((A E B C S G K F N T D class))
			(str frame-know #" /\ (lpc_good E /\ (lpc_good B /\ lpc_good C)) -> lpc_expr (lciOf A E B C) S G K F N T D")
			(let* ((code '(Lsyl lciFrameCode anl)) (arms `(Lsyl lciGood (iand ,(snd code) ,(snd 'anr))))
					(first `(Lsyl lcoExpr (iand (Lsyl lciFirstTyped anl) (iand ,(fst 'anr) ,(fst (fst (fst code)))))))
					(h (fst (up 3))) (o (at 3 1)) (q (at 3 2)) (r 'anr))
				(open `(Lsyl (!! lcoExprOut o1) ,first)
					(list '(o1)
						(open `(Lsyl (!! lcoExprOut q1) ,(down (fst arms)))
							(list '(q1)
								(open `(Lsyl (!! lcoExprOut r1) ,(downs 2 (snd arms)))
									(list '(r1)
										`(Lsyl (lcoExprIn ,(tset '(4 o1 q1 . r1)))
											(iand
												(iand (Lsyl lciMeans (iand ,h (iand ,(fst (fst o)) (iand ,(fst (fst q)) ,(fst (fst r)))))) (La1i lciNotLam))
												(Lsyl (!! lciFrameAll z1) (iand (iand ,h ,(snd o)) (iand ,(snd q) ,(snd r))))))))))))))))
