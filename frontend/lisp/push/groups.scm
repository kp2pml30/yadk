# The lambdas of a group: 1 name and 1 block for each, all in the scope of the group
(define-library (frontend lisp push groups)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push places) head-ne)
		(only (frontend lisp push ifs) size split-by)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push ifs) F) frontend/lisp/push/ifs:)
		(prefix (only (frontend lisp push letrecs) F) frontend/lisp/push/letrecs:)
		(prefix (only (frontend lisp push keys) F) frontend/lisp/push/keys:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/groups"))
		(import-unit F frontend/lisp/push/ifs:F)
		(import-unit F frontend/lisp/push/letrecs:F)
		(import-unit F frontend/lisp/push/keys:F)
		(define name-set `(xSetP ,(tset 10) sxd_spSet))
		(define nil '(La1i sx_isLDatum_ldNil))

		# -- The first name of a list of names
		(generate F (λ (env mutation)
			(list (equation env '(lcuFirstsE (Y E R) ((ws_isSet Y) (ws_isSet E) (ws_isSet R) (sx_sized (sx_ldPair (sx_ldPair Y E) R))) (lps_firsts (sx_ldPair (sx_ldPair Y E) R)))))))
		(theorem F lcuFirsts ((Y E R class)) #"(sx_isLDatum Y /\ sx_isLDatum E) /\ sx_isLDatum R -> lps_firsts (sx_ldPair (sx_ldPair Y E) R) = sx_ldPair Y (lps_firsts R)"
			(mp* 'lcuFirstsE '(Lsyl sx_indSet (Lsyl anl anl)) '(Lsyl sx_indSet (Lsyl anr anl)) '(Lsyl sx_indSet anr)
				`(Lsyl sx_isLDatumSized ,(mp* 'sx_isLDatum_ldPair (mp* 'sx_isLDatum_ldPair (fst 'anl) (snd 'anl)) 'anr))))
		(theorem F lcuNoNil ((X Y class)) #"~ sx_ldPair X Y = sx_ldNil" (head-ne 'ldPair 'ldNil))
		(def F local lcuNamed ((X Y H W K class)) wff
			#"(X = sx_ldSym W /\ H = sx_Cons (sx_Some W) K) /\ ((lwiWord W /\ lt_free (lpn_name W)) /\ (lps_names Y sx_Nil = sx_Some K /\ lps_index W K sx_Z = sx_None))")
		(def F local lcuHasNames ((X Y H class) (dummy w k set)) wff #"E. w E. k lcuNamed X Y H w k")
		(theorem F lcuNamesOut ((X Y H class) (bound w k set)) #"lcuHasNames X Y H -> E. w E. k lcuNamed X Y H w k" 'Lid)
		(theorem F lcuNamesIn ((X Y H class) (bound w k set)) #"E. w E. k lcuNamed X Y H w k -> lcuHasNames X Y H" 'Lid)
		(theorem F lcuNames ((X Y H class)) #"sx_isLDatum (sx_ldPair X Y) /\ lps_names (sx_ldPair X Y) sx_Nil = sx_Some H -> lcuHasNames X Y H"
			(open '(Lsyl (!! lpn_namesInv w1 r1 k1) Lid)
				(list '() `(sylc absurd (La1i lcuNoNil) ,(fst 'anr)))
				(list '(w1 r1 k1)
					(let ((is (fst (fst 'anr))))
						`(Lsyl (!! lcuNamesIn w1 k1) ,(ex '(w1 k1)
							`(iand (iand (Lsyl sx_ldPair_inj1 ,is) ,(snd (fst 'anr)))
								(iand ,(fst (snd 'anr)) (iand ,(tr (mp* 'lps_namesEq `(Lsyl sx_ldPair_inj2 ,is) refl) (fst (snd (snd 'anr)))) ,(snd (snd (snd 'anr))))))))))))

		# -- The datum, its types and its code
		(def F local lcuFirst ((X H P B class)) class #"sx_ldPair X (sx_ldPair (lclOf H P B) sx_ldNil)")
		(def F local lcuOf ((X H P B R class)) class #"sx_ldPair (lcuFirst X H P B) R")
		(def F local lcuKnow ((X H P B R L S G K F N T C class)) wff
			(str #"(lpcTyped (lcuOf X H P B R) S G K F N /\ ((sx_isLDatum X /\ sx_isLDatum R) /\ lclParts3 H P B)) /\ "
				#"(((lps_way sx_lmGroup (lcuFirst X H P B) = sx_lyGroup /\ lps_word H = sx_lwLambda) /\ lps_names P sx_Nil = sx_Some L) /\ "
				#"lps_code sx_lmGroup (lcuOf X H P B R) S G K F N = sx_lLams T C)"))
		(define (know x p)
			(let ((parts (snd (fst p))) (way (fst (snd p))))
				(case x
					((x) (fst (fst parts))) ((r) (snd (fst parts))) ((lambda) (snd parts)) ((h) (fst (snd parts))) ((p) (fst (snd (snd parts)))) ((b) (snd (snd (snd parts))))
					((way) (fst (fst way))) ((word) (snd (fst way))) ((names) (snd way)) ((code) (snd (snd p)))
					(else (field x (fst (fst p)))))))
		(define (is x) (know x 'Lid))
		(define (is-set x) `(Lsyl sx_indSet ,(is x)))
		(define names-ty `(Lsyl lcoNames (iand ,(is 'p) ,(is 'names))))
		(theorem F lcuLenTy ((X H P B R L S G K F N T C class)) #"lcuKnow X H P B R L S G K F N T C -> sx_isNat (list_len L)"
			(mp* 'list_lenTy names-ty '(La1i (ax_mp (ax_mp sxt_NatSized sxt_ListSized) sxt_OptionSized))))
		(define (lam-ty p) (mp* 'sx_isLDatum_ldPair (fst p) (mp* 'sx_isLDatum_ldPair (fst (snd p)) (mp* 'sx_isLDatum_ldPair (snd (snd p)) nil))))
		(define one '(ax_mp sx_isNat_Z sx_isNat_B1))
		(define two `(ax_mp ljNotZ (ax_mp ,one sx_isNat_B0)))
		(def F local lcuRest ((B R S N class)) class #"lps_code sx_lmGroup R S sx_Z (sx_B1 sx_Z) (sx_B0 (sx_B1 sx_Z)) (lcfFrom B N)")
		(theorem F lcuBodyTyped ((X H P B R L S G K F N T C class)) #"lcuKnow X H P B R L S G K F N T C -> lpcTyped B (sx_Cons L S) sx_Z (sx_B1 sx_Z) (sx_B0 (sx_B1 sx_Z)) (nat_inc N)"
			(typed (is 'b) (mp* 'sx_isList_Cons `(Lsyl sx_isList_el ,names-ty) (is 'scope)) '(La1i sx_isNat_Z) `(La1i ,one) `(La1i ,two) `(Lsyl nat_incTy ,(is 'n))))
		(theorem F lcuRestTyped ((X H P B R L S G K F N T C class)) #"lcuKnow X H P B R L S G K F N T C -> lpcTyped R S sx_Z (sx_B1 sx_Z) (sx_B0 (sx_B1 sx_Z)) (lcfFrom B N)"
			(typed (is 'r) (is 'scope) '(La1i sx_isNat_Z) `(La1i ,one) `(La1i ,two) `(Lsyl lcfFromTy (iand ,(is 'b) ,(is 'n)))))
		(def F local lcuCode ((L N T C Y Z class)) wff
			(str #"(Y = sx_lCode (sx_arg1 Y) (sx_arg2 Y) /\ (sx_isLTerm (sx_arg1 Y) /\ sx_isList sxt_LBlock (sx_arg2 Y))) /\ "
				#"((Z = sx_lLams (sx_arg1 Z) (sx_arg2 Z) /\ (sx_isList sxt_LLam (sx_arg1 Z) /\ sx_isList sxt_LBlock (sx_arg2 Z))) /\ "
				#"(T = sx_Cons (sx_lLam (list_len L) N) (sx_arg1 Z) /\ C = sx_Cons (sx_lbBody N (sx_arg1 Y)) (list_append (sx_arg2 Y) (sx_arg2 Z))))"))
		(theorem F lcuCodeOf ((X H P B R L S G K F N T C class)) #"lcuKnow X H P B R L S G K F N T C -> lcuCode L N T C (lclInner B L S N) (lcuRest B R S N)"
			(let* ((tys (λ (lemma) (map (λ (x) (field x `(Lsyl ,lemma Lid))) '(datum scope g k f n))))
					(eq (apply mp*
							(append (cons 'lpq_group (cons '(La1i sx_lmGroup_set) (map is-set '(x h p b r)))) (list `(Lsyl sx_indSet ,names-ty)) (map is-set '(scope g k f n))
								(list `(Lsyl sx_isLDatumSized ,(is 'datum)) (is 'way) (is 'word) (is 'names)))))
					(split `(Lsyl lpvLam ,(tr (sym eq) (is 'code)))))
				`(iand (Lsyl lpvCode (iand ,(apply mp* (ilist 'lps_codeTy '(La1i sx_isLMode_lmExpr) (tys 'lcuBodyTyped))) ,(fst (fst split))))
					(iand (Lsyl lpvLams (iand ,(apply mp* (ilist 'lps_codeTy '(La1i sx_isLMode_lmGroup) (tys 'lcuRestTyped))) ,(snd (fst split)))) ,(snd split)))))
		(theorem F lcuDatum ((X H P B R class)) #"(sx_isLDatum X /\ sx_isLDatum R) /\ lclParts3 H P B -> lpd_datum (lcuOf X H P B R) = lm_pair (lp_two (lpd_datum X) (lpd_datum (lclOf H P B))) (lpd_datum R)"
			(let* ((x (fst 'anl)) (lam (lam-ty 'anr)) (rest (mp* 'sx_isLDatum_ldPair lam nil)))
				(tr (mp* 'lpd_datumPair (mp* 'sx_isLDatum_ldPair x rest) (snd 'anl))
					(mp* 'lpnPairC
						(tr (mp* 'lpd_datumPair x rest) (mp* 'lpnPairC refl (tr (mp* 'lpd_datumPair lam nil) (mp* 'lpnPairC refl '(La1i lpd_datumNil)))))
						refl))))

		# -- The numbers of the blocks: N itself, then those of B, then those of R
		(theorem F lcuArmsNums ((M O B R X class))
			#"((pNat M /\ (pNat B /\ pNat R)) /\ (O = pAdd M B /\ X = pAdd u2 (pAdd B (pAdd u2 (pAdd R u1))))) -> ((~ paLT M M /\ ~ paLT (pAdd M X) (pAdd M B)) /\ (~ paLT O M /\ ~ paLT (pAdd M X) (pAdd O R))) /\ ~ paLT O (pAdd M B)"
			'(Lsyl lciArmsNums Lid))
		(theorem F lcuFromNum ((M N B class)) #"(pNat N /\ pNat B) /\ M = ms N -> ms (pAdd N B) = pAdd M B" (proof (by lia :cert ((0 -1)))))
		(theorem F lcuArmsSplit ((B R N class)) #"(sx_isLDatum B /\ sx_isLDatum R) /\ sx_isNat N -> ljSplit (lciArms B R) (nat_inc N) B (nat_inc N) R (lcfFrom B N)"
			(let* ((b (fst 'anl)) (r (snd 'anl)) (n 'anr) (size-ty `(Lsyl lps_sizeTy ,b)) (inc `(Lsyl nat_incTy ,n)))
				(split-by
					`(Lsyl lcuArmsNums (iand (iand (Lsyl natvNat ,inc) (iand ,(size b) ,(size r)))
						(iand ,(tr (tr `(Lsyl sxa_incV ,(mp* 'nat_addTy n size-ty)) `(Lsyl Tsuceq ,(mp* 'sxa_addV n size-ty)))
								`(Lsyl lcuFromNum (iand (iand (Lsyl natvNat ,n) ,(size b)) (Lsyl sxa_incV ,n))))
							(Lsyl lciArmsSize anl))))
					`(iand ,b ,inc) `(iand ,r (Lsyl lcfFromTy (iand ,b ,n))) `(iand (Lsyl lciArmsTy anl) ,inc))))
		(theorem F lcuNums ((N M X H P B R Y A C class))
			(str #"(((pNat N /\ pNat X) /\ ((pNat H /\ pNat P) /\ (pNat B /\ pNat R))) /\ ((M = ms N /\ A = pAdd u2 (pAdd B (pAdd u2 (pAdd R u1)))) /\ "
				#"(C = pAdd u2 (pAdd H (pAdd u2 (pAdd P (pAdd u2 (pAdd B u1))))) /\ Y = pAdd u2 (pAdd (pAdd u2 (pAdd X (pAdd u2 (pAdd C u1)))) R)))) -> "
				#"(~ paLT M N /\ ~ paLT (pAdd N Y) (pAdd M A)) /\ (paLT N (pAdd N Y) /\ paLT N M)")
			(proof (by lia :cert ((((0 -1)) ((0 1) (1 1) (3 -1) (2 -1))) (((2 -1) (3 -1)) ((0 -1)))))))
		(theorem F lcuSize ((X H P B R class)) #"(sx_isLDatum X /\ sx_isLDatum R) /\ lclParts3 H P B -> natv (lps_size (lcuOf X H P B R)) = pAdd u2 (pAdd (pAdd u2 (pAdd (natv (lps_size X)) (pAdd u2 (pAdd (natv (lps_size (lclOf H P B))) u1)))) (natv (lps_size R)))"
			(let* ((x (fst 'anl)) (lam (lam-ty 'anr)) (rest (mp* 'sx_isLDatum_ldPair lam nil)))
				(tr `(Lsyl ljPair (iand ,(mp* 'sx_isLDatum_ldPair x rest) ,(snd 'anl)))
					`(Taddeqd ,refl (Taddeqd
						,(tr `(Lsyl ljPair (iand ,x ,rest)) `(Taddeqd ,refl (Taddeqd ,refl ,(tr `(Lsyl ljPair (iand ,lam ,nil)) `(Taddeqd ,refl (Taddeqd ,refl (La1i ljNil)))))))
						,refl)))))
		(theorem F lcuRange ((X H P B R L S G K F N T C class))
			#"lcuKnow X H P B R L S G K F N T C -> ljSub (lciArms B R) (nat_inc N) (lcuOf X H P B R) N /\ (lpc_in (lcuOf X H P B R) N (natv N) /\ ~ lpc_in (lciArms B R) (nat_inc N) (natv N))"
			(let* ((n (is 'n)) (nat `(Lsyl natvNat ,n)) (arms `(iand ,(is 'b) ,(is 'r)))
					(nums `(Lsyl lcuNums (iand
								(iand (iand ,nat ,(size (is 'x))) (iand (iand ,(size (is 'h)) ,(size (is 'p))) (iand ,(size (is 'b)) ,(size (is 'r)))))
								(iand (iand (Lsyl sxa_incV ,n) (Lsyl lciArmsSize ,arms)) (iand (Lsyl lclSize ,(is 'lambda)) (Lsyl lcuSize ,(snd (fst 'Lid)))))))))
				`(iand
					(Lsyl (!! ljSubOf b1) (iand (iand (iand (Lsyl lciArmsTy ,arms) (Lsyl nat_incTy ,n)) (iand ,(is 'datum) ,n)) ,(fst nums)))
					(iand (iand ,nat (iand (Lsyl ordIrrefl ,nat) ,(fst (snd nums)))) (Lmpd ,(snd (snd nums)) (La1i (ax_mp ,(fst '(Lsyl anr Lid)) con2)))))))

		# -- 1 scope, 1 program: W is the first name, J are the others, V the lambdas in B and U those of R
		(def F local lcuGiven ((X H P B R L S G K F N T C Q O E M J Z V U class)) wff
			(str #"(lcuKnow X H P B R L S G K F N T C /\ lclTakes L S Q O) /\ (lclBodyRuns V B L S N E Q Z /\ "
				"lcoGroupWith U J R S (lcfFrom B N) (sx_arg1 (lcuRest B R S N)) (sx_arg2 (lcuRest B R S N)) M Z)"))
		(def F local lcuU ((V U N L Q E Z class)) class #"lclU (lt_both V U) N L Q E Z")
		(define given "lcuGiven X H P B R L S G K F N T C q o e t J z v u")
		(define range `(Lsyl lcuRange (Lsyl anl anl)))
		(define split `(Lsyl lcuArmsSplit (iand (iand ,(know 'b '(Lsyl anl anl)) ,(know 'r '(Lsyl anl anl))) ,(know 'n '(Lsyl anl anl)))))
		(define within `(iand ,(fst (fst 'anr)) ,(fst (fst (snd 'anr)))))
		(define both-within `(Lsyl (!! ljTwoWithin b1 w1) (iand ,split ,within)))
		(theorem F lcuWithin ((X H P B R L S G K F N T C J class) (q o e t z v u set)) (str given " -> lpc_within (lcuU v u N L q e z) (lcuOf X H P B R) N")
			`(Lsyl (!! ljWithinPart b1 w1 sxd_natvSet lclWSet) (iand (iand ,(fst range) ,(fst (snd range))) ,both-within)))
		(theorem F lcuParts ((M X H P B R L S G K F N T C J class) (q o e t z v u set))
			(str given #" /\ lpc_agrees M (lcuU v u N L q e z) (lcuOf X H P B R) N -> (lpc_agrees M v B (nat_inc N) /\ lpc_agrees M u R (lcfFrom B N)) /\ lpr_only M (natv N) (lclW L q e z)")
			(let ((part `(Lsyl (!! ljPartAdd b1 w1 sxd_natvSet lclWSet) (iand ,(down range) (iand ,(down both-within) anr)))))
				`(iand (Lsyl (!! ljTwoAgrees b1 w1) (iand (iand ,(down split) ,(down within)) ,(fst part))) ,(snd part))))
		(theorem F lcuGroupC ((M L R T Z Q class)) #"R = Q -> (lpn_group M L R T Z <-> lpn_group M L Q T Z)" (proof (by congr)))
		(theorem F lcuLamsC ((X Y class)) #"X = Y -> lpd_lams X = lpd_lams Y" (proof (by congr)))
		(theorem F lcuHas ((X H P B R L S G K F N T C W J class) (bound m set) (q o e t z v u set))
			(str given #" /\ lckNew W J -> lcoHas (lcuU v u N L q e z) (sx_Cons (sx_Some W) J) (lcuOf X H P B R) N T (yb_set t (lpn_name W) (pr q e)) z")
			(let* ((h '(Lsyl anl (Lsyl anl anl))) (parts `(Lsyl lcuParts (iand ,(fst 'anl) anr))) (code `(Lsyl lcuCodeOf ,(fst h)))
					(lam (mp* 'sx_isLLam_lLam `(Lsyl lcuLenTy ,(fst h)) (know 'n (fst h)))))
				`(!! iald m (exp (mpbird
					(Lsyl lcuGroupC ,(tr `(Lsyl lcuLamsC ,(fst (snd (snd code)))) (mp* 'lpd_lamsCons lam (fst (snd (fst (snd code)))))))
					(Lsyl (lckGroupConsAt sxd_natvSet sxd_natvSet xSetS xSetS)
						(iand (iand ,(snd 'anl) (Lmpd ,(snd (fst parts)) (Lsyl (!! lcoHasAt m) ,(snd (fst (snd (snd (fst 'anl)))))))) ,(snd parts))))))))
		(theorem F lcuLams ((X H P B R L S G K F N T C J class) (bound m p set) (q o e t z v u set))
			(str given #" -> lcoLams (lcuU v u N L q e z) (lcuOf X H P B R) S N C z")
			(let* ((h '(Lsyl anl (Lsyl anl anl))) (code `(Lsyl lcuCodeOf ,h)) (here '(Lsyl ljHere anr)) (parts `(Lsyl lcuParts (iand anl ,(fst (fst here)))))
					(y (fst code)) (z (fst (snd code)))
					(blocks `(mpbid (Lsyl (!! ljInCons x4 b4) (iand ,(mp* 'sx_isLBlock_lbBody (know 'n h) (fst (snd y))) ,(mp* 'list_appendTy (snd (snd y)) (snd (snd z)) '(La1i sxt_LBlockSized))))
							(mpbid (Lsyl ljBlocksC ,(snd (snd (snd code)))) ,(snd (fst here)))))
					(two `(Lsyl (!! ljInAppend u3 v3 x3 l3) (iand (iand ,(snd (snd y)) ,(snd (snd z))) ,(fst blocks))))
					(made `(Lsyl (!! lclBlockRun m p)
							(iand (iand ,(snd (fst 'anl)) ,(fst (snd 'anl)))
								(iand (iand (iand ,(fst (fst parts)) ,(fst two)) (sylc xElL (La1i lpd_blockBody) ,(snd blocks))) ,(snd here)))))
					(rest `(Lmpd (Lsyl ljHereIn (iand (iand ,(snd (fst parts)) ,(snd two)) ,(snd here))) (Lsyl (!! lcoLamsAt m p) ,(snd (snd (snd 'anl)))))))
				`(!! iald m (!! iald p (exp (Lsyl (!! ljLambdasAdd b1 v1 sxd_natvSet lclWSet)
					(iand (Lsyl (!! ljLambdasBoth b1 v1) (iand ,(fst made) ,rest)) (iand ,(snd parts) ,(snd made)))))))))

		# -- The case
		(define def-goes (str #"((lt_free n /\ ~ n e. lt_names r) /\ (w = lm_pair (lp_two n a) d /\ g = yb_set r n (pr q b))) /\ "
				#"(lt_expr s a (lm_lam q b) /\ sx_ind lt_exprRule (lt_isR s d r)) -> sx_ind lt_exprRule (lt_isR s w g)"))
		(theorem F lcuDef ((s n a d q b r w g set)) def-goes `(Lsyl lpmDef (anim1 (anim1 (anim2 (con3 sx_elOf))))))
		(define F (fold (over-classes '()) F (list (list 'lcuDef '(s n a d q b r w g) def-goes))))
		(define put-set `(smSetSet xSetS (xSetP ,name-set (xSetP xSetS xSetS))))
		(theorem F lcuNew ((W K T class)) #"(lckNew W K /\ lps_index W K sx_Z = sx_None) /\ lpn_keys K T -> ~ lpn_name W e. lt_names T"
			`(mpbid (Lmpd ,(fst (fst 'anl)) (Lsyl lckKeysOf anr)) ,(snd 'anl)))
		(theorem F lcuDatumC ((X Y class)) #"X = Y -> lpd_datum X = lpd_datum Y" (proof (by congr)))
		(theorem F lcuNameOf ((X W class)) #"X = sx_ldSym W /\ lwiWord W -> lpd_datum X = lpn_name W" (tr '(Lsyl lcuDatumC anl) '(Lsyl lpd_datumSym anr)))
		(theorem F lcuTwoC ((N A D Q class)) #"N = Q -> lm_pair (lp_two N A) D = lm_pair (lp_two Q A) D" (proof (by congr)))
		(def F local lcuMeant ((X H P B R L S G K F N T C W Q O E M class)) wff
			(str #"(lcuKnow X H P B R L S G K F N T C /\ ((X = sx_ldSym W /\ (lwiWord W /\ lt_free (lpn_name W))) /\ ~ lpn_name W e. lt_names M)) /\ "
				#"(((lt_params (lpd_datum P) Q O /\ lcoFrames L Q O) /\ lcoMeans B (sx_Cons L S) E) /\ lcoNamed R S M)"))
		(theorem F lcuMeans ((X H P B R L S G K F N T C W class) (q o e t set))
			#"lcuMeant X H P B R L S G K F N T C W q o e t -> lcoNamed (lcuOf X H P B R) S (yb_set t (lpn_name W) (pr q e))"
			(let* ((h '(Lsyl anl (Lsyl anl anl))) (name '(Lsyl anl (Lsyl anr (Lsyl anl anl)))))
				`(!! iald c1 (exp (Lsyl (lcuDefAt xSetS ,name-set sxd_trSet sxd_trSet xSetS xSetS xSetS sxd_trSet ,put-set)
					(iand
						(iand (iand ,(snd (snd name)) ,(snd '(Lsyl anr (Lsyl anl anl))))
							(iand ,(tr `(Lsyl lcuDatum ,(snd (fst h))) `(Lsyl lcuTwoC (Lsyl lcuNameOf (iand ,(fst name) ,(fst (snd name)))))) ,refl))
						(iand
							(Lmpd anr (Lsyl lcoMeansSet (Lsyl lclMeansBy (iand (iand (iand ,(know 'lambda h) ,(know 'word h)) ,(know 'scope h)) ,(fst '(Lsyl anr anl))))))
							(Lmpd anr (Lsyl lcoNamedSet ,(snd '(Lsyl anr anl)))))))))))
		(theorem F lcuAllOf ((X H P B R L S G K F N T C W J class) (q o e t set) (bound z set))
			(str #"((lcuKnow X H P B R L S G K F N T C /\ lclTakes L S q o) /\ lckNew W J) /\ (lclAll B L S N e /\ "
				#"lcoGroupAll J R S (lcfFrom B N) (sx_arg1 (lcuRest B R S N)) (sx_arg2 (lcuRest B R S N)) t) -> "
				#"lcoGroupAll (sx_Cons (sx_Some W) J) (lcuOf X H P B R) S N T C (yb_set t (lpn_name W) (pr q e))")
			`(!! iald z
				,(open `(Lsyl (lcoAllAt (xSetP (xSetP (xSetN pZeroNat) xSetS) xSetS)) ,(fst 'anr))
					(list '(v1)
						(open `(Lsyl lcoGroupAllSet ,(down (snd 'anr)))
							(list '(u1)
								(let ((given `(iand ,(fst (fst (up 2))) (iand ,(at 2 1) anr))))
									`(Lsyl (lcoGroupDoesIn (lnAddSet (lnBothSet xSetS xSetS) (xSetP sxd_natvSet lclWSet)))
										(iand (iand (Lsyl lcuWithin ,given) (Lsyl (!! lcuHas m1) (iand ,given ,(snd (fst (up 2)))))) (Lsyl (!! lcuLams m1 p1) ,given))))))))))
		(theorem F lcuCaseC ((H J D S N L B class)) #"H = J -> (lpc_group H D S N L B <-> lpc_group J D S N L B)" (proof (by congr)))
		(theorem F lcuGroup ((I X H P B R L S G K F N T C class))
			#"(lcuKnow X H P B R L S G K F N T C /\ lps_names (lps_firsts (lcuOf X H P B R)) sx_Nil = sx_Some I) /\ (lpc_good B /\ lpc_good R) -> lpc_group I (lcuOf X H P B R) S N T C"
			(let* ((k (λ (x d) (know x (downs d (fst 'anl))))) (names '(Lsyl anr anl)) (code `(Lsyl lcuCodeOf ,(fst 'anl)))
					(rest-ty (mp* 'sx_isLDatum_ldPair (lam-ty (k 'lambda 0)) nil))
					(first (tr (sym (mp* 'lps_namesEq `(Lsyl lcuFirsts (iand (iand ,(k 'x 0) ,rest-ty) ,(k 'r 0))) refl)) names))
					(body `(Lsyl lcoExpr (iand (Lsyl lcuBodyTyped ,(fst 'anl)) (iand ,(fst 'anr) ,(fst (fst code)))))))
				(open `(Lsyl (!! lcuNamesOut w1 k1) (Lsyl lcuNames (iand ,(mp* 'sx_isLDatum_ldPair (k 'x 0) `(Lsyl lps_firstsTy ,(k 'r 0))) ,first)))
					(list '(w1 k1)
						(open `(Lsyl (!! lcoParams q1 t1) (iand ,(k 'p 1) ,(k 'names 1)))
							(list '(q1 t1)
								(open `(Lsyl (!! lcoExprOut e1) ,(downs 2 body))
									(list '(e1)
										(open `(Lsyl (!! lcoGroupOut r1) (Lsyl lcoGroup (iand (Lsyl lcuRestTyped ,(downs 3 (fst 'anl)))
													(iand ,(downs 3 (snd 'anr)) (iand ,(fst (snd (snd (at 3 1)))) ,(downs 3 (fst (fst (snd code)))))))))
											(list '(r1)
												(let* ((h (fst (fst (up 4)))) (name (at 4 1)) (params (at 4 2)) (e (at 4 3)) (r 'anr) (word (fst (fst (snd name))))
														(new `(iand ,word (Lsyl lcoNames (iand (Lsyl lps_firstsTy ,(know 'r h)) ,(fst (snd (snd name))))))))
													`(mpbird (Lsyl lcuCaseC ,(snd (fst name)))
														(Lsyl (lcoGroupIn ,put-set)
															(iand
																(iand
																	(Lsyl lcuMeans (iand
																		(iand ,h (iand (iand ,(fst (fst name)) ,(fst (snd name))) (Lsyl lcuNew (iand (iand ,new ,(snd (snd (snd name)))) ,(snd (fst r))))))
																		(iand (iand (iand ,(fst (fst params)) ,(snd params)) ,(fst (fst e))) ,(fst (fst r)))))
																	(Lsyl (!! lckKeysCons w3 (xSetP xSetS xSetS)) (iand ,new ,(snd (fst r)))))
																(Lsyl (!! lcuAllOf z1) (iand
																	(iand (iand ,h (iand (iand ,(snd (fst params)) ,(snd params)) ,(know 'scope h))) ,new)
																	(iand ,(snd e) ,(snd r))))))))))))))))))

		# -- No lambda is left
		(define end-sized '(ax_mp sx_isLDatum_ldNil sx_isLDatumSized))
		(theorem F lcuNoPair ((P wff)) #"~ (sx_head sx_ldNil = sym_ldPair /\ P)"
			`(mt anl (mt ,(tr (sym '(La1i sx_headNode)) 'Lid) ,(sx-sym-ne 'ldNil 'ldPair))))
		(theorem F lcuFirstsEnd () #"lps_firsts sx_ldNil = sx_ldNil"
			(list 'ax_mp 'tru (tr '(La1i (ax_mp sx_ldNil_set lps_firsts_eq)) (tr `(La1i (ax_mp ,end-sized ws_ifT)) '(La1i (ax_mp lcuNoPair ws_ifF))))))
		(def F local lcuEnd ((I S G K F N T C class)) wff
			#"(lpcTyped sx_ldNil S G K F N /\ lps_names (lps_firsts sx_ldNil) sx_Nil = sx_Some I) /\ lps_code sx_lmGroup sx_ldNil S G K F N = sx_lLams T C")
		(theorem F lcuEndNames ((H class)) #"lps_names sx_ldNil sx_Nil = sx_Some H -> H = sx_Nil"
			(open `(Lsyl (!! lpn_namesInv w1 r1 k1) (iand ,nil Lid))
				(list '() (snd 'anr))
				(list '(w1 r1 k1) `(sylc absurd (La1i lcuNoNil) ,(sym (fst (fst 'anr)))))))
		(theorem F lcuEndIs ((I S G K F N T C class)) #"lcuEnd I S G K F N T C -> I = sx_Nil /\ (T = sx_Nil /\ C = sx_Nil)"
			(let ((is-code (tr (sym (apply mp* (append (cons 'lpq_groupEnd (map (λ (x) `(Lsyl sx_indSet ,(field x (fst 'anl)))) '(scope g k f n))) (list `(La1i ,end-sized))))) 'anr)))
				`(iand (Lsyl lcuEndNames ,(tr (sym (mp* 'lps_namesEq '(La1i lcuFirstsEnd) refl)) (snd 'anl)))
					(iand (Lsyl Teqcom (Lsyl sx_lLams_inj1 ,is-code)) (Lsyl Teqcom (Lsyl sx_lLams_inj2 ,is-code))))))
		(theorem F lcuEndHas ((S N T C class) (bound m p set) (z set)) #"T = sx_Nil -> lcoGroupWith mz sx_Nil sx_ldNil S N T C mz z"
			`(iand
				(iand (La1i (ax_mp mEqId (!! lpaNoneWithin b1 w1)))
					(!! iald m (a1d (mpbird (Lsyl lcuGroupC ,(tr '(Lsyl lcuLamsC Lid) '(La1i lpd_lamsNil))) (La1i (!! lckGroupNil w1 j1 i1 m1 c1))))))
				(!! iald m (!! iald p (La1i (La1i (ax_mp mEqId (!! lpaNoLambdas b1 u1))))))))
		(theorem F lcuGroupEnd ((I S G K F N T C class)) #"lcuEnd I S G K F N T C -> lpc_group I sx_ldNil S N T C"
			`(mpbird (Lsyl lcuCaseC ,(fst 'lcuEndIs))
				(Lsyl (lcoGroupIn (xSetN pZeroNat))
					(iand (iand (!! iald c1 (La1i (La1i (ax_mp lpd_datumNil (lpmNoneAt xSetS sxd_trSet))))) (La1i (!! lckKeysNil w1)))
						(!! iald z1 (Lsyl (lcoGroupDoesIn (xSetN pZeroNat)) (Lsyl (!! lcuEndHas m1 p1) ,(fst (snd 'lcuEndIs)))))))))))
