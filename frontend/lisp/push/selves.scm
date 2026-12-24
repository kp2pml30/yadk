# A definition whose value is a lambda, which has its own name in its scope: a group of 1
(define-library (frontend lisp push selves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push ifs) size)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push cases) F) frontend/lisp/push/cases:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/selves"))
		(import-unit F frontend/lisp/push/cases:F)
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(define nil '(La1i sx_isList_Nil))
		(define nil-datum '(La1i sx_isLDatum_ldNil))
		(define name-set `(xSetP ,(tset 10) sxd_spSet))

		# -- The code: V is that of the value, and I that of the body of its lambda
		(def F local lcdInner ((B Q L S N class)) class #"lclInner B Q (sx_Cons L S) (nat_inc N)")
		(def F local lcdLam ((Q I N class)) class #"lps_lam (list_len Q) (nat_inc N) I (sx_lLams sx_Nil sx_Nil)")
		(def F local lcdName ((F class)) class #"nat_inc (nat_inc F)")
		(def F local lcdCall ((F K class)) class #"sx_ltApply F (sx_Cons (lcdName F) sx_Nil) K")
		(def F local lcdLet ((F K class)) class #"sx_lCode (sx_ltLet (lcdName F) (sx_loVar (nat_inc F) sx_Z sx_Z) (lcdCall F K)) sx_Nil")
		(def F local lcdV ((G K F N Q I class)) class #"lps_group G (nat_inc F) (lcdLam Q I N) (lcdLet F K)")
		(def F local lcdLams ((Q N class)) class #"sx_Cons (sx_lLam (list_len Q) (nat_inc N)) sx_Nil")
		(def F local lcdKnow ((G K F N Q I class)) wff
			#"(((sx_isNat G /\ sx_isNat K) /\ (sx_isNat F /\ sx_isNat N)) /\ (sx_isNat (list_len Q) /\ sx_isLCode I)) /\ lcyIsCode (lcdV G K F N Q I)")
		(define g (fst (fst (fst 'anl))))
		(define k (snd (fst (fst 'anl))))
		(define f (fst (snd (fst 'anl))))
		(define n (snd (snd (fst 'anl))))
		(define len (fst (snd 'anl)))
		(define next `(Lsyl nat_incTy ,f))
		(define name `(Lsyl nat_incTy ,next))
		(define lams-ty (mp* 'sx_isList_Cons `(Lsyl sx_isLLam_el ,(mp* 'sx_isLLam_lLam len `(Lsyl nat_incTy ,n))) nil))
		(def F local lcdParts ((G K F N Q I class)) wff
			(str #"lcyIsCode I /\ (sx_isList sxt_LBlock (sx_arg2 (lcdLam Q I N)) /\ (sx_arg2 (lcdLam Q I N) = sx_Cons (sx_lbBody (nat_inc N) (sx_arg1 I)) (list_append (sx_arg2 I) sx_Nil) /\ "
				#"(sx_arg1 (lcdV G K F N Q I) = sx_ltLet (nat_inc F) (sx_loRec (lcdLams Q N) G) (sx_ltLet (lcdName F) (sx_loVar (nat_inc F) sx_Z sx_Z) (lcdCall F K)) /\ "
				#"sx_arg2 (lcdV G K F N Q I) = list_append (sx_arg2 (lcdLam Q I N)) sx_Nil)))"))
		(theorem F lcdPartsOf ((G K F N Q I class)) #"lcdKnow G K F N Q I -> lcdParts G K F N Q I"
			(let* ((group `(Lsyl lpvGroup ,(fst 'anr)))
					(lams `(Lsyl lpvLams (iand ,(mp* 'lps_lamTy len `(Lsyl nat_incTy ,n) (snd (snd 'anl)) (mp* 'sx_isLCode_lLams nil nil)) ,(fst (fst group)))))
					(lam `(Lsyl lpvLam ,(fst lams))) (is (snd lam)))
				`(iand (Lsyl lpvCode (iand ,(snd (snd 'anl)) ,(fst (fst lam))))
					(iand ,(snd (snd lams))
						(iand ,(tr (snd is) (mp* 'sx_Cons_eq refl (mp* 'list_appendEq refl '(La1i sx_arg2Node))))
							(iand
								,(tr (fst (snd group)) (mp* 'sx_ltLet_eq refl (mp* 'sx_loRec_eq (tr (fst is) (mp* 'sx_Cons_eq refl '(La1i sx_arg1Node))) refl) '(La1i sx_arg1Node)))
								,(tr (snd (snd group)) (mp* 'list_appendEq refl '(La1i sx_arg2Node)))))))))
		(define call-ty (mp* 'sx_isLTerm_ltApply f (mp* 'sx_isList_Cons `(Lsyl sx_isNat_el ,name) nil) k))
		(define var-ty (mp* 'sx_isLOp_loVar next '(La1i sx_isNat_Z) '(La1i sx_isNat_Z)))
		(theorem F lcdTerm ((G K F N Q I class))
			(str #"lcdKnow G K F N Q I -> lpd_term (sx_arg1 (lcdV G K F N Q I)) = "
				#"yb_let (natv (nat_inc F)) (ll_rec (lpd_lams (lcdLams Q N)) (natv G)) (yb_let (natv (lcdName F)) (lpd_op (sx_loVar (nat_inc F) sx_Z sx_Z)) (lpd_term (lcdCall F K)))")
			(tr `(Lsyl lpaTermC ,(fst (snd (snd (snd 'lcdPartsOf)))))
				(tr (mp* 'lpd_termLet next (mp* 'sx_isLOp_loRec lams-ty g) (mp* 'sx_isLTerm_ltLet name var-ty call-ty))
					(tr '(La1i (ax_mp lpd_opRec lcrLetC)) `(Lsyl lpaLetC ,(mp* 'lpd_termLet name var-ty call-ty))))))
		(theorem F lcdBlocks ((G K F N Q I class) (p set))
			#"lcdKnow G K F N Q I /\ ljIn (sx_arg2 (lcdV G K F N Q I)) p -> ljIn (sx_arg2 I) p /\ pr (natv (nat_inc N)) (pr lpd_body (lpd_term (sx_arg1 I))) e. p"
			(let* ((parts '(Lsyl lcdPartsOf anl)) (code (snd (fst parts))) (lams (snd parts)) (number `(Lsyl nat_incTy ,(down n)))
					(lam (fst `(Lsyl (!! ljInAppend u3 v3 x3 l3) (iand (iand ,(fst lams) ,nil) (mpbid (Lsyl ljBlocksC ,(snd (snd (snd lams)))) anr)))))
					(all `(mpbid (Lsyl (!! ljInCons x1 b1) (iand ,(mp* 'sx_isLBlock_lbBody number (fst code)) ,(mp* 'list_appendTy (snd code) nil '(La1i sxt_LBlockSized))))
							(mpbid (Lsyl ljBlocksC ,(fst (snd lams))) ,lam))))
				`(iand ,(fst `(Lsyl (!! ljInAppend u3 v3 x3 l3) (iand (iand ,(snd code) ,nil) ,(fst all)))) (sylc xElL (La1i lpd_blockBody) ,(snd all)))))

		# -- The numbers of the blocks: N is that of the forms behind, the next that of the lambda
		(theorem F lcdFree ((N class)) #"sx_isNat N -> lciFree N = nat_inc (nat_inc N)"
			(mp* 'natvInj 'lciFreeTy '(Lsyl nat_incTy nat_incTy) (tr 'lciFreeV (sym '(Lsyl sxa_incV nat_incTy)))))
		(theorem F lcdNums ((N B R X O M class))
			#"((pNat N /\ (pNat B /\ (pNat R /\ pNat X))) /\ (M = ms (ms N) /\ O = pAdd M B)) /\ ~ paLT X (pAdd u2 (pAdd B R)) -> (~ paLT (ms N) N /\ paLT (ms N) (pAdd N X)) /\ ((paLT (ms N) M /\ paLT (ms N) O) /\ ~ ms N = N)"
			(proof (by lia :cert ((#false ((2 1))) ((((0 -1)) ((0 -1) (1 -1))) #false)))))
		(def F local lcdRange ((D N B R O class)) wff
			(str #"lcyRange D N B (nat_inc (nat_inc N)) R O /\ "
				#"(lpc_in D N (natv (nat_inc N)) /\ ((~ lpc_in B (nat_inc (nat_inc N)) (natv (nat_inc N)) /\ ~ lpc_in R O (natv (nat_inc N))) /\ ~ natv (nat_inc N) = natv N))"))
		(theorem F lcdRangeC ((D N A R O X Y class)) #"X = Y -> (lcyRange D N A X R O <-> lcyRange D N A Y R O)" (proof (by congr)))
		(theorem F lcdInC ((D N B C class)) #"B = C -> (lpc_in D N B <-> lpc_in D N C)" (proof (by congr)))
		(theorem F lcdNeC ((N B C class)) #"B = C -> (~ B = N <-> ~ C = N)" (proof (by congr)))
		(theorem F lcdRangeOf ((D N B R class))
			#"((sx_isLDatum D /\ sx_isNat N) /\ (sx_isLDatum B /\ sx_isLDatum R)) /\ ~ paLT (natv (lps_size D)) (pAdd u2 (pAdd (natv (lps_size B)) (natv (lps_size R)))) -> lcdRange D N B R (lchFrom B N)"
			(let* ((d (fst (fst 'anl))) (n (snd (fst 'anl))) (b (fst (snd 'anl))) (r (snd (snd 'anl))) (nat `(Lsyl natvNat ,n)) (inc `(Lsyl sxa_incV ,n))
					(start `(Lsyl sxa_incV (Lsyl nat_incTy ,n)))
					(nums `(Lsyl lcdNums (iand (iand (iand ,nat (iand ,(size b) (iand ,(size r) ,(size d))))
								(iand ,(tr start `(Lsyl Tsuceq ,inc))
									,(tr (mp* 'sxa_addV `(Lsyl lciFreeTy ,n) `(Lsyl lps_sizeTy ,b)) `(Taddeqd (Lsyl natvEq (Lsyl lcdFree ,n)) ,refl)))) anr)))
					(as (λ (p) `(mpbird (Lsyl lcdInC ,inc) ,p))) (not-in (λ (lt) `(mtbird (Lsyl lcdInC ,inc) (Lmpd ,lt (La1i (ax_mp ,(fst '(Lsyl anr Lid)) con2)))))))
				`(iand (mpbid (Lsyl lcdRangeC (Lsyl lcdFree ,n)) lchRange)
					(iand ,(as `(iand (Lsyl pSuccNat ,nat) ,(fst nums)))
						(iand (iand ,(not-in (fst (fst (snd nums)))) ,(not-in (snd (fst (snd nums))))) (mpbird (Lsyl lcdNeC ,inc) ,(snd (snd nums))))))))
		# X is the name, H the forms behind and Y the lambda of the value
		(def F local lcdU ((V W N X H Z Y class)) class #"lt_add (lcyU V W N X H Z) (pr (natv (nat_inc N)) Y)")
		(def F local lcdApart ((V W D N B R O class)) wff #"lcdRange D N B R O /\ (lpc_within V B (nat_inc (nat_inc N)) /\ lpc_within W R O)")
		(theorem F lcdWithin ((D N B R O Y class) (v w x h z set) (hy #"xSet Y")) #"lcdApart v w D N B R O -> lpc_within (lcdU v w N x h z Y) D N"
			`(Lsyl (!! ljWithinAdd b1 w1 sxd_natvSet hy) (iand (Lsyl lcyWithin (iand ,(fst 'anl) anr)) ,(fst (snd 'anl)))))
		(theorem F lcdAgrees ((P D N B R O Y class) (v w x h z set) (hy #"xSet Y"))
			(str #"lcdApart v w D N B R O /\ lpc_agrees P (lcdU v w N x h z Y) D N -> "
				#"(lpc_agrees P v B (nat_inc (nat_inc N)) /\ lpc_agrees P w R O) /\ (lpr_only P (natv N) (lcyLam x h z) /\ lpr_only P (natv (nat_inc N)) Y)")
			(let* ((range (fst 'anl)) (split (fst (fst range))) (out (snd (fst range))) (more (snd range)) (within (snd 'anl)) (ne (snd (snd more)))
					(past (λ (sub no-next no)
							`(Lsyl (!! ljAgreesPast b1 w1 sxd_natvSet lcyLamSet)
								(iand (Lsyl (!! ljAgreesPast b1 w1 sxd_natvSet hy) (iand anr (iand ,sub ,no-next))) (iand (La1i (!! ax_gen b1 Lid)) ,no)))))
					(misses (λ (p no) `(Lsyl (!! ljMissesIn w1 sxd_natvSet) (iand ,p ,no))))
					(both (λ (no) `(Lsyl (!! ljMissesBoth w1 sxd_natvSet) (iand ,(misses (fst within) (fst no)) ,(misses (snd within) (snd no))))))
					(only (λ (in p) `(Lsyl (!! ljOnlyFrom w1 sxd_natvSet) (iand anr (iand ,in ,p))))))
				`(iand
					(iand
						(Lsyl (!! ljAgreesTrans b1 w1) (iand ,(past (fst (fst split)) (fst (fst (snd more))) (fst (snd out)))
								(Lsyl (!! ljAgreesLeft b1 w1) (iand ,(snd within) ,(snd split)))))
						(Lsyl (!! ljAgreesTrans b1 w1) (iand ,(past (snd (fst split)) (snd (fst (snd more))) (snd (snd out)))
								(Lsyl (!! ljAgreesRight b1 w1) (iand ,(fst within) (Lsyl (!! ljApartSwap b1) ,(snd split)))))))
					(iand
						,(only (fst out)
							`(Lsyl (!! ljOnlyPast w1 sxd_natvSet sxd_natvSet hy) (iand (Lsyl (!! ljOnlyHere w1 sxd_natvSet lcyLamSet) ,(both (snd out))) (mtd ,ne (exp ,(sym 'anr))))))
						,(only (fst more)
							`(Lsyl (!! ljOnlyHere w1 sxd_natvSet hy) (Lsyl (!! ljMissesAdd w1 sxd_natvSet sxd_natvSet lcyLamSet) (iand ,(both (fst (snd more))) ,ne))))))))

		# -- The scope of the lambda: the group P of 1 lambda, which is I in the machine, of the name X with the word J
		(def F local lcdNames ((J L X class)) wff #"(lckNew J sx_Nil /\ L = sx_Cons (sx_Some J) sx_Nil) /\ X = lpn_name J")
		(def F local lcdSelf ((Q N X A E Z P I M class)) wff #"P = lpd_lams (lcdLams Q N) /\ (I = yb_set mz X (pr A E) /\ M = lpr_group P I Z)")
		(theorem F lcdPutC ((G A B V class)) #"A = B -> yb_set G A V = yb_set G B V" (proof (by congr)))
		(theorem F lcdConsC ((H A B class)) #"A = B -> sxd_cons H A = sxd_cons H B" (proof (by congr)))
		(theorem F lcdGroupC ((M L R T Z A B C class)) #"L = A /\ (R = B /\ T = C) -> (lpn_group M L R T Z <-> lpn_group M A B C Z)" (proof (by congr)))
		(theorem F lcdKeysC ((L T A B class)) #"L = A /\ T = B -> (lpn_keys L T <-> lpn_keys A B)" (proof (by congr)))
		(define new (fst (fst 'anl)))
		(define frame-is (snd (fst 'anl)))
		(define self-is (tr (fst (snd 'anr)) `(Lsyl lcdPutC ,(snd 'anl))))
		(def F local lcdKnown ((J L X Q N A E Z P I M class)) wff #"lcdNames J L X /\ lcdSelf Q N X A E Z P I M")
		(theorem F lcdKeys ((J L Q N class) (x a e z p g k set)) #"lcdKnown J L x Q N a e z p g k -> lpn_keys L g"
			`(mpbird (Lsyl lcdKeysC (iand ,frame-is ,self-is)) (Lsyl (!! lckKeysCons w1 (xSetP xSetS xSetS)) (iand ,new (La1i (!! lckKeysNil w1))))))
		(theorem F lcdFrameTy ((J L X class)) #"lcdNames J L X -> sx_isList (sxt_Option (sxt_List sxt_Nat)) L"
			`(mpbird (Lsyl sx_indCong ,(snd 'anl)) (Lsyl lwiFrameCons (Lsyl lckCons ,(fst 'anl)))))
		(theorem F lcdGroup ((J L Q N class) (m x a e z p g k set))
			#"lcdKnown J L x Q N a e z p g k /\ ((sx_isNat (list_len Q) /\ sx_isNat N) /\ lpr_only m (natv (nat_inc N)) (lclW Q a e k)) -> lpn_group m L p g k"
			(let ((lam (mp* 'sx_isLLam_lLam (fst (fst 'anr)) `(Lsyl nat_incTy ,(snd (fst 'anr))))))
				`(mpbird (Lsyl lcdGroupC (iand ,(down frame-is)
							(iand ,(tr (fst (snd 'anl)) (tr (mp* 'lpd_lamsCons lam nil) '(La1i (ax_mp lpd_lamsNil lcdConsC)))) ,(down self-is))))
					(Lsyl (lckGroupConsAt sxd_natvSet sxd_natvSet xSetS xSetS) (iand (iand ,(down new) (La1i (!! lckGroupNil w1 j1 i1 m1 c1))) ,(snd 'anr))))))
		(theorem F lcdScopeC ((M S Y Z class)) #"Y = Z -> (lpn_scope M S Y <-> lpn_scope M S Z)" (proof (by congr)))
		(theorem F lcdLastC ((M L P I Y Z class)) #"Y = Z -> (lpn_group M L P I Y <-> lpn_group M L P I Z)" (proof (by congr)))
		(theorem F lcdScope ((J L S Q N class) (m x a e z p g k set))
			#"(lcdKnown J L x Q N a e z p g k /\ lpn_isScope S) /\ (lpn_group m L p g k /\ lpn_scope m S z) -> lpn_scope m (sx_Cons L S) k"
			(let* ((known (fst 'anl)) (is (snd (snd (snd known)))))
				`(mpbird (Lsyl lcdScopeC ,is)
					(Lsyl lpn_groupScope
						(iand (iand ,(snd 'anl) (Lsyl lcdFrameTy ,(fst known)))
							(iand (iand (Lsyl lcdKeys ,known) (mpbid (Lsyl lcdLastC ,is) ,(fst 'anr))) ,(snd 'anr)))))))

		# -- The variable of the name is the first of the innermost frame
		(def F local lcdPlaceAt ((M S Z W I J class)) wff #"sx_isList sxt_Nat W /\ lps_place W S sx_Z = sx_lpAt I J -> lpg_var M Z (lpn_name W) (natv I) (natv J)")
		(theorem F lcdPlaceC ((M S Z W I J A B C class)) #"W = A /\ (I = B /\ J = C) -> (lcdPlaceAt M S Z W I J <-> lcdPlaceAt M S Z A B C)" (proof (by congr)))
		(theorem F lcdPlace ((M S Z class) (w i j set)) #"lpn_scope M S Z -> lcdPlaceAt M S Z w i j" (use-all '(w1 i1 j1) '(w i j) 'lcdPlaceC))
		(theorem F lcdVarC ((M Z A B I J class)) #"A = B -> (lpg_var M Z A I J <-> lpg_var M Z B I J)" (proof (by congr)))
		(theorem F lcdVar ((J L S M Z X class)) #"(lcdNames J L X /\ lpn_isScope S) /\ lpn_scope M (sx_Cons L S) Z -> lpg_var M Z X (natv sx_Z) (natv sx_Z)"
			(let* ((names (fst 'anl)) (word (fst (fst (fst names)))) (scope `(iand (Lsyl lcdFrameTy ,names) ,(snd 'anl)))
					(index (tr (mp* 'lps_indexEq refl (snd (fst names)) refl) `(Lsyl lwiIndexHit (iand (iand (iand ,word (Lsyl lckCons ,(fst (fst names)))) (La1i sx_isNat_Z)) ,refl)))))
				`(mpbird (Lsyl lcdVarC ,(snd names))
					(Lmpd (iand ,word (Lsyl lwiPlaceHit (iand (iand (iand ,word ,scope) (La1i sx_isNat_Z)) ,index)))
						,(gets 0 `((w1 ,(is-set word)) (i1 (La1i sx_Z_set)) (j1 (La1i sx_Z_set)))
							`(mpbid (Lsyl lcdPlaceC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl lcdPlace ,(snd (up 3)))))))))
		(theorem F lcdOpStep ((M class) (s x i j g f set)) #"lpg_var M s x i j /\ f = ll_var g i j -> lpg_op M s (lm_var x) g f" '(:steps (by decide lpg_var (same lpoVarSameC))))
		(define F (fold (over-classes '(M)) F (list (list 'lcdOpStep '(s x i j g f) #"lpg_var M s x i j /\ f = ll_var g i j -> lpg_op M s (lm_var x) g f"))))

		# -- The value: the group, and the variable of its name
		(def F local lcdArgs ((G X class)) class #"lm_arg (lm_rec G (lm_var X)) lm_end")
		(theorem F lcdRecC ((F A B G J class)) #"A = B -> yb_let F (ll_rec A G) J = yb_let F (ll_rec B G) J" (proof (by congr)))
		(theorem F lcdTwoIs ((F W class)) #"sx_isNat F /\ sx_isNat W -> lcvMore (lcxOne F) W = sx_Cons F (sx_Cons W sx_Nil)"
			(let ((last (mp* 'sx_isList_Cons '(Lsyl sx_isNat_el anr) nil)))
				(tr `(Lsyl abs_appCons (iand (Lsyl (ax_mp sxt_NatSized sx_isListSized) (Lsyl lcxOneTy anl)) (iand ,(is-set 'anl) (iand (La1i sx_Nil_set) ,(is-set last)))))
					(mp* 'sx_Cons_eq refl `(Lsyl abs_appNilT ,(is-set last))))))
		(def F local lcdFound ((M J L S Q N X A E Z P I T class)) wff
			#"(lcdKnown J L X Q N A E Z P I T /\ lpn_isScope S) /\ (lpn_group M L P I T /\ lpn_scope M (sx_Cons L S) T)")
		(define scope-set '(xSetP (xSetP (xSetN tu1) (xSetP xSetS xSetS)) xSetS))
		(theorem F lcdSpine ((J L S Q N G K F I class) (m p x a e z r g k set))
			#"lcdKnow G K F N Q I /\ lcdFound m J L S Q N x a e z r g k -> lcoSpine m p (lcxOne F) G K (nat_inc F) (sx_arg1 (lcdV G K F N Q I)) (lcdArgs g x) z"
			(let* ((h '(Lsyl anl anl)) (found '(Lsyl anr anl)) (known (fst (fst found))) (self (snd known)) (is (snd (snd self))) (types (λ (p) `(Lsyl ,p ,h)))
					(var `(mpbid (Lsyl lpoVarSameC (iand ,refl (iand ,is (iand ,refl (iand ,refl ,refl)))))
							(Lsyl lcdVar (iand (iand ,(fst known) ,(snd (fst found))) ,(snd (snd found))))))
					(end `(Lsyl lcxEnd (iand ,(typed nil-datum (snd (fst found)) (types g) (types k) `(Lsyl nat_incTy ,(types name)) (types n))
								(iand ,(types f) ,(mp* 'sx_isList_Cons `(Lsyl sx_isNat_el ,(types name)) nil)))))
					(names `(mpbid (Lsyl lcxNamesC (Lsyl lcdTwoIs (iand ,(types f) ,(types name)))) (Lsyl lcvNames (iand (iand (Lsyl lcxOneTy ,(types f)) ,(types name)) anr)))))
				`(!! iald l1 (exp (mpbird (Lsyl lcvSpineC ,(tr `(Lsyl lcdTerm ,h) `(Lsyl lcdRecC ,(sym (fst self)))))
					(Lsyl (lpbArgRecAt ,(tset '(0 . x)) ,(tset '(6 . 0)) xSetS sxd_natvSet sxd_natvSet sxd_natvSet xSetS lpnOpSet xSetS xSetS sxd_natvSet sxd_natvSet sxd_trSet)
						(iand
							(iand
								(iand (Lsyl lcrGroup (mpbid (Lsyl lcdLastC ,is) ,(fst (snd found))))
									(Lsyl (lcdOpStepAt ,scope-set xSetS sxd_natvSet sxd_natvSet sxd_natvSet lpnOpSet) (iand ,var (La1i lpd_opVar))))
								(iand (Lsyl sxa_incV ,(types next)) (Lsyl sxa_incV ,(types name))))
							(Lsyl (lcoSpineAt (xSetP xSetS sxd_natvSet)) (iand (Lsyl lcxEndSpine ,end) ,names)))))))))

		# -- 1 scope, 1 program
		(def F local lcdPushed ((D S G K F N T C Y B R L Q O class)) wff
			#"(lcyKnow D S G K F N T C Y (lcdV G K F N Q (lcdInner B Q L S N)) /\ lcdKnow G K F N Q (lcdInner B Q L S N)) /\ lcdRange D N B R O")
		(def F local lcdGiven ((D S G K F N T C Y B R L Q O J A U E X H V W Z P I M class)) wff
			(str #"(lcdPushed D S G K F N T C Y B R L Q O /\ lclTakes Q (sx_Cons L S) A U) /\ "
				#"(lcdKnown J L X Q N A E Z P I M /\ (lcyBehind W R L S O Y X H Z /\ lclBodyRuns V B Q (sx_Cons L S) (nat_inc N) E A M))"))
		(define given #"lcdGiven D S G K F N T C Y B R L Q O J a t e x h v w z r g k")
		(theorem F lcdApartOf ((D S G K F N T C Y B R L Q O J class) (a t e x h v w z r g k set)) (str given " -> lcdApart v w D N B R O")
			`(iand ,(snd (fst 'anl)) (iand ,(fst (snd (snd 'anr))) ,(fst (snd (fst (snd 'anr)))))))
		(theorem F lcdRun ((D S G K F N T C Y B R L Q O J class) (bound m p set) (a t e x h v w z r g k set))
			(str given " -> lcoTopRun m p (lcdU v w N x h z (lclW Q a e k)) D S G K F N T C (lcyCall x h (lcdArgs g x)) z")
			(let* ((pushed (fst (fst 'anl))) (know (fst (fst pushed))) (own-know (snd (fst pushed))) (known (fst (snd 'anl))) (runs (snd (snd 'anl)))
					(here '(Lsyl ljHere (Lsyl anl anr))) (scope (field 'scope (fst know))) (types (λ (p) `(Lsyl ,p ,own-know)))
					(agrees `(Lsyl (lcdAgrees lclWSet) (iand (Lsyl lcdApartOf anl) ,(fst (fst here))))) (only (snd agrees))
					(blocks `(Lsyl lcyBlocks (iand ,know ,(snd (fst here))))) (own `(Lsyl lcdBlocks (iand ,own-know ,(snd (fst blocks)))))
					(group `(Lsyl lcdGroup (iand ,known (iand (iand ,(types len) ,(types n)) ,(snd only)))))
					(in-group `(Lsyl lcdScope (iand (iand ,known ,scope) (iand ,group ,(snd here)))))
					(made `(Lsyl (!! lclBlockRun m p) (iand (iand ,(snd (fst 'anl)) ,(snd runs)) (iand (iand (iand ,(fst (fst agrees)) ,(fst own)) ,(snd own)) ,in-group))))
					(behind `(Lsyl (!! lcyBlock m p) (iand ,(fst runs)
								(iand (iand (iand ,(snd (fst agrees)) ,(fst (fst blocks))) ,(snd blocks)) (iand ,(snd here) ,(snd 'anr))))))
					(spine `(Lsyl lcdSpine (iand ,own-know (iand (iand ,known ,scope) (iand ,group ,in-group))))))
				`(exp (iand
					(Lsyl (!! ljLambdasAdd b1 v1 sxd_natvSet lclWSet)
						(iand
							(Lsyl (!! ljLambdasAdd b1 v1 sxd_natvSet lcyLamSet)
								(iand (Lsyl (!! ljLambdasBoth b1 v1) (iand ,(fst made) ,(fst behind))) (iand ,(fst only) ,(snd behind))))
							(iand ,(snd only) ,(snd made))))
					(Lsyl (lcyCallRun ,(tset '(7 (3 g 0 . x) 6 . 0))) (iand (iand ,know ,(fst only)) ,spine))))))

		# -- All scopes, all programs
		(def F local lcdGroupIs ((Q N X A E P I class)) wff #"P = lpd_lams (lcdLams Q N) /\ I = yb_set mz X (pr A E)")
		(def F local lcdAlls ((R L S O Y X H B Q N E class)) wff
			(str #"(lcoScopes L (lcyQ X) S /\ lcoTopAll R (sx_Cons L S) sx_Z (" (sxb-lit 1) ") (" (sxb-lit 2) #") O (sx_arg1 Y) (sx_arg2 Y) H) /\ "
				#"lclAll B Q (sx_Cons L S) (nat_inc N) E"))
		(theorem F lcdAllOf ((D S G K F N T C Y B R L Q O J class) (a t e x h r g set) (bound z set))
			(str #"((lcdPushed D S G K F N T C Y B R L Q O /\ lclTakes Q (sx_Cons L S) a t) /\ (lcdNames J L x /\ lcdGroupIs Q N x a e r g)) /\ lcdAlls R L S O Y x h B Q N e -> "
				#"lcoTopAll D S G K F N T C (lcyCall x h (lcdArgs g x))")
			`(!! iald z (!! opsUse k1 (La1i ,scope-set)
				,(open `(Lsyl (lcoTopAllAt (xSetP ,(tset '(0 2 x 0 . 0)) xSetS)) ,(down (snd (fst 'anr))))
					(list '(w1)
						(open `(Lsyl (lcoAllAt (xSetP (xSetP (xSetN pZeroNat) xSetS) xSetS)) ,(downs 2 (snd 'anr)))
							(list '(v1)
								(let* ((h (up 3)) (of (λ (p) `(Lsyl ,p ,h))) (names (of (fst (snd 'anl)))) (group (of (snd (snd 'anl))))
										(all `(iand ,(of (fst 'anl))
												(iand (iand ,names (iand ,(fst group) (iand ,(snd group) ,(at 3 1)))) (iand (iand ,(of (fst (fst 'anr))) ,(at 3 2)) anr)))))
									`(Lsyl (lcoTopDoesIn (lnAddSet (lnAddSet (lnBothSet xSetS xSetS) (xSetP sxd_natvSet lcyLamSet)) (xSetP sxd_natvSet lclWSet)))
										(iand (Lsyl (lcdWithin lclWSet) (Lsyl lcdApartOf ,all)) (!! iald m1 (!! iald p1 (Lsyl (!! lcdRun m1 p1) ,all)))))))))))))

		# -- The meaning
		(def F local lcdOf ((A X H P B R class)) class #"sx_ldPair (lclOf A X (lclOf H P B)) R")
		(def F local lcdDatum ((A X H P B R class)) wff
			#"((lclParts3 A X (lclOf H P B) /\ sx_isLDatum R) /\ lclParts3 H P B) /\ (lps_word A = sx_lwDefine /\ lps_word H = sx_lwLambda)")
		(theorem F lcdTopC ((C W X G J E class)) #"G = J -> (sx_ind lt_formsRule (pr C (pr W (lt_let X (lm_rec G (lm_var X)) E))) <-> sx_ind lt_formsRule (pr C (pr W (lt_let X (lm_rec J (lm_var X)) E))))"
			(proof (by congr)))
		(theorem F lcdTops ((A X H P B R L Q S class) (a t e x h g set))
			(str #"((lcdDatum A X H P B R /\ lpn_isScope (sx_Cons L S)) /\ (lchNamed X L S x /\ g = yb_set mz x (pr a e))) /\ "
				#"(((lt_params (lpd_datum P) a t /\ lcoFrames Q a t) /\ lcoMeans B (sx_Cons Q (sx_Cons L S)) e) /\ lcoTops R (sx_Cons L S) h) -> "
				#"lcoTops (lcdOf A X H P B R) S (lt_let x (lm_rec g (lm_var x)) h)")
			(let* ((h '(Lsyl anl anl)) (data (fst (fst (fst h)))) (words (snd (fst (fst h)))) (named (fst (snd h)))
					(binds `(Lmpd anr (Lsyl lchBindsAt ,(snd (snd named))))) (add-set '(lnAddSet xSetS xSetS)))
				`(!! iald c1 (exp (mpbird (Lsyl lcdTopC ,(snd (snd h)))
					(Lsyl (lctNamedAt xSetS xSetS sxd_trSet sxd_trSet xSetS xSetS xSetS sxd_trSet)
						(iand
							(iand
								(iand ,(fst (fst named))
									(Lsyl (lcoMeansAt ,add-set) (iand (Lsyl lclMeansBy (iand (iand (iand ,(snd data) ,(snd words)) ,(snd (fst '(Lsyl anl anl)))) ,(fst '(Lsyl anr anl)))) ,binds)))
								(Lsyl lchDefDatum (iand (iand ,(fst data) ,(fst words)) ,(snd (fst named)))))
							(Lsyl (lcoTopsAt ,add-set) (iand ,(snd '(Lsyl anr anl)) ,binds)))))))))

		# -- The case
		(generate F (λ (env mutation) (list (equation env '(lcdNoNamesE () ((sx_sized (sx_ldNil))) (lps_names (sx_ldNil) (sx_Nil)))))))
		(def F local lcdCase ((A X H P B R L Q S G K F N T C class)) wff
			(str #"((lpcTyped (lcdOf A X H P B R) S G K F N /\ lcdDatum A X H P B R) /\ (lps_names (sx_ldPair X sx_ldNil) sx_Nil = sx_Some L /\ lps_names P sx_Nil = sx_Some Q)) /\ "
				#"((lps_way sx_lmForms (lclOf A X (lclOf H P B)) = sx_lyNamed /\ lps_code sx_lmForms (lcdOf A X H P B R) S G K F N = sx_lCode T C) /\ (lpc_good B /\ lpc_good R))"))
		(define c-typed (fst (fst 'anl)))
		(define c-data (snd (fst 'anl)))
		(define c-outer (fst (fst c-data)))
		(define c-lambda (snd (fst c-data)))
		(define c-names (snd 'anl))
		(define c-x (fst (snd (fst c-outer))))
		(define c-r (snd c-outer))
		(define c-p (fst (snd c-lambda)))
		(define c-b (snd (snd c-lambda)))
		(define (c-of x) (field x c-typed))
		(define option-sized '(ax_mp (ax_mp sxt_NatSized sxt_ListSized) sxt_OptionSized))
		(define c-one `(iand ,(mp* 'sx_isLDatum_ldPair c-x nil-datum) ,(fst c-names)))
		(theorem F lcdL ((A X H P B R L Q S G K F N T C class)) #"lcdCase A X H P B R L Q S G K F N T C -> sx_isList (sxt_Option (sxt_List sxt_Nat)) L" `(Lsyl lcoNames ,c-one))
		(theorem F lcdQ ((A X H P B R L Q S G K F N T C class)) #"lcdCase A X H P B R L Q S G K F N T C -> sx_isList (sxt_Option (sxt_List sxt_Nat)) Q" `(Lsyl lcoNames (iand ,c-p ,(snd c-names))))
		(theorem F lcdScopeTy ((A X H P B R L Q S G K F N T C class)) #"lcdCase A X H P B R L Q S G K F N T C -> lpn_isScope (sx_Cons L S)"
			(mp* 'sx_isList_Cons '(Lsyl sx_isList_el lcdL) (c-of 'scope)))
		(define (lit n) `(La1i ,(sxb-isnat n)))
		(theorem F lcdBodyTyped ((A X H P B R L Q S G K F N T C class))
			#"lcdCase A X H P B R L Q S G K F N T C -> lpcTyped B (sx_Cons Q (sx_Cons L S)) sx_Z (sx_B1 sx_Z) (sx_B0 (sx_B1 sx_Z)) (nat_inc (nat_inc N))"
			(typed c-b (mp* 'sx_isList_Cons '(Lsyl sx_isList_el lcdQ) 'lcdScopeTy) '(La1i sx_isNat_Z) (lit 1) (lit 2) `(Lsyl nat_incTy (Lsyl nat_incTy ,(c-of 'n)))))
		(theorem F lcdSizeNums ((R B H P Y X class))
			#"(((pNat X /\ pNat R) /\ (pNat B /\ (pNat H /\ pNat P))) /\ Y = pAdd u2 (pAdd H (pAdd u2 (pAdd P (pAdd u2 (pAdd B u1)))))) /\ ~ paLT X (pAdd u2 (pAdd Y R)) -> ~ paLT X (pAdd u2 (pAdd B R))"
			(proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lcdSize ((A X H P B R L Q S G K F N T C class))
			#"lcdCase A X H P B R L Q S G K F N T C -> ~ paLT (natv (lps_size (lcdOf A X H P B R))) (pAdd u2 (pAdd (natv (lps_size B)) (natv (lps_size R))))"
			`(Lsyl lcdSizeNums (iand (iand (iand (iand ,(size (c-of 'datum)) ,(size c-r)) (iand ,(size c-b) (iand ,(size (fst c-lambda)) ,(size c-p)))) (Lsyl lclSize ,c-lambda)) (Lsyl lchDefSize ,c-outer))))
		(define behind-ty
			(typed c-r 'lcdScopeTy '(La1i sx_isNat_Z) (lit 1) (lit 2) (mp* 'nat_addTy `(Lsyl lciFreeTy ,(c-of 'n)) `(Lsyl lps_sizeTy ,c-b))))
		(theorem F lcdPushedOf ((A X H P B R L Q S G K F N T C class))
			#"lcdCase A X H P B R L Q S G K F N T C -> lcdPushed (lcdOf A X H P B R) S G K F N T C (lchBehind R L S (lchFrom B N)) B R L Q (lchFrom B N)"
			(let* ((set (λ (p) (is-set p))) (n (c-of 'n)) (len (mp* 'list_lenTy 'lcdQ `(La1i ,option-sized))) (next `(Lsyl nat_incTy ,(c-of 'f)))
					(inner (apply mp* (ilist 'lps_codeTy '(La1i sx_isLMode_lmExpr) (map (λ (x) (field x 'lcdBodyTyped)) '(datum scope g k f n)))))
					(let-ty (mp* 'sx_isLCode_lCode (mp* 'sx_isLTerm_ltLet `(Lsyl nat_incTy ,next) (mp* 'sx_isLOp_loVar next '(La1i sx_isNat_Z) '(La1i sx_isNat_Z))
								(mp* 'sx_isLTerm_ltApply (c-of 'f) (mp* 'sx_isList_Cons `(Lsyl sx_isNat_el (Lsyl nat_incTy ,next)) nil) (c-of 'k))) nil))
					(value-ty (mp* 'lps_groupTy (c-of 'g) next (mp* 'lps_lamTy len `(Lsyl nat_incTy ,n) inner (mp* 'sx_isLCode_lLams nil nil)) let-ty))
					(eq (apply mp* (append (list 'lpq_named '(La1i sx_lmForms_set)) (map set (list (fst (fst c-outer)) c-x (fst c-lambda) c-p c-b c-r 'lcdL 'lcdQ))
									(map (λ (x) (set (c-of x))) '(scope g k f n))
									(list `(Lsyl sx_isLDatumSized ,(c-of 'datum)) (fst (fst 'anr)) (fst c-names) (snd c-names)))))
					(same (mp* 'lps_closureEq refl refl refl refl refl
							(mp* 'lps_groupEq refl refl (mp* 'lps_lamEq refl refl (mp* 'lps_codeEq refl refl refl refl refl refl `(Lsyl lcdFree ,n)) refl) refl)))
					(code `(Lsyl lchCode (iand (iand ,c-typed (iand ,behind-ty ,value-ty)) ,(tr (sym (tr eq same)) (snd (fst 'anr)))))))
				`(iand (iand ,code (iand (iand ,(snd c-typed) (iand ,len ,inner)) ,(snd (fst (snd code)))))
					(Lsyl lcdRangeOf (iand (iand (iand ,(c-of 'datum) ,n) (iand ,c-b ,c-r)) lcdSize)))))
		(define group-set '(smSetSet (xSetN pZeroNat) (xSetP xSetS (xSetP xSetS xSetS))))
		(theorem F lcdNamed ((A X H P B R L Q S G K F N T C class)) #"lcdCase A X H P B R L Q S G K F N T C -> lpc_forms (lcdOf A X H P B R) S G K F N T C"
			(let* ((code (fst (fst 'lcdPushedOf))) (behind-code (fst (fst (snd code)))) (own (snd (fst 'lcdPushedOf))))
				(open `(Lsyl (!! lchNameOf x1) (iand (iand ,c-x ,(c-of 'scope)) ,(fst c-names)))
					(list '(x1)
						(open `(Lsyl (!! lcuNamesOut w1 j1) (Lsyl lcuNames ,(down c-one)))
							(list '(w1 j1)
								(open `(Lsyl (!! lcoParams q1 t1) (iand ,(downs 2 c-p) ,(downs 2 (snd c-names))))
									(list '(q1 t1)
										(open `(Lsyl (!! lcoExprOut e1) ,(downs 3 `(Lsyl lcoExpr (iand lcdBodyTyped (iand ,(fst (snd 'anr)) ,(fst (fst `(Lsyl lcdPartsOf ,own))))))))
											(list '(e1)
												(open `(Lsyl (!! lcoFormsOut h1) ,(downs 4 `(Lsyl lchBehindGood (iand (iand ,behind-ty ,(snd (snd 'anr))) ,behind-code))))
													(list '(h1)
														`(!! opsUse r1 (La1i lcrLamsSet) (!! opsUse g1 (La1i ,group-set)
															,(let* ((case (up 7)) (named (at 7 1)) (word (at 7 2)) (params (at 7 3)) (e (at 7 4)) (h (at 7 5))
																	(none (tr (sym '(La1i (ax_mp (ax_mp sx_isLDatum_ldNil sx_isLDatumSized) lcdNoNamesE))) (fst (snd (snd word)))))
																	(is-nil `(Lsyl sx_Some_inj1 ,(sym none)))
																	(names `(iand (iand (iand ,(fst (fst (snd word))) (La1i sx_isList_Nil)) ,(tr (snd (fst word)) (mp* 'sx_Cons_eq refl is-nil)))
																			,(tr (sym (snd (fst named))) `(Lsyl lcuNameOf (iand ,(fst (fst word)) ,(fst (fst (snd word))))))))
																	(scope `(Lsyl lcdScopeTy ,case)))
																`(Lsyl (lcoFormsIn ,(tset '(5 7 (2 (2 x1 0 . 0) . h1) 7 (3 g1 0 . x1) 6 . 0)))
																	(iand
																		(Lsyl lcdTops (iand (iand (iand (Lsyl ,c-data ,case) ,scope) (iand ,named anr))
																			(iand (iand (iand ,(fst (fst params)) ,(snd params)) ,(fst (fst e))) ,(fst h))))
																		(Lsyl (!! lcdAllOf z1) (iand
																			(iand (iand (Lsyl lcdPushedOf ,case) (iand (iand ,(snd (fst params)) ,(snd params)) ,scope)) (iand ,names (iand ,(at 7 6) anr)))
																			(iand (iand ,(fst (snd named)) ,(snd h)) ,(snd e)))))))))))))))))))))
		))
