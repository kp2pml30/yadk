# A definition whose value is a lambda, which has its own name in its scope: a group of 1
(define-library (frontend lisp push selves)
	(import (owl toplevel)
		(core file)
		(core mm1)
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
		))
