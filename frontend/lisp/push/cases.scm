# The forms of a program: an expression, and a definition
(define-library (frontend lisp push cases)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push ifs) size split-by)
		(only (frontend lisp push opens) field mp* typed)
		(prefix (only (frontend lisp push defines) F) frontend/lisp/push/defines:)
		(prefix (only (frontend lisp push ifs) F) frontend/lisp/push/ifs:)
		(prefix (only (frontend lisp push groups) F) frontend/lisp/push/groups:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/cases"))
		(import-unit F frontend/lisp/push/defines:F)
		(import-unit F frontend/lisp/push/ifs:F)
		(import-unit F frontend/lisp/push/groups:F)
		(define (is-set p) `(Lsyl sx_indSet ,p))
		(define (nat-ty n) `(La1i ,(sxb-isnat n)))
		(define nil '(La1i sx_isList_Nil))

		# -- The value A, whose code is V, for both ways to make it
		(def F local lchOp ((A S G K F class)) class #"lps_let (nat_inc F) (lps_simple A S G) (lcxCall F K)")
		(def F local lchThen ((A S G K F N M class)) class #"lps_then G K (nat_inc F) (nat_inc N) (lcxOne F) (lcxInner A S G F M) lcxLast")
		(def F local lchWays ((V A S G K F N M class)) wff
			#"lps_simple__p A = sx_True /\ V = lchOp A S G K F \/ lps_simple__p A = sx_False /\ V = lchThen A S G K F N M")
		(def F local lchTyped ((V A S G K F N M class)) wff #"(lpcTyped A S G K F M /\ sx_isNat N) /\ lchWays V A S G K F N M")
		(define t '(Lsyl anl anl))
		(define (of x) (field x t))
		(define op-ty
			(let ((next `(Lsyl nat_incTy ,(of 'f))))
				(mp* 'lps_letTy next (mp* 'lps_simpleTy (of 'datum) (of 'scope) (of 'g))
					(mp* 'sx_isLCode_lCode (mp* 'sx_isLTerm_ltApply (of 'f) `(Lsyl lcxOneTy ,next) (of 'k)) nil))))
		(define then-ty
			(let* ((next `(Lsyl nat_incTy ,(of 'f))) (inner (mp* 'lps_codeTy '(La1i sx_isLMode_lmExpr) (of 'datum) (of 'scope) (of 'g) next `(Lsyl nat_incTy ,next) (of 'n)))
					(last (mp* 'sx_isLCode_lCode (mp* 'sx_isLTerm_ltApply (nat-ty 3) (mp* 'sx_isList_Cons `(Lsyl sx_isNat_el (La1i sx_isNat_Z)) nil) (nat-ty 2)) nil)))
				(mp* 'lps_thenTy (of 'g) (of 'k) next `(Lsyl nat_incTy ,(snd 'anl)) `(Lsyl lcxOneTy ,(of 'f)) inner last)))
		(theorem F lchCodeTy ((V A S G K F N M class)) #"lchTyped V A S G K F N M -> sx_isLCode V"
			(cases* 'anr
				`(mpbird (Lsyl sx_indCong ,(snd 'anr)) ,(down op-ty))
				`(mpbird (Lsyl sx_indCong ,(snd 'anr)) ,(down then-ty))))
		(theorem F lchValue ((V A S G K F N M class))
			#"(lchTyped V A S G K F N M /\ lcyIsCode V) /\ lpc_good A -> lcxValue A S G K F M (sx_arg1 V) (sx_arg2 V)"
			(let* ((h (fst (fst (fst 'anl)))) (is `(Lsyl anl ,(snd (fst 'anl)))))
				(cases* (snd (fst 'anl))
					`(Lsyl lcxOp (iand ,(down h) (iand ,(fst 'anr) ,(tr (sym (snd 'anr)) (down (fst (snd 'anl)))))))
					`(Lsyl lcxThen (iand (iand (iand ,(down h) (Lsyl nat_incTy ,(down (snd (fst (fst 'anl)))))) ,(tr (sym (snd 'anr)) (down (fst (snd 'anl))))) ,(down 'anr))))))

		# -- The code of a form
		(def F local lchBehind ((R L S O class)) class
			(str "lps_code sx_lmForms R (sx_Cons L S) sx_Z (" (sxb-lit 1) ") (" (sxb-lit 2) ") O"))
		(def F local lchBehindTyped ((R L S O class)) wff (str "lpcTyped R (sx_Cons L S) sx_Z (" (sxb-lit 1) ") (" (sxb-lit 2) ") O"))
		(def F local lchKnow ((D S G K F N T B R L O V class)) wff
			(str #"(lpcTyped D S G K F N /\ (lchBehindTyped R L S O /\ sx_isLCode V)) /\ lps_closure G F N (" (sxb-lit 1) ") (lchBehind R L S O) V = sx_lCode T B"))
		(theorem F lchCode ((D S G K F N T B R L O V class)) #"lchKnow D S G K F N T B R L O V -> lcyKnow D S G K F N T B (lchBehind R L S O) V"
			(let ((split '(Lsyl lpvClosure anr)) (tys (map (λ (x) (field x (fst (snd 'anl)))) '(datum scope g k f n))))
				`(iand ,(fst 'anl)
					(iand (iand (Lsyl lpvCode (iand ,(apply mp* (ilist 'lps_codeTy '(La1i sx_isLMode_lmForms) tys)) ,(fst (fst split))))
							(Lsyl lpvCode (iand ,(snd (snd 'anl)) ,(snd (fst split)))))
						,(snd split)))))
		(theorem F lchBehindGood ((R L S O class))
			(str "(lchBehindTyped R L S O /\\ lpc_good R) /\\ lcyIsCode (lchBehind R L S O) -> lpc_forms R (sx_Cons L S) sx_Z (" (sxb-lit 1) ") (" (sxb-lit 2) ") O (sx_arg1 (lchBehind R L S O)) (sx_arg2 (lchBehind R L S O))")
			`(Lsyl lcoForms (iand ,(fst 'anl) (iand ,(snd 'anl) ,(fst 'anr)))))

		# -- The numbers of the blocks: 2 are the form's own, then those of the value A, then those of the forms R
		(def F local lchFrom ((A N class)) class #"nat_add (lciFree N) (lps_size A)")
		(theorem F lchNums ((N A R X M O class))
			#"((pNat N /\ (pNat A /\ (pNat R /\ pNat X))) /\ (M = ms (ms N) /\ O = pAdd M A)) /\ ~ paLT X (pAdd u2 (pAdd A R)) -> (((~ paLT M N /\ ~ paLT (pAdd N X) (pAdd M A)) /\ (~ paLT O N /\ ~ paLT (pAdd N X) (pAdd O R))) /\ ~ paLT O (pAdd M A)) /\ (paLT N (pAdd N X) /\ (paLT N M /\ paLT N O))"
			(proof (by lia :cert ((((((0 -1)) ((0 1) (2 1))) (((0 -1) (1 -1)) ((2 1) (1 1) (0 1)))) ((1 -1))) (((2 1)) (((0 -1)) ((0 -1) (1 -1))))))))
		(theorem F lchRange ((D N A R class))
			#"((sx_isLDatum D /\ sx_isNat N) /\ (sx_isLDatum A /\ sx_isLDatum R)) /\ ~ paLT (natv (lps_size D)) (pAdd u2 (pAdd (natv (lps_size A)) (natv (lps_size R)))) -> lcyRange D N A (lciFree N) R (lchFrom A N)"
			(let* ((d (fst (fst 'anl))) (n (snd (fst 'anl))) (a (fst (snd 'anl))) (r (snd (snd 'anl))) (nat `(Lsyl natvNat ,n)) (m `(Lsyl lciFreeTy ,n)) (s `(Lsyl lps_sizeTy ,a))
					(nums `(Lsyl lchNums (iand (iand (iand ,nat (iand ,(size a) (iand ,(size r) ,(size d)))) (iand ,(tr `(Lsyl lciFreeV ,n) `(Lsyl Tsuceq (Lsyl sxa_incV ,n))) ,(mp* 'sxa_addV m s))) anr)))
					(not-in (λ (lt) `(Lmpd ,lt (La1i (ax_mp ,(fst '(Lsyl anr Lid)) con2))))))
				`(iand
					,(split-by (fst nums) `(iand ,a ,m) `(iand ,r ,(mp* 'nat_addTy m s)) `(iand ,d ,n))
					(iand (iand ,nat (iand (Lsyl ordIrrefl ,nat) ,(fst (snd nums)))) (iand ,(not-in (fst (snd (snd nums)))) ,(not-in (snd (snd (snd nums)))))))))

		# -- The value and the forms behind it, for a frame L of 1 name
		(define two-lit (sxb-lit 2))
		(def F local lchGiven ((D S G K F N T B A R L V class)) wff
			(str #"((lpcTyped D S G K F N /\ (sx_isLDatum A /\ sx_isLDatum R)) /\ (sx_isList (sxt_Option (sxt_List sxt_Nat)) L /\ ~ paLT (natv (lps_size D)) (pAdd u2 (pAdd (natv (lps_size A)) (natv (lps_size R)))))) /\ "
				#"((lchWays V A S G K F N (lciFree N) /\ lps_closure G F N (" (sxb-lit 1) #") (lchBehind R L S (lchFrom A N)) V = sx_lCode T B) /\ (lpc_good A /\ lpc_good R))"))
		(define g-typed (fst (fst 'anl)))
		(define g-a (fst (snd (fst 'anl))))
		(define g-r (snd (snd (fst 'anl))))
		(define g-data (snd (fst 'anl)))
		(define (g-of x) (field x g-typed))
		(define g-free `(Lsyl lciFreeTy ,(g-of 'n)))
		(theorem F lchTypedOf ((D S G K F N T B A R L V class)) #"lchGiven D S G K F N T B A R L V -> lchTyped V A S G K F N (lciFree N)"
			`(iand (iand ,(typed g-a (g-of 'scope) (g-of 'g) (g-of 'k) (g-of 'f) g-free) ,(g-of 'n)) ,(fst (fst 'anr))))
		(theorem F lchKnowOf ((D S G K F N T B A R L V class)) #"lchGiven D S G K F N T B A R L V -> lchKnow D S G K F N T B R L (lchFrom A N) V"
			`(iand (iand ,g-typed
					(iand ,(typed g-r (mp* 'sx_isList_Cons `(Lsyl sx_isList_el ,(fst (snd 'anl))) (g-of 'scope)) '(La1i sx_isNat_Z) (nat-ty 1) (nat-ty 2) (mp* 'nat_addTy g-free `(Lsyl lps_sizeTy ,g-a)))
						(Lsyl lchCodeTy lchTypedOf)))
				,(snd (fst 'anr))))
		(define g-code '(Lsyl lchCode lchKnowOf))
		(theorem F lchValueOf ((D S G K F N T B A R L V class) (bound e set)) #"lchGiven D S G K F N T B A R L V -> E. e lcxValueOf A S G K F (lciFree N) (sx_arg1 V) (sx_arg2 V) e"
			`(Lsyl (!! lcxValueOut e) (Lsyl lchValue (iand (iand lchTypedOf ,(snd (fst (snd g-code)))) ,(fst (snd 'anr))))))
		(def F local lchBehindOf ((A R L S N H class)) wff
			(str "lcoFormsOf R (sx_Cons L S) sx_Z (" (sxb-lit 1) ") (" two-lit ") (lchFrom A N) (sx_arg1 (lchBehind R L S (lchFrom A N))) (sx_arg2 (lchBehind R L S (lchFrom A N))) H"))
		(theorem F lchBehindOut ((D S G K F N T B A R L V class) (bound h set)) #"lchGiven D S G K F N T B A R L V -> E. h lchBehindOf A R L S N h"
			`(Lsyl (!! lcoFormsOut h) (Lsyl lchBehindGood (iand (iand ,(fst (snd (fst 'lchKnowOf))) ,(snd (snd 'anr))) ,(fst (fst (snd g-code)))))))
		(theorem F lchForms ((D S G K F N T B A R L V class) (x e h set))
			#"(lchGiven D S G K F N T B A R L V /\ (lcxValueOf A S G K F (lciFree N) (sx_arg1 V) (sx_arg2 V) e /\ lchBehindOf A R L S N h)) /\ (lcoScopes L (lcyQ x) S /\ lcoTops D S (lt_let x e h)) -> lpc_forms D S G K F N T B"
			(let* ((h (fst 'anl)) (of (λ (p) `(Lsyl ,p ,h))))
				`(Lsyl lcyForms
					(iand
						(iand (iand (Lsyl lchCode (Lsyl lchKnowOf ,h))
								(Lsyl lchRange (iand (iand (iand ,(of (g-of 'datum)) ,(of (g-of 'n))) (iand ,(of g-a) ,(of g-r))) ,(of (snd (snd 'anl))))))
							(iand (iand ,(fst 'anr) ,(snd (snd (snd 'anl)))) ,(snd (fst (snd 'anl)))))
						,(snd 'anr)))))

		# -- An expression: its value has no name
		(theorem F lchNoSymbol ((l set)) #"u1 = lp_sym l -> ~ u1 = lp_sym l" (proof (by decide)))
		(theorem F lchNotZero ((x set)) #"x = u1 -> ~ x = mz" `(mtd (La1i ,(ne 1 0)) (exp ,(tr (sym 'anl) 'anr))))
		(theorem F lchNoName ((x set)) #"x = u1 -> ~ lt_isSymbol x /\ ~ x = mz" `(iand (mtbird lnSymbolC (La1i (!! nexi l (ax_mp lchNoSymbol inot)))) lchNotZero))
		(theorem F lchNoScopes ((S class) (bound m z set) (x set)) #"lpn_isScope S /\ x = u1 -> lcoScopes lpnFrame1 (lcyQ x) S"
			`(!! iald m (!! iald z (iand
				(exp (Lsyl (!! lpnScope1 w1 i1 j1) (anim1 (iand anl ,(fst '(Lsyl lchNoName anr))))))
				(exp (Lsyl lpnSys1 (anim1 (iand anl ,(snd '(Lsyl lchNoName anr))))))))))
		(theorem F lchLetC ((C W X Y E H class)) #"X = Y -> (sx_ind lt_formsRule (pr C (pr W (lt_let X E H))) <-> sx_ind lt_formsRule (pr C (pr W (lt_let Y E H))))" (proof (by congr)))
		(theorem F lchRunTops ((A R S class) (e h set) (bound x set))
			#"(((sx_isLDatum A /\ sx_isLDatum R) /\ lpn_isScope S) /\ x = u1) /\ (lcoMeans A S e /\ lcoTops R (sx_Cons lpnFrame1 S) h) -> lcoTops (sx_ldPair A R) S (lt_let x e h)"
			(let* ((is-1 (snd (fst 'anl))) (data (fst (fst (fst 'anl))))
					(binds (fst `(Lsyl (!! lpn_unnamed x m1 z1) (iand (iand ,(snd (fst (fst 'anl))) ,(fst `(Lsyl lchNoName ,is-1))) anr)))))
				`(!! iald c1 (exp (mpbird (Lsyl lchLetC ,is-1)
					(Lsyl (lctRunAt xSetS sxd_trSet sxd_trSet xSetS xSetS sxd_trSet)
						(iand (iand (Lmpd anr (Lsyl lcoMeansSet ,(fst (snd 'anl)))) ,(mp* 'lpd_datumPair (fst data) (snd data)))
							(Lsyl (lcoTopsAt xSetS) (iand ,(snd (snd 'anl)) ,binds)))))))))
		(theorem F lchRunBy ((A R S G K F N T B V class)) #"lchGiven (sx_ldPair A R) S G K F N T B A R lpnFrame1 V -> lpc_forms (sx_ldPair A R) S G K F N T B"
			`(!! opsUse x1 (La1i ,(tset 1))
				,(open '(Lsyl (!! lchValueOf e1) anl)
					(list '(e1)
						(open `(Lsyl (!! lchBehindOut h1) ,(fst 'anl))
							(list '(h1)
								(let* ((given (fst (up 2))) (is-1 (snd (up 2))) (value (at 2 1)) (data `(Lsyl ,g-data ,given)) (scope `(Lsyl ,(g-of 'scope) ,given)))
									`(Lsyl lchForms
										(iand (iand ,given (iand ,value anr))
											(iand (Lsyl (!! lchNoScopes m1 z1) (iand ,scope ,is-1))
												(Lsyl (!! lchRunTops x1)
													(iand (iand (iand ,data ,scope) ,is-1) (iand ,(fst (fst value)) ,(fst 'anr))))))))))))))

		(theorem F lchBool ((A class)) #"sx_isLDatum A -> lps_simple__p A = sx_True \/ lps_simple__p A = sx_False" '(Lsyl sx_isBoolInv lps_simple__pTy))
		(def F local lchRunKnow ((A R S G K F N T B class)) wff
			#"(lpcTyped (sx_ldPair A R) S G K F N /\ (sx_isLDatum A /\ sx_isLDatum R)) /\ ((lps_way sx_lmForms A = sx_lyRun /\ lps_code sx_lmForms (sx_ldPair A R) S G K F N = sx_lCode T B) /\ (lpc_good A /\ lpc_good R))")
		(define r-data (snd (fst 'anl)))
		(define frame-ty '(La1i (ax_mp sx_isList_Nil (ax_mp (ax_mp sx_isOption_None sx_isOption_el) sx_isList_Cons))))
		(theorem F lchRunSize ((A R class)) #"sx_isLDatum A /\ sx_isLDatum R -> ~ paLT (natv (lps_size (sx_ldPair A R))) (pAdd u2 (pAdd (natv (lps_size A)) (natv (lps_size R))))"
			`(mtbid (Lsyl ordLtCongR ljPair) (Lsyl ordIrrefl ,(size (mp* 'sx_isLDatum_ldPair 'anl 'anr)))))
		(define (run-given equation way)
			(let* ((sets (map (λ (x) (is-set (field x (fst (fst 'anl))))) '(scope g k f n))) (a (fst r-data)) (r (snd r-data))
					(eq (apply mp* (append (list equation '(La1i sx_lmForms_set) (is-set a) (is-set r)) sets
									(list `(Lsyl sx_isLDatumSized ,(field 'datum (fst (fst 'anl)))) (fst (fst (snd 'anl))) 'anr)))))
				`(Lsyl lchRunBy
					(iand (iand ,(fst 'anl) (iand ,frame-ty (Lsyl lchRunSize ,r-data)))
						(iand (iand (,way (iand anr ,refl)) ,(tr (sym eq) (snd (fst (snd 'anl))))) ,(snd (snd 'anl)))))))
		(theorem F lchRun ((A R S G K F N T B class)) #"lchRunKnow A R S G K F N T B -> lpc_forms (sx_ldPair A R) S G K F N T B"
			(cases* `(Lsyl lchBool ,(fst (snd (fst 'Lid)))) (run-given 'lpq_runOp 'orld) (run-given 'lpq_runThen 'orrd)))

		# -- The name X of a definition, in the frame L for the forms behind it
		(def F local lchBind ((L S X C class)) wff #"lpn_binds S C -> lpn_binds (sx_Cons L S) (lt_add C X)")
		(def F local lchBinds ((L S X class) (dummy c set)) wff #"A. c lchBind L S X c")
		(theorem F lchBindC ((L S X C E class)) #"C = E -> (lchBind L S X C <-> lchBind L S X E)" (proof (by congr)))
		(theorem F lchBindsAt ((L S X class) (c set)) #"lchBinds L S X -> lchBind L S X c" (use-all '(c1) '(c) 'lchBindC))
		(def F local lchNamed ((X L S E class)) wff #"(lt_free E /\ lpd_datum X = E) /\ (lcoScopes L (lcyQ E) S /\ lchBinds L S E)")
		(theorem F lchScopesC ((L S Q P class)) #"Q = P -> (lcoScopes L Q S <-> lcoScopes L P S)" (proof (by congr)))
		(theorem F lchBothC ((S C T R class)) #"T = R -> (lpn_binds S (lt_both C T) <-> lpn_binds S (lt_both C R))" (proof (by congr)))
		(define name-set `(xSetP ,(tset 10) sxd_spSet))
		(theorem F lchBothAdd ((L C X class)) #"lpn_binds L (lt_both C (lt_add mz X)) -> lpn_binds L (lt_add C X)"
			`(!! lpnBindsC w1
				(bitr (lnBothAt ,name-set)
					(bitr (oreq2i (bitr (lnAddAt ,name-set) (ibii (eori (sylc absurd (La1i lnNot0) Lid) Lid) orr))) (ax_mp (lnAddAt ,name-set) bicom)))))
		(define one-data (mp* 'sx_isLDatum_ldPair (fst 'anl) '(La1i sx_isLDatum_ldNil)))
		(theorem F lchNameOf ((X L S class) (bound x set))
			#"(sx_isLDatum X /\ lpn_isScope S) /\ lps_names (sx_ldPair X sx_ldNil) sx_Nil = sx_Some L -> E. x lchNamed X L S x"
			(open `(Lsyl (!! lcuNamesOut w1 k1) (Lsyl lcuNames (iand ,one-data anr)))
				(list '(w1 k1)
					(open `(Lsyl (!! lcoParams q1 t1) (iand ,(down one-data) ,(snd 'anl)))
						(list '(q1 t1)
							(let* ((named (at 3 1)) (params (at 3 2)) (h (up 3)) (data (fst (fst h))) (word (fst (snd named)))
									(name (tr `(Lsyl lcuNameOf (iand ,(fst (fst named)) ,(fst word))) (sym 'anr)))
									(free `(mpbird (Lsyl lpmFreeC anr) ,(snd word)))
									(one (tr (mp* 'lpd_datumPair data '(La1i sx_isLDatum_ldNil)) (mp* 'lpnPairC name '(La1i lpd_datumNil))))
									(is `(Lsyl (lctOneIsAt xSetS sxd_trSet xSetS xSetS) (iand (iand ,free ,one) ,(fst (fst params)))))
									(frames `(Lsyl lcoFramesAt (iand ,(snd params) ,(snd (fst h))))))
								`(!! xPut x ,name-set
									(iand (iand ,free ,name)
										(iand (mpbid (Lsyl lchScopesC ,(fst is)) ,(snd frames))
											(!! iald c1 (exp (Lsyl lchBothAdd
												(mpbid (Lsyl lchBothC ,(down (snd is))) (Lmpd anr (Lsyl lcoBindsAt ,(down (fst frames)))))))))))))))))

		# -- A definition whose value is no lambda
		(define (define-datum h parts r word name)
			(tr (mp* 'lpd_datumPair h r)
				(mp* 'lpnPairC
					(tr `(Lsyl lclShape (iand ,parts (mpbid ,(fst (snd (snd (snd `(Lsyl lpn_word ,(fst parts)))))) ,word))) (mp* 'lchTailC (mp* 'lpnPairC name refl)))
					refl)))
		(theorem F lchTailC ((A B C class)) #"B = C -> lm_pair A B = lm_pair A C" '(Lmpd Lid (Lmpd (La1i mEqId) (La1i lpnPairC))))
		(define parts-ty (λ (p) (mp* 'sx_isLDatum_ldPair (fst p) (mp* 'sx_isLDatum_ldPair (fst (snd p)) (mp* 'sx_isLDatum_ldPair (snd (snd p)) '(La1i sx_isLDatum_ldNil))))))
		(theorem F lchDefDatum ((H X E R W class))
			#"((lclParts3 H X E /\ sx_isLDatum R) /\ lps_word H = sx_lwDefine) /\ lpd_datum X = W -> lpd_datum (sx_ldPair (lclOf H X E) R) = lm_pair (lt_l3 lt_define W (lpd_datum E)) (lpd_datum R)"
			(let ((parts (fst (fst 'anl))))
				(define-datum (parts-ty parts) parts (snd (fst 'anl)) (snd 'anl) 'anr)))
		(theorem F lchDefTops ((H X E R L S class) (e h x set))
			#"(((lclParts3 H X E /\ sx_isLDatum R) /\ lps_word H = sx_lwDefine) /\ lchNamed X L S x) /\ ((lcoMeans E S e /\ ~ lt_isLam e) /\ lcoTops R (sx_Cons L S) h) -> lcoTops (sx_ldPair (lclOf H X E) R) S (lt_let x e h)"
			(let* ((named (snd (fst 'anl))) (value (fst (snd 'anl))))
				`(!! iald c1 (exp
					(Lsyl (lctDefAt xSetS xSetS sxd_trSet sxd_trSet xSetS xSetS sxd_trSet)
						(iand (iand (iand ,(fst (fst named)) (iand (Lmpd anr (Lsyl lcoMeansSet ,(fst value))) ,(snd value)))
								(Lsyl lchDefDatum (iand ,(fst (fst 'anl)) ,(snd (fst named)))))
							(Lsyl (lcoTopsAt (lnAddSet xSetS xSetS)) (iand ,(snd (snd 'anl)) (Lmpd anr (Lsyl lchBindsAt ,(snd (snd named))))))))))))
		(theorem F lchDefNums ((H X E R Y Z class))
			#"((pNat H /\ pNat X) /\ (pNat E /\ pNat R)) /\ (Z = pAdd u2 (pAdd H (pAdd u2 (pAdd X (pAdd u2 (pAdd E u1))))) /\ Y = pAdd u2 (pAdd Z R)) -> ~ paLT Y (pAdd u2 (pAdd E R))"
			(proof (by lia :cert ((1 -1) (0 -1)))))
		(theorem F lchDefSize ((H X E R class)) #"lclParts3 H X E /\ sx_isLDatum R -> ~ paLT (natv (lps_size (sx_ldPair (lclOf H X E) R))) (pAdd u2 (pAdd (natv (lps_size E)) (natv (lps_size R))))"
			`(Lsyl lchDefNums
				(iand (iand (iand ,(size (fst 'anl)) ,(size (fst (snd 'anl)))) (iand ,(size (snd (snd 'anl))) ,(size 'anr)))
					(iand (Lsyl lclSize anl) (Lsyl ljPair (iand ,(parts-ty 'anl) anr))))))
		(def F local lchDefKnow ((H X E R S G K F N T B L class)) wff
			(str #"((lpcTyped (sx_ldPair (lclOf H X E) R) S G K F N /\ (lclParts3 H X E /\ sx_isLDatum R)) /\ ((lps_word H = sx_lwDefine /\ ~ lpc_isLambda E) /\ lps_names (sx_ldPair X sx_ldNil) sx_Nil = sx_Some L)) /\ "
				#"((lps_way sx_lmForms (lclOf H X E) = sx_lyDefine /\ lps_code sx_lmForms (sx_ldPair (lclOf H X E) R) S G K F N = sx_lCode T B) /\ (lpc_good E /\ lpc_good R))"))
		(define d-typed (fst (fst 'anl)))
		(define d-parts (snd (fst 'anl)))
		(define d-name (snd (snd 'anl)))
		(define d-x (fst (snd (fst d-parts))))
		(define d-e (snd (snd (fst d-parts))))
		(define d-frame `(Lsyl lcoNames (iand ,(mp* 'sx_isLDatum_ldPair d-x '(La1i sx_isLDatum_ldNil)) ,d-name)))
		(theorem F lchDefBy ((H X E R S G K F N T B L V class))
			#"lchDefKnow H X E R S G K F N T B L /\ lchGiven (sx_ldPair (lclOf H X E) R) S G K F N T B E R L V -> lpc_forms (sx_ldPair (lclOf H X E) R) S G K F N T B"
			(open `(Lsyl (!! lchNameOf x1) (Lsyl (iand (iand ,d-x ,(field 'scope d-typed)) ,d-name) anl))
				(list '(x1)
					(open '(Lsyl (!! lchValueOf e1) (Lsyl anr anl))
						(list '(e1)
							(open `(Lsyl (!! lchBehindOut h1) ,(snd (up 2)))
								(list '(h1)
									(let* ((know (fst (up 3))) (given (snd (up 3))) (named (at 3 1)) (value (at 3 2)) (means (fst value)))
										`(Lsyl lchForms
											(iand (iand ,given (iand ,value anr))
												(iand ,(fst (snd named))
													(Lsyl lchDefTops
														(iand (iand (iand (Lsyl ,d-parts ,know) (Lsyl ,(fst (fst (snd 'anl))) ,know)) ,named)
															(iand (iand ,(fst means) (mtd (Lsyl ,(snd (fst (snd 'anl))) ,know) ,(snd means))) ,(fst 'anr)))))))))))))))
		(define (def-given equation way)
			(let* ((at (λ (p) `(Lsyl ,p anl))) (set (λ (p) (is-set (at p))))
					(eq (apply mp* (append (list equation '(La1i sx_lmForms_set)) (map set (list (fst (fst d-parts)) d-x d-e (snd d-parts) d-frame))
									(map (λ (x) (set (field x d-typed))) '(scope g k f n))
									(list `(Lsyl sx_isLDatumSized ,(at (field 'datum d-typed))) (at (fst (fst 'anr))) (at d-name) 'anr)))))
				`(Lsyl lchDefBy
					(iand anl
						(iand (iand (iand ,(at d-typed) (iand ,(at d-e) ,(at (snd d-parts)))) (iand ,(at d-frame) (Lsyl lchDefSize ,(at d-parts))))
							(iand (iand (,way (iand anr ,refl)) ,(tr (sym eq) (at (snd (fst 'anr))))) ,(at (snd 'anr))))))))
		(theorem F lchDef ((H X E R S G K F N T B L class)) #"lchDefKnow H X E R S G K F N T B L -> lpc_forms (sx_ldPair (lclOf H X E) R) S G K F N T B"
			(cases* `(Lsyl lchBool ,d-e) (def-given 'lpq_defineOp 'orld) (def-given 'lpq_defineThen 'orrd)))
		))
