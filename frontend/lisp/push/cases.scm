# A definition whose value is no lambda, also as the first form behind a group of lambdas that is still open
(define-library (frontend lisp push cases)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push over) over-classes)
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
		(define nil-datum '(La1i sx_isLDatum_ldNil))
		(define two-lit (sxb-lit 2))
		(define name-set `(xSetP ,(tset 10) sxd_spSet))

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
			(str "lps_code (sx_lmForms sx_False) R (sx_Cons L S) sx_Z (" (sxb-lit 1) ") (" two-lit ") O"))
		(def F local lchBehindTyped ((R L S O class)) wff (str "lpcTyped R (sx_Cons L S) sx_Z (" (sxb-lit 1) ") (" two-lit ") O"))
		(def F local lchKnow ((D S G K F N T B R L O V class)) wff
			#"(lpcTyped D S G K F N /\ (lchBehindTyped R L S O /\ sx_isLCode V)) /\ lps_closure G F N lcyOne (lchBehind R L S O) V = sx_lCode T B")
		(define behind-ty
			(apply mp* (ilist 'lps_codeTy '(La1i (ax_mp sx_isBool_False sx_isLMode_lmForms)) (map (λ (x) (field x (fst (snd 'anl)))) '(datum scope g k f n)))))
		(theorem F lchCode ((D S G K F N T B R L O V class)) #"lchKnow D S G K F N T B R L O V -> lcyKnow D S G K F N T B (lchBehind R L S O) V"
			(let ((split '(Lsyl lpvClosure anr)))
				`(iand ,(fst 'anl)
					(iand (iand (Lsyl lpvCode (iand ,behind-ty ,(fst (fst split)))) (Lsyl lpvCode (iand ,(snd (snd 'anl)) ,(snd (fst split))))) ,(snd split)))))
		(theorem F lchBehindGood ((R L S O class))
			(str "(lchBehindTyped R L S O /\\ lpc_good R) /\\ lcyIsCode (lchBehind R L S O) -> lpc_forms R (sx_Cons L S) sx_Z (" (sxb-lit 1) ") (" two-lit ") O (sx_arg1 (lchBehind R L S O)) (sx_arg2 (lchBehind R L S O))")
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
		(def F local lchGiven ((D S G K F N T B A R L V class)) wff
			(str #"((lpcTyped D S G K F N /\ (sx_isLDatum A /\ sx_isLDatum R)) /\ (lpn_isFrame L /\ ~ paLT (natv (lps_size D)) (pAdd u2 (pAdd (natv (lps_size A)) (natv (lps_size R)))))) /\ "
				#"((lchWays V A S G K F N (lciFree N) /\ lps_closure G F N lcyOne (lchBehind R L S (lchFrom A N)) V = sx_lCode T B) /\ (lpc_good A /\ lpc_good R))"))
		(define g-typed (fst (fst 'anl)))
		(define g-a (fst (snd (fst 'anl))))
		(define g-r (snd (snd (fst 'anl))))
		(define (g-of x) (field x g-typed))
		(define g-free `(Lsyl lciFreeTy ,(g-of 'n)))
		(theorem F lchTypedOf ((D S G K F N T B A R L V class)) #"lchGiven D S G K F N T B A R L V -> lchTyped V A S G K F N (lciFree N)"
			`(iand (iand ,(typed g-a (g-of 'scope) (g-of 'g) (g-of 'k) (g-of 'f) g-free) ,(g-of 'n)) ,(fst (fst 'anr))))
		(define (typed-behind r l s free a)
			(typed r (mp* 'sx_isList_Cons `(Lsyl sx_isList_el ,l) s) '(La1i sx_isNat_Z) (nat-ty 1) (nat-ty 2) (mp* 'nat_addTy free `(Lsyl lps_sizeTy ,a))))
		(theorem F lchKnowOf ((D S G K F N T B A R L V class)) #"lchGiven D S G K F N T B A R L V -> lchKnow D S G K F N T B R L (lchFrom A N) V"
			`(iand (iand ,g-typed (iand ,(typed-behind g-r (fst (snd 'anl)) (g-of 'scope) g-free g-a) (Lsyl lchCodeTy lchTypedOf))) ,(snd (fst 'anr))))
		(define g-code '(Lsyl lchCode lchKnowOf))
		(theorem F lchValueOf ((D S G K F N T B A R L V class) (bound e set)) #"lchGiven D S G K F N T B A R L V -> E. e lcxValueOf A S G K F (lciFree N) (sx_arg1 V) (sx_arg2 V) e"
			`(Lsyl (!! lcxValueOut e) (Lsyl lchValue (iand (iand lchTypedOf ,(snd (fst (snd g-code)))) ,(fst (snd 'anr))))))
		(def F local lchBehindOf ((A R L S N H class)) wff
			(str "lcoFormsOf R (sx_Cons L S) sx_Z (" (sxb-lit 1) ") (" two-lit ") (lchFrom A N) (sx_arg1 (lchBehind R L S (lchFrom A N))) (sx_arg2 (lchBehind R L S (lchFrom A N))) H"))
		(theorem F lchBehindOut ((D S G K F N T B A R L V class) (bound h set)) #"lchGiven D S G K F N T B A R L V -> E. h lchBehindOf A R L S N h"
			`(Lsyl (!! lcoFormsOut h) (Lsyl lchBehindGood (iand (iand ,(fst (snd (fst 'lchKnowOf))) ,(snd (snd 'anr))) ,(fst (fst (snd g-code)))))))
		(theorem F lchForms ((D S G K F N T B A R L V class) (x e h set))
			#"(lchGiven D S G K F N T B A R L V /\ (lcxValueOf A S G K F (lciFree N) (sx_arg1 V) (sx_arg2 V) e /\ lchBehindOf A R L S N h)) /\ (lcyFrame L x S /\ lcoTops D S (lt_let x e h)) -> lpc_forms D S G K F N T B"
			(let* ((h (fst 'anl)) (of (λ (p) `(Lsyl ,p ,h))))
				`(Lsyl lcyForms
					(iand
						(iand (iand (Lsyl lchCode (Lsyl lchKnowOf ,h))
								(Lsyl lchRange (iand (iand (iand ,(of (g-of 'datum)) ,(of (g-of 'n))) (iand ,(of g-a) ,(of g-r))) ,(of (snd (snd 'anl))))))
							(iand (iand ,(fst 'anr) ,(snd (snd (snd 'anl)))) ,(snd (fst (snd 'anl)))))
						,(snd 'anr)))))

		# -- The name W, which is x, and the frame for the forms behind it
		(theorem F lchBoundC ((S T W V class)) #"W = V -> ((lwiWord W -> (lps_place W S sx_Z = sx_lpNone <-> ~ lpn_name W e. T)) <-> (lwiWord V -> (lps_place V S sx_Z = sx_lpNone <-> ~ lpn_name V e. T)))"
			(proof (by congr)))
		(theorem F lchBoundSet ((S T class) (w set)) #"lpn_binds S T -> lwiWord w -> (lps_place w S sx_Z = sx_lpNone <-> ~ lpn_name w e. T)" (use-all '(w1) '(w) 'lchBoundC))
		(theorem F lchBoundAt ((S T W class)) #"lpn_binds S T /\ lwiWord W -> (lps_place W S sx_Z = sx_lpNone <-> ~ lpn_name W e. T)"
			`(Lmpd anr (!! opsUse w1 (Lsyl sx_indSet anr) (mpbid (Lsyl lchBoundC anr) (Lsyl lchBoundSet ,(fst 'anl))))))
		(def F local lchNew ((W S L class)) wff #"(lwiWord W /\ (lpn_isScope S /\ lpn_isFrame L)) /\ lps_new__p W S L = sx_True")
		(theorem F lchUntaken ((W S L C class) (x set)) #"(lchNew W S L /\ x = lpn_name W) /\ lpn_binds S C -> ~ x e. lt_taken C"
			(let* ((new (fst 'anl)) (facts `(Lsyl lpn_new ,new)) (never (λ (p) `(sylc absurd ,(downs 2 p) (sylc xElL ,(downs 2 (snd 'anl)) anr)))))
				`(Lsyl inot (exp
					,(cases* '(Lsyl (bi1i (lnBothAt xSetS)) anr)
						(never `(mpbid (Lsyl lchBoundAt (iand anr ,(fst (fst new)))) ,(fst (snd facts))))
						(never (snd (fst facts))))))))
		(def F local lchBind ((L S X C class)) wff #"lpn_binds S C -> lpn_binds (sx_Cons L S) (lt_add C X)")
		(def F local lchBinds ((L S X class) (dummy c set)) wff #"A. c lchBind L S X c")
		(theorem F lchBindC ((L S X C E class)) #"C = E -> (lchBind L S X C <-> lchBind L S X E)" (proof (by congr)))
		(theorem F lchBindsAt ((L S X class) (c set)) #"lchBinds L S X -> lchBind L S X c" (use-all '(c1) '(c) 'lchBindC))
		(theorem F lchBindNameC ((L S X Y C class)) #"X = Y -> (lchBind L S X C <-> lchBind L S Y C)" (proof (by congr)))
		(theorem F lchFrameC ((L S X Y class)) #"X = Y -> (lcyFrame L X S <-> lcyFrame L Y S)" (proof (by congr)))
		(theorem F lchFreeC ((X Y class)) #"X = Y -> (lt_free X <-> lt_free Y)" (proof (by congr)))
		(def F local lchNamed ((W S L X class)) wff #"((lchNew W S L /\ X = lpn_name W) /\ lt_free X) /\ (lcyFrame (sx_Cons W sx_Nil) X S /\ lchBinds (sx_Cons W sx_Nil) S X)")
		(theorem F lchNameOf ((W S L class) (x set)) #"lchNew W S L /\ x = lpn_name W -> lchNamed W S L x"
			(let ((one (λ (names) `(Lsyl (! lpn_one W S ,names m1 z1) (iand ,(fst (fst 'anl)) ,(fst (snd (fst 'anl))))))))
				`(iand (iand Lid (mpbird (Lsyl lchFreeC anr) ,(fst (fst '(Lsyl lpn_new anl)))))
					(iand (mpbird (Lsyl lchFrameC anr) (iand ,(fst (fst (one 'mz))) ,(snd (one 'mz))))
						(!! iald c1 (mpbird (Lsyl lchBindNameC anr) ,(snd (fst (one 'c1)))))))))

		# -- The datum of a definition, which begins no group
		(def F local lchOf ((H W E R class)) class #"sx_ldPair (lclOf H (sx_ldSym W) E) R")
		(def F local lchParts ((H W E R class)) wff #"(sx_isLDatum H /\ (lwiWord W /\ sx_isLDatum E)) /\ sx_isLDatum R")
		(define (sym-ty p) (mp* 'sx_isLDatum_ldSym p))
		(define parts-3 `(iand ,(fst 'anl) (iand ,(sym-ty (fst (snd 'anl))) ,(snd (snd 'anl)))))
		(theorem F lchParts3 ((H W E R class)) #"lchParts H W E R -> lclParts3 H (sx_ldSym W) E" parts-3)
		(define (form-ty p) (mp* 'sx_isLDatum_ldPair (fst p) (mp* 'sx_isLDatum_ldPair (fst (snd p)) (mp* 'sx_isLDatum_ldPair (snd (snd p)) nil-datum))))
		(theorem F lchTailC ((A B C class)) #"B = C -> lm_pair A B = lm_pair A C" '(Lmpd Lid (Lmpd (La1i mEqId) (La1i lpnPairC))))
		(def F local lchDefines ((H E class)) wff #"lps_define__p H = sx_True /\ ~ lps_lambda__p E = sx_True")
		(theorem F lchDatum ((H W E R X class))
			#"(lchParts H W E R /\ lps_define__p H = sx_True) /\ X = lpn_name W -> lpd_datum (lchOf H W E R) = lm_pair (lt_l3 lt_define X (lpd_datum E)) (lpd_datum R)"
			(let* ((parts `(Lsyl lchParts3 ,(fst 'anl))) (h (fst parts)))
				(tr (mp* 'lpd_datumPair (form-ty parts) (snd (fst 'anl)))
					(mp* 'lpnPairC
						(tr `(Lsyl lclShape (iand ,parts (mpbid ,(fst `(Lsyl lpn_defines ,h)) ,(snd 'anl))))
							(mp* 'lchTailC (mp* 'lpnPairC (tr `(Lsyl lpd_datumSym ,(fst (snd (fst (fst 'anl))))) (sym 'anr)) refl)))
						refl))))
		(define no-start #"w = lm_pair (lt_l3 lt_define n a) d /\ ~ lt_isLambda a -> ~ loStarts w")
		(theorem F lchStartsOut ((G class) (bound t x b e set)) #"loStarts G -> E. t E. x E. b E. e (G = lm_pair t e /\ (t = lt_l3 lt_define x b /\ lt_isLambda b))" 'Lid)
		(theorem F lchSameValue ((n a d w t x b e set)) #"w = lm_pair (lt_l3 lt_define n a) d /\ (w = lm_pair t e /\ (t = lt_l3 lt_define x b /\ lt_isLambda b)) -> lt_isLambda a"
			(proof (by decide lt_isLambda (same lctLambdaC))))
		(theorem F lchNoStart ((n a d w set)) no-start
			`(mtd anr (exp ,(open '(Lsyl (!! lchStartsOut t1 x1 b1 e1) anr) (list '(t1 x1 b1 e1) `(Lsyl lchSameValue (iand ,(down '(Lsyl anl anl)) anr)))))))
		(define F (fold (over-classes '()) F (list (list 'lchNoStart '(n a d w) no-start))))
		(theorem F lchDefNoStart ((H W E R class)) #"lchParts H W E R /\ lchDefines H E -> ~ loStarts (lpd_datum (lchOf H W E R))"
			`(Lsyl (lchNoStartAt ,name-set sxd_trSet sxd_trSet sxd_trSet)
				(iand (Lsyl lchDatum (iand (iand anl ,(fst 'anr)) ,refl)) (mpbid (Lsyl noteq ,(snd `(Lsyl lpn_defines ,(snd (snd (fst 'anl)))))) ,(snd 'anr)))))
		(theorem F lchDefTops ((H W E R S L class) (e h x set))
			#"((lchParts H W E R /\ lchDefines H E) /\ lchNamed W S L x) /\ (lcoMeans E S e /\ lcoTops R (sx_Cons (sx_Cons W sx_Nil) S) h) -> lcoTops (lchOf H W E R) S (lt_let x e h)"
			(let* ((known (fst 'anl)) (named (snd 'anl)) (def (snd known)) (new (fst (fst named))))
				`(!! iald c1 (exp
					(Lsyl (lctDefAt xSetS xSetS sxd_trSet sxd_trSet xSetS xSetS sxd_trSet)
						(iand
							(iand
								(iand (iand ,(down (snd (fst named))) (Lsyl lchUntaken (iand ,(down new) anr)))
									(iand (Lmpd anr (Lsyl lcoMeansSet ,(fst (snd 'anl)))) (mpbid (Lsyl noteq ,(snd `(Lsyl lpn_defines ,(snd (snd (fst (fst (down known)))))))) ,(snd (down def)))))
								(Lsyl lchDatum (iand (iand ,(fst (down known)) ,(fst (down def))) ,(snd (down new)))))
							(Lsyl (lcoTopsAt (lnAddSet xSetS xSetS)) (iand ,(snd (snd 'anl)) (Lmpd anr (Lsyl lchBindsAt ,(snd (snd (down named)))))))))))))

		# -- The case, for each environment G and the names from F on
		(theorem F lchDefNums ((H X E R Y Z class))
			#"((pNat H /\ pNat X) /\ (pNat E /\ pNat R)) /\ (Z = pAdd u2 (pAdd H (pAdd u2 (pAdd X (pAdd u2 (pAdd E u1))))) /\ Y = pAdd u2 (pAdd Z R)) -> ~ paLT Y (pAdd u2 (pAdd E R))"
			(proof (by lia :cert ((1 -1) (0 -1)))))
		(theorem F lchDefSize ((H X E R class)) #"lclParts3 H X E /\ sx_isLDatum R -> ~ paLT (natv (lps_size (sx_ldPair (lclOf H X E) R))) (pAdd u2 (pAdd (natv (lps_size E)) (natv (lps_size R))))"
			`(Lsyl lchDefNums
				(iand (iand (iand ,(size (fst 'anl)) ,(size (fst (snd 'anl)))) (iand ,(size (snd (snd 'anl))) ,(size 'anr)))
					(iand (Lsyl lclSize anl) (Lsyl ljPair (iand ,(form-ty 'anl) anr))))))
		(def F local lchDefKnow ((H W E R S G K F N class)) wff
			#"((lpcTyped (lchOf H W E R) S G K F N /\ lchParts H W E R) /\ (lchDefines H E /\ lps_new__p W S sx_Nil = sx_True)) /\ (lpc_good E /\ lpc_good R)")
		(define d-typed (fst (fst 'anl)))
		(define d-parts (snd (fst 'anl)))
		(define d-word (fst (snd (fst d-parts))))
		(define d-e (snd (snd (fst d-parts))))
		(define d-r (snd d-parts))
		(define d-frame (mp* 'sx_isList_Cons `(Lsyl sx_isList_el ,d-word) nil))
		(define d-new `(iand (iand ,d-word (iand ,(field 'scope d-typed) ,nil)) ,(snd (snd 'anl))))
		(theorem F lchDefBy ((H W E R S G K F N T B V class))
			#"lchDefKnow H W E R S G K F N /\ (lchWays V E S G K F N (lciFree N) /\ lps_closure G F N lcyOne (lchBehind R (sx_Cons W sx_Nil) S (lchFrom E N)) V = sx_lCode T B) -> lpc_forms (lchOf H W E R) S G K F N T B"
			(let* ((of (λ (p) `(Lsyl ,p anl)))
					(given `(iand
								(iand (iand ,(of d-typed) (iand ,(of d-e) ,(of d-r))) (iand ,(of d-frame) (Lsyl lchDefSize (iand (Lsyl lchParts3 ,(of d-parts)) ,(of d-r)))))
								(iand anr ,(of 'anr)))))
				`(!! opsUse x1 (La1i ,name-set)
					,(open `(Lsyl (!! lchValueOf e1) ,(down given))
						(list '(e1)
							(open `(Lsyl (!! lchBehindOut h1) ,(downs 2 given))
								(list '(h1)
									(let* ((h (fst (up 2))) (know (fst h)) (value (at 2 1)) (named `(Lsyl lchNameOf (iand (Lsyl ,d-new ,know) ,(snd (up 2))))))
										`(Lsyl lchForms
											(iand (iand (Lsyl ,given ,h) (iand ,value anr))
												(iand ,(fst (snd named))
													(Lsyl lchDefTops
														(iand (iand (iand (Lsyl ,d-parts ,know) (Lsyl ,(fst (snd 'anl)) ,know)) ,named)
															(iand ,(fst value) ,(fst 'anr)))))))))))))))
		(theorem F lchBool ((A class)) #"sx_isLDatum A -> lps_simple__p A = sx_True \/ lps_simple__p A = sx_False" '(Lsyl sx_isBoolInv lps_simple__pTy))
		(def F local lchCased ((M I H W E R S G K F N C class)) wff
			#"lps_way M (lclOf H (sx_ldSym W) E) = sx_lyDefine I /\ lps_code M (lchOf H W E R) S G K F N = C")
		# what the code is by the equation NAME, for the mode with the set MODE and 1 kind of the value
		(define (eq-of name mode)
			(let* ((at (λ (p) `(Lsyl ,p (Lsyl anl anl)))) (set (λ (p) (is-set (at p)))))
				(tr (sym (apply mp* (append (list name `(La1i ,mode)) (map set (list (fst (fst d-parts)) d-word d-e d-r))
										(map (λ (x) (set (field x d-typed))) '(scope g k f n))
										(list `(Lsyl sx_isLDatumSized ,(at (field 'datum d-typed))) (fst (snd 'anl)) (at (snd (snd 'anl))) 'anr))))
					(snd (snd 'anl)))))
		(define mode-out '(ax_mp sx_False_set sx_lmForms_set))
		(define mode-in '(ax_mp sx_True_set sx_lmForms_set))
		(theorem F lchDef ((H W E R S G K F N T B class))
			#"lchDefKnow H W E R S G K F N /\ lchCased (sx_lmForms sx_False) sx_False H W E R S G K F N (sx_lCode T B) -> lpc_forms (lchOf H W E R) S G K F N T B"
			(let ((by (λ (name way) `(Lsyl lchDefBy (iand ,(fst 'anl) (iand (,way (iand anr ,refl)) ,(eq-of name mode-out)))))))
				(cases* `(Lsyl lchBool (Lsyl ,d-e anl)) (by 'lpq_defineOp 'orld) (by 'lpq_defineThen 'orrd))))

		# -- Forms that do not go on with a lambda, behind a group that is open: it gets no other lambda, F is its environment
		(theorem F lchLater ((D S class) (e set)) #"lcoTops D S e -> lcoLaters S lm_nil (lpd_datum D) mz e"
			`(!! iald c1 (exp (iand (La1i (ax_mp mEqId (lpmNoneAt xSetS ,(tset '(0 . 0))))) (Lmpd anr (Lsyl lcoTopsSet anl))))))
		(theorem F lchHasNone ((U D N Z class) (bound m set)) #"lcoHas U sx_Nil D N sx_Nil mz Z"
			`(!! ax_gen m (La1i (ax_mp (!! lckGroupNil w1 j1 i1 m1 c1) (bi2i (ax_mp lpd_lamsNil lcuGroupC))))))
		(theorem F lchJoinAll ((D S K F N V B class) (e set) (bound z set)) #"lcoAll D S F K (nat_inc F) N V B e -> lcoJoinAll sx_Nil D S K F N sx_Nil V B mz e"
			`(!! iald z
				,(open '(Lsyl lcoAllSet Lid)
					(list '(u1) `(Lsyl (lcoJoinDoesIn xSetS) (iand (iand ,(fst 'anr) (La1i (!! lchHasNone m1))) ,(snd 'anr)))))))
		(theorem F lchNoKeysOf ((bound b w set)) #"lpn_keys sx_Nil mz /\ A. b (b ec. lt_names mz -> E. w (sx_isList sxt_Nat w /\ b = lpn_name w))"
			'(iani (!! lckKeysNil w) (!! ax_gen b (Lsyl (ax_mp (lnNames0 xSetS) absurd) sx_elOf))))
		(theorem F lchNoKeys ((bound b w set)) #"lpc_keys sx_Nil mz" '(ax_mp (!! lchNoKeysOf b w) Lid))
		(theorem F lchJoined ((D S K F N V B class)) #"~ loStarts (lpd_datum D) /\ lpc_forms D S F K (nat_inc F) N V B -> lpc_joined sx_Nil D S K F N sx_Nil V B"
			(open '(Lsyl (!! lcoFormsOut e1) anr)
				(list '(e1)
					`(Lsyl (lcoJoinIn ,(tset '(0 . 0)) sxd_trSet (xSetN pZeroNat) xSetS)
						(iand
							(iand (iand (Lsyl (lctNoneAt sxd_trSet) ,(fst 'anl)) (La1i (!! lchNoKeys b1 w1))) (Lsyl lchLater ,(fst 'anr)))
							(Lsyl (!! lchJoinAll z1) ,(snd 'anr)))))))
		(def F local lchNoLams () class #"sx_lLams sx_Nil sx_Nil")
		(theorem F lchInC ((H D S G K F N T B A C class)) #"T = A /\ B = C -> (lpc_formsIn H D S G K F N T B <-> lpc_formsIn H D S G K F N A C)" (proof (by congr)))
		(theorem F lchOpen ((D S G K F N T B C class))
			(str #"((lpcTyped D S G K F N /\ ~ loStarts (lpd_datum D)) /\ (sx_isLCode C /\ lps_group G F lchNoLams C = sx_lCode T B)) /\ "
				#"(lcyIsCode C -> lpc_forms D S F K (nat_inc F) N (sx_arg1 C) (sx_arg2 C)) -> lpc_formsIn sx_Nil D S G K F N T B")
			(let* ((split `(Lsyl lpvGroup ,(snd (snd 'anl)))) (code `(Lsyl lpvCode (iand ,(fst (snd 'anl)) ,(snd (fst split))))))
				`(mpbird
					(Lsyl lchInC (iand
						,(tr (fst (snd split)) (mp* 'sx_ltLet_eq refl (mp* 'sx_loRec_eq '(La1i sx_arg1Node) refl) refl))
						,(tr (snd (snd split)) (tr (mp* 'list_appendEq '(La1i sx_arg2Node) refl) `(Lsyl abs_appNilT ,(is-set (snd (snd code))))))))
					(Lsyl lcoInIn (iand (iand (La1i sx_Nil_set) ,(is-set (fst (snd code))))
						(iand ,refl (Lsyl lchJoined (iand ,(snd (fst 'anl)) (Lmpd ,code anr)))))))))
		(theorem F lchDefEnv ((H W E R S G K F N class)) #"lchDefKnow H W E R S G K F N -> lchDefKnow H W E R S F K (nat_inc F) N"
			`(iand (iand (iand ,(typed (field 'datum d-typed) (field 'scope d-typed) (field 'f d-typed) (field 'k d-typed) `(Lsyl nat_incTy ,(field 'f d-typed)) (field 'n d-typed)) ,d-parts) ,(snd 'anl)) anr))
		(def F local lchInCode ((W E R S F N V class)) class #"lps_closure F (nat_inc F) N lcyOne (lchBehind R (sx_Cons W sx_Nil) S (lchFrom E N)) V")
		(theorem F lchInCodeTy ((H W E R S G K F N V class)) #"lchDefKnow H W E R S G K F N /\ lchWays V E S F K (nat_inc F) N (lciFree N) -> sx_isLCode (lchInCode W E R S F N V)"
			(let* ((of (λ (p) `(Lsyl ,p (Lsyl lchDefEnv anl)))) (get (λ (x) (of (field x d-typed)))) (free `(Lsyl lciFreeTy ,(get 'n)))
					(behind `(Lsyl ,(typed-behind d-r d-frame (field 'scope d-typed) `(Lsyl lciFreeTy ,(field 'n d-typed)) d-e) (Lsyl lchDefEnv anl))))
				(mp* 'lps_closureTy (get 'g) (get 'f) (get 'n) '(La1i lcyOneTy)
					(apply mp* (ilist 'lps_codeTy '(La1i (ax_mp sx_isBool_False sx_isLMode_lmForms)) (map (λ (x) (field x behind)) '(datum scope g k f n))))
					`(Lsyl lchCodeTy (iand (iand ,(typed (of d-e) (get 'scope) (get 'g) (get 'k) (get 'f) free) ,(get 'n)) anr)))))
		(theorem F lchDefIn ((H W E R S G K F N T B class))
			#"lchDefKnow H W E R S G K F N /\ lchCased (sx_lmForms sx_True) sx_True H W E R S G K F N (sx_lCode T B) -> lpc_formsIn sx_Nil (lchOf H W E R) S G K F N T B"
			(let ((by
						(λ (name way)
							(let ((ways `(,way (iand anr ,refl))))
								`(Lsyl lchOpen
									(iand
										(iand
											(iand (Lsyl ,d-typed (Lsyl anl anl)) (Lsyl lchDefNoStart (iand (Lsyl ,d-parts (Lsyl anl anl)) (Lsyl ,(fst (snd 'anl)) (Lsyl anl anl)))))
											(iand (Lsyl lchInCodeTy (iand ,(fst 'anl) ,ways)) ,(eq-of name mode-in)))
										(exp (Lsyl lchDefBy (iand (Lsyl lchDefEnv ,(down (fst 'anl))) (iand ,(down ways) ,(fst 'anr)))))))))))
				(cases* `(Lsyl lchBool (Lsyl ,d-e anl)) (by 'lpq_defineInOp 'orld) (by 'lpq_defineInThen 'orrd))))))
