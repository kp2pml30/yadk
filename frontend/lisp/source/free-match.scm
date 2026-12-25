# The simulation: from related states the machine's own steps lead to related states, unless a suspension has to be evaluated first
(define-library (frontend lisp source free-match)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) add-theorem add-lifted fine show takes makes)
		(only (frontend lisp source free-relation) same add-related)
		(prefix (only (frontend lisp source free-stops) F) frontend/lisp/source/free-stops:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-match"))
		(import-unit F frontend/lisp/source/free-stops:F)
		(define (same-on a b) `(Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,a ,b))))

		# -- What the tables of names give is related: each has 1 value for a name
		(theorem F lfwHas ((g h x a b set)) (str "(" (same 1 'g 'h) " /\\ pr x a e. g) /\\ pr x b e. h -> " (same 0 'a 'b))
			(open '(Lsyl lfrLookup anl)
				(list '(c)
					`(mpbid ,(same-on refl `(Lsyl lcOneOf (iand (Lsyl lfrRight1 (Lsyl lfrRightAll ,(fst (fst (up 1))))) (iand ,(fst 'anr) ,(snd (up 1)))))) ,(snd 'anr)))))
		(theorem F lfwBound ((q a b r g k h j set))
			(str "(lm_binds q a (lm_recEnv r g) h /\\ (" (fine 2 'r) " /\\ (" (same 0 'a 'b) " /\\ " (same 1 'g 'k) "))) /\\ lm_binds q b (lm_recEnv r k) j -> " (same 1 'h 'j))
			(open '(Lsyl lfrBindsRec anl)
				(list '(j1) `(mpbid ,(same-on refl `(Lsyl lm_bindsOnce (iand ,(fst 'anr) ,(snd (up 1))))) ,(snd 'anr)))))

		# -- The same by the kinds of steps. A test on a suspension is early
		(define F (add-theorem F 'lfwEarlyIf '((s e g b c h n set)) #"mz = mz /\ s = lm_rt (lm_one (lf_sus e g)) (pr (lm_kIf b c h) n) -> lfcTests s" '(:steps (by decide))))
		(theorem F lfwEarlySeq ((s e g b h n set)) #"mz = mz /\ s = lm_rt (lm_one (lf_sus e g)) (pr (lm_kSeq b h) n) -> lfcTests s"
			`(!! xPut e1 (! xSetS e) (!! xPut g1 (! xSetS g) (!! xPut k1 ,(tset '((5 b . h) . n))
				(iand
					,(tr (snd (up 3)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 3 1)) ,(sym (at 3 2)))) ,refl)) ,(sym (at 3 3)))))
					(!! xPut b1 (! xSetS b) (!! xPut c1 ,(num-set 0) (!! xPut h1 (! xSetS h) (!! xPut n1 (! xSetS n)
						(orrd ,(tr (at 7 3) `(sylc xPairEq (sylc xPairEq ,refl (sylc xPairEq ,(sym (at 7 4)) ,(sym (at 7 6)))) ,(sym (at 7 7))))))))))))))
		(def F local lfwSus ((Y class) (dummy e g set)) wff #"E. e E. g Y = lf_sus e g")
		(define rules '(lfrGives lfrStops (same lfrGivesC lfrStopsC lfrIsRecC lfPlainC)))
		# what the atom X stands for is X, and only X or a suspension stands for it
		(define (add-from u name by ns a b like)
			(let ((from (string->symbol (str name "From"))) (id (λ (x) x)))
				(add-lifted
					(add-theorem
						(add-theorem u from (list (append ns '(y x1 j1 set)) '(bound z1 set))
							(str "(A. z1 (z1 es. j1 -> z1 ec. sxuOf lfrRule) /\\ lfrStep j1 x1) /\\ x1 = pr mz (pr " (show a) " " (show b) ") -> " (like id)) `(:steps (by decide ,@rules)))
						name (list (append ns '(y set))) (str (same 0 a b) " -> " (like id))
						`(!! sxuInv x1 j1 z1 lfrMono (Lsyl (!! ,from z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfrStepAt) ,(snd 'anl))) anr))))
					by name (append ns '(y)) (λ (on) (same 0 (on a) (on b))) like)))
		(define atoms
			'(("False" () lm_false) ("True" () lp_true) ("Values" () lm_values) ("Cwv" () lm_cwv) ("Apply" () lm_apply) ("Sym" (n) (lp_sym n)) ("Nat" (n) (lp_nat n)) ("Neg" (n) (lp_neg n))
				("Bytes" (n) (lp_bytes n))))
		(define (each s) (map (λ (a) (string->symbol (str s (car a)))) atoms))
		(define F
			(fold
				(λ (u a)
					(lets ((name (λ (s) (string->symbol (str s (car a))))) (ns (cadr a)) (x (caddr a)) (is (λ (on) (str (on 'y) " = " (show (on x))))))
						(add-from
							(add-from u (name "lfwOf") (name "lfwBy") ns x 'y is)
							(name "lfwTo") (name "lfwFrom") ns 'y x (λ (on) (str (is on) " \\/ lfwSus " (on 'y))))))
				F (append atoms '(("Null" () lm_nil)))))
		(define F (add-lifted F 'lfwMkFine 'lfrFine0 '(x) (λ (on) (fine 0 (on 'x))) (λ (on) (same 0 (on 'x) (on 'x)))))
		(define F
			(fold
				(λ (u step)
					(add-related u (string->symbol (str "lfw" (car step))) '((s z t w set))
						(str "(" (same 6 's 'z) " /\\ " (cadr step) " s t) /\\ " (cadr step) " z w -> " (same 6 't 'w) " \\/ lfcTests s")
						'lm_binds 'lm_isList (append '(through lfwHas lfwBound lfwFromFalse) (each "lfwBy") takes) (append '(back lfwMkFine lfrInRec lfRecEnvSet lfRecEnvFine lfwEarlyIf lfwEarlySeq) makes) '(same lfrBindsC lfcListC)))
				F '(("Ev" "lm_evStep") ("Rt" "lm_rtStep") ("Ap" "lm_apStep") ("Act" "lfcActs"))))

		# -- What the primitives ask of a value holds of related ones alike, but for a suspension
		(define F
			(fold
				(λ (u a) (add-from u (string->symbol (str "lfwTo" (car a))) (string->symbol (str "lfwFrom" (car a))) (cadr a) 'y (caddr a) (λ (on) (str (cadddr a) " " (on 'y) " \\/ lfwSus " (on 'y)))))
				F '(("Pair" (a b) (lm_pair a b) "rwIsPair") ("Typed" (a b) (lp_typed a b) "rwIsTyped") ("Clo" (a) (pr (Tb1 u1) a) "lp_isProc") ("Prim" (a) (lm_prim a) "lp_isProc")
					("Built" (a) (pr (Tb1 u2) a) "lp_isProc"))))
		(define F (add-from F 'lfwOfClo 'lfwByClo '(a) '(pr (Tb1 u1) a) 'y (λ (on) (str "lp_isProc " (on 'y)))))
		(define F (add-from F 'lfwOfBuilt 'lfwByBuilt '(a) '(pr (Tb1 u2) a) 'y (λ (on) (str "lp_isProc " (on 'y)))))
		(def F local lfwInt ((X class) (dummy n set)) wff #"E. n (X = lp_nat n \/ X = lp_neg n)")
		(define F (add-theorem F 'lfwIntIs '((x set)) #"lp_isInt x -> lfwInt x" '(:steps (by decide pNat finiteNat))))
		(theorem F lfwIsIntC ((A B class)) #"A = B -> (lp_isInt A <-> lp_isInt B)" (proof (by congr)))
		(theorem F lfwSmallC ((A B class)) #"A = B -> (lp_small A <-> lp_small B)" (proof (by congr)))
		(define froms (append '(lfwFromPair lfwFromTyped lfwFromClo lfwFromPrim lfwFromBuilt) (each "lfwFrom")))
		# such a value is kept as it is
		(define F (add-related F 'lfwIntOne '((x y set)) (str (same 0 'x 'y) " /\\ lp_isInt x -> y = x") 'lp_isInt (cons 'through (cons 'lfwIntIs (each "lfwBy")))))
		(define F (add-related F 'lfwIntBack '((x y set)) (str (same 0 'x 'y) " /\\ lp_isInt y -> x = y \\/ lfwSus x") 'lp_isInt (append '(through lfwIntIs) (each "lfwFrom"))))
		(define F (add-related F 'lfwSmallOne '((x y set)) (str (same 0 'x 'y) " /\\ lp_small x -> y = x") (cons 'through (each "lfwBy"))))
		(define F (add-related F 'lfwSmallBack '((x y set)) (str (same 0 'x 'y) " /\\ lp_small y -> x = y \\/ lfwSus x") (append '(through lfwFromNull) (each "lfwFrom"))))
		(define F
			(fold
				(λ (u p)
					(let ((n (λ (s) (string->symbol (str s (cadr p))))) (p (car p)))
						(add-related
							(add-related u (n "lfwKeep") '((x y set)) (str (same 0 'x 'y) " /\\ " p " x -> " p " y") (append '(through lfwByClo lfwByBuilt lfrByPrim) (each "lfwBy")))
							(n "lfwBack") '((x y set)) (str (same 0 'x 'y) " /\\ " p " y -> " p " x \\/ lfwSus x") (cons 'through froms))))
				F '(("rwIsPair" "Pairs") ("rwIsSymbol" "Symbols") ("rwIsBytes" "Octets") ("rwIsTyped" "Typeds") ("lp_isProc" "Procs"))))
		(define F (add-related F 'lfwKeepInts '((x y set)) (str (same 0 'x 'y) " /\\ lp_isInt x -> lp_isInt y") 'lp_isInt '(through lfwIntOne) '(same lfwIsIntC)))
		(define F (add-related F 'lfwBackInts '((x y set)) (str (same 0 'x 'y) " /\\ lp_isInt y -> lp_isInt x \\/ lfwSus x") 'lp_isInt '(through lfwIntBack) '(same lfwIsIntC)))

		# A list of octets has no suspension in it, so what it stands for is the list itself
		(def F local lfwAlone ((T class) (dummy l m s set)) wff (str "A. l A. s A. m (T = pr l s -> sxrSeq s /\\ (" (same 0 'l 'm) " -> m = l))"))
		(def F local lfwAlones ((dummy t set)) class #"{t | lfwAlone t}")
		(theorem F lfwAloneC ((T S class)) #"T = S -> (lfwAlone T <-> lfwAlone S)" (proof (by congr)))
		(theorem F lfwAloneAt ((T class)) #"T e. lfwAlones -> lfwAlone T" '(!! sx_abE t v lfwAloneC))
		(theorem F lfwAloneIn ((y set)) #"lfwAlone y -> y ec. lfwAlones" '(bi2i (ax_mp mEqId (!! indBeta t lfwAloneC))))
		(define (alone-of m body)
			(inst '(l1 s1 m1) (list 'l 's m) '(Lsyl lfwAloneAt anl)
				(λ (p) (body `(Lmpd (sylc xPairEq ,(sym (at 3 1)) ,(sym (at 3 2))) ,p)))))
		(theorem F lfwAloneUse ((l s m set)) (str "pr l s e. lfwAlones /\\ " (same 0 'l 'm) " -> m = l")
			(alone-of 'm (λ (p) (tr (sym (at 3 3)) (tr `(Lmpd (mpbird ,(same-on (at 3 1) (at 3 3)) ,(snd (up 3))) ,(snd p)) (at 3 1))))))
		(theorem F lfwAloneSeqAnd ((l s set)) #"pr l s e. lfwAlones /\ mz = mz -> sxrSeq s"
			(alone-of 'l (λ (p) `(mpbid (Lsyl sxrSeqC ,(at 3 2)) ,(fst p)))))
		(theorem F lfwAloneSeq ((l s set)) #"pr l s e. lfwAlones -> sxrSeq s" '(Lsyl lfwAloneSeqAnd (iand Lid (La1i mEqId))))
		(define F
			(add-related F 'lfwAloneStep '((i y l s m set) (bound z set))
				(str "((A. z (z es. i -> z ec. lfwAlones) /\\ loNamed i y) /\\ y = pr l s) /\\ " (same 0 'l 'm) " -> m = l")
				'sxrSeq (append '(through lfwAloneUse) (each "lfwBy"))))
		(theorem F lfwAloneAll ((X class)) #"sx_ind lp_octetsRule X -> X e. lfwAlones"
			(let ((named `(Lsyl (!! loName l2 s2 (Lsyl lfwAloneSeq (sylc (!! sxuSub z) anl anr))) (iand ,(fst 'anl) (Lsyl (bi1i loOctAt) ,(snd 'anl))))))
				`(!! sx_indInd2 i y z (exp (Lsyl lfwAloneIn (!! iald l (!! iald s (!! iald m (exp
					(iand (Lsyl loOrSeq (Lsyl loSeqsStep (iand ,named anr)))
						(exp (Lsyl (!! lfwAloneStep z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl ,named anl)) ,(snd 'anl)) anr)))))))))))))
		(theorem F lfwAloneOf ((l s m set)) (str (same 0 'l 'm) " /\\ lp_octets l s -> m = l") '(Lsyl lfwAloneUse (iand (Lsyl lfwAloneAll anr) anl)))

		# -- The rows of the primitives for related arguments
		(theorem F lfwOctetsC ((A B S class)) #"A = B -> (lp_octets A S <-> lp_octets B S)" (proof (by congr)))
		(define F
			(add-related F 'lfwUnaryRow '((n x y v w set))
				(str "(" (same 0 'x 'y) " /\\ rwUnary n x v) /\\ rwUnary n y w -> " (same 0 'v 'w) " \\/ lfwSus x")
				'rwIsPair 'rwIsSymbol 'rwIsBytes 'rwIsTyped 'lp_isInt 'lp_isProc 'lp_octets 'bytes_seq
				(append '(through lfwAloneOf rwOctets rwLength lfwFromNull) (append (each "lfwBy") (append (each "lfwFrom")
					(foldr append '() (map (λ (s) (map (λ (k) (string->symbol (str s k))) '("Pairs" "Symbols" "Octets" "Typeds" "Procs" "Ints"))) '("lfwKeep" "lfwBack"))))))
				'(back lfwMkFine) '(same lfwOctetsC)))
	))
