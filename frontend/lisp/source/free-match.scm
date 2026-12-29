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

		(define (never p) `(sylc absurd (La1i ,(ne 0 1)) ,p))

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
				F (append atoms '(("Null" () lm_nil) ("File" (n) (lp_file n))))))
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
		(define F
			(add-related F 'lfwBinaryRow '((n x y a b v w set))
				(str "((" (same 0 'x 'y) " /\\ " (same 0 'a 'b) ") /\\ lp_binary n x a v) /\\ lp_binary n y b w -> " (same 0 'v 'w) " \\/ (lfwSus x \\/ lfwSus a)")
				'lp_small 'x_seq 'bytes_at 'rwByteTwo
				(append '(through lfwSmallOne lfwSmallBack)(append (each "lfwBy") (each "lfwFrom"))) '(back lfwMkFine) '(same lfwSmallC)))
		(define F
			(add-related F 'lfwMakerRow '((n x y a b v w set))
				(str "(((" (same 0 'x 'y) " /\\ " (same 0 'a 'b) ") /\\ lp_binary n x a v) /\\ lp_binary n y b w) /\\ (n = lp_cons \\/ n = lp_type) -> " (same 0 'v 'w))
				'lp_small 'x_seq 'bytes_at 'lp_says (cons 'through (each "lfwBy")) '(back lfwMkFine)))
		(theorem F lfwDiffC ((Z A B C D class)) #"A = C /\ B = D -> (lp_diff Z A B <-> lp_diff Z C D)" (proof (by congr)))
		(define (add-int u name binders stmt a b)
			(add-theorem u name binders stmt
				`(!! opsUse a1 (La1i ,a) (!! opsUse b1 (La1i ,b) ,(ex '(a1 b1) `(mpbird (Lsyl lfwDiffC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))))
		(define F (add-int F 'lfwDiffInt '((z a b set)) #"lp_diff z a b -> lp_isInt z" '(! xSetS a) '(! xSetS b)))
		(define F (add-int F 'lfwDiffOver '((z a set)) #"lp_diff z a mz -> lp_isInt z" '(! xSetS a) (num-set 0)))
		(define F (add-int F 'lfwDiffUnder '((z b set)) #"lp_diff z mz b -> lp_isInt z" (num-set 0) '(! xSetS b)))
		(define F
			(add-theorem F 'lfwArithInts '((n x a v set)) #"lp_arith n x a v -> lp_isInt x /\ lp_isInt a"
				'(:steps (by decide lp_diff lp_isInt lp_says paLT (through lfwDiffInt lfwDiffOver lfwDiffUnder)))))
		(theorem F lfwArithC ((N X A Y B V class)) #"X = Y /\ A = B -> (lp_arith N X A V <-> lp_arith N Y B V)" (proof (by congr)))
		(theorem F lfwFineIs ((v w set)) (str (fine 0 'v) " /\\ v = w -> " (same 0 'v 'w)) `(mpbid ,(same-on refl 'anr) (Lsyl lfrFine0 anl)))
		(theorem F lfwBitsInts ((n x a v set)) #"lp_bits n x a v -> lp_isInt x /\ lp_isInt a" '(Lsyl anl lp_bitsInts))
		(theorem F lfwBitsC ((N X A Y B V class)) #"X = Y /\ A = B -> (lp_bits N X A V <-> lp_bits N Y B V)" (proof (by congr)))
		(define (row-of ints-of fine-of once cong)
			(let ((ints `(Lsyl ,ints-of ,(snd 'anl))))
				`(Lsyl lfwFineIs (iand (Lsyl ,fine-of ,(snd 'anl))
					(Lsyl ,once (iand ,(snd 'anl)
						(mpbid (Lsyl ,cong (iand (Lsyl lfwIntOne (iand ,(fst (fst 'anl)) ,(fst ints))) (Lsyl lfwIntOne (iand ,(snd (fst 'anl)) ,(snd ints))))) anr)))))))
		(define (row-text op) (str "((" (same 0 'x 'y) " /\\ " (same 0 'a 'b) ") /\\ " op " n x a v) /\\ " op " n y b w -> " (same 0 'v 'w)))
		(theorem F lfwArithRow ((n x y a b v w set)) (row-text "lp_arith") (row-of 'lfwArithInts 'klArith 'rwArithFun 'lfwArithC))
		(theorem F lfwBitsRow ((n x y a b v w set)) (row-text "lp_bits") (row-of 'lfwBitsInts 'klBits 'lp_bitsOnce 'lfwBitsC))

		# -- A suspension among the arguments is there for `lf_holds`
		(define F (add-theorem F 'lfwPutHere '((s v l y i set)) #"mz = mz /\ y = lf_put s v (lm_pair s l) (lm_pair v l) -> lfePut i y" '(:steps (by decide))))
		(theorem F lfwInHead ((s v l set)) #"lf_inList s v (lm_pair s l) (lm_pair v l)"
			`(ax_mp mEqId (sylc (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i lfePutAt) lfwPutHere)))) Lid (La1i ,(tset '((s . v) . ((2 s . l) . (2 v . l))))))))
		(define F
			(add-theorem F 'lfwPutThere '((s v a l m x z w y i set))
				#"((((((lf_inList s v l m /\ x = lf_put s v l m) /\ z = lf_put s v l m) /\ w = lf_put s v l m) /\ y = lf_put s v (lm_pair a l) (lm_pair a m)) /\ x es. i) /\ z es. i) /\ w es. i -> lfePut i y"
				'(:steps (by decide lf_inList))))
		(theorem F lfwInTail ((s v a l m set)) #"lf_inList s v l m -> lf_inList s v (lm_pair a l) (lm_pair a m)"
			`(!! lfrCloseAny x z w y i ,(tset '((s . v) . ((2 a . l) . (2 a . m)))) (iand Lid (iand Lid Lid)) (Lsyl (bi2i lfePutAt) lfwPutThere)))
		(theorem F lfwInC ((S V L M A B C D class)) #"(S = A /\ V = B) /\ (L = C /\ M = D) -> (lf_inList S V L M <-> lf_inList A B C D)" (proof (by congr)))
		(theorem F lfwHoldsSome ((s e g l m v set)) #"((lf_inList s v l m /\ s = lf_sus e g) /\ v = mz) -> lf_holds l"
			`(!! xPut e1 (! xSetS e) (!! xPut g1 (! xSetS g) (!! xPut m1 (! xSetS m)
				(mpbid (Lsyl lfwInC (iand (iand ,(tr (snd (fst (up 3))) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 3 1)) ,(sym (at 3 2))))) ,(snd (up 3))) (iand ,refl ,(sym (at 3 3)))))
					,(fst (fst (up 3))))))))
		(theorem F lfwHoldsHead ((x l set)) #"lfwSus x -> lf_holds (lm_pair x l)"
			(open 'Lid
				(list '(e g)
					`(!! opsUse v (La1i ,(num-set 0)) (!! opsUse a (La1i ,(tset '(2 x . l))) (!! opsUse m (La1i ,(tset '(2 v . l)))
						(mpbid (Lsyl lfcHoldsC ,(at 3 2))
							(Lsyl lfwHoldsSome (iand (iand (mpbird (Lsyl lfwInC (iand (iand ,refl ,refl) (iand ,(at 3 2) ,(at 3 3)))) (La1i lfwInHead)) ,(at 4 1)) ,(at 3 1))))))))))
		(theorem F lfwHoldsTail ((a l set)) #"lf_holds l -> lf_holds (lm_pair a l)"
			(open 'Lid
				(list '(e g b)
					`(!! opsUse s (La1i ,(tset '(12 e . g))) (!! opsUse v (La1i ,(num-set 0)) (!! opsUse c (La1i ,(tset '(2 a . l))) (!! opsUse m (La1i ,(tset '(2 a . b)))
						(mpbid (Lsyl lfcHoldsC ,(at 4 3))
							(Lsyl lfwHoldsSome (iand (iand
								(mpbird (Lsyl lfwInC (iand (iand ,refl ,refl) (iand ,(at 4 3) ,(at 4 4))))
									(Lsyl lfwInTail (mpbird (Lsyl lfwInC (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,refl ,refl))) ,(at 5 1))))
								,(at 4 1)) ,(at 4 2)))))))))))
		(define F (add-lifted F 'lfwAtHead 'lfwHoldsHead '(x l) (λ (on) (str "lfwSus " (on 'x))) (λ (on) (str "lf_holds (lm_pair " (on 'x) " " (on 'l) ")"))))
		(define F (add-lifted F 'lfwAtTail 'lfwHoldsTail '(a l) (λ (on) (str "lf_holds " (on 'l))) (λ (on) (str "lf_holds (lm_pair " (on 'a) " " (on 'l) ")"))))

		# -- So for all calls that give a value
		(theorem F lfwNotBoth ((n x y a b v w set)) #"lp_binary n x a v /\ lp_arith n y b w -> mz = u1" (proof (by decide lp_diff lp_divides lp_says x_seq bytes_at)))
		(theorem F lfwBinaryBits ((n x y a b v w set)) #"lp_binary n x a v /\ lp_bits n y b w -> mz = u1" '(Lsyl rwBitsOnly (iand anr (Lsyl orl anl))))
		(theorem F lfwArithBits ((n x y a b v w set)) #"lp_arith n x a v /\ lp_bits n y b w -> mz = u1" '(Lsyl rwBitsOnly (iand anr (Lsyl orr anl))))
		(theorem F lfwUnaryC ((N X V M Y W class)) #"N = M /\ (X = Y /\ V = W) -> (lp_unary N X V <-> lp_unary M Y W)" (proof (by congr)))
		(theorem F lfwBinaryC ((N X A V M Y B W class)) #"N = M /\ (X = Y /\ (A = B /\ V = W)) -> (lp_binary N X A V <-> lp_binary M Y B W)" (proof (by congr)))
		(theorem F lfwArithD ((N X A V M Y B W class)) #"N = M /\ (X = Y /\ (A = B /\ V = W)) -> (lp_arith N X A V <-> lp_arith M Y B W)" (proof (by congr)))
		(theorem F lfwBitsD ((N X A V M Y B W class)) #"N = M /\ (X = Y /\ (A = B /\ V = W)) -> (lp_bits N X A V <-> lp_bits M Y B W)" (proof (by congr)))
		(theorem F lfwPureC ((N A V M B W class)) #"N = M /\ (A = B /\ V = W) -> (rwPure N A V <-> rwPure M B W)" (proof (by congr)))
		(define (pures u name binders premise conclusion . more)
			(apply add-related
				(ilist u name binders (str "((" (same 0 'a 'b) " /\\ rwPure n a v) /\\ rwPure n b w)" premise " -> " conclusion) 'lp_unary 'lp_binary 'lp_arith 'lp_bits 'lfwSus 'lf_holds '(same lfwUnaryC lfwBinaryC lfwArithD lfwBitsD lfcHoldsC) more)))
		(define F
			(fold
				(λ (u m)
					(lets ((is (str "n = " (cadr m))) (n (λ (s) (string->symbol (str s (car m)))))
							(u (add-theorem u (n "lfwUnary") '((n x v set)) (str "lp_unary n x v /\\ " is " -> mz = u1") '(:steps (by decide lp_says lp_octets bytes_seq lp_isInt lp_isProc))))
							(u (add-theorem u (n "lfwArith") '((n x y v set)) (str "lp_arith n x y v /\\ " is " -> mz = u1") '(:steps (by decide lp_says lp_diff lp_divides))))
							(u (add-theorem u (n "lfwBitsIs") '((n set)) (str "lbiIsBits n /\\ " is " -> mz = u1") '(:steps (by decide))))
							(u (add-theorem u (n "lfwBits") '((n x y v set)) (str "lp_bits n x y v /\\ " is " -> mz = u1") `(Lsyl ,(n "lfwBitsIs") (anim1 lbiBitsIs))))
							(u (add-theorem u (n "lfwMaker") '((n x y a b v w set))
									(str "(((" (same 0 'x 'y) " /\\ " (same 0 'a 'b) ") /\\ lp_binary n x a v) /\\ lp_binary n y b w) /\\ " is " -> " (same 0 'v 'w))
									`(Lsyl lfwMakerRow (iand anl (Lsyl ,(if (eq? (car m) 'Cons) 'orl 'orr) anr))))))
						(pures u (n "lfwPure") '((n a b v w set)) (str " /\\ " is) (same 0 'v 'w)
							(list 'through (n "lfwUnary") (n "lfwMaker") (n "lfwArith") (n "lfwBits") 'lfwNotBoth 'lfwBinaryBits 'lfwArithBits))))
				F '((Cons lp_cons) (Type lp_type))))
		(theorem F lfwUnaryLooks ((n x y v w set)) (str "(" (same 0 'x 'y) " /\\ lp_unary n x v) /\\ lp_unary n y w -> " (same 0 'v 'w) " \\/ lfwSus x")
			`(Lsyl lfwUnaryRow (iand (iand ,(fst 'anl) (Lsyl rwUnaryOf ,(snd 'anl))) (Lsyl rwUnaryOf anr))))
		(define F
			(pures F 'lfwPureLooks '((n a b v w set)) "" (str (same 0 'v 'w) " \\/ lf_holds a")
				'(through lfwUnaryLooks lfwBinaryRow lfwArithRow lfwBitsRow lfwNotBoth lfwBinaryBits lfwArithBits) '(back lfwAtHead lfwAtTail)))
		(define (is-maker p) `(Lsyl ,p (iand ,(fst (up 1)) anr)))
		(def F local lfwMakes ((N class)) wff #"N = lp_cons \/ N = lp_type")
		(theorem F lfwPureMakes ((n a b v w set))
			(str "((" (same 0 'a 'b) " /\\ rwPure n a v) /\\ rwPure n b w) /\\ lfwMakes n -> " (same 0 'v 'w))
			(cases* (snd 'Lid) (is-maker 'lfwPureCons) (is-maker 'lfwPureType)))
		(def F local lfwGives ((N A V class) (dummy w set)) wff #"E. w (V = lm_one w /\ rwPure N A w)")
		(define F (add-theorem F 'lfwRowParts '((n y a v set)) #"(rwRow n y /\ y = pr a (pr mz v)) /\ ~ v = mz -> lfwGives n a v" '(:steps (by decide bytes_seq rwPure lp_pure (through rwPureOf) (same klPureC lfwPureC)))))
		(theorem F lfwRowGives ((n a v set)) #"pr n (pr a (pr mz v)) e. lp_table /\ ~ v = mz -> lfwGives n a v"
			`(!! opsUse y1 (La1i (xSetP xSetS (xSetP ,(num-set 0) xSetS)))
				(Lsyl lfwRowParts (iand (iand (Lsyl (bi1i rwRowAt) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) ,(fst 'anl)))) anr) ,(snd 'anl)))))
		(def F local lfwCalls ((S T class) (dummy n a v k set)) wff
			#"E. n E. a E. v E. k ((S = lm_ap (lm_prim n) a k /\ (lfwMakes n \/ lfcOther n)) /\ (lfwGives n a v /\ T = lm_rt v k))")
		(theorem F lfwCallsOf ((s t set)) #"lfcCalls s t -> lfwCalls s t"
			(open 'Lid
				(list '(n a v k)
					(ex '(n a v k)
						`(iand (iand ,(fst (fst 'anr)) (La1i em)) (iand (Lsyl lfwRowGives (iand ,(snd (fst 'anr)) ,(fst (snd 'anr)))) ,(snd (snd 'anr))))))))
		(define F
			(add-related F 'lfwCalled '((s z t w set))
				(str "(" (same 6 's 'z) " /\\ lfwCalls s t) /\\ lfwCalls z w -> " (same 6 't 'w) " \\/ lfcTakes s")
				'lfwMakes 'lfcOther 'rwPure 'lf_holds '(through lfwPureLooks lfwPureMakes lfrByPrim) '(back lfwMkFine) '(same lfwPureC lfcHoldsC)))

		# -- From related states no step is of another kind
		(define kinds '(("Ev" "lm_evStep") ("Rt" "lm_rtStep") ("Ap" "lm_apStep") ("Call" "lfwCalls") ("Act" "lfcActs")))
		(define (pair-name a b) (string->symbol (str "lfwNo" (car a) (car b))))
		(define F
			(fold
				(λ (u a)
					(fold
						(λ (u b)
							(if (eq? a b) u
								(add-related u (pair-name a b) '((s z t w set)) (str "(" (same 6 's 'z) " /\\ " (cadr a) " s t) /\\ " (cadr b) " z w -> mz = u1")
									'lm_binds 'lm_isList 'lfwGives 'lfwMakes 'lfcOther '(through lfrByPrim lfwByClo lfwByApply lfwByValues lfwByCwv))))
						u kinds))
				F kinds))

		# -- `lfpMatches`: the 1st of what free-stops.scm takes from the simulation
		(def F local lfwKind ((S T class)) wff #"((lm_evStep S T \/ lm_rtStep S T) \/ lm_apStep S T) \/ (lfwCalls S T \/ lfcActs S T)")
		(theorem F lfwKinds ((s t set)) #"lfcMoves s t /\ ~ t = mz -> lfwKind s t"
			(let ((is0 (fst (at 3 1))))
				(open 'anl
					(list '(e1)
						(cases* (snd 'anr)
							(cases* 'anr
								`(orld ,(snd 'anr))
								`(orrd (orld (Lsyl lfwCallsOf (Lsyl lfcOutPrim (iand (iand ,is0 ,(snd (up 3))) anr))))))
							(cases* 'anr
								`(orrd (orrd (Lsyl lfcOutRun (iand ,is0 anr))))
								`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lfcNoEnd (iand ,is0 anr)))))))))
		# LEAF of each kind and of how many facts its cases add
		(define (split p leaf)
			(cases* p
				(cases* 'anr (cases* 'anr (leaf (list-ref kinds 0) 3) (leaf (list-ref kinds 1) 3)) (leaf (list-ref kinds 2) 2))
				(cases* 'anr (leaf (list-ref kinds 3) 2) (leaf (list-ref kinds 4) 2))))
		(theorem F lfwEarlyIs ((s set)) #"lfcTests s \/ lfcTakes s \/ lfcDoes s -> lf_early s" 'Lid)
		(theorem F lfwEarlyTests ((s set)) #"lfcTests s -> lf_early s" '(Lsyl lfwEarlyIs (orld (orld Lid))))
		(theorem F lfwEarlyTakes ((s set)) #"lfcTakes s -> lf_early s" '(Lsyl lfwEarlyIs (orld (orrd Lid))))
		(theorem F lfwBoth ((s z w t set)) (str "(" (same 6 's 'z) " /\\ lfwKind z w) /\\ lfwKind s t -> " (same 6 't 'w) " \\/ lf_early s")
			(split 'anr
				(λ (a da)
					(split (snd (fst (up da)))
						(λ (b db)
							(let ((given `(iand (iand ,(fst (fst (up (+ da db)))) (Lsyl anr ,(up db))) anr)))
								(if (eq? a b)
									(let ((call? (equal? (car a) "Call")))
										(cases* (list 'Lsyl (if call? 'lfwCalled (string->symbol (str "lfw" (car a)))) given)
											'(orld anr)
											`(orrd (Lsyl ,(if call? 'lfwEarlyTakes 'lfwEarlyTests) anr))))
									`(sylc absurd (La1i ,(ne 0 1)) (Lsyl ,(pair-name a b) ,given)))))))))
		(theorem F lfwMatch ((s z w t set)) #"lfpMatch s z w t"
			(cases* `(Lsyl lfwBoth (iand (iand ,(fst 'anl) (Lsyl lfwKinds ,(snd 'anl))) (Lsyl lfwKinds ,(snd 'anr))))
				'anr
				`(sylc absurd ,(fst (snd (up 1))) anr)))
		(theorem F lfwMatches () #"lfpMatches" '(ax_mp tru (!! iald s (!! iald z (!! iald w (!! iald t (La1i lfwMatch)))))))

		# -- `lfqWaits`: a free state has no step of its own where the eager one waits for the platform
		(define F
			(fold
				(λ (u step)
					(add-related u (car step) '((s z e t set)) (str "(" (same 6 's 'z) " /\\ lfmActs z) /\\ (e = mz /\\ " (cadr step) ") -> mz = u1")
						'lm_binds 'lm_isList '(through lfwBySym lfcNoRow)))
				F '((lfwIdleEv "lm_evStep s t") (lfwIdleRt "lm_rtStep s t") (lfwIdleAp "lm_apStep s t") (lfwIdlePrim "lm_primStep lp_table s e t") (lfwIdleRun "lm_runStep mz s e t")
					(lfwIdleEnd "lm_endStep s e t"))))
		(theorem F lfwIdle ((s z t set)) (str "(" (same 6 's 'z) " /\\ lfmActs z) /\\ lfcMoves s t -> mz = u1")
			(let ((by (λ (d name . p) `(Lsyl ,name (iand ,(fst (up d)) (iand ,(fst (at d 1)) ,(if (null? p) 'anr (car p))))))))
				(open 'anr
					(list '(e1)
						(cases* (snd 'anr)
							(cases* 'anr
								(cases* (snd 'anr) (cases* 'anr (by 5 'lfwIdleEv) (by 5 'lfwIdleRt)) (by 4 'lfwIdleAp))
								(by 3 'lfwIdlePrim))
							(cases* 'anr (by 3 'lfwIdleRun) (by 3 'lfwIdleEnd)))))))
		(theorem F lfwWait ((s z t set)) #"lfqWait s z t" `(Lsyl inot (exp ,(never 'lfwIdle))))
		(theorem F lfwWaits () #"lfqWaits" '(ax_mp tru (!! iald s (!! iald z (!! iald t (La1i lfwWait))))))
	))
