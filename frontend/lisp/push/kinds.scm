# Values that are related are of 1 kind: equal data, 2 pairs, 2 values of 1 type or 2 lambdas; so the tests of a value say the same of both
(define-library (frontend lisp push kinds)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp push values) last-step by)
		(only (frontend lisp source fine) add-theorem)
		(prefix (only (frontend lisp push calls) F) frontend/lisp/push/calls:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/kinds"))
		(import-unit F frontend/lisp/push/calls:F)
		(def F local lqkClo ((X class) (dummy n b r g set)) wff #"E. n E. b E. r E. g X = lm_clo n b r g")
		(def F local lqkPair ((X class) (dummy y n set)) wff #"E. y E. n X = lm_pair y n")
		(def F local lqkTwin ((X Y class) (dummy n a b set)) wff #"E. n E. a E. b (X = lp_typed (lp_sym n) a /\ Y = lp_typed (lp_sym n) b)")
		(def F local lqkKinds ((X Y class)) wff
			#"(lpr_plain X /\ Y = X) \/ ((lqkPair X /\ lqkPair Y) \/ (lqkTwin X Y \/ (lqkClo X /\ lqkClo Y)))")
		(theorem F lqkKindsStep ((M class) (v w set) (bound i u z set)) (last-step "mz = mz" "lqkKinds v w") (proof (by decide lpr_plain lpr_only lm_binds (same lpiPlainC))))
		(theorem F lqkKind ((M class) (v w set)) #"lpr_value M v w -> lqkKinds v w" `(Lsyl ,(by 'lqkKindsStep) (iand ,refl Lid)))
		(theorem F lqkEither ((M class) (k v w set)) #"lqaEither M k v w -> lqkKinds v w \/ lqkKinds w v"
			'(eor (Lsyl orl (Lsyl lqkKind anr)) (Lsyl orr (Lsyl lqkKind anr))))
		(theorem F lqkNotPair ((a set)) #"lpr_plain a /\ lqkPair a -> mz = u1" (proof (by decide lpr_plain (through lprPlainPair))))
		(theorem F lqkNotClo ((a set)) #"lpr_plain a /\ lqkClo a -> mz = u1" (proof (by decide lpr_plain (through lprPlainClo))))
		(theorem F lqkNotTwin ((a b set)) #"lpr_plain a /\ lqkTwin a b -> mz = u1" (proof (by decide lpr_plain (through lprPlainTyped))))
		(theorem F lqkNotTwinOf ((a b set)) #"lpr_plain a /\ lqkTwin b a -> mz = u1" (proof (by decide lpr_plain (through lprPlainTyped))))
		(define kinds '(lpr_plain lqaEither lqkPair lqkTwin lqkClo (through lqkEither lqkNotPair lqkNotTwin lqkNotTwinOf lqkNotClo) (same lpiPlainC)))
		(theorem F lqkPlainOf ((M class) (k v w set)) #"lpr_plain v /\ lqaEither M k v w -> w = v" `(:steps (by decide ,@kinds)))
		(theorem F lqkPlainTo ((M class) (k v w set)) #"lpr_plain w /\ lqaEither M k v w -> v = w" `(:steps (by decide ,@kinds)))
		# data that holds no other value, by the shape IS of a
		(define F
			(fold
				(λ (u data)
					(lets ((name (car data)) (binders (cadr data)) (is (caddr data))
							(lemma (λ (part) (string->symbol (str name part))))
							(not (λ (part what) (λ (u) (add-theorem u (lemma part) binders (str is " /\\ " what " a -> mz = u1") '(:steps (by decide))))))
							(u ((not "Holds" "lpr_holds") u)) (u ((not "Proc" "lp_isProc") u))
							(no (λ (part) `(sylc absurd (La1i ,(ne 0 1)) ,(lemma part)))))
						(add-theorem u name binders (str is " -> lpr_plain a")
							(with-dummies (d1) `(iand (Lsyl inot (exp ,(no "Holds"))) (exp ,(no "Proc")))))))
				F
				'((lqkTrue ((a set)) "a = lp_true")
					(lqkFalse ((a set)) "a = lm_false")
					(lqkNat ((a n set)) "a = lp_nat n")
					(lqkNeg ((a n set)) "a = lp_neg n")
					(lqkSym ((a l set)) "a = lp_sym l")
					(lqkBytes ((a l set)) "a = lp_bytes l"))))

		(theorem F lqkIntC ((X Y class)) #"X = Y -> (lp_isInt X <-> lp_isInt Y)" (proof (by congr)))
		(theorem F lqkDiff ((x set) (A B class)) #"lp_diff x A B -> lpr_plain x" (proof (by decide lpr_plain (back lqkNat lqkNeg) (same lpiPlainC))))
		(theorem F lqkInt ((x set)) #"lp_isInt x -> lpr_plain x" '(!! eex a (!! eex b lqkDiff)))

		# -- The tests of 1 value
		(def F local lqkSymbol ((X class) (dummy n set)) wff #"E. n X = lp_sym n")
		(def F local lqkOctets ((X class) (dummy n set)) wff #"E. n X = lp_bytes n")
		(def F local lqkBox ((X class) (dummy y n set)) wff #"E. y E. n X = lp_typed y n")
		(define F
			(fold
				(λ (u test)
					(lets ((name (car test)) (of (cadr test))
							(way (λ (part a b) (λ (u) (add-theorem u (string->symbol (str name part)) '((v w set)) (str "lqkKinds v w /\\ " (of a) " -> " (of b))
								`(:steps (by decide lpr_plain ,@(cddr test)))))))
							(u ((way "There" "v" "w") u)) (u ((way "Back" "w" "v") u))
							(both (λ (there back) `(ibid (exp ,there) (exp ,back))))
							(there (string->symbol (str name "There"))) (back (string->symbol (str name "Back"))))
						(add-theorem u name '((M class) (k v w set)) (str "lqaEither M k v w -> (" (of "v") " <-> " (of "w") ")")
							`(Lsyl (eor ,(both there back) ,(both back there)) lqkEither))))
				F
				(list
					(list 'lqkIsNil (λ (x) (str x " = lm_nil")) '(same lpiPlainC))
					(list 'lqkIsPair (λ (x) (str "lqkPair " x)) '(same lpiPlainC))
					(list 'lqkIsInt (λ (x) (str "lp_isInt " x)) 'lp_isInt 'lqkPair 'lqkTwin 'lqkClo
						'(through lqkInt lqkNotPair lqkNotTwin lqkNotTwinOf lqkNotClo) '(same lpiPlainC lqkIntC))
					(list 'lqkIsSym (λ (x) (str "lqkSymbol " x)) '(same lpiPlainC))
					(list 'lqkIsBool (λ (x) (str "(" x " = lp_true \\/ " x " = lm_false)")) '(same lpiPlainC))
					(list 'lqkIsProc (λ (x) (str "lp_isProc " x)) '(same lpiPlainC))
					(list 'lqkIsBytes (λ (x) (str "lqkOctets " x)) '(same lpiPlainC))
					(list 'lqkIsTyped (λ (x) (str "lqkBox " x)) '(same lpiPlainC)))))))
