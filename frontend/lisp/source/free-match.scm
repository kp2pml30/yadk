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
		(define F (add-lifted F 'lfwMkFine 'lfrFine0'(x) (λ (on) (fine 0 (on 'x))) (λ (on) (same 0 (on 'x) (on 'x)))))
		(define F
			(fold
				(λ (u step)
					(add-related u (string->symbol (str "lfw" (car step))) '((s z t w set))
						(str "(" (same 6 's 'z) " /\\ " (cadr step) " s t) /\\ " (cadr step) " z w -> " (same 6 't 'w) " \\/ lfcTests s")
						'lm_binds 'lm_isList (append '(through lfwHas lfwBound lfwFromFalse) (each "lfwBy") takes) (append '(back lfwMkFine lfrInRec lfRecEnvSet lfRecEnvFine lfwEarlyIf lfwEarlySeq) makes) '(same lfrBindsC lfcListC)))
				F '(("Ev" "lm_evStep") ("Rt" "lm_rtStep") ("Ap" "lm_apStep") ("Act" "lfcActs"))))
	))
