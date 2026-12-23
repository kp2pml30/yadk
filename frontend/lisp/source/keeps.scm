# Each step of the machine with the table of the primitives goes from a fine state to a fine one
(define-library (frontend lisp source keeps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset tcong inst)
		(only (frontend lisp source once) grows)
		(only (frontend lisp source fine) fine add-theorem makes takes)
		(prefix (only (frontend lisp source fine) F) frontend/lisp/source/fine:))
	(export F add-decided)
	(begin
		(define F (unit "frontend/lisp/source/keeps"))
		(import-unit F frontend/lisp/source/fine:F)
		# a theorem by `decide` with all that is known of fine things
		(define (add-decided u name binders stmt . more)
			(let ((under (λ (tag) (foldr append '() (map cdr (filter (λ (x) (and (pair? x) (eq? (car x) tag))) more))))))
				(add-theorem u name binders stmt
					`(:steps (by decide ,@(remove pair? more) (through ,@(under 'through) ,@takes) (back ,@(under 'back) ,@makes) (same ,@(under 'same)))))))

		# -- Arguments bound to parameters
		(def F local klRows ((i y set) (dummy x q v a g h set)) wff
			(str #"E. g (y = lm_bind lm_qEnd lm_nil g g) \/ E. x E. a E. g (y = lm_bind (lm_qRest x) a g (yb_set g x a)) \/ "
				#"E. x E. q E. v E. a E. g E. h (lm_bind q a (yb_set g x v) h e. i /\ y = lm_bind (lm_qArg x q) (lm_pair v a) g h)"))
		(theorem F klRowsC ((i y j x set)) #"i = j /\ y = x -> (klRows i y <-> klRows j x)" (proof (by congr)))
		(theorem F klRowsAt ((i y set)) #"iterEdge i y lm_bindRule <-> klRows i y"
			(with-dummies (d1 d2 d3 d4 d5 d6) `(!! relationAt i1 y1 @ exp @ Lsyl klRowsC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(def F local klTake ((T Q A G H class)) wff
			(str "T = lm_bind Q A G H -> " (fine 1 'G) " /\\ " (fine 0 'A) " -> " (fine 1 'H)))
		(def F local klBind ((T class) (dummy q a g h set)) wff #"A. q A. a A. g A. h klTake T q a g h")
		(def F local klBinds ((dummy t set)) class #"{t | klBind t}")
		(theorem F klBindC ((T S class)) #"T = S -> (klBind T <-> klBind S)" (proof (by congr)))
		(theorem F klBindAt ((T class)) #"T e. klBinds -> klBind T" '(!! sx_abE t v klBindC))
		(theorem F klBindIn ((y set)) #"klBind y -> y ec. klBinds" '(bi2i (ax_mp mEqId (!! indBeta t klBindC))))
		(theorem F klBindUse ((q a g x v h set))
			(str "lm_bind q a (yb_set g x v) h e. klBinds /\\ ((" (fine 1 'g) " /\\ " (fine 0 'v) ") /\\ " (fine 0 'a) ") -> " (fine 1 'h))
			(lets ((env '(smSetSet xSetS (xSetP xSetS xSetS))) (is (λ (p) `(sylc xPairEq ,refl ,p))))
				(inst '(q1 a1 g1 h1) (list 'q 'a (list 'the 'G env) 'h) '(Lsyl klBindAt anl)
					(λ (p)
						`(mpbid (Lsyl sx_indCong ,(is (at 4 4)))
							(Lmpd (iand (mpbird (Lsyl sx_indCong ,(is (at 4 3))) (Lsyl lfInEnvSet ,(fst (snd (up 4))))) (mpbird (Lsyl sx_indCong ,(is (at 4 2))) ,(snd (snd (up 4)))))
								(Lmpd (sylc xPairEq (sylc xPairEq ,(sym (at 4 1)) ,(sym (at 4 2))) (sylc xPairEq ,(sym (at 4 3)) ,(sym (at 4 4)))) ,p)))))))
		(define F
			(add-decided F 'klBindStep '((i y q a g h set) (bound z set))
				(str "((A. z (z es. i -> z ec. klBinds) /\\ klRows i y) /\\ y = lm_bind q a g h) /\\ (" (fine 1 'g) " /\\ " (fine 0 'a) ") -> " (fine 1 'h))
				'(through klBindUse)))
		(theorem F klBindAll ((X class)) #"sx_ind lm_bindRule X -> X e. klBinds"
			`(!! sx_indInd2 i y z (exp (Lsyl klBindIn (!! iald q (!! iald a (!! iald g (!! iald h (exp (exp
				(Lsyl (!! klBindStep z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i klRowsAt) ,(snd (fst 'anl)))) ,(snd 'anl)) anr))))))))))))
		(theorem F klBindFine ((q a g h set)) (str "lm_binds q a g h /\\ (" (fine 1 'g) " /\\ " (fine 0 'a) ") -> " (fine 1 'h))
			(inst '(q1 a1 g1 h1) '(q a g h) '(Lsyl klBindAt (Lsyl klBindAll anl))
				(λ (p)
					(let ((is (λ (i) `(Lsyl sx_indCong (sylc xPairEq ,refl ,(at 4 i))))))
						`(mpbid ,(is 4)
							(Lmpd (iand (mpbird ,(is 3) ,(fst (snd (up 4)))) (mpbird ,(is 2) ,(snd (snd (up 4)))))
								(Lmpd (sylc xPairEq (sylc xPairEq ,(sym (at 4 1)) ,(sym (at 4 2))) (sylc xPairEq ,(sym (at 4 3)) ,(sym (at 4 4)))) ,p)))))))
		(theorem F klBindRec ((q a r g h set)) (str "lm_binds q a (lm_recEnv r g) h /\\ ((" (fine 2 'r) " /\\ " (fine 1 'g) ") /\\ " (fine 0 'a) ") -> " (fine 1 'h))
			`(!! opsUse e (Lsyl lfRecEnvSet (Lsyl anl (Lsyl anl anr)))
				(Lsyl klBindFine (iand
					(mpbird (Lsyl lmBindsC (iand (iand ,refl ,refl) (iand anr ,refl))) ,(fst 'anl))
					(iand (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl anr)) (Lsyl lfRecEnvFine ,(fst (snd 'anl)))) ,(snd (snd 'anl)))))))

		# -- The steps
		(define F
			(fold
				(λ (u step)
					(add-decided u (car step) '((s t set)) (str (fine 6 's) " /\\ " (cdr step) " s t -> " (fine 6 't))
						'(through lfEnvGiven klBindRec) '(back lfRecEnvSet lfRecEnvFine)))
				F '((klEv . "lm_evStep") (klRt . "lm_rtStep") (klAp . "lm_apStep"))))

		# -- The rows of the table
		(def F local klText ((P class) (dummy l s set)) wff (str "A. l A. s (P = pr l s -> sxrSeq s /\\ " (fine 0 'l) ")"))
		(def F local klTexts ((dummy p set)) class #"{p | klText p}")
		(theorem F klTextC ((P Q class)) #"P = Q -> (klText P <-> klText Q)" (proof (by congr)))
		(theorem F klTextIn ((y set)) #"klText y -> y ec. klTexts" '(bi2i (ax_mp mEqId (!! indBeta p klTextC))))
		(theorem F klTextUse ((l s set)) (str "pr l s e. klTexts -> sxrSeq s /\\ " (fine 0 'l))
			(inst '(l1 s1) '(l s) '(Lsyl (!! sx_abE p v klTextC) Lid)
				(λ (p)
					`(mpbid (aneqd (Lsyl sxrSeqC ,(at 2 2)) (Lsyl sx_indCong (sylc xPairEq ,refl ,(at 2 1))))
						(Lmpd (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))) ,p)))))
		(define F
			(add-decided F 'klTextStep '((i y l s set) (bound z set))
				(str "(A. z (z es. i -> z ec. klTexts) /\\ loNamed i y) /\\ y = pr l s -> (s = bytes_empty \\/ sxrSeq s) /\\ " (fine 0 'l))
				'sxrSeq '(through klTextUse)))
		(theorem F klOctets ((l s set)) (str "lp_octets l s -> " (fine 0 'l))
			`(Lsyl anr (Lsyl klTextUse (!! sx_indInd2 i y z (exp (Lsyl klTextIn (!! iald l1 (!! iald s1 (exp
				(Lsyl (anim1 loOrSeq) (Lsyl (!! klTextStep z) (iand
					(iand ,(fst 'anl)
						(Lsyl (!! loName l2 s2 (Lsyl anl (Lsyl klTextUse (sylc (!! sxuSub z) anl anr))))
							(iand ,(fst 'anl) (Lsyl (bi1i loOctAt) ,(snd 'anl)))))
					anr))))))))))))
		(define F (add-decided F 'klDiff '((V A B class)) (str "lp_diff V A B -> " (fine 0 'V))))
		(define F (add-decided F 'klNum '((V A B M class)) (str "lp_num V A B M -> " (fine 0 'V)) '(through klDiff)))
		(theorem F klBindNone ((q a h set)) (str "lm_binds q a mz h /\\ " (fine 0 'a) " -> " (fine 1 'h))
			`(!! opsUse g (La1i ,(num-set 0)) (Lsyl klBindFine (iand
				(mpbird (Lsyl lmBindsC (iand (iand ,refl ,refl) (iand anr ,refl))) ,(fst 'anl))
				(iand (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl anr)) (La1i lfInEnv0)) ,(snd 'anl))))))
		(def F local klIsRecord ((X T class) (dummy g set)) wff #"E. g X = lp_record T g")
		(def F local klField ((N A V class) (dummy t q g x set)) wff
			(str "E. t (E. q E. g (N = lp_maker t q /\\ (lm_binds q A mz g /\\ V = lp_record t g)) \\/ "
				"E. x (N = lp_tester t /\\ (A = lm_one x /\\ lp_says V (klIsRecord x t))) \\/ E. x E. g (N = lp_getter t x /\\ (A = lm_one (lp_record t g) /\\ pr x V e. g)))"))
		(theorem F klFieldOf ((N A V class)) #"lp_fields N A V -> klField N A V" 'Lid)
		(define F
			(fold
				(λ (u row)
					(add-decided u (car row) (list (append (cadr row) '(set))) (str (caddr row) " -> " (fine 0 'v))
						'lp_isInt 'rwIsPair 'rwIsSymbol 'lp_isProc 'lp_parts 'klIsRecord '(through klNum klDiff klBindNone lfEnvGiven)))
				F
				(list
					(list 'klUnary '(n x v) (str (fine 0 'x) " /\\ rwUnary n x v"))
					(list 'klBinary '(n x y v) (str "(" (fine 0 'x) " /\\ " (fine 0 'y) ") /\\ lp_binary n x y v"))
					(list 'klArith '(n x y v) "lp_arith n x y v")
					(list 'klFields '(n a v) (str (fine 0 'a) " /\\ klField n a v")))))
		(def F local klRow ((N A V class) (dummy x y set)) wff
			#"E. x (A = lm_one x /\ rwUnary N x V) \/ E. x E. y (A = lp_two x y /\ (lp_binary N x y V \/ lp_arith N x y V)) \/ klField N A V")
		(theorem F klRowOf ((N A V class)) #"lp_pure N A V -> klRow N A V" 'Lid)
		(define F
			(add-decided F 'klPure '((n a v set)) (str (fine 0 'a) " /\\ klRow n a v -> " (fine 0 'v))
				'rwUnary 'lp_binary 'lp_arith 'klField '(through klUnary klBinary klArith klFields)))
		(define F
			(add-decided F 'klEffect '((n a e v set)) (str (fine 0 'a) " /\\ lp_effect n a e v -> v = mz \\/ " (fine 0 'v))
				'word_below 'io_starts 'bytes_seq '(through klOctets)))
		(def F local klEntry ((N Y class) (dummy a e v w set)) wff
			#"E. a E. e E. v (Y = pr a (pr e v) /\ (e = mz /\ E. w (v = lm_one w /\ lp_pure N a w) \/ lp_effect N a e v))")
		(theorem F klEntryC ((n m y x set)) #"n = m /\ y = x -> (klEntry n y <-> klEntry m x)" (proof (by congr)))
		(theorem F klEntryAt ((n y set)) #"pr n y e. lp_table <-> klEntry n y"
			`(bitr (ax_mp xEdge bicom) (!! relationAt n1 y1 @ exp @ Lsyl klEntryC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F klPureC ((N A V M B W class)) #"N = M /\ (A = B /\ V = W) -> (lp_pure N A V <-> lp_pure M B W)" (proof (by congr)))
		(theorem F klEffectC ((N A E V M B D W class)) #"N = M /\ (A = B /\ (E = D /\ V = W)) -> (lp_effect N A E V <-> lp_effect M B D W)" (proof (by congr)))
		(theorem F klPureFine ((n a v set)) (str (fine 0 'a) " /\\ lp_pure n a v -> " (fine 0 'v)) '(Lsyl klPure (anim2 klRowOf)))
		(define F
			(add-decided F 'klEntryFine '((n y a e v set)) (str "(" (fine 0 'a) " /\\ klEntry n y) /\\ y = pr a (pr e v) -> v = mz \\/ " (fine 0 'v))
				'(through klPureFine klEffect) '(same klPureC klEffectC)))
		(theorem F klRowFine ((n a e v set)) (str (fine 0 'a) " /\\ pr n (pr a (pr e v)) e. lp_table -> v = mz \\/ " (fine 0 'v))
			`(!! opsUse y1 (La1i (xSetP xSetS (xSetP xSetS xSetS)))
				(Lsyl klEntryFine (iand (iand ,(fst 'anl) (Lsyl (bi1i klEntryAt) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) ,(snd 'anl)))) anr))))
		(define F
			(add-decided F 'klPrim '((s e t set)) (str (fine 6 's) " /\\ lm_primStep lp_table s e t -> " (fine 6 't)) '(through klRowFine)))
		(define F
			(add-decided F 'klGo '((s e t set)) (str (fine 6 's) " /\\ lm_go lp_table s e t -> " (fine 6 't)) '(through klEv klRt klAp klPrim)))
		(theorem F klDone ((t set)) (str "t = mz -> " (fine 6 't)) '(mpbird (Lsyl sx_indCong (sylc xPairEq (La1i mEqId) Lid)) (La1i lfInDone)))
		(theorem F klErr ((P class) (s e t set) (bound f u m n set))
			#"lmErr P s e t -> (~ s = mz /\ ~ E. f E. u lm_go P s f u) /\ (E. m E. n (bytes_seq m n /\ e = lm_err m) /\ t = mz)" 'Lid)
		(theorem F klStep ((s e t set)) (str (fine 6 's) " /\\ pr s (pr e t) e. lm_step lp_table -> " (fine 6 't))
			(cases* `(mpbid (La1i (ax_mp mEqId (lmStepAt xSetS))) anr) `(Lsyl klGo (iand ,(fst 'anl) anr)) '(Lsyl klDone (Lsyl anr (Lsyl anr (Lsyl (!! klErr f1 u1 m1 n1) anr))))))
	))
