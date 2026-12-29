# Each step of the machine with the tables of the primitives and the operations goes from a fine state to a fine one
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

		# -- The rows of the tables
		(define F (add-decided F 'klDiff '((V A B class)) (str "lp_diff V A B -> " (fine 0 'V)) 'finiteNat))
		(define F
			(add-decided F 'klUnaryRow '((n x v set)) (str (fine 0 'x) " /\\ rwUnary n x v -> " (fine 0 'v))
				'rwIsPair 'rwIsSymbol 'rwIsBytes 'rwIsTyped 'lp_isInt 'lp_isProc 'lp_octets 'bytes_seq))
		(theorem F klUnary ((n x v set)) (str (fine 0 'x) " /\\ lp_unary n x v -> " (fine 0 'v)) '(Lsyl klUnaryRow (anim2 rwUnaryOf)))
		(define F
			(add-decided F 'klBinary '((n x y v set)) (str "(" (fine 0 'x) " /\\ " (fine 0 'y) ") /\\ lp_binary n x y v -> " (fine 0 'v)) 'lp_small 'x_seq 'bytes_at))
		(define F (add-decided F 'klArith '((n x y v set)) (str "lp_arith n x y v -> " (fine 0 'v)) '(through klDiff)))
		(define F (add-decided F 'klInt '((v set)) (str "lp_isInt v -> " (fine 0 'v)) '(through klDiff)))
		(theorem F klBits ((n x y v set)) (str "lp_bits n x y v -> " (fine 0 'v)) '(Lsyl klInt (Lsyl anr lp_bitsInts)))
		(define F (add-decided F 'klPureRow '((n a v set)) (str (fine 0 'a) " /\\ rwPure n a v -> " (fine 0 'v)) '(through klUnary klBinary klArith klBits)))
		(theorem F klPure ((n a v set)) (str (fine 0 'a) " /\\ lp_pure n a v -> " (fine 0 'v)) '(Lsyl klPureRow (anim2 rwPureOf)))
		(theorem F klPureC ((N A V M B W class)) #"N = M /\ (A = B /\ V = W) -> (lp_pure N A V <-> lp_pure M B W)" (proof (by congr)))
		(theorem F klOperationC ((N A E V M B D W class)) #"N = M /\ (A = B /\ (E = D /\ V = W)) -> (lp_operation N A E V <-> lp_operation M B D W)" (proof (by congr)))
		(define F (add-decided F 'klGives '((n a v set)) (str "lp_gives n a v -> " (fine 0 'v)) 'bytes_seq 'finiteNat 'lp_isFile 'lp_isDir))
		(define F (add-decided F 'klFailed '((v set)) (str "lp_failed v -> " (fine 0 'v))))
		(define F
			(add-decided F 'klOperation '((n a e v set)) (str "lp_operation n a e v -> v = mz \\/ " (fine 0 'v)) 'bytes_seq 'io_starts 'finiteNat 'lp_gives 'lp_failed
				'(through klGives klFailed)))
		(define (row name) (str "(" (fine 0 'a) " /\\ " name " n y) /\\ y = pr a (pr e v) -> v = mz \\/ " (fine 0 'v)))
		(define F (add-decided F 'klRowOf '((n y a e v set)) (row "rwRow") 'bytes_seq '(through klPure) '(same klPureC)))
		(define F (add-decided F 'klOperationOf '((n y a e v set)) (row "rwOperation") '(through klOperation) '(same klOperationC)))
		# the same of <n, <a, <e, v>>> in the class of which EDGES says what its edges are
		(define (in-table edges row)
			`(!! opsUse y1 (La1i (xSetP xSetS (xSetP xSetS xSetS)))
				(Lsyl ,row (iand (iand ,(fst 'anl) (Lsyl (bi1i ,edges) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) ,(snd 'anl))))) anr))))
		(theorem F klRowFine ((n a e v set)) (str (fine 0 'a) " /\\ pr n (pr a (pr e v)) e. lp_table -> v = mz \\/ " (fine 0 'v)) (in-table 'rwRowAt 'klRowOf))
		(theorem F klOperationFine ((n a e v set)) (str (fine 0 'a) " /\\ pr n (pr a (pr e v)) e. lp_operations -> v = mz \\/ " (fine 0 'v))
			(in-table 'rwOperationAt 'klOperationOf))

		# -- The steps
		(define F
			(fold
				(λ (u step)
					(add-decided u (car step) (list (append (cadr step) '(set))) (str (fine 6 's) " /\\ " (caddr step) (foldr (λ (x l) (str " " x l)) "" (cadr step)) " -> " (fine 6 't))
						'(through lfEnvGiven klBindRec klRowFine klOperationFine) '(back lfRecEnvSet lfRecEnvFine)))
				F
				'((klEv (s t) "lm_evStep") (klRt (s t) "lm_rtStep") (klAp (s t) "lm_apStep") (klPrim (s e t) "lm_primStep lp_table")
					(klRun (s e t) "lm_runStep lp_operations") (klEnd (s e t) "lm_endStep"))))
		(theorem F klGo ((s e t set)) (str (fine 6 's) " /\\ lm_go lp_table lp_operations s e t -> " (fine 6 't))
			(let ((by (λ (d lemma) `(Lsyl ,lemma (iand ,(fst (up d)) anr)))))
				(cases* 'anr
					(cases* 'anr
						(cases* (snd 'anr) (cases* 'anr (by 4 'klEv) (by 4 'klRt)) (by 3 'klAp))
						(by 2 'klPrim))
					(cases* 'anr (by 2 'klRun) (by 2 'klEnd)))))
		(theorem F klDone ((t set)) (str "t = mz -> " (fine 6 't)) '(mpbird (Lsyl sx_indCong (sylc xPairEq (La1i mEqId) Lid)) (La1i lfInDone)))
	))
