# Where the eager machine goes on, a tidy state that stands for the same goes on too: by the same kind of step, or by a look at a suspension
(define-library (frontend lisp source free-progress)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) show add-theorem add-lifted)
		(only (frontend lisp source free-relation) same)
		(only (frontend lisp source free-tidy) tidy add-tidy add-induction)
		(prefix (only (frontend lisp source free-text) F) frontend/lisp/source/free-text:))
	(export F add-from-eager)
	(begin
		(define F (unit "frontend/lisp/source/free-progress"))
		(import-unit F frontend/lisp/source/free-text:F)
		(define (named s . l) (string->symbol (fold str s l)))
		(define (second x) (string->symbol (str x "w")))

		# -- What stands for what a row makes is made by the same row, or is a suspension. NAME KIND FORM RELATED
		(define rights
			'((Pair 0 (lm_pair a d) (a d) ((0 a) (0 d))) (Typed 0 (lp_typed n x) (n x) ((0 n) (0 x))) (Clo 0 (lm_clo q b r g) (q b r g) ((1 g))) (Prim 0 (lm_prim n) (n) ())
				(Kont 4 (pr d k) (d k) ((5 d) (4 k)))
				(KCall 5 (lm_kCall) () ()) (KIf 5 (lm_kIf b d g) (b d g) ((1 g))) (KArg 5 (lm_kArg b g) (b g) ((1 g))) (KRest 5 (lm_kRest v) (v) ((0 v)))
				(KRecv 5 (lm_kRecv f) (f) ((0 f))) (KSeq 5 (lm_kSeq b g) (b g) ((1 g))) (KRun 5 (lm_kRun) () ()) (KThen 5 (lm_kThen f) (f) ((0 f)))
				(Ev 6 (lm_ev e g k) (e g k) ((1 g) (4 k))) (Rt 6 (lm_rt a k) (a k) ((0 a) (4 k))) (Ap 6 (lm_ap f a k) (f a k) ((0 f) (0 a) (4 k)))))
		(define (conj ss) (if (null? (cdr ss)) (car ss) (str "(" (car ss) " /\\ " (conj (cdr ss)) ")")))
		(define (binds names s) (foldr (λ (x s) (str "E. " x " " s)) s names))
		(define numerals '("mz" "u1" "u2" "(Tb1 u1)" "u4" "(Tb1 u2)" "(Tb0 (Tb1 u1))"))
		(define F
			(fold
				(λ (u r)
					(lets ((n (λ (s) (named s (car r)))) (kind (cadr r)) (form (caddr r)) (ns (list-ref r 3)) (parts (list-ref r 4)) (old (map cadr parts))
							(other (let loop ((t form)) (cond ((pair? t) (map loop t)) ((memq t old) (second t)) (else t))))
							(all (append ns '(y))) (like (λ (on) (fold (λ (s x) (str s " " (on x))) (str (n "lfzLike")) all)))
							(body (binds (map second old) (conj (cons (str "y = " (show other)) (map (λ (p) (same (car p) (second (cadr p)) (cadr p))) parts)))))
							(from (n "lfzFrom"))
							(u (put u 'decls (cons (list 'def (n "lfzLike") 'local
								(def-text (n "lfzLike") (cons (append all '(class)) (if (null? old) '() (list (cons 'dummy (append (map second old) '(set)))))) 'wff (if (= kind 0) (str body " \\/ lfwSus y") body)) #false) (get u 'decls '()))))
							(u (add-theorem u from (list (append all '(x1 j1 set)) '(bound z1 set))
								(str "(A. z1 (z1 es. j1 -> z1 ec. sxuOf lfrRule) /\\ lfrStep j1 x1) /\\ x1 = pr " (list-ref numerals kind) " (pr y " (show form) ") -> " (like (λ (x) x)))
								'(:steps (by decide lfrGives lfrStops (same lfrGivesC lfrStopsC lfrIsRecC lfPlainC)))))
							(u (add-theorem u (n "lfzOf") (list (append all '(set))) (str (same kind 'y form) " -> " (like (λ (x) x)))
								`(!! sxuInv x1 j1 z1 lfrMono (Lsyl (!! ,from z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfrStepAt) ,(snd 'anl))) anr))))))
						(add-lifted u (n "lfzBy") (n "lfzOf") all (λ (on) (same kind (on 'y) (on form))) like)))
				F rights))
		(define inverses (map (λ (r) (named "lfzBy" (car r))) rights))
		# what is known of related things from the eager side, and of tidy ones
		(define (add-from-eager u name binders stmt . more)
			(let ((under (λ (tag) (foldr append '() (map cdr (filter (λ (x) (and (pair? x) (eq? (car x) tag))) more))))))
				(apply add-tidy (append (ilist u name binders stmt (remove pair? more))
					(list (append '(through lfyNoSus lfwFromNull) (append (under 'through) inverses)) (cons 'back (under 'back)) (cons 'same (under 'same)))))))

		# -- 1 value for 1 value
		(def F local lfzOne ((A V class) (dummy x set)) wff (str "E. x (A = lm_one x /\\ (" (same 0 'x 'V) " /\\ " (tidy 0 'x) "))"))
		(define F (add-from-eager F 'lfzOneOf '((a v set)) (str (same 0 'a '(lm_one v)) " /\\ " (tidy 7 'a) " -> lfzOne a v")))

		# -- The parameters of a call: the arguments that stand for ones that fit do so in each environment
		(def F local lfzFits ((Q B class) (dummy j k set)) wff #"A. k E. j lm_binds Q B k j")
		(theorem F lfzFitsC ((Q A R B class)) #"Q = R /\ A = B -> (lfzFits Q A <-> lfzFits R B)" (proof (by congr)))
		(theorem F lfzFitsEnd () #"mz = mz -> lfzFits lm_qEnd lm_nil"
			`(!! iald k1 (!! xPut j1 (! xSetS k1) (mpbird (Lsyl lmBindsC (iand (iand ,refl ,refl) (iand ,refl anr))) (La1i lfrBindEnd)))))
		(theorem F lfzFitsRest ((x b set)) #"mz = mz -> lfzFits (lm_qRest x) b" '(!! iald k1 (!! xPut j1 (smSetSet xSetS (xSetP xSetS xSetS)) (Lsyl lfrBindRest anr))))
		(theorem F lfzFitsArg ((x q v b set)) #"lfzFits q b -> lfzFits (lm_qArg x q) (lm_pair v b)"
			`(!! iald k1 (!! opsUse e1 (La1i (smSetSet xSetS (xSetP xSetS xSetS)))
				,(open '(Lsyl (!! eal e1) anl)
					(list '(j1)
						`(!! xPut j2 (! xSetS j1)
							(mpbird (Lsyl lmBindsC (iand (iand ,refl ,refl) (iand ,refl anr)))
								(Lsyl lfrBindArg (mpbid (Lsyl lmBindsC (iand (iand ,refl ,refl) (iand ,(at 3 1) ,refl))) ,(at 2 1))))))))))
		(define F (add-lifted F 'lfzMkRest 'lfzFitsRest '(x b) (λ (on) "mz = mz") (λ (on) (str "lfzFits (lm_qRest " (on 'x) ") " (on 'b)))))
		(define F
			(add-lifted F 'lfzMkArg 'lfzFitsArg '(x q v b) (λ (on) (str "lfzFits " (on 'q) " " (on 'b))) (λ (on) (str "lfzFits (lm_qArg " (on 'x) " " (on 'q) ") (lm_pair " (on 'v) " " (on 'b) ")"))))
		(define over (append '(through lfyNoSus lfwFromNull) inverses))
		(define F
			(add-induction F "lfzBind" "lm_bindRule" "klRows" 'klRowsAt '(q a g h b) '(lm_bind q a g h) (λ (on) (str (same 0 (on 'b) (on 'a)) " /\\ " (tidy 7 (on 'b))))
				(λ (on) (str "lfzFits " (on 'q) " " (on 'b))) (append over '(lfzBindBy)) '(back lfzFitsEnd lfzMkRest lfzMkArg) '(same lfzFitsC)))

		# -- A list of values is one of them where nothing in it is a suspension
		(def F local lfzListed ((M class)) wff #"lm_isList M \/ lf_holds M")
		(define F (add-theorem F 'lfzAtNil '((y i set)) #"mz = mz /\ y = lm_nil -> lfyListRow i y" '(:steps (by decide))))
		(theorem F lfzListAt ((i y set)) #"lfyListRow i y -> iterEdge i y lm_listRule" '(bi2i lfyListRowAt))
		(theorem F lfzNil () #"mz = mz -> lm_isList lm_nil" `(sylc (!! sx_indI0c y (exp (!! iald i (Lsyl lfzListAt lfzAtNil)))) Lid (La1i ,(tset '(0 . 0)))))
		(theorem F lfzAtPair ((v l x z w y i set))
			#"((((((lm_isList l /\ x = l) /\ z = l) /\ w = l) /\ y = lm_pair v l) /\ x es. i) /\ z es. i) /\ w es. i -> lfyListRow i y"
			`(orrd (!! xPut v1 (! xSetS v) (!! xPut a1 (! xSetS x)
				(iand (mpbird (Lsyl elemEq (Lsyl (bi1i mSetEq) anr)) ,(at 9 5)) ,(tr (at 9 4) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) ,(tr (sym (at 9 1)) (sym (at 2 2)))))))))))
		(theorem F lfzPair ((v l set)) #"lm_isList l -> lm_isList (lm_pair v l)"
			`(!! lfrCloseAny x z w y i ,(tset '(2 v . l)) (iand Lid (iand Lid Lid)) (Lsyl lfzListAt lfzAtPair)))
		(define F (add-lifted F 'lfzMkPair 'lfzPair '(v l) (λ (on) (str "lm_isList " (on 'l))) (λ (on) (str "lm_isList (lm_pair " (on 'v) " " (on 'l) ")"))))
		(define F (add-theorem F 'lfzPutSelf '((s v y i set)) #"mz = mz /\ y = lf_put s v s v -> lfePut i y" '(:steps (by decide))))
		(theorem F lfzInSelf ((s v set)) #"lf_inList s v s v"
			`(ax_mp mEqId (sylc (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i lfePutAt) lfzPutSelf)))) Lid (La1i ,(tset '((s . v) s . v))))))
		(theorem F lfzHoldsSelf ((s set)) #"lfwSus s -> lf_holds s"
			(open 'Lid
				(list '(e g)
					`(!! opsUse v (La1i ,(num-set 0)) (Lsyl lfwHoldsSome (iand (iand (La1i lfzInSelf) ,(at 2 1)) anr))))))
		(define holds '(lfzHoldsSelf lfwAtHead lfwAtTail))
		(define F
			(add-induction F "lfzAll" "lm_listRule" "lfyListRow" 'lfyListRowAt '(l m) 'l (λ (on) (str (same 0 (on 'm) (on 'l)) " /\\ " (tidy 0 (on 'm)))) (λ (on) (str "lfzListed " (on 'm)))
				'lm_isList 'lf_holds 'lfwSus (append over '(lfzAllBy)) (append '(back lfzNil lfzMkPair) holds) '(same lfcListC lfcHoldsC lfySusC)))
		(theorem F lfzLists ((l m set)) (str "lm_isList l /\\ (" (same 0 'm 'l) " /\\ " (tidy 0 'm) ") -> lfzListed m") 'lfzAllOf)

		# -- What stands for a list of octets is that list, or has a suspension
		(def F local lfzSameList ((M L class)) wff #"M = L \/ lf_holds M")
		(theorem F lfzSameListC ((M L N K class)) #"M = N /\ L = K -> (lfzSameList M L <-> lfzSameList N K)" (proof (by congr)))
		(def F local lfzOct ((T class) (dummy l m s set)) wff (str "A. l A. s A. m (T = pr l s -> sxrSeq s /\\ (" (same 0 'm 'l) " -> lfzSameList m l))"))
		(def F local lfzOcts ((dummy t set)) class #"{t | lfzOct t}")
		(theorem F lfzOctC ((T S class)) #"T = S -> (lfzOct T <-> lfzOct S)" (proof (by congr)))
		(theorem F lfzOctAt ((T class)) #"T e. lfzOcts -> lfzOct T" '(!! sx_abE t v lfzOctC))
		(theorem F lfzOctIn ((y set)) #"lfzOct y -> y ec. lfzOcts" '(bi2i (ax_mp mEqId (!! indBeta t lfzOctC))))
		(define (oct-of m body)
			(inst '(l1 s1 m1) (list 'l 's m) '(Lsyl lfzOctAt anl) (λ (p) (body `(Lmpd (sylc xPairEq ,(sym (at 3 1)) ,(sym (at 3 2))) ,p)))))
		(theorem F lfzOctUse ((l s m set)) (str "pr l s e. lfzOcts /\\ " (same 0 'm 'l) " -> lfzSameList m l")
			(oct-of 'm
				(λ (p) `(mpbid (Lsyl lfzSameListC (iand ,(at 3 3) ,(at 3 1))) (Lmpd (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,(at 3 3) ,(at 3 1)))) ,(snd (up 3))) ,(snd p))))))
		(theorem F lfzOctSeqAnd ((l s set)) #"pr l s e. lfzOcts /\ mz = mz -> sxrSeq s" (oct-of 'l (λ (p) `(mpbid (Lsyl sxrSeqC ,(at 3 2)) ,(fst p)))))
		(theorem F lfzOctSeq ((l s set)) #"pr l s e. lfzOcts -> sxrSeq s" '(Lsyl lfzOctSeqAnd (iand Lid (La1i mEqId))))
		(define F
			(add-from-eager F 'lfzOctStep '((i y l s m set) (bound z set)) (str "((A. z (z es. i -> z ec. lfzOcts) /\\ loNamed i y) /\\ y = pr l s) /\\ " (same 0 'm 'l) " -> lfzSameList m l")
				'sxrSeq 'word_below 'lf_holds 'lfwSus '(through lfwFromNat lfzOctUse) (cons 'back holds) '(same lfcHoldsC lfySusC)))
		(theorem F lfzOctAll ((X class)) #"sx_ind lp_octetsRule X -> X e. lfzOcts"
			(let ((named `(Lsyl (!! loName l2 s2 (Lsyl lfzOctSeq (sylc (!! sxuSub z) anl anr))) (iand ,(fst 'anl) (Lsyl (bi1i loOctAt) ,(snd 'anl))))))
				`(!! sx_indInd2 i y z (exp (Lsyl lfzOctIn (!! iald l (!! iald s (!! iald m (exp
					(iand (Lsyl loOrSeq (Lsyl loSeqsStep (iand ,named anr)))
						(exp (Lsyl (!! lfzOctStep z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl ,named anl)) ,(snd 'anl)) anr)))))))))))))
		(theorem F lfzOctets ((l s m set)) (str "lp_octets l s /\\ " (same 0 'm 'l) " -> lfzSameList m l") '(Lsyl lfzOctUse (anim1 lfzOctAll)))

		# -- The rows of the primitives. Those that say whether have an answer for each value
		(define asks
			'(("isNull" "y = lm_nil") ("isPair" "rwIsPair y") ("isInteger" "lp_isInt y") ("isSymbol" "rwIsSymbol y") ("isBoolean" "(y = lp_true \\/ y = lm_false)") ("isProcedure" "lp_isProc y")
				("isBytes" "rwIsBytes y") ("isTyped" "rwIsTyped y")))
		(define (either ss) (if (null? (cdr ss)) (car ss) (str "(" (car ss) " \\/ " (either (cdr ss)) ")")))
		(def F local lfzHas1 ((N Y class) (dummy v set)) wff #"E. v lp_unary N Y v")
		(define unary-closed '(rwIsPair lp_isInt rwIsSymbol lp_isProc rwIsBytes rwIsTyped lp_octets bytes_seq))
		(theorem F lfzOfUnary ((bound v set) (n y set)) #"rwUnary n y v -> lfzHas1 n y" '(!! iex v))
		# (NAME SETS WHERE RESULT ITS-SET)
		(define results
			'(("Car" (a d) "n = lp_car /\\ y = lm_pair a d" "a" a) ("Cdr" (a d) "n = lp_cdr /\\ y = lm_pair a d" "d" d) ("Name" (a b) "n = lp_typeName /\\ y = lp_typed a b" "a" a)
				("Inner" (a b) "n = lp_inner /\\ y = lp_typed a b" "b" b)))
		(define (add-result u name ns where value t)
			(lets ((at (named "lfzAt" name))
					(u (add-theorem u at (list (append ns '(n y v set))) (str "(" where ") /\\ v = " value " -> rwUnary n y v") `(:steps (by decide ,@unary-closed)))))
				(add-theorem u (named "lfz" name) (list (append ns '(n y set))) (str where " -> lfzHas1 n y") `(!! opsUse v1 (La1i ,(tset t)) (Lsyl (!! lfzOfUnary v1) ,at)))))
		(define F (fold (λ (u r) (apply add-result (cons u r))) F results))
		(define F
			(fold
				(λ (u a)
					(lets ((is (str "n = lp_" (car a))) (n (λ (s) (named "lfz" (car a) s)))
							(u (add-result u (n "Yes") '() (str is " /\\ " (cadr a)) "lp_true" '(7 . 0)))
							(u (add-result u (n "No") '() (str is " /\\ ~ " (cadr a)) "lm_false" '(1 . 0))))
						(add-theorem u (n "") '((n y set)) (str is " -> lfzHas1 n y")
							(cases* `(La1i (! em ,(cadr a))) `(Lsyl ,(named "lfz" (n "Yes")) Lid) `(Lsyl ,(named "lfz" (n "No")) Lid)))))
				F asks))
		# what Y may be where X, for which it stands, has an answer
		(def F local lfzAPair ((N M Y class) (dummy a b set)) wff #"E. a E. b (N = M /\ Y = lm_pair a b)")
		(def F local lfzATyped ((N M Y class) (dummy a b set)) wff #"E. a E. b (N = M /\ Y = lp_typed a b)")
		(def F local lfzASym ((N M Y class) (dummy a set)) wff #"E. a (N = M /\ Y = lp_sym a)")
		(def F local lfzCan ((N Y X class)) wff
			(str "(lfwSus Y \\/ (N = lp_ofList /\\ lf_holds Y)) \\/ "
				(either (append '("Y = X" "lfzAPair N lp_car Y" "lfzAPair N lp_cdr Y" "lfzATyped N lp_typeName Y" "lfzATyped N lp_inner Y") (map (λ (a) (str "N = lp_" (car a))) asks)))))
		(define F
			(add-from-eager F 'lfzCans '((n x y v set)) (str (same 0 'y 'x) " /\\ rwUnary n x v -> lfzCan n y x")
				'rwIsPair 'lp_isInt 'rwIsSymbol 'lp_isProc 'rwIsBytes 'rwIsTyped 'lp_octets 'bytes_seq 'lp_says 'lfwSus 'lf_holds '(through lfwFromBytes lfzOctets) '(same lfwOctetsC lfcHoldsC lfySusC)))
		(theorem F lfzUnary ((n x y v set)) (str (same 0 'y 'x) " /\\ lp_unary n x v -> lfzHas1 n y \\/ (lfwSus y \\/ (n = lp_ofList /\\ lf_holds y))")
			(lets ((of (λ (name) `(orld (Lsyl ,name anr)))) (some (λ (names name) (open 'anr (list names (of name)))))
					(whether (let loop ((as asks)) (if (null? (cdr as)) (of (named "lfz" (caar as))) (cases* 'anr (of (named "lfz" (caar as))) (loop (cdr as)))))))
				(cases* '(Lsyl lfzCans (anim2 rwUnaryOf))
					'(orrd anr)
					(cases* 'anr
						`(orld (!! xPut v1 (! xSetS v) (mpbird (Lsyl lfwUnaryC (iand ,refl (iand ,(at 2 1) anr))) ,(snd (up 3)))))
						(cases* 'anr (some '(a b) 'lfzCar) (cases* 'anr (some '(a b) 'lfzCdr) (cases* 'anr (some '(a b) 'lfzName) (cases* 'anr (some '(a b) 'lfzInner) whether))))))))
		(def F local lfzHas2 ((N Y C class) (dummy v set)) wff #"E. v (lp_binary N Y C v \/ lp_arith N Y C v \/ lp_bits N Y C v)")
		(theorem F lfzOfBinary ((bound v set) (n y c set)) #"lp_binary n y c v -> lfzHas2 n y c" '(Lsyl (!! iex v) (Lsyl orl orl)))
		(define results2
			'(("Cons" () "n = lp_cons /\\ mz = mz" "lm_pair y c" (2 y . c)) ("EqYes" () "n = lp_eq /\\ (y = c /\\ lp_small y)" "lp_true" (7 . 0))
				("EqNo" () "n = lp_eq /\\ ~ (y = c /\\ lp_small y)" "lm_false" (1 . 0)) ("Type" (a) "n = lp_type /\\ y = lp_sym a" "lp_typed y c" (11 y . c))))
		(define F
			(fold
				(λ (u r)
					(lets ((name (car r)) (ns (cadr r)) (where (caddr r)) (at (named "lfzAt" name))
							(u (add-theorem u at (list (append ns '(n y c v set))) (str "(" where ") /\\ v = " (cadddr r) " -> lp_binary n y c v") '(:steps (by decide lp_small x_seq bytes_at)))))
						(add-theorem u (named "lfz" name) (list (append ns '(n y c set))) (str where " -> lfzHas2 n y c") `(!! opsUse v1 (La1i ,(tset (list-ref r 4))) (Lsyl (!! lfzOfBinary v1) ,at)))))
				F results2))
		(def F local lfzCan2 ((N Y C X A class)) wff
			(str "(lfwSus Y \\/ lfwSus C) \\/ " (either '("(Y = X /\\ C = A)" "(N = lp_cons /\\ mz = mz)" "N = lp_eq" "lfzASym N lp_type Y"))))
		(define F
			(add-from-eager F 'lfzCans2 '((n x y a c v set)) (str "(" (same 0 'y 'x) " /\\ " (same 0 'c 'a) ") /\\ lp_binary n x a v -> lfzCan2 n y c x a")
				'lp_small 'x_seq 'bytes_at 'lp_says 'lfwSus '(through lfwFromBytes lfwFromNat lfwFromSym) '(same lfySusC)))
		(define sus2 "(lfwSus y \\/ lfwSus c)")
		(theorem F lfzBinary ((n x y a c v set)) (str "(" (same 0 'y 'x) " /\\ " (same 0 'c 'a) ") /\\ lp_binary n x a v -> lfzHas2 n y c \\/ " sus2)
			(let ((of (λ (name) `(orld (Lsyl ,name anr)))))
				(cases* 'lfzCans2
					'(orrd anr)
					(cases* 'anr
						`(orld (!! xPut v1 (! xSetS v) (orld (orld (mpbird (Lsyl lfwBinaryC (iand ,refl (iand ,(fst (at 2 1)) (iand ,(snd (at 2 1)) anr)))) ,(snd (up 3)))))))
						(cases* 'anr (of 'lfzCons)
							(cases* 'anr
								(cases* '(La1i (! em #"y = c /\ lp_small y")) `(orld (Lsyl lfzEqYes (iand ,(at 2 1) anr))) `(orld (Lsyl lfzEqNo (iand ,(at 2 1) anr))))
								(open 'anr (list '(a1) (of 'lfzType)))))))))
		(define (on-ints op) (str "(" (same 0 'y 'x) " /\\ " (same 0 'c 'a) ") /\\ " op " n x a v -> lfzHas2 n y c \\/ " sus2))
		(define (by-ints ints-of side cong)
			(note `(Lsyl ,ints-of anr)
				(cases* `(Lsyl lfwIntBack (iand ,(fst (fst (up 1))) ,(fst 'anr)))
					(cases* `(Lsyl lfwIntBack (iand ,(snd (fst (up 2))) ,(snd (at 2 1))))
						`(orld (!! xPut v1 (! xSetS v) ,(side `(mpbird (Lsyl ,cong (iand ,refl (iand ,(at 3 1) (iand ,(at 3 2) anr)))) ,(snd (up 4))))))
						'(orrd (orrd anr)))
					'(orrd (orld anr)))))
		(theorem F lfzArith ((n x y a c v set)) (on-ints "lp_arith") (by-ints 'lfwArithInts (λ (p) `(orld (orrd ,p))) 'lfwArithD))
		(theorem F lfzBits ((n x y a c v set)) (on-ints "lp_bits") (by-ints 'lfwBitsInts (λ (p) `(orrd ,p)) 'lfwBitsD))

		# -- So for all calls that give a value
		(def F local lfzHas ((N A class) (dummy v set)) wff #"E. v rwPure N A v")
		(def F local lfzOnList ((N A class) (dummy l set)) wff #"E. l (N = lp_ofList /\ (A = lm_one l /\ lf_holds l))")
		(def F local lfzCallable ((N A class)) wff #"lfzHas N A \/ (lf_holds A \/ lfzOnList N A)")
		(def F local lfzTwo ((B X Z class) (dummy c y set)) wff (str "E. y E. c (B = lp_two y c /\\ (" (same 0 'y 'X) " /\\ " (same 0 'c 'Z) "))"))
		(define F (add-from-eager F 'lfzTwoOf '((b x z set)) (str (same 0 'b '(lp_two x z)) " /\\ " (tidy 7 'b) " -> lfzTwo b x z")))
		(define (add-held u name ns stmt) (add-theorem u name (list (append ns '(set))) stmt '(:steps (by decide lfwSus (back lfwAtHead lfwAtTail) (same lfcHoldsC lfySusC)))))
		(define F (add-held F 'lfzHeld1 '(a y) #"a = lm_one y /\ lfwSus y -> lf_holds a"))
		(define F (add-held F 'lfzHeld2 '(a y c) #"a = lp_two y c /\ lfwSus y -> lf_holds a"))
		(define F (add-held F 'lfzHeld3 '(a y c) #"a = lp_two y c /\ lfwSus c -> lf_holds a"))
		(define (moved p k) `(mpbid (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,refl ,k))) ,p))
		(def F local lfzPure1 ((N A V class) (dummy x set)) wff #"E. x (A = lm_one x /\ lp_unary N x V)")
		(def F local lfzPure2 ((N A V class) (dummy x y set)) wff #"E. x E. y (A = lp_two x y /\ rwTwo N x y V)")
		(theorem F lfzPures ((n a v set)) #"rwPure n a v -> lfzPure1 n a v \/ lfzPure2 n a v" 'Lid)
		(theorem F lfzToPure ((n a v set)) #"lfzPure1 n a v \/ lfzPure2 n a v -> rwPure n a v" 'Lid)
		(theorem F lfzGives1 ((bound w y set) (n b set)) #"b = lm_one y /\ lp_unary n y w -> lfzCallable n b"
			`(orld (Lsyl (!! iex w) (Lsyl lfzToPure (orld ,(ex '(y) 'Lid))))))
		(theorem F lfzGives2 ((bound w y c set) (n b set)) #"b = lp_two y c /\ rwTwo n y c w -> lfzCallable n b"
			`(orld (Lsyl (!! iex w) (Lsyl lfzToPure (orrd ,(ex '(y c) 'Lid))))))
		(theorem F lfzHeld ((n b set)) #"lf_holds b -> lfzCallable n b" '(orrd (orld Lid)))
		(theorem F lfzListHeld ((bound y set) (n b set)) #"n = lp_ofList /\ (b = lm_one y /\ lf_holds y) -> lfzCallable n b" `(orrd (orrd ,(ex '(y) 'Lid))))
		(theorem F lfzCall ((n a b v set)) (str "((" (same 0 'b 'a) " /\\ " (tidy 7 'b) ") /\\ rwPure n a v) -> lfzCallable n b")
			(cases* '(Lsyl lfzPures anr)
				(open 'anr
					(list '(x)
						(open `(Lsyl lfzOneOf (iand ,(moved (fst (fst (up 2))) (fst 'anr)) ,(snd (fst (up 2)))))
							(list '(y)
								(cases* `(Lsyl lfzUnary (iand ,(fst (snd 'anr)) ,(snd (at 2 1))))
									(open 'anr (list '(w) `(Lsyl (!! lfzGives1 w y) (iand ,(fst (at 3 1)) anr))))
									(cases* 'anr
										`(Lsyl lfzHeld (Lsyl lfzHeld1 (iand ,(fst (at 3 1)) anr)))
										`(Lsyl (!! lfzListHeld y) (iand ,(fst 'anr) (iand ,(fst (at 3 1)) ,(snd 'anr))))))))))
				(open 'anr
					(list '(x z)
						(open `(Lsyl lfzTwoOf (iand ,(moved (fst (fst (up 2))) (fst 'anr)) ,(snd (fst (up 2)))))
							(list '(y c)
								(let ((finish
										(λ (which d)
											(let ((is (fst (at (+ d 2) 1))))
												(cases* `(Lsyl ,which (iand ,(snd (at d 1)) anr))
													(open 'anr (list '(w) `(Lsyl (!! lfzGives2 w y c) (iand ,is anr))))
													(cases* 'anr `(Lsyl lfzHeld (Lsyl lfzHeld2 (iand ,is anr))) `(Lsyl lfzHeld (Lsyl lfzHeld3 (iand ,is anr)))))))))
									(cases* (snd (at 2 1)) (cases* 'anr (finish 'lfzBinary 3) (finish 'lfzArith 3)) (finish 'lfzBits 2)))))))))
	))
