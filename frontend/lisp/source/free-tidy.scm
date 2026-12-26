# The states of the free machine that come from a text are tidy: what `lm_call` has is a spine, also in each closure and suspension, so that
# a call has a list of arguments, and only values in it may be suspensions. Of what `apply` gets in its last argument nothing is said
(define-library (frontend lisp source free-tidy)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (core form) def-text)
		(only (frontend lisp source once) grows)
		(only (frontend lisp source fine) add-theorem add-lifted show)
		(prefix (only (frontend lisp source free-looks) F) frontend/lisp/source/free-looks:))
	(export F tidy add-tidy add-induction)
	(begin
		(define F (unit "frontend/lisp/source/free-tidy"))
		(import-unit F frontend/lisp/source/free-looks:F)

		# -- The kinds: values 0, environments 1, recursive definitions 2, expressions 3, spines 4, continuations 5, those that wait for a list 6,
		# lists of values 7, states 8, waiting forms 9; of the reader: what is open 10, 1 of these 11
		(define numerals '("mz" "u1" "u2" "(Tb1 u1)" "u4" "(Tb1 u2)" "(Tb0 (Tb1 u1))" "(Tb1 (Tb1 u1))" "u8" "(Tb1 u4)" "(Tb0 (Tb1 u2))" "(Tb1 (Tb1 u2))"))
		(define (of-kind k x) (str "pr " (list-ref numerals k) " " (show x)))
		(define (tidy k x) (str "sx_ind lfyRule (" (of-kind k x) ")"))
		(define (in k x) (str (of-kind k x) " e. i"))
		(define (conj ss) (if (null? (cdr ss)) (car ss) (str "(" (car ss) " /\\ " (conj (cdr ss)) ")")))
		# NAME KIND FORM TUPLE NAMES PARTS, a part being `(KIND NAME)`
		(define rows
			'((Pair 0 (lm_pair a d) (2 a . d) (a d) ((0 a) (0 d)))
				(Clo 0 (lm_clo q b r g) (3 (q . b) r . g) (q b r g) ((2 r) (1 g) (3 b)))
				(Typed 0 (lp_typed (lp_sym n) x) (11 (10 . n) . x) (n x) ((0 x)))
				(Sus 0 (lf_sus e g) (12 e . g) (e g) ((3 e) (1 g)))
				(Env0 1 (mz) 0 () ())
				(EnvSet 1 (yb_set g x v) (set g x v) (g x v) ((1 g) (0 v)))
				(Recs0 2 (mz) 0 () ())
				(RecsSet 2 (yb_set r x (pr q b)) (set r x (q . b)) (r x q b) ((2 r) (3 b)))
				(Var 3 (lm_var x) (0 . x) (x) ())
				(Const 3 (lm_const v) (1 . v) (v) ((0 v)))
				(Lam 3 (lm_lam q b) (2 q . b) (q b) ((3 b)))
				(Rec 3 (lm_rec r b) (3 r . b) (r b) ((2 r) (3 b)))
				(If 3 (lm_if a b d) (4 a b . d) (a b d) ((3 a) (3 b) (3 d)))
				(Call 3 (lm_call a) (5 . a) (a) ((4 a)))
				(Seq 3 (lm_seq a b) (8 a . b) (a b) ((3 a) (3 b)))
				(End 4 (lm_end) (6 . 0) () ())
				(Arg 4 (lm_arg a b) (7 a . b) (a b) ((3 a) (4 b)))
				(Kont0 5 (mz) 0 () ())
				(Kont 5 (pr d k) (d . k) (d k) ((9 d) (5 k)))
				(KArg 5 (pr (lm_kArg b g) k) ((2 b . g) . k) (b g k) ((4 b) (1 g) (6 k)))
				(KLook 5 (pr (lf_kLook (lf_sus a b) s) mz) ((8 (12 a . b) . s) . 0) (a b s) ((8 s)))
				(KCall 6 (pr lm_kCall k) ((0 . 0) . k) (k) ((5 k)))
				(KRest 6 (pr (lm_kRest v) k) ((3 . v) . k) (v k) ((0 v) (6 k)))
				(Nil 7 (lm_nil) (0 . 0) () ())
				(Cons 7 (lm_pair a d) (2 a . d) (a d) ((0 a) (7 d)))
				(Done 8 (mz) 0 () ())
				(Ev 8 (lm_ev e g k) (0 e g . k) (e g k) ((3 e) (1 g) (5 k)))
				(EvArgs 8 (lm_ev e g k) (0 e g . k) (e g k) ((4 e) (1 g) (6 k)))
				(Rt 8 (lm_rt a k) (1 a . k) (a k) ((7 a) (5 k)))
				(RtArgs 8 (lm_rt (lm_one a) k) (1 (2 a 0 . 0) . k) (a k) ((7 a) (6 k)))
				(Ap 8 (lm_ap f a k) (2 f a . k) (f a k) ((0 f) (7 a) (5 k)))
				(KIf 9 (lm_kIf b d g) (1 b d . g) (b d g) ((3 b) (3 d) (1 g)))
				(KRecv 9 (lm_kRecv f) (4 . f) (f) ((0 f)))
				(KSeq 9 (lm_kSeq b g) (5 b . g) (b g) ((3 b) (1 g)))
				(KRun 9 (lm_kRun) (6 . 0) () ())
				(KThen 9 (lm_kThen f) (7 . f) (f) ((0 f)))
				(Stack0 10 (mz) 0 () ())
				(Stack 10 (pr d k) (d . k) (d k) ((11 d) (10 k)))
				(Open 11 (lr_open q a) (0 q . a) (q a) ((0 a)))
				(Tail 11 (lr_tail a) (1 . a) (a) ((0 a)))
				(Shut 11 (lr_shut a d) (2 a . d) (a d) ((0 a) (0 d)))
				(Mark 11 (lr_mark x) (3 . x) (x) ((0 x)))))
		(define (kind r) (list-ref r 1))
		(define (form r) (list-ref r 2))
		(define (names r) (list-ref r 4))
		(define (parts r) (list-ref r 5))
		(define (binds names s) (foldr (λ (x s) (str "E. " x " " s)) s names))
		(define (row-text r)
			(let ((is (str "y = " (of-kind (kind r) (form r)))))
				(binds (names r) (if (null? (parts r)) is (str "(" (conj (map (λ (p) (in (car p) (cadr p))) (parts r))) " /\\ " is ")")))))
		(define first-rows (list #"E. n E. x (lfPlain n /\ y = pr mz (pr n x))" #"E. r E. g ((pr u2 r e. i /\ pr u1 g e. i) /\ lfIsRec y r g)"))
		(define all-rows (append first-rows (map row-text rows)))
		(def F local lfyStep ((i y set) (dummy a b d e f g k n q r s v x set)) wff (foldr (λ (s l) (if (equal? l "") s (str s " \\/ " l))) "" all-rows))
		(def F local lfyRule ((dummy i y set)) class #"relationClass i y (lfyStep i y)")
		(theorem F lfyStepC ((i y j x set)) #"i = j /\ y = x -> (lfyStep i y <-> lfyStep j x)" (proof (by congr)))
		(theorem F lfyStepAt ((i y set)) #"iterEdge i y lfyRule <-> lfyStep i y" `(!! relationAt i1 y1 @ exp @ Lsyl lfyStepC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(define closed '(lfPlain lfIsRec (same lfPlainC lfIsRecC)))
		(theorem F lfyStepMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lfyStep r y -> lfyStep s y" `(:steps (by decide ,@closed)))
		(theorem F lfyMono () #"sx_mono lfyRule" (grows 'lfyStepAt 'lfyStepMore))

		# -- `lfyInNAME`: the FORM of a row is tidy if its parts are
		(define (named s r) (string->symbol (str s (car r))))
		(define (sets names) (if (null? names) '() (list (append names '(set)))))
		(define (list-of-3 l) (case (length l) ((1) (list (car l) (car l) (car l))) ((2) (list (car l) (cadr l) (cadr l))) (else l)))
		(define (row-set r)
			(let ((k (kind r)) (t (list-ref r 3)))
				(if (and (pair? t) (eq? (car t) 'set))
					`(xSetP ,(num-set k) (smSetSet xSetS ,(tset (cons (list-ref t 2) (list-ref t 3)))))
					(tset (cons k t)))))
		(define decided `(:steps (by decide ,@closed)))
		(theorem F lfyLeaf ((G wff) (Y class) (bound y i set) (hy #"xSet Y") (h #"G /\ y = Y -> lfyStep i y")) #"G -> sx_ind lfyRule Y"
			'(sylc (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i lfyStepAt) h)))) Lid (La1i hy)))
		(define (add-leaf u r)
			(let ((u (add-theorem u (named "lfyAt" r) (append (sets (names r)) '((y1 i1 set))) (str "mz = mz /\\ y1 = " (of-kind (kind r) (form r)) " -> lfyStep i1 y1") decided)))
				(add-theorem u (named "lfyIn" r) (sets (names r)) (tidy (kind r) (form r)) `(ax_mp mEqId (!! lfyLeaf y1 i1 ,(row-set r) ,(named "lfyAt" r))))))
		(define (add-inner u r)
			(lets ((all (conj (map (λ (p) (tidy (car p) (cadr p))) (parts r)))) (ps (map (λ (p) (of-kind (car p) (cadr p))) (list-of-3 (parts r))))
					(where (str "((((((" all " /\\ x1 = " (car ps) ") /\\ z1 = " (cadr ps) ") /\\ w1 = " (caddr ps) ") /\\ y1 = " (of-kind (kind r) (form r)) ") /\\ x1 es. i1) /\\ z1 es. i1) /\\ w1 es. i1 -> lfyStep i1 y1"))
					(u (add-theorem u (named "lfyAt" r) (append (sets (names r)) '((x1 z1 w1 y1 i1 set))) where decided))
					(from (case (length (parts r)) ((1) '(iand Lid (iand Lid Lid))) ((2) (list 'iand (fst 'Lid) (list 'iand (snd 'Lid) (snd 'Lid)))) (else 'Lid))))
				(add-theorem u (named "lfyIn" r) (sets (names r)) (str all " -> " (tidy (kind r) (form r)))
					`(!! lfrCloseAny x1 z1 w1 y1 i1 ,(row-set r) ,from (Lsyl (bi2i lfyStepAt) ,(named "lfyAt" r))))))
		(define F (fold (λ (u r) ((if (null? (parts r)) add-leaf add-inner) u r)) F rows))
		(define F (add-theorem F 'lfyAtPlain '((n x y i set)) #"lfPlain n /\ y = pr mz (pr n x) -> lfyStep i y" decided))
		(theorem F lfyInPlain ((n x set)) (str "lfPlain n -> " (tidy 0 '(pr n x))) `(!! lfyLeaf y i ,(tset '(0 n . x)) lfyAtPlain))
		(define F
			(add-theorem F 'lfyAtRecEnv '((r g y0 x z w y i set))
				(str "((((((((" (tidy 2 'r) " /\\ " (tidy 1 'g) ") /\\ lfIsRec y0 r g) /\\ x = pr u2 r) /\\ z = pr u1 g) /\\ w = pr u1 g) /\\ y = y0) /\\ x es. i) /\\ z es. i) /\\ w es. i -> lfyStep i y") decided))
		(theorem F lfyInRecEnv ((r g y set)) (str "(" (tidy 2 'r) " /\\ " (tidy 1 'g) ") /\\ lfIsRec y r g -> sx_ind lfyRule y")
			`(!! lfrCloseAny x z w y1 i xSetS (iand ,(fst 'anl) (iand ,(snd 'anl) ,(snd 'anl))) (Lsyl (bi2i lfyStepAt) lfyAtRecEnv)))

		# -- `lfyOfNAME`: what is known of the parts of what is tidy
		(define (from-rules x like) (str "(A. z1 (z1 es. j1 -> z1 ec. sxuOf lfyRule) /\\ lfyStep j1 x1) /\\ x1 = " x " -> " like))
		(define (by-inverse step) `(!! sxuInv x1 j1 z1 lfyMono (Lsyl ,(list '!! step 'z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfyStepAt) ,(snd 'anl))) anr))))
		(define (add-inversion u name ns k form like)
			(let ((from (string->symbol (str name "From"))))
				(add-theorem
					(add-theorem u from (list (append ns '(x1 j1 set)) '(bound z1 set)) (from-rules (of-kind k form) like) '(:steps (by decide)))
					name (sets ns) (str (tidy k form) " -> " like) (by-inverse from))))
		(define (add-inverse u r) (add-inversion u (named "lfyOf" r) (names r) (kind r) (form r) (conj (map (λ (p) (tidy (car p) (cadr p))) (parts r)))))
		(define invertible
			(filter (λ (r) (memq (car r) '(Pair Clo Sus Const Lam Rec If Call Seq Arg KIf KRecv KSeq KThen Cons Ap Stack Open Tail Shut Mark))) rows))
		(define F (fold add-inverse F invertible))
		(define (either . ss) (foldr (λ (s l) (if (equal? l "") s (str s " \\/ " l))) "" ss))
		(def F local lfyNamed ((N X class) (dummy m set)) wff (str "E. m N = lp_sym m /\\ " (tidy 0 'X)))
		(define F (add-inversion F 'lfyOfTyped '(n x) 0 '(lp_typed n x) "lfyNamed n x"))
		(def F local lfyTop ((D K class) (dummy b g r e s set)) wff
			(either (str "(" (tidy 9 'D) " /\\ " (tidy 5 'K) ")")
				(str "E. b E. g (D = lm_kArg b g /\\ ((" (tidy 4 'b) " /\\ " (tidy 1 'g) ") /\\ " (tidy 6 'K) "))")
				(str "E. r E. e E. s (D = lf_kLook (lf_sus r e) s /\\ (K = mz /\\ " (tidy 8 's) "))")))
		(define F (add-inversion F 'lfyOfTop '(d k) 5 '(pr d k) "lfyTop d k"))
		(def F local lfyWants ((D K class) (dummy v set)) wff
			(either (str "(D = lm_kCall /\\ " (tidy 5 'K) ")") (str "E. v (D = lm_kRest v /\\ (" (tidy 0 'v) " /\\ " (tidy 6 'K) "))")))
		(define F (add-inversion F 'lfyOfWants '(d k) 6 '(pr d k) "lfyWants d k"))
		(define F (add-inversion F 'lfyOfNoWant '() 6 'mz "mz = u1"))
		(def F local lfyEvs ((E G K class)) wff
			(either (str "((" (tidy 3 'E) " /\\ " (tidy 1 'G) ") /\\ " (tidy 5 'K) ")") (str "((" (tidy 4 'E) " /\\ " (tidy 1 'G) ") /\\ " (tidy 6 'K) ")")))
		(define F (add-inversion F 'lfyOfEv '(e g k) 8 '(lm_ev e g k) "lfyEvs e g k"))
		(def F local lfyRts ((A K class) (dummy l set)) wff
			(either (str "(" (tidy 7 'A) " /\\ " (tidy 5 'K) ")") (str "E. l (A = lm_one l /\\ (" (tidy 7 'l) " /\\ " (tidy 6 'K) "))")))
		(define F (add-inversion F 'lfyOfRt '(a k) 8 '(lm_rt a k) "lfyRts a k"))
		# the shapes of a kind, by the number that they begin with
		(define (shape ns) (str "E. n E. x (T = pr n x /\\ (" (apply either (map (λ (n) (str "n = " (list-ref numerals n))) ns)) "))"))
		(def F local lfyExpr ((T class) (dummy n x set)) wff (shape '(0 1 2 3 4 5 8)))
		(def F local lfySpine ((T class) (dummy n x set)) wff (shape '(6 7)))
		(def F local lfyFrame ((T class) (dummy n x set)) wff (shape '(1 4 5 6 7)))
		(def F local lfyListy ((T class) (dummy n x set)) wff (shape '(0 2)))
		(define shapes '((Expr 3) (Spine 4) (Frame 9) (Listy 7)))
		(define F (fold (λ (u s) (add-inversion u (named "lfyOf" s) '(l) (cadr s) 'l (str (named "lfy" s) " l"))) F shapes))

		# -- The same for classes that are sets: `lfyMkNAME` and `lfyByNAME`
		(define (add-class-rule u r)
			(let ((all (λ (on) (conj (map (λ (p) (tidy (car p) (on (cadr p)))) (parts r))))) (is (λ (on) (tidy (kind r) (on (form r))))))
				(let ((u (add-lifted u (named "lfyMk" r) (named "lfyIn" r) (names r) (and (pair? (parts r)) all) is)))
					(if (memq r invertible) (add-lifted u (named "lfyBy" r) (named "lfyOf" r) (names r) is all) u))))
		(define F (fold add-class-rule F (filter (λ (r) (pair? (names r))) rows)))
		(define two-names
			(ilist (list 'lfyByTyped 'lfyOfTyped '(n x) 0 '(lp_typed n x) "lfyNamed") (list 'lfyByTop 'lfyOfTop '(d k) 5 '(pr d k) "lfyTop") (list 'lfyByWants 'lfyOfWants '(d k) 6 '(pr d k) "lfyWants")
				(list 'lfyByEv 'lfyOfEv '(e g k) 8 '(lm_ev e g k) "lfyEvs") (list 'lfyByRt 'lfyOfRt '(a k) 8 '(lm_rt a k) "lfyRts")
				(map (λ (s) (list (named "lfyBy" s) (named "lfyOf" s) '(l) (cadr s) 'l (str (named "lfy" s)))) shapes)))
		(define F
			(fold (λ (u l) (add-lifted u (car l) (cadr l) (caddr l) (λ (on) (tidy (list-ref l 3) (on (list-ref l 4)))) (λ (on) (foldr (λ (x s) (str s " " (on x))) (list-ref l 5) (reverse (caddr l))))))
				F two-names))
		(define F (add-lifted F 'lfyMkPlain 'lfyInPlain '(n x) (λ (on) (str "lfPlain " (on 'n))) (λ (on) (tidy 0 (on '(pr n x))))))
		(define takes (append '(lfyOfNoWant) (append (map car two-names) (map (λ (r) (named "lfyBy" r)) invertible))))
		(define makes (append '(lfyMkPlain) (map (λ (r) (named (if (null? (names r)) "lfyIn" "lfyMk") r)) rows)))
		(define (add-tidy u name binders stmt . more)
			(let ((under (λ (tag) (foldr append '() (map cdr (filter (λ (x) (and (pair? x) (eq? (car x) tag))) more))))))
				(add-theorem u name binders stmt
					`(:steps (by decide ,@(remove pair? more) (through ,@(under 'through) ,@takes) (back ,@(under 'back) ,@makes) (same ,@(under 'same)))))))

		# -- What an environment has for a name is tidy, and so is what definitions have. The part of an environment that they make is a set
		(def F local lfyDef ((A class) (dummy q b set)) wff (str "E. q E. b (A = pr q b /\\ " (tidy 3 'b) ")"))
		(def F local lfyHas ((P G X A class)) wff (str "(P = pr u1 G -> lfHas X A G -> " (tidy 0 'A) ") /\\ (P = pr u2 G -> lfHas X A G -> lfyDef A)"))
		(def F local lfyPart ((P S R G class)) wff #"P = pr u2 S -> lfPartIs S R G")
		(def F local lfyGood ((P class) (dummy a g x set)) wff #"A. g A. x A. a (lfyHas P g x a /\ lfyPart P g x a)")
		(def F local lfyGoods ((dummy p set)) class #"{p | sx_ind lfyRule p /\ lfyGood p}")
		(theorem F lfyGoodC ((P Q class)) #"P = Q -> (lfyGood P <-> lfyGood Q)" (proof (by congr)))
		(theorem F lfyBothC ((P Q G H X Y A B class)) #"P = Q /\ (G = H /\ (X = Y /\ A = B)) -> (lfyHas P G X A /\ lfyPart P G X A <-> lfyHas Q H Y B /\ lfyPart Q H Y B)" (proof (by congr)))
		(theorem F lfyGoodAt ((T class)) #"T e. lfyGoods -> sx_ind lfyRule T /\ lfyGood T" '(!! sx_abE p v (aneqd sx_indCong lfyGoodC)))
		(theorem F lfyGoodIn ((y set)) #"sx_ind lfyRule y /\ lfyGood y -> y ec. lfyGoods" '(bi2i (ax_mp mEqId (!! indBeta p (aneqd sx_indCong lfyGoodC)))))
		(theorem F lfyGoodUse ((P class) (g x a set)) #"P e. lfyGoods -> lfyHas P g x a /\ lfyPart P g x a"
			(inst '(g1 x1 a1) '(g x a) '(Lsyl anr lfyGoodAt)
				(λ (p) `(mpbid (Lsyl lfyBothC (iand ,refl (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))) ,p))))
		(theorem F lfyGoodEnv ((g x a set)) (str "pr u1 g e. lfyGoods /\\ lfHas x a g -> " (tidy 0 'a)) `(Lmpd anr (Lmpd ,refl (Lsyl anl (Lsyl anl (Lsyl lfyGoodUse anl))))))
		(theorem F lfyGoodRec ((g x a set)) #"pr u2 g e. lfyGoods /\ lfHas x a g -> lfyDef a" `(Lmpd anr (Lmpd ,refl (Lsyl anr (Lsyl anl (Lsyl lfyGoodUse anl))))))
		(theorem F lfyGoodPart ((s r g set)) #"pr u2 s e. lfyGoods -> lfPartIs s r g" `(Lmpd ,refl (Lsyl anr lfyGoodUse)))
		(define F
			(fold (λ (u k) (add-theorem u (string->symbol (str "lfyGood" k)) '((v set)) (str (of-kind k 'v) " e. lfyGoods -> " (tidy k 'v)) '(Lsyl anl lfyGoodAt)))
				F '(0 1 2 3)))
		(theorem F lfyDefPair ((a q b set)) (str "lfyDef a /\\ a = pr q b -> " (tidy 3 'b)) (proof (by decide)))
		(theorem F lfyGoodPair ((g x q b set)) (str "pr u2 g e. lfyGoods /\\ lfHas x (pr q b) g -> " (tidy 3 'b))
			`(!! opsUse a (La1i (xSetP xSetS xSetS)) (Lsyl lfyDefPair (iand (Lsyl lfyGoodRec (iand ,(fst 'anl) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) ,(snd 'anl)))) anr))))
		(theorem F lfyHasC ((X A G H class)) #"G = H -> (lfHas X A G <-> lfHas X A H)" (proof (by congr)))
		(theorem F lfyPartIsC ((S T R G class)) #"S = T -> (lfPartIs S R G <-> lfPartIs T R G)" (proof (by congr)))
		(define good-step "(A. z (z es. i -> z ec. lfyGoods) /\\ lfyStep i y)")
		(define F
			(add-tidy F 'lfyStepEnv '((i y g x a set) (bound z set)) (str "(" good-step " /\\ y = pr u1 g) /\\ lfHas x a g -> " (tidy 0 'a))
				'(through lfNone lfSplit lfRecSplit lfyGoodEnv lfyGoodPair lfyGood0 lfyGood1 lfyGood2 lfyGood3) '(same lfyHasC)))
		(define F
			(add-tidy F 'lfyStepDef '((i y g x a set) (bound z set)) (str "(" good-step " /\\ y = pr u2 g) /\\ lfHas x a g -> lfyDef a")
				'(through lfNone lfSplit2 lfyGoodRec lfyGood3) '(same lfyHasC)))
		(theorem F lfyPart0 ((r g set)) #"mz = mz -> lfPartIs mz r g" '(La1i (lmrPart0 xSetS)))
		(theorem F lfyPartSet ((s x q c r g set)) #"lfPartIs s r g -> lfPartIs (yb_set s x (pr q c)) r g" 'lfPartSet)
		(define F
			(add-tidy F 'lfyStepPart '((i y s r g set) (bound z set)) (str good-step " /\\ y = pr u2 s -> lfPartIs s r g")
				'(through lfyGoodPart) '(back lfyPart0 lfyPartSet) '(same lfyPartIsC)))
		(define F
			(add-tidy F 'lfyClosed '((i y set) (bound z set)) #"A. z (z es. i -> z ec. sxuOf lfyRule) /\ lfyStep i y -> sx_ind lfyRule y"
				'lfIsRec 'lfPlain '(through lfyInRecEnv)'(same lfPlainC lfIsRecC)))
		(theorem F lfyGoodFines ((i set) (bound z set)) #"A. z (z es. i -> z ec. lfyGoods) -> A. z (z es. i -> z ec. sxuOf lfyRule)"
			`(!! alimi z (imim2i (Lsyl (bi2i (ax_mp mEqId (!! indBeta p sx_indCong))) (Lsyl anl (Lsyl lfyGoodAt sx_elOf))))))
		(theorem F lfyGoodAll ((X class)) #"sx_ind lfyRule X -> X e. lfyGoods"
			(let ((step '(Lsyl (bi1i lfyStepAt) anr)))
				`(!! sx_indInd2 i y z (exp (Lsyl lfyGoodIn (iand
					(Lsyl (!! lfyClosed z) (iand (Lsyl (!! lfyGoodFines z) anl) ,step))
					(!! iald g (!! iald x (!! iald a (iand
						(iand (exp (exp (Lsyl (!! lfyStepEnv z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i lfyStepAt) ,(snd (fst 'anl)))) ,(snd 'anl)) anr))))
							(exp (exp (Lsyl (!! lfyStepDef z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i lfyStepAt) ,(snd (fst 'anl)))) ,(snd 'anl)) anr)))))
						(exp (Lsyl (!! lfyStepPart z) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfyStepAt) ,(snd 'anl))) anr)))))))))))))
		(theorem F lfyEnvGiven ((g x a set)) (str (tidy 1 'g) " /\\ pr x a e. g -> " (tidy 0 'a)) '(Lsyl lfyGoodEnv (anim1 lfyGoodAll)))
		(theorem F lfyRecEnvSet ((r g set)) (str (tidy 2 'r) " -> xSet (lm_recEnv r g)") '(Lsyl lfyGoodPart lfyGoodAll))
		(theorem F lfyRecEnv ((r g set)) (str (tidy 2 'r) " /\\ " (tidy 1 'g) " -> " (tidy 1 '(lm_recEnv r g)))
			`(!! opsUse h (Lsyl lfyRecEnvSet anl) (!! opsUse y (La1i (xSetP ,(num-set 1) (! xSetS h)))
				(mpbid (Lsyl sx_indCong ,(tr 'anr `(sylc xPairEq ,refl ,(at 2 1))))
					(Lsyl lfyInRecEnv (iand ,(up 2) (!! xPut k xSetS (iand ,(tr 'anr (at 3 1)) ,(tr (at 3 2) `(sylc xPairEq ,refl ,(sym 'anr)))))))))))

		# -- By induction on a rule, whose rows are STEP i y by AT: for what is made as FORM of NAMES, PREMISE gives
		# CONCLUSION, texts that take what renames. `N` is that for all, `NBy` its use for a premise of a row, `NOf` what comes out. MORE goes to
		# `decide` for the last row; a function in it adds what that needs besides
		(define (add-induction u n rule step at-rule ns form premise conclusion . more)
			(lets ((name (λ (s) (string->symbol (str n s)))) (id (λ (x) x)) (body (λ (on) (str (premise on) " -> " (conclusion on)))) (own (map (λ (x) (string->symbol (str x "1"))) ns)) (count (length ns))
					(to-own (λ (t) (let loop ((t t)) (cond ((pair? t) (cons (loop (car t)) (loop (cdr t)))) ((assq t (zip cons ns own)) => cdr) (else t)))))
					(are (conj (zip (λ (x y) (str x " = " y)) own ns)))
					(all (str (foldr (λ (x s) (str "A. " x " " s)) "" ns) "(T = " (show form) " -> " (body id) ")"))
					(def! (λ (u name binders kind value) (put u 'decls (cons (list 'def name 'local (def-text name binders kind value) #false) (get u 'decls '())))))
					(u (def! u (name "") (list '(T class) (cons 'dummy (append ns '(set)))) 'wff all))
					(u (def! u (name "s") '((dummy t set)) 'class (str "{t | " n " t}")))
					(u (add-theorem u (name "C") '((T S class)) (str "T = S -> (" n " T <-> " n " S)") '(:steps (by congr))))
					(u (add-theorem u (name "Same") (list (append ns (append own '(set)))) (str are " -> (("(body to-own) ") <-> (" (body id) "))") '(:steps (by congr))))
					(u (add-theorem u (name "FormSame") (list (append ns (append own '(set)))) (str are " -> "(show form) " = " (show (to-own form))) 
								(if (pair? form) '(:steps (by congr)) (sym (let loop ((l ns) (p 'Lid)) (cond ((null? (cdr l)) p) ((eq? (car l) form) (fst p)) (else (loop (cdr l) (snd p)))))))))
					(u (add-theorem u (name "At") '((T class)) (str "T e. " n "s -> " n " T") `(!! sx_abE t v ,(name "C"))))
					(u (add-theorem u (name "In") '((y set)) (str n " y -> y ec. " n "s") `(bi2i (ax_mp mEqId (!! indBeta t ,(name "C"))))))
					(facts (let loop ((l (iota 1 1 (+ count 1)))) (if (null? (cdr l)) (at count (car l)) `(iand ,(at count (car l)) ,(loop (cdr l))))))
					(u (add-theorem u (name "Use") (list (append ns '(set))) (str (show form) " e. " n "s -> " (body id))
							(inst own ns (name "At") (λ (p) `(mpbid (Lsyl ,(name "Same") ,facts) (Lmpd (Lsyl ,(name "FormSame") ,facts) ,p))))))
					(member (λ (on) (str "(" (show (on form)) " e. " n "s /\\ (" (premise on) "))")))
					(u (add-theorem u (name "UseAnd") (list (append ns '(set))) (str (member id) " -> " (conclusion id)) `(imp ,(name "Use"))))
					(u (add-lifted u (name "By") (name "UseAnd") ns member conclusion))
					(u (fold (λ (u add) (add u)) u (filter function? more))) (more (remove function? more))
					(u (apply add-tidy (ilist u (name "Step") (list (append '(i y) ns '(set)) '(bound z set))
						(str "((A. z (z es. i -> z ec. " n "s) /\\ " step " i y) /\\ y = " (show form) ") /\\ (" (premise id) ") -> " (conclusion id)) more)))
					(u (add-theorem u (name "All") '((X class)) (str "sx_ind " rule " X -> X e. " n "s")
							`(!! sx_indInd2 i y z (exp (Lsyl ,(name "In") ,(foldr (λ (x p) `(!! iald ,x ,p)) `(exp (exp (Lsyl (!! ,(name "Step") z) (iand (iand (iand ,(fst (fst 'anl)) (Lsyl (bi1i ,at-rule) ,(snd (fst 'anl)))) ,(snd 'anl)) anr)))) ns)))))))
				(add-theorem u (name "Of") (list (append ns '(set))) (str "sx_ind " rule " (" (show form) ") /\\ (" (premise id) ") -> " (conclusion id))
					`(Lsyl ,(name "UseAnd") (anim1 ,(name "All"))))))
		(define F
			(add-induction F "lfyVal" "lfyRule" "lfyStep" 'lfyStepAt '(l) '(pr (Tb1 (Tb1 u1)) l) (λ (on) (tidy 7 (on 'l))) (λ (on) (tidy 0 (on 'l)))
				'(through lfyValBy)))
		(theorem F lfyValue ((l set)) (str (tidy 7 'l) " -> " (tidy 0 'l)) '(Lsyl lfyValOf (iand Lid Lid)))
		(theorem F lfySusC ((A B class)) #"A = B -> (lfwSus A <-> lfwSus B)" (proof (by congr)))
		(theorem F lfyNoSus ((l set)) (str "lfwSus l /\\ " (tidy 7 'l) " -> mz = u1") (proof (by decide (through lfyOfListy))))
		(define F (add-lifted F 'lfyOfList 'lfyValue '(l) (λ (on) (tidy 7 (on 'l))) (λ (on) (tidy 0 (on 'l)))))
		(def F local lfyListRow ((i y set) (dummy v a set)) wff #"y = lm_nil \/ E. v E. a (a es. i /\ y = lm_pair v a)")
		(theorem F lfyListRowAt ((i y set)) #"iterEdge i y lm_listRule <-> lfyListRow i y" 
			(with-dummies (d1 d2) `(!! relationAt i1 y1 @ exp @ oreqd (Lsyl Teqeq1 ,(eqs 'anr)) (exeqd @ exeqd @ aneqd (Lsyl memREq anl) (Lsyl Teqeq1 ,(eqs 'anr))))))
		(define F
			(add-induction F "lfyIsList" "lm_listRule" "lfyListRow" 'lfyListRowAt '(l) 'l (λ (on) (tidy 0 (on 'l))) (λ (on) (tidy 7 (on 'l))) '(through lfyIsListBy)))
		(theorem F lfyListAnd ((l set)) (str "lm_isList l /\\ " (tidy 0 'l) " -> " (tidy 7 'l)) 'lfyIsListOf)

		# -- Arguments bound to parameters, and a suspension replaced in a list
		(define F
			(add-induction F "lfyBind" "lm_bindRule" "klRows" 'klRowsAt '(q a g h) '(lm_bind q a g h) (λ (on) (str (tidy 1 (on 'g)) " /\\ " (tidy 0 (on 'a)))) (λ (on) (tidy 1 (on 'h)))
				(λ (u)
					(add-theorem u 'lfyBindEnv '((q a g x v h set)) (str "lm_bind q a (yb_set g x v) h e. lfyBinds /\\ ((" (tidy 1 'g) " /\\ " (tidy 0 'v) ") /\\ " (tidy 0 'a) ") -> " (tidy 1 'h))
						'(Lsyl lfyBindBy (iand (La1i (iani xSetS (iani xSetS (iani (smSetSet xSetS (xSetP xSetS xSetS)) xSetS)))) (anim2 (anim1 lfyInEnvSet))))))
				'(through lfyBindEnv)))
		(theorem F lfyBound ((q a g h set)) (str "lm_binds q a g h /\\ (" (tidy 1 'g) " /\\ " (tidy 0 'a) ") -> " (tidy 1 'h)) 'lfyBindOf)
		(theorem F lfyBoundRec ((q a r g h set)) (str "lm_binds q a (lm_recEnv r g) h /\\ ((" (tidy 2 'r) " /\\ " (tidy 1 'g) ") /\\ " (tidy 0 'a) ") -> " (tidy 1 'h))
			`(!! opsUse e (Lsyl lfyRecEnvSet (Lsyl anl (Lsyl anl anr)))
				(Lsyl lfyBound (iand
					(mpbird (Lsyl lmBindsC (iand (iand ,refl ,refl) (iand anr ,refl))) ,(fst 'anl))
					(iand (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl anr)) (Lsyl lfyRecEnv ,(fst (snd 'anl)))) ,(snd (snd 'anl)))))))
		(define F
			(add-induction F "lfyPut" "lf_putRule" "lfePut" 'lfePutAt '(s v l m) '(lf_put s v l m)
				(λ (on) (str (tidy 0 (on 'v)) " /\\ " (tidy 0 (on 'l)))) (λ (on) (tidy 0 (on 'm))) '(through lfyPutBy)))
		(define F
			(add-induction F "lfyPutEach" "lf_putRule" "lfePut" 'lfePutAt '(s v l m) '(lf_put s v l m)
				(λ (on) (str "lfwSus " (on 's) " /\\ (" (tidy 0 (on 'v)) " /\\ " (tidy 7 (on 'l)) ")")) (λ (on) (tidy 7 (on 'm))) '(through lfyNoSus lfyPutEachBy) '(same lfySusC)))
		(define F
			(add-induction F "lfyHeld" "lf_putRule" "lfePut" 'lfePutAt '(s v l m) '(lf_put s v l m) (λ (on) (tidy 0 (on 'l))) (λ (on) (tidy 0 (on 's))) '(through lfyHeldBy)))
		(theorem F lfyHolds ((s v l m set)) (str "lf_inList s v l m /\\ " (tidy 0 'l) " -> " (tidy 0 's)) 'lfyHeldOf)
		(theorem F lfyPutVal ((s v l m set)) (str "lf_inList s v l m /\\ (" (tidy 0 'v) " /\\ " (tidy 0 'l) ") -> " (tidy 0 'm)) 'lfyPutOf)
		(theorem F lfyPutList ((s v l m set)) (str "lf_inList s v l m /\\ (lfwSus s /\\ (" (tidy 0 'v) " /\\ " (tidy 7 'l) ")) -> " (tidy 7 'm)) 'lfyPutEachOf)

		# -- The rows of the tables
		(define F (add-tidy F 'lfyDiff '((V A B class)) (str "lp_diff V A B -> " (tidy 0 'V)) 'finiteNat))
		(define F
			(add-tidy F 'lfyUnaryRow '((n x v set)) (str (tidy 0 'x) " /\\ rwUnary n x v -> " (tidy 0 'v))
				'rwIsPair 'rwIsSymbol 'rwIsBytes 'rwIsTyped 'lp_isInt 'lp_isProc 'lp_octets 'bytes_seq))
		(theorem F lfyUnary ((n x v set)) (str (tidy 0 'x) " /\\ lp_unary n x v -> " (tidy 0 'v)) '(Lsyl lfyUnaryRow (anim2 rwUnaryOf)))
		(define F
			(add-tidy F 'lfyBinary '((n x y v set)) (str "(" (tidy 0 'x) " /\\ " (tidy 0 'y) ") /\\ lp_binary n x y v -> " (tidy 0 'v)) 'lp_small 'x_seq 'bytes_at))
		(define F (add-tidy F 'lfyArith '((n x y v set)) (str "lp_arith n x y v -> " (tidy 0 'v)) '(through lfyDiff)))
		(define F (add-tidy F 'lfyInt '((v set)) (str "lp_isInt v -> " (tidy 0 'v)) '(through lfyDiff)))
		(theorem F lfyBits ((n x y v set)) (str "lp_bits n x y v -> " (tidy 0 'v)) '(Lsyl lfyInt (Lsyl anr lp_bitsInts)))
		(define F (add-tidy F 'lfyPure '((n a v set)) (str (tidy 7 'a) " /\\ rwPure n a v -> " (tidy 0 'v)) '(through lfyUnary lfyBinary lfyArith lfyBits)))
		(define F (add-tidy F 'lfyOperation '((n a e v set)) (str "lp_operation n a e v -> v = mz \\/ " (tidy 7 'v)) 'bytes_seq 'io_starts 'finiteNat))

		# -- The steps. What a look puts in the place of a suspension
		(define F (add-tidy F 'lfyListOne '((v set)) (str (tidy 0 'v) " -> " (tidy 7 '(lm_one v)))))
		(define F
			(fold
				(λ (u l)
					(add-tidy u (car l) (list (append (cadr l) '(set))) (str (tidy 8 's) " /\\ " (caddr l) " -> " (tidy 8 't))
						'lf_early 'lfwGives '(through lfyEnvGiven lfyBoundRec lfyListAnd lfyOfList lfyPure) '(back lfyRecEnvSet lfyRecEnv lfyOfList) '(same lfcListC lmBindsC)))
				F
				'((lfyGoEv (s t) "lm_evStep s t") (lfyGoRt (s t) "lm_rtStep s t") (lfyGoAp (s t) "lm_apStep s t") (lfyGoAct (s t) "lfcActs s t")
					(lfyGoPass (s t) "lfcPasses s t") (lfyGoWake (s t) "lfcWakes s t"))))
		(theorem F lfyRowC ((N A V M B W class)) #"N = M /\ (A = B /\ V = W) -> (rwPure N A V <-> rwPure M B W)" (proof (by congr)))
		(define F (add-tidy F 'lfyGoCalls '((s t set)) (str (tidy 8 's) " /\\ lfwCalls s t -> " (tidy 8 't)) 'rwPure 'lfwMakes 'lfcOther '(through lfyPure) '(back lfyListOne) '(same lfyRowC)))
		(define F
			(add-tidy F 'lfyRunRow '((n y a e v set)) (str "(rwOperation n y /\\ y = pr a (pr e v)) /\\ ~ v = mz -> " (tidy 7 'v)) '(through lfyOperation) '(same klOperationC)))
		(theorem F lfyRunFine ((n a e v set)) (str "pr n (pr a (pr e v)) e. lp_operations /\\ ~ v = mz -> " (tidy 7 'v))
			`(!! opsUse y1 (La1i (xSetP xSetS (xSetP xSetS xSetS)))
				(Lsyl lfyRunRow (iand (iand (Lsyl (bi1i rwOperationAt) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) ,(fst 'anl)))) anr) ,(snd 'anl)))))
		(define F (add-tidy F 'lfyGoRun '((s e t set)) (str (tidy 8 's) " /\\ lm_runStep lp_operations s e t -> " (tidy 8 't)) '(through lfyRunFine lfyOfList)))

		# a look: S is a suspension, and V a head form in its place
		(define F
			(add-tidy F 'lfyPutCall '((f s v a b set)) (str "(lf_inCall f s v a b /\\ lfwSus s) /\\ (" (tidy 0 'v) " /\\ " (tidy 7 'a) ") -> " (tidy 7 'b))
				'lf_inList '(through lfyNoSus lfyPutVal lfyPutList lfyOfList) '(back lfyListOne lfyOfList) '(same lfwInC)))
		(define F
			(add-tidy F 'lfyPutAction '((s v a b set)) (str "(lf_inAction s v a b /\\ lfwSus s) /\\ (" (tidy 0 'v) " /\\ " (tidy 0 'a) ") -> " (tidy 0 'b))
				'lf_inList '(through lfyNoSus lfyPutVal) '(same lfwInC)))
		(define F
			(add-tidy F 'lfyLooked '((s v t u set)) (str "(lf_looks s v t u /\\ lfwSus s) /\\ (" (tidy 0 'v) " /\\ " (tidy 8 't) ") -> " (tidy 8 'u))
				'lf_inCall 'lf_inAction '(through lfyNoSus lfyPutCall lfyPutAction) '(back lfyListOne) '(same lfcInCallC lfcInActionC)))
		(theorem F lfySusIs ((e g s set)) #"s = lf_sus e g /\ mz = mz -> lfwSus s" (proof (by decide)))
		(theorem F lfyLookedAt ((e g s v t u set)) (str "(lf_looks s v t u /\\ s = lf_sus e g) /\\ (" (tidy 0 'v) " /\\ " (tidy 8 't) ") -> " (tidy 8 'u))
			'(Lsyl lfyLooked (anim1 (anim2 (Lsyl lfySusIs (iand Lid (La1i mEqId)))))))
		(define F
			(fold
				(λ (u l)
					(add-tidy u (car l) (list (append (cadr l) '(set))) (str (caddr l) " /\\ " (tidy (car (cadddr l)) (cadr (cadddr l))) " -> " (tidy 0 's))
						(list-ref l 4) 'lf_inList (append '(through lfyHolds lfyOfList) (list-ref l 5))))
				F
				'((lfyHeldArgs (s v a b) "lf_inArgs s v a b" (0 a) lf_inList ()) (lfyHeldCall (f s v a b) "lf_inCall f s v a b" (0 a) lf_inArgs (lfyHeldArgs))
					(lfyHeldAction (s v a b) "lf_inAction s v a b" (0 a) lf_inArgs (lfyHeldArgs)))))
		(define F
			(add-tidy F 'lfyHeldLook '((s v t u set)) (str "lf_looks s v t u /\\ " (tidy 8 't) " -> " (tidy 0 's)) 'lf_inCall 'lf_inAction '(through lfyHeldCall lfyHeldAction lfyOfList)))
		(define F (add-lifted F 'lfyHeldOn 'lfyHeldLook '(s v t u) (λ (on) (str "(lf_looks " (on 's) " " (on 'v) " " (on 't) " " (on 'u) " /\\ " (tidy 8 (on 't)) ")")) (λ (on) (tidy 0 (on 's)))))
		(define F
			(add-tidy F 'lfyAsked '((e g s t set)) (str "(" (tidy 0 '(lf_sus e g)) " /\\ " (tidy 8 's) ") /\\ t = lm_ev e g (pr (lf_kLook (lf_sus e g) s) mz) -> " (tidy 8 't))))
		(theorem F lfyGoAsk ((s t set)) (str (tidy 8 's) " /\\ lfcAsks s t -> " (tidy 8 't))
			(open 'anr
				(list '(e1 g1 u1)
					`(Lsyl lfyAsked
						(iand (iand (Lsyl lfyHeldOn (iand (La1i (iani ,(tset '(12 e1 . g1)) (iani ,(num-set 0) (iani xSetS xSetS)))) (iand ,(fst 'anr) ,(fst (up 1))))) ,(fst (up 1)))
							,(snd 'anr))))))
		(define F
			(add-tidy F 'lfyGoTell '((s t set)) (str (tidy 8 's) " /\\ lfcTold s t -> " (tidy 8 't)) 'lfcHead '(through lfyLookedAt) '(same lfcLooksC)))
		(define (kept name . d) `(Lsyl ,name (iand ,(if (null? d) 'anl (fst (up (car d)))) anr)))
		(theorem F lfyGoLazy ((s t set)) (str (tidy 8 's) " /\\ lfcLazy s t -> " (tidy 8 't))
			(cases* 'anr (cases* 'anr (cases* 'anr (kept 'lfyGoPass 3) (kept 'lfyGoWake 3)) (kept 'lfyGoAsk 2)) (kept 'lfyGoTell 1)))
		(define F (add-tidy F 'lfyDone '((t set)) (str "mz = mz /\\ t = mz -> " (tidy 8 't))))
		(theorem F lfyGoMoves ((s t set)) (str (tidy 8 's) " /\\ lfcMoves s t -> " (tidy 8 't))
			(cases* '(La1i (! em #"t = mz"))
				'(Lsyl lfyDone (iand (La1i mEqId) anr))
				(note `(Lsyl lfwKinds (iand ,(snd (up 1)) anr))
					(cases* 'anr
						(cases* 'anr (cases* 'anr (kept 'lfyGoEv 5) (kept 'lfyGoRt 5)) (kept 'lfyGoAp 4))
						(cases* 'anr (kept 'lfyGoCalls 4) (kept 'lfyGoAct 4))))))
		(theorem F lfyGo ((s t set)) (str (tidy 8 's) " /\\ lfrFreeP s t -> " (tidy 8 't))
			(cases* '(Lsyl lfpKinds anr) `(Lsyl lfyGoMoves (iand ,(fst (up 1)) ,(snd 'anr))) (kept 'lfyGoLazy 1)))
	))
