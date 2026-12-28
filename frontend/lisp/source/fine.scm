# What a run is made of: values, environments, recursive definitions, expressions, continuations, their waiting forms and states, each
# with parts of the right kind; what the reader has open too. An environment of these gives 1 value for a name
(define-library (frontend lisp source fine)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(frontend sx text terms)
		(only (frontend sx source tac) tset tcong)
		(only (frontend lisp source once) grows)
		(prefix (only (frontend lisp source rec-env) F) frontend/lisp/source/rec-env:)
		(prefix (only (frontend lisp source names) F) frontend/lisp/source/names:)
		(prefix (only (frontend lisp source rows) F) frontend/lisp/source/rows:))
	(export F fine show add-theorem add-lifted upper makes takes)
	(begin
		(define F (unit "frontend/lisp/source/fine"))
		(import-unit F frontend/lisp/source/rec-env:F)
		(import-unit F frontend/lisp/source/names:F)
		(import-unit F frontend/lisp/source/rows:F)

		# -- The kinds: values 0, environments 1, recursive definitions 2, expressions 3, continuations 4, waiting forms 5, states 6;
		# of the reader: what is open 7, 1 of these 8
		(define (show t) (if (pair? t) (str "(" (foldr (λ (x s) (if (equal? s "") x (str x " " s))) "" (map show t)) ")") (str t)))
		(define (of-kind k x) (str "pr " (list-ref '("mz" "u1" "u2" "(Tb1 u1)" "u4" "(Tb1 u2)" "(Tb0 (Tb1 u1))" "(Tb1 (Tb1 u1))" "u8") k) " " (show x)))
		(define (fine k x) (str "sx_ind lfRule (" (of-kind k x) ")"))
		(define (in k x) (str (of-kind k x) " e. i"))
		(define (conj ss) (if (null? (cdr ss)) (car ss) (str "(" (car ss) " /\\ " (conj (cdr ss)) ")")))
		(define (iands ps) (if (null? (cdr ps)) (car ps) `(iand ,(car ps) ,(iands (cdr ps)))))
		# NAME KIND FORM TUPLE NAMES PARTS, a part being `(KIND NAME)`
		(define rows
			'((Pair 0 (lm_pair a d) (2 a . d) (a d) ((0 a) (0 d)))
				(Clo 0 (lm_clo q b r g) (3 (q . b) r . g) (q b r g) ((2 r) (1 g) (3 b)))
				(Typed 0 (lp_typed n x) (11 n . x) (n x) ((0 n) (0 x)))
				(Env0 1 (mz) 0 () ())
				(EnvSet 1 (yb_set g x v) (set g x v) (g x v) ((1 g) (0 v)))
				(Recs0 2 (mz) 0 () ())
				(RecsSet 2 (yb_set r x (pr q b)) (set r x (q . b)) (r x q b) ((2 r) (3 b)))
				(Var 3 (lm_var x) (0 . x) (x) ())
				(Const 3 (lm_const v) (1 . v) (v) ((0 v)))
				(Lam 3 (lm_lam q b) (2 q . b) (q b) ((3 b)))
				(Rec 3 (lm_rec r b) (3 r . b) (r b) ((2 r) (3 b)))
				(If 3 (lm_if a b d) (4 a b . d) (a b d) ((3 a) (3 b) (3 d)))
				(Call 3 (lm_call a) (5 . a) (a) ((3 a)))
				(End 3 (lm_end) (6 . 0) () ())
				(Arg 3 (lm_arg a b) (7 a . b) (a b) ((3 a) (3 b)))
				(Seq 3 (lm_seq a b) (8 a . b) (a b) ((3 a) (3 b)))
				(Kont0 4 (mz) 0 () ())
				(Kont 4 (pr d k) (d . k) (d k) ((5 d) (4 k)))
				(KCall 5 (lm_kCall) (0 . 0) () ())
				(KIf 5 (lm_kIf b d g) (1 b d . g) (b d g) ((3 b) (3 d) (1 g)))
				(KArg 5 (lm_kArg b g) (2 b . g) (b g) ((3 b) (1 g)))
				(KRest 5 (lm_kRest v) (3 . v) (v) ((0 v)))
				(KRecv 5 (lm_kRecv f) (4 . f) (f) ((0 f)))
				(KSeq 5 (lm_kSeq b g) (5 b . g) (b g) ((3 b) (1 g)))
				(KRun 5 (lm_kRun) (6 . 0) () ())
				(KThen 5 (lm_kThen f) (7 . f) (f) ((0 f)))
				(Done 6 (mz) 0 () ())
				(Ev 6 (lm_ev e g k) (0 e g . k) (e g k) ((3 e) (1 g) (4 k)))
				(Rt 6 (lm_rt a k) (1 a . k) (a k) ((0 a) (4 k)))
				(Ap 6 (lm_ap f a k) (2 f a . k) (f a k) ((0 f) (0 a) (4 k)))
				(Stack0 7 (mz) 0 () ())
				(Stack 7 (pr d k) (d . k) (d k) ((8 d) (7 k)))
				(Open 8 (lr_open q a) (0 q . a) (q a) ((0 a)))
				(Tail 8 (lr_tail a) (1 . a) (a) ((0 a)))
				(Shut 8 (lr_shut a d) (2 a . d) (a d) ((0 a) (0 d)))
				(Mark 8 (lr_mark x) (3 . x) (x) ((0 x)))))
		(define (kind r) (list-ref r 1))
		(define (names r) (list-ref r 4))
		(define (parts r) (list-ref r 5))
		(define (binds names s) (foldr (λ (x s) (str "E. " x " " s)) s names))
		(define (row-text r)
			(let ((is (str "y = " (of-kind (kind r) (list-ref r 2)))))
				(binds (names r) (if (null? (parts r)) is (str "(" (conj (map (λ (p) (in (car p) (cadr p))) (parts r))) " /\\ " is ")")))))
		(def F local lfPlain ((N class)) wff
			#"((N = mz \/ N = u1) \/ (N = u4 \/ N = Tb1 u2)) \/ (((N = Tb0 (Tb1 u1) \/ N = Tb1 (Tb1 u1)) \/ (N = u8 \/ N = Tb1 u4)) \/ (N = Tb0 (Tb1 u2) \/ N = Tb1 (Tb0 (Tb1 u1))))")
		(def F local lfIsRec ((Y R G class) (dummy h set)) wff #"E. h (h = lm_recEnv R G /\ Y = pr u1 h)")
		(define first-rows (list #"E. n E. x (lfPlain n /\ y = pr mz (pr n x))" #"E. r E. g ((pr u2 r e. i /\ pr u1 g e. i) /\ lfIsRec y r g)"))
		(define all-rows (append first-rows (map row-text rows)))
		(define count (length all-rows))
		(def F local lfStep ((i y set) (dummy a b d e f g k n q r v x set)) wff (foldr (λ (s l) (if (equal? l "") s (str s " \\/ " l))) "" all-rows))
		(def F local lfRule ((dummy i y set)) class #"relationClass i y (lfStep i y)")
		(theorem F lfStepC ((i y j x set)) #"i = j /\ y = x -> (lfStep i y <-> lfStep j x)" (proof (by congr)))
		(theorem F lfStepAt ((i y set)) #"iterEdge i y lfRule <-> lfStep i y"
			`(!! relationAt i1 y1 @ exp @ Lsyl lfStepC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(theorem F lfStepMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lfStep r y -> lfStep s y" (proof (by decide lfPlain lfIsRec)))
		(theorem F lfMono () #"sx_mono lfRule" (grows 'lfStepAt 'lfStepMore))

		# -- The rules of `lfRule`, 3 premises at most, and what is known of the parts
		(theorem F lfClose ((G wff) (X Z W Y class) (bound x z w y i set) (hy #"xSet Y") (hp #"G -> sx_ind lfRule X /\ (sx_ind lfRule Z /\ sx_ind lfRule W)")
				(h #"((((((G /\ x = X) /\ z = Z) /\ w = W) /\ y = Y) /\ x es. i) /\ z es. i) /\ w es. i -> lfStep i y"))
			#"G -> sx_ind lfRule Y"
			(let ((in (λ (d i p) `(Lsyl (bi1i sx_indS) (mpbird (Lsyl sx_indCong ,(at d i)) ,(p `(Lsyl hp ,(up d)))))))
					(x fst) (z (λ (p) (fst (snd p)))) (w (λ (p) (snd (snd p)))))
				`(!! opsUse x (Lsyl sx_indSet ,(x 'hp)) @ !! opsUse z (Lsyl sx_indSet ,(z '(Lsyl hp anl))) @ !! opsUse w (Lsyl sx_indSet ,(w `(Lsyl hp ,(up 2)))) @ !! opsUse y (La1i hy) @
					mpbid (Lsyl sx_indCong ,(at 4 4))
						(!! opsUse c ,(in 4 1 x) @ !! opsUse e ,(in 5 2 z) @ !! opsUse f ,(in 6 3 w) @
							!! opsUse u (La1i (! ws_hull2 c e u)) @ !! opsUse v (La1i (! ws_hull2 u f v)) @ !! opsUse d (La1i (! hullExists v y d)) @
							Lsyl sx_indOf @ Lsyl (!! lnIn3 i y) @ iand
								(iand
									(iand ,(at 10 5) (sylc ws_inclTr (sylc ws_inclTr ,(fst (at 10 8)) ,(fst (at 10 9))) ,(fst (at 10 10))))
									(iand
										(iand ,(at 10 6) (sylc ws_inclTr (sylc ws_inclTr ,(snd (at 10 8)) ,(fst (at 10 9))) ,(fst (at 10 10))))
										(iand ,(at 10 7) (sylc ws_inclTr ,(snd (at 10 9)) ,(fst (at 10 10))))))
								(iand ,(snd (at 10 10))
									(!! iald i @ exp @ exp @ exp @ Lsyl (bi2i lfStepAt) @ Lsyl h
										,(fold (λ (p i) `(iand ,p ,(at 13 i))) (up 13) '(1 2 3 4 11 12 13))))))))
		(theorem F lfLeaf ((G wff) (Y class) (bound y i set) (hy #"xSet Y") (h #"G /\ y = Y -> lfStep i y")) #"G -> sx_ind lfRule Y"
			'(sylc (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i lfStepAt) h)))) Lid (La1i hy)))
		(define (add-theorem u name binders stmt proof)
			(put u 'decls (cons (list 'theorem name 'local (assert-text "theorem" name binders stmt) (cons proof binders)) (get u 'decls '()))))
		(define (named s r . more) (string->symbol (foldr str "" (ilist s (car r) more))))
		(define (part p) (fine (car p) (cadr p)))
		(define (sets names) (if (null? names) '() (list (append names '(set)))))
		(define (list-of-3 l) (case (length l) ((1) (list (car l) (car l) (car l))) ((2) (list (car l) (cadr l) (cadr l))) (else l)))
		(define decided '(:steps (by decide lfPlain lfIsRec)))
		# that the tuple of a row is a set
		(define (row-set r)
			(let ((k (kind r)) (t (list-ref r 3)))
				(if (and (pair? t) (eq? (car t) 'set))
					`(xSetP ,(num-set k) (smSetSet xSetS ,(tset (cons (list-ref t 2) (list-ref t 3)))))
					(tset (cons k t)))))
		# `lfInNAME`: the FORM of a row is fine if its parts are; `lfOfNAME` is the other direction
		(define (add-leaf u r)
			(lets ((form (list-ref r 2))
					(u (add-theorem u (named "lfAt" r) (append (sets (names r)) '((y1 i1 set))) (str "mz = mz /\\ y1 = " (of-kind (kind r) form) " -> lfStep i1 y1") decided)))
				(add-theorem u (named "lfIn" r) (sets (names r)) (fine (kind r) form) `(ax_mp mEqId (!! lfLeaf y1 i1 ,(row-set r) ,(named "lfAt" r))))))
		(define (add-inner u r)
			(lets ((form (list-ref r 2)) (all (conj (map part (parts r))))
					(is (λ (x p) (str x " = " (of-kind (car p) (cadr p)) ") /\\ "))) (is3 (foldr string-append "" (zip is '("x1" "z1" "w1") (list-of-3 (parts r)))))
					(where (str "((((((" all " /\\ " is3 "y1 = " (of-kind (kind r) form) ") /\\ x1 es. i1) /\\ z1 es. i1) /\\ w1 es. i1 -> lfStep i1 y1"))
					(u (add-theorem u (named "lfAt" r) (append (sets (names r)) '((x1 z1 w1 y1 i1 set))) where decided))
					(from (case (length (parts r)) ((1) (iands '(Lid Lid Lid))) ((2) (iands (list (fst 'Lid) (snd 'Lid) (snd 'Lid)))) (else 'Lid))))
				(add-theorem u (named "lfIn" r) (sets (names r)) (str all " -> " (fine (kind r) form))
					`(!! lfClose x1 z1 w1 y1 i1 ,(row-set r) ,from ,(named "lfAt" r)))))
		(define F (fold (λ (u r) ((if (null? (parts r)) add-leaf add-inner) u r)) F rows))
		(theorem F lfPlainC ((M N class)) #"M = N -> (lfPlain M <-> lfPlain N)" (proof (by congr)))
		(theorem F lfIsRecC ((Y Z R S G H class)) #"Y = Z /\ (R = S /\ G = H) -> (lfIsRec Y R G <-> lfIsRec Z S H)" (proof (by congr)))
		(theorem F lfAtLeaf ((n x set) (bound n1 x1 y i set)) #"lfPlain n /\ y = pr mz (pr n x) -> lfStep i y"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8 d9 e1)
				(nth-or 0 count `(!! xPut n1 xSetS (!! xPut x1 xSetS (iand (mpbird (Lsyl lfPlainC ,(at 2 1)) ,(fst (up 2)))
					,(tr (snd (up 2)) `(sylc xPairEq ,refl (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2)))))))))))
		(theorem F lfInLeaf ((n x set)) (str "lfPlain n -> " (fine 0 '(pr n x))) `(!! lfLeaf y i ,(tset '(0 n . x)) (!! lfAtLeaf n1 x1)))
		(theorem F lfAtRecEnv ((r g y0 x z w y i set) (bound r1 g1 set))
			#"((((((((sx_ind lfRule (pr u2 r) /\ sx_ind lfRule (pr u1 g)) /\ lfIsRec y0 r g) /\ x = pr u2 r) /\ z = pr u1 g) /\ w = pr u1 g) /\ y = y0) /\ x es. i) /\ z es. i) /\ w es. i -> lfStep i y"
			(let ((in (λ (i j k) `(sylc xElL ,(tr (at 9 i) `(sylc xPairEq ,refl ,(sym (at 9 k)))) (Lsyl sx_elOf (Lsyl (bi2i mMember) ,(at 9 j)))))))
				(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8 d9 e1)
					(nth-or 1 count `(!! xPut r1 xSetS (!! xPut g1 xSetS
						(iand (iand ,(in 1 5 8) ,(in 2 6 9)) (mpbird (Lsyl lfIsRecC (iand ,(at 9 4) (iand ,(at 9 8) ,(at 9 9)))) ,(snd (up 9))))))))))
		(theorem F lfInRecEnv ((r g y set)) #"(sx_ind lfRule (pr u2 r) /\ sx_ind lfRule (pr u1 g)) /\ lfIsRec y r g -> sx_ind lfRule y"
			`(!! lfClose x z w y1 i xSetS (iand ,(fst 'anl) (iand ,(snd 'anl) ,(snd 'anl))) (!! lfAtRecEnv r1 g1)))

		(define (add-inverse u r)
			(lets ((all (conj (map part (parts r)))) (is (of-kind (kind r) (list-ref r 2)))
					(u (add-theorem u (named "lfFrom" r) (append (sets (names r)) '((x1 j1 set) (bound z1 set)))
							(str "(A. z1 (z1 es. j1 -> z1 ec. sxuOf lfRule) /\\ lfStep j1 x1) /\\ x1 = " is " -> " all) '(:steps (by decide)))))
				(add-theorem u (named "lfOf" r) (sets (names r)) (str (fine (kind r) (list-ref r 2)) " -> " all)
					`(!! sxuInv x1 j1 z1 lfMono (Lsyl ,(list '!! (named "lfFrom" r) 'z1) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfStepAt) ,(snd 'anl))) anr))))))
		(define invertible (filter (λ (r) (and (pair? (parts r)) (not (memq (car r) '(EnvSet RecsSet))))) rows))
		(define F (fold add-inverse F invertible))
		(define F
			(add-theorem F 'lfClosed '((i y set) (bound z set)) #"A. z (z es. i -> z ec. sxuOf lfRule) /\ lfStep i y -> sx_ind lfRule y"
				`(:steps (by decide lfPlain lfIsRec lfInRecEnv ,(ilist 'back 'lfInLeaf (map (λ (r) (named "lfIn" r)) rows))))))

		# -- An environment G has 1 value for a name, a fine one, and so do the definitions R, of which lm_recEnv makes a set
		(def F local lfHas ((X A G class)) wff #"pr X A e. G")
		(def F local lfIsDef ((A class) (dummy q b set)) wff #"E. q E. b (A = pr q b /\ sx_ind lfRule (pr (Tb1 u1) b))")
		(def F local lfOne ((X A B G class)) wff #"lfHas X B G -> A = B")
		(def F local lfEnvAt ((G X A class) (dummy b set)) wff #"lfHas X A G -> sx_ind lfRule (pr mz A) /\ A. b lfOne X A b G")
		(def F local lfRecAt ((G X A class) (dummy b set)) wff #"lfHas X A G -> lfIsDef A /\ A. b lfOne X A b G")
		(def F local lfPartIs ((S R G class)) wff #"xSet (lmrPart S R G)")
		(def F local lfEnvOk ((G class) (dummy x a set)) wff #"A. x A. a lfEnvAt G x a")
		(def F local lfRecOk ((R class) (dummy x a r g set)) wff #"A. x A. a lfRecAt R x a /\ A. r A. g lfPartIs R r g")
		(theorem F lfOneC ((X A B C G class)) #"B = C -> (lfOne X A B G <-> lfOne X A C G)" (proof (by congr)))
		(theorem F lfEnvAtC ((G X Y A B class)) #"X = Y /\ A = B -> (lfEnvAt G X A <-> lfEnvAt G Y B)" (proof (by congr)))
		(theorem F lfRecAtC ((G X Y A B class)) #"X = Y /\ A = B -> (lfRecAt G X A <-> lfRecAt G Y B)" (proof (by congr)))
		(theorem F lfPartC ((S X Y A B class)) #"X = Y /\ A = B -> (lfPartIs S X A <-> lfPartIs S Y B)" (proof (by congr)))
		# of `A. y A. c P` that P holds of 2 sets, C being its congruence
		(define (both c) `(!! get y (Lcom12 (!! get c (exp (exp (mpbid (Lsyl ,c (iand ,(eqs 'anr) ,(eqs 'anll))) anlr)))))))
		(theorem F lfOneAt ((x a b g set) (bound c set)) #"A. c lfOne x a c g -> lfOne x a b g" `(!! get c (exp (mpbid (Lsyl lfOneC ,(eqs 'anl)) anr))))
		(theorem F lfEnvAll ((g x a set) (bound y c set)) #"lfEnvOk g -> lfEnvAt g x a" (both 'lfEnvAtC))
		(theorem F lfRecAll ((g x a set) (bound y c set)) #"A. y A. c lfRecAt g y c -> lfRecAt g x a" (both 'lfRecAtC))
		(theorem F lfPartAll ((s r g set) (bound y c set)) #"A. y A. c lfPartIs s y c -> lfPartIs s r g" (both 'lfPartC))
		(define (one all) `(Lmpd ,(snd 'anr) (Lsyl (!! lfOneAt c) (Lsyl anr (Lmpd ,(fst 'anr) (Lsyl ,all anl))))))
		(define (given all) `(Lsyl anl (Lmpd anr (Lsyl ,all anl))))
		(theorem F lfEnvGive ((g x a set)) #"lfEnvOk g /\ lfHas x a g -> sx_ind lfRule (pr mz a)" (with-dummies (d1) (given '(!! lfEnvAll y c))))
		(theorem F lfEnvOne ((g x a b set)) #"lfEnvOk g /\ (lfHas x a g /\ lfHas x b g) -> a = b" (one '(!! lfEnvAll y c)))
		(theorem F lfRecGive ((g x a set)) #"lfRecOk g /\ lfHas x a g -> lfIsDef a" (with-dummies (d1 d2 d3) (given '(Lsyl (!! lfRecAll y c) anl))))
		(theorem F lfRecOne ((g x a b set)) #"lfRecOk g /\ (lfHas x a g /\ lfHas x b g) -> a = b" (with-dummies (d1 d2) (one '(Lsyl (!! lfRecAll y c) anl))))
		(theorem F lfRecSet ((s r g set)) #"lfRecOk s -> xSet (lmrPart s r g)" (with-dummies (d1 d2) '(Lsyl (!! lfPartAll y c) anr)))
		(theorem F lfEnvBuild ((H wff) (G class) (bound x a b set) (h #"H /\ lfHas x a G -> sx_ind lfRule (pr mz a)") (k #"H /\ (lfHas x a G /\ lfHas x b G) -> a = b"))
			#"H -> lfEnvOk G"
			'(!! iald x (!! iald a (exp (iand h (!! iald b (exp (Lsyl k (iand (Lsyl anl anl) (iand (Lsyl anr anl) anr))))))))))
		(theorem F lfRecBuild ((H wff) (G class) (bound x a b r g set) (h #"H /\ lfHas x a G -> lfIsDef a") (k #"H /\ (lfHas x a G /\ lfHas x b G) -> a = b")
				(s #"H -> xSet (lmrPart G r g)"))
			#"H -> lfRecOk G"
			'(iand (!! iald x (!! iald a (exp (iand h (!! iald b (exp (Lsyl k (iand (Lsyl anl anl) (iand (Lsyl anr anl) anr)))))))))
				(!! iald r (!! iald g s))))
		(theorem F lfNone ((x a set)) #"lfHas x a mz -> mz = u1" `(Lsyl xNone (iand ,refl Lid)))
		(theorem F lfSplit ((g x v y a set)) #"lfHas y a (yb_set g x v) -> (y = x /\ a = v) \/ (~ y = x /\ lfHas y a g)" '(bi1i (smSetAt xSetS xSetS)))
		(theorem F lfSplit2 ((g x q b y a set)) #"lfHas y a (yb_set g x (pr q b)) -> (y = x /\ a = pr q b) \/ (~ y = x /\ lfHas y a g)"
			'(bi1i (smSetAt xSetS xSetS)))
		(def F local lfSome ((X R class) (dummy p set)) wff #"E. p lfHas X p R")
		(def F local lfMade ((R G X A class) (dummy q b set)) wff #"E. q E. b (lfHas X (pr q b) R /\ A = lm_clo q b R G)")
		(theorem F lfRecSplit ((r g x a set)) #"lfHas x a (lm_recEnv r g) -> lfMade r g x a \/ (~ lfSome x r /\ lfHas x a g)" '(bi1i lmrPartAt))
		(theorem F lfSomeOf ((x q b r set)) #"lfHas x (pr q b) r -> lfSome x r"
			`(!! xPut p (xSetP xSetS xSetS) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) anl)))
		(define pair-is `(sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) (Lsyl anr anl)))
		(theorem F lfDefOf ((a q b set)) #"lfIsDef a /\ a = pr q b -> sx_ind lfRule (pr (Tb1 u1) b)" (proof (by decide)))
		(theorem F lfRecPair ((g x q b set)) #"lfRecOk g /\ lfHas x (pr q b) g -> sx_ind lfRule (pr (Tb1 u1) b)"
			`(!! opsUse a (La1i (xSetP xSetS xSetS)) (Lsyl lfDefOf (iand (Lsyl lfRecGive (iand ,(fst 'anl) ,pair-is)) anr))))
		(theorem F lfRecPairs ((g x q b p c set)) #"lfRecOk g /\ (lfHas x (pr q b) g /\ lfHas x (pr p c) g) -> q = p /\ b = c"
			(let ((is (λ (i side) `(sylc xElL (sylc xPairEq ,refl ,(sym (at 2 i))) ,(side (snd (up 2)))))))
				`(!! opsUse a (La1i (xSetP xSetS xSetS)) (!! opsUse d (La1i (xSetP xSetS xSetS))
					(xInjD xSetS xSetS xSetS xSetS
						,(tr (sym (at 2 1)) (tr `(Lsyl lfRecOne (iand ,(fst (up 2)) (iand ,(is 1 fst) ,(is 2 snd)))) (at 2 2))))))))

		# what makes them stays so
		(theorem F lfSetGive ((g x v y a set)) #"(lfEnvOk g /\ sx_ind lfRule (pr mz v)) /\ lfHas y a (yb_set g x v) -> sx_ind lfRule (pr mz a)"
			(proof (by decide lfHas lfEnvGive lfSplit)))
		(theorem F lfSetOne ((g x v y a b set)) #"(lfEnvOk g /\ sx_ind lfRule (pr mz v)) /\ (lfHas y a (yb_set g x v) /\ lfHas y b (yb_set g x v)) -> a = b"
			(proof (by decide lfHas lfEnvOne lfSplit)))
		(theorem F lfDefGive ((g x q c y a set)) #"(lfRecOk g /\ sx_ind lfRule (pr (Tb1 u1) c)) /\ lfHas y a (yb_set g x (pr q c)) -> lfIsDef a"
			(proof (by decide lfHas lfRecGive lfSplit2)))
		(theorem F lfDefOne ((g x q c y a b set))
			#"(lfRecOk g /\ sx_ind lfRule (pr (Tb1 u1) c)) /\ (lfHas y a (yb_set g x (pr q c)) /\ lfHas y b (yb_set g x (pr q c))) -> a = b"
			(proof (by decide lfHas lfRecOne lfSplit2)))
		(def F local lfTogether ((R G class)) wff #"(lfRecOk R /\ sx_ind lfRule (pr u2 R)) /\ (lfEnvOk G /\ sx_ind lfRule (pr u1 G))")
		(theorem F lfRecEnvGive ((r g y a set)) #"lfTogether r g /\ lfHas y a (lm_recEnv r g) -> sx_ind lfRule (pr mz a)"
			(proof (by decide lfHas lfRecPair lfEnvGive lfRecSplit (back lfInClo))))
		(theorem F lfRecEnvOne ((r g y a b set)) #"lfTogether r g /\ (lfHas y a (lm_recEnv r g) /\ lfHas y b (lm_recEnv r g)) -> a = b"
			(proof (by decide lfHas lfRecPairs lfSomeOf lfSome lfEnvOne lfRecSplit)))

		(theorem F lfEnvZero ((H wff)) #"H -> lfEnvOk mz"
			`(!! lfEnvBuild x a b (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfNone anr)) (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfNone ,(fst 'anr)))))
		(theorem F lfEnvSet ((g x v set)) #"lfEnvOk g /\ sx_ind lfRule (pr mz v) -> lfEnvOk (yb_set g x v)" '(!! lfEnvBuild y a b lfSetGive lfSetOne))
		(theorem F lfEnvRec ((r g set)) #"lfTogether r g -> lfEnvOk (lm_recEnv r g)" '(!! lfEnvBuild y a b lfRecEnvGive lfRecEnvOne))
		(theorem F lfRecZero ((H wff)) #"H -> lfRecOk mz"
			`(!! lfRecBuild x a b r g (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfNone anr)) (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfNone ,(fst 'anr))) (La1i (lmrPart0 xSetS))))
		(theorem F lfPartSet ((s x q c r g set)) #"xSet (lmrPart s r g) -> xSet (lmrPart (yb_set s x (pr q c)) r g)"
			`(!! opsUse p Lid (!! xPut e (smSetSet xSetS ,(tset '(x 3 (q . c) r . g)))
					,(tr 'anr (tr `(Lsyl smSetC (iand (iand ,(at 2 1) ,refl) ,refl)) '(La1i (ax_mp (lmrPartSet xSetS xSetS) Teqcom)))))))
		(theorem F lfRecSets ((s x q c set)) #"lfRecOk s /\ sx_ind lfRule (pr (Tb1 u1) c) -> lfRecOk (yb_set s x (pr q c))"
			'(!! lfRecBuild y a b r g lfDefGive lfDefOne (Lsyl lfPartSet (Lsyl lfRecSet anl))))

		# -- By the rules, all fine environments and definitions are so
		(def F local lfGoodFor ((P G class)) wff #"(P = pr u1 G -> lfEnvOk G) /\ (P = pr u2 G -> lfRecOk G)")
		(def F local lfGood ((P class) (dummy g set)) wff #"A. g lfGoodFor P g")
		(def F local lfGoodP ((dummy p set)) class #"{p | sx_ind lfRule p /\ lfGood p}")
		(theorem F lfGoodC ((P Q class)) #"P = Q -> (lfGood P <-> lfGood Q)" (proof (by congr)))
		(theorem F lfEnvOkC ((P Q class)) #"P = Q -> (lfEnvOk P <-> lfEnvOk Q)" (proof (by congr)))
		(theorem F lfRecOkC ((P Q class)) #"P = Q -> (lfRecOk P <-> lfRecOk Q)" (proof (by congr)))
		(define with-c '(aneqd sx_indCong lfGoodC))
		(theorem F lfGoodAt ((T class)) #"T e. lfGoodP -> sx_ind lfRule T /\ lfGood T" `(!! sx_abE p v ,with-c))
		(theorem F lfGoodIn ((y set)) #"sx_ind lfRule y /\ lfGood y -> y ec. lfGoodP" `(bi2i (ax_mp mEqId (!! indBeta p ,with-c))))
		(theorem F lfGoodForC ((P G H class)) #"G = H -> (lfGoodFor P G <-> lfGoodFor P H)" (proof (by congr)))
		(theorem F lfGoodSpec ((P class) (h set)) #"lfGood P -> lfGoodFor P h" `(!! get g (exp (mpbid (Lsyl lfGoodForC ,(eqs 'anl)) anr))))
		(theorem F lfGoodEnv ((h set)) #"pr u1 h e. lfGoodP -> lfEnvOk h /\ sx_ind lfRule (pr u1 h)"
			`(iand (Lmpd ,refl (Lsyl anl (Lsyl lfGoodSpec (Lsyl anr lfGoodAt)))) (Lsyl anl lfGoodAt)))
		(theorem F lfGoodRec ((h set)) #"pr u2 h e. lfGoodP -> lfRecOk h /\ sx_ind lfRule (pr u2 h)"
			`(iand (Lmpd ,refl (Lsyl anr (Lsyl lfGoodSpec (Lsyl anr lfGoodAt)))) (Lsyl anl lfGoodAt)))
		(theorem F lfGoodVal ((v set)) #"pr mz v e. lfGoodP -> sx_ind lfRule (pr mz v)" '(Lsyl anl lfGoodAt))
		(theorem F lfGoodExpr ((v set)) #"pr (Tb1 u1) v e. lfGoodP -> sx_ind lfRule (pr (Tb1 u1) v)" '(Lsyl anl lfGoodAt))
		(theorem F lfEnvZeroIs () #"lfEnvOk mz" '(ax_mp tru lfEnvZero))
		(theorem F lfRecZeroIs () #"lfRecOk mz" '(ax_mp tru lfRecZero))
		(theorem F lfStepEnv ((i y g set) (bound z set)) #"(A. z (z es. i -> z ec. lfGoodP) /\ lfStep i y) /\ y = pr u1 g -> lfEnvOk g"
			(proof (by decide lfRecOk lfGoodEnv lfGoodRec lfGoodVal (back lfEnvZeroIs lfEnvSet lfEnvRec) (same lfEnvOkC lfRecOkC))))
		(theorem F lfStepRec ((i y g set) (bound z set)) #"(A. z (z es. i -> z ec. lfGoodP) /\ lfStep i y) /\ y = pr u2 g -> lfRecOk g"
			(proof (by decide lfEnvOk lfGoodRec lfGoodExpr (back lfRecZeroIs lfRecSets) (same lfEnvOkC lfRecOkC))))
		(theorem F lfFineAll ((i set) (bound z set)) #"A. z (z es. i -> z ec. lfGoodP) -> A. z (z es. i -> z ec. sxuOf lfRule)"
			`(!! alimi z (imim2i (Lsyl (bi2i (ax_mp mEqId (!! indBeta p sx_indCong))) (Lsyl anl (Lsyl lfGoodAt sx_elOf))))))
		(theorem F lfAllGood ((X class)) #"sx_ind lfRule X -> X e. lfGoodP"
			`(!! sx_indInd2 i y z (exp (Lsyl lfGoodIn (iand
				(Lsyl (!! lfClosed z) (iand (Lsyl (!! lfFineAll z) anl) (Lsyl (bi1i lfStepAt) anr)))
				(!! iald g (iand (exp (Lsyl (!! lfStepEnv z) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfStepAt) ,(snd 'anl))) anr)))
					(exp (Lsyl (!! lfStepRec z) (iand (iand ,(fst 'anl) (Lsyl (bi1i lfStepAt) ,(snd 'anl))) anr))))))))))
		(theorem F lfEnvFine ((g set)) #"sx_ind lfRule (pr u1 g) -> lfEnvOk g" '(Lsyl anl (Lsyl lfGoodEnv lfAllGood)))
		(theorem F lfEnvGiven ((g x a set)) #"sx_ind lfRule (pr u1 g) /\ pr x a e. g -> sx_ind lfRule (pr mz a)" '(Lsyl lfEnvGive (iand (Lsyl lfEnvFine anl) anr)))
		(theorem F lfRecFine ((r set)) #"sx_ind lfRule (pr u2 r) -> lfRecOk r" '(Lsyl anl (Lsyl lfGoodRec lfAllGood)))
		(theorem F lfRecEnvSet ((r g set)) #"sx_ind lfRule (pr u2 r) -> xSet (lm_recEnv r g)" '(Lsyl lfRecSet lfRecFine))
		(theorem F lfRecEnvFine ((r g set)) #"sx_ind lfRule (pr u2 r) /\ sx_ind lfRule (pr u1 g) -> sx_ind lfRule (pr u1 (lm_recEnv r g))"
			`(!! opsUse h (Lsyl lfRecEnvSet anl) (!! opsUse y (La1i (xSetP ,(num-set 1) (! xSetS h)))
				(mpbid (Lsyl sx_indCong ,(tr 'anr `(sylc xPairEq ,refl ,(at 2 1))))
					(Lsyl lfInRecEnv (iand ,(up 2) (!! xPut k xSetS (iand ,(tr 'anr (at 3 1)) ,(tr (at 3 2) `(sylc xPairEq ,refl ,(sym 'anr)))))))))))

		# -- The same for classes that are sets: `lfMkNAME` and `lfByNAME`
		(define (upper x) (string->symbol (list->string (map (λ (c) (- c 32)) (string->list (symbol->string x))))))
		# NAME is FROM, a theorem for the sets XS. PREMISE, or #f, and CONCLUSION give the text of theirs, and take what renames a formula
		(define (add-lifted u name from xs premise conclusion)
			(lets ((big (map (λ (x) (cons x (upper x))) xs))
					(bigger (λ (t) (let loop ((t t)) (if (pair? t) (cons (loop (car t)) (loop (cdr t))) (let ((x (assq t big))) (if x (cdr x) t))))))
					(says (λ (on) (if premise (str (premise on) " -> " (conclusion on)) (conclusion on))))
					(xsets (conj (map (λ (x) (str "xSet " (cdr x))) big))) (n (length xs)) (same (string->symbol (str name "C")))
					(set-at (λ (i) (let loop ((i i) (n n) (p 'Lid)) (cond ((= n 1) p) ((= i 0) (fst p)) (else (loop (- i 1) (- n 1) (snd p)))))))
					(u (add-theorem u same (list (append xs '(set)) (append (map cdr big) '(class)))
							(str (conj (map (λ (x) (str (car x) " = " (cdr x))) big)) " -> ((" (says (λ (t) t)) ") <-> (" (says bigger) "))") '(:steps (by congr))))
					(proof
						(gets 0 (zip (λ (x i) (list x (set-at i))) xs (iota 0 1 n))
							`(mpbid (Lsyl ,same ,(iands (map (λ (i) (at n i)) (iota 1 1 (+ n 1))))) (La1i ,from)))))
				(if premise
					(add-theorem u name (list (append (map cdr big) '(class))) (str xsets " /\\ " (premise bigger) " -> " (conclusion bigger)) `(imp ,proof))
					(add-theorem u name (list (append (map cdr big) '(class))) (str xsets " -> " (conclusion bigger)) proof))))
		(define (add-classes u to from r)
			(let ((form (λ (on) (fine (kind r) (on (list-ref r 2))))) (all (λ (on) (conj (map (λ (p) (fine (car p) (on (cadr p)))) (parts r))))))
				(cond
					((null? (parts r)) (add-lifted u (named to r) (named from r) (names r) #false form))
					((eq? to 'lfMk) (add-lifted u (named to r) (named from r) (names r) all form))
					(else (add-lifted u (named to r) (named from r) (names r) form all)))))
		(define F (fold (λ (u r) (add-classes u 'lfMk "lfIn" r)) F (filter (λ (r) (pair? (names r))) rows)))
		(define F (fold (λ (u r) (add-classes u 'lfBy "lfOf" r)) F invertible))
		(theorem F lfLeafC ((n x set) (N X class)) (str "n = N /\\ x = X -> ((lfPlain n -> " (fine 0 '(pr n x)) ") <-> (lfPlain N -> " (fine 0 '(pr N X)) "))") (proof (by congr)))
		(theorem F lfMkLeaf ((N X class)) (str "(xSet N /\\ xSet X) /\\ lfPlain N -> " (fine 0 '(pr N X)))
			`(imp ,(gets 0 '((n anl) (x anr)) `(mpbid (Lsyl lfLeafC (iand ,(at 2 1) ,(at 2 2))) (La1i lfInLeaf)))))
		# the lemmas for `decide` that make something fine from its parts, and that take it apart
		(define makes (append '(lfMkLeaf) (map (λ (r) (named (if (null? (names r)) "lfIn" "lfMk") r)) rows)))
		(define takes (map (λ (r) (named "lfBy" r)) invertible))))
