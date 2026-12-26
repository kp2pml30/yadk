# 1 lemma for each way that a row goes: what the state before it says, from what the one behind it says
(define-library (frontend lisp reader proof ways)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend sx source tac) tset the meet at-of)
		(only (frontend lisp reader proof tasks) form)
		(prefix (only (frontend lisp reader proof rests) F) frontend/lisp/reader/proof/rests:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/ways"))
		(import-unit F frontend/lisp/reader/proof/rests:F)
		(define F
			(fold (over-classes '()) F
				(list
					(list 'lraPlugHole '(j p) "lra_plug mz j p -> p = lra_got j")
					(list 'lraPlugLet '(f x o j p) "lra_plug (lra_let f x o) j p -> lra_plug o (yb_let f x j) p")
					(list 'lraPlugOne '(x o j p) "lra_plug (lra_one x o) j p -> p = lra_two x j o")
					(list 'lraPlugTwo '(x k o j p) "lra_plug (lra_two x k o) j p -> lra_plug o (yb_branch x k j) p"))))
		# LEMMA for classes that are sets, each a tree
		(define (at-trees lemma . trees) (cons (string->symbol (str lemma "At")) (map tset trees)))
		(define f1 (the '(ms f) 'smMsSet))
		(define f2 (the '(ms (ms f)) '(lpqMsSet smMsSet)))
		(define two (the '(lra_two2 g k) 'lraTwoSet))
		(define types (the 'types 'lraRestSet))
		(define in-let '(1 (f . x) . o))

		# -- A block that is written whole
		(define closed-goes #"lra_plug mz j w /\ lraSays P B (lraAt (pr (lra_end z v p) i) w n s) -> lpg_block P z v j /\ lraSays P B (lraAt i p n s)")
		(theorem F lraClosed ((P B class) (z v p i w n s j set)) closed-goes
			(open '(Lsyl lraEnd anr) (list '(j2)
				(let ((is (at-of (meet '(4 . j) '(4 . j2) (tr (sym (down '(Lsyl lraPlugHole anl))) (fst (fst 'anr)))))))
					`(iand (mpbird (Lsyl lpqBlockC (iand ,refl (iand ,refl ,(is 'j)))) ,(snd (fst 'anr))) ,(snd 'anr))))))
		(define F (fold (over-classes '(P B)) F (list (list 'lraClosed '(z v p i w n s j) closed-goes))))
		(define F
			(fold (over-classes '(P B)) F
				(list (list 'lraOpSays '(n s a g x u v o) "lra_op n s a g x u v /\\ lraSays P B (lraAt v o n s) -> lraHas P B n s a g x (lraAt u o n s)"))))
		(theorem F lraExOf ((n d e set)) #"lraTask n (lra_ex d) e -> lt_expr n d e" (proof (by decide lt_expr (same lraExprC))))
		(theorem F lraFmOf ((n d e set)) #"lraTask n (lra_fm d) e -> lraForms n d e" (proof (by decide lt_expr lraForms (same lraExprC lraFormsC))))
		(define F
			(fold (over-classes '()) F
				(list (list 'lraExOf '(n d e) "lraTask n (lra_ex d) e -> lt_expr n d e") (list 'lraFmOf '(n d e) "lraTask n (lra_fm d) e -> lraForms n d e"))))

		# -- A task
		(define (says item o) (str "lraSays P B (lraAt (pr (" item ") i) (" o ") n s)"))
		(define (task t) (says (str "lra_do (" t ") g k f") "o"))
		(define rest-types "(lpg_rest (Tb1 u1))")
		(theorem F lraWayCut ((P B class) (t g k f i o n s z p set))
			(str "lra_plug o (yb_let f (ll_frame z (lra_two2 g k)) (yb_let (ms f) (ll_const lm_nil) (ll_return f (ms f)))) p /\\ "
				(says (str "lra_rest z " rest-types " (lra_do t u1 u2 (Tb1 u1))") "p") " -> " (task "t"))
			(open `(Lsyl ,(at-trees 'lraDo 't 1 2 3 `((7 z ,types . p) . i) 0 'n 's) (Lsyl ,(at-trees 'lraRest 'z types '(0 t 1 2 . 3) 'i 'p 'n 's) anr))
				(list '(e1 j1 w1)
					(let ((closed `(Lsyl ,(at-trees 'lraClosed 'z types 'p 'i 'w1 'n 's 'j1) (iand ,(fst (snd (fst 'anr))) ,(snd 'anr)))))
						`(Lsyl lraDoCut (iand (iand ,(fst (fst 'anr)) (iand ,(fst closed) ,(snd (snd (fst 'anr))))) (iand ,(down 'anl) ,(snd closed))))))))
		(theorem F lraWayOp ((P B class) (a g k f i o n s x j p set))
			(str "lra_op n s a g x i j /\\ (lra_plug o (yb_let f x (ll_return k f)) p /\\ lraSays P B (lraAt j p n s)) -> " (task "lra_ex a"))
			(open `(Lsyl lraOpSays (iand anl ,(snd 'anr)))
				(list '(e1) `(Lsyl lraDoOp (iand ,(fst 'anr) (iand ,(down (fst 'anr)) ,(snd 'anr)))))))
		(theorem F lraWayCall ((P B class) (a c g k f i o n s set)) (str (says "lra_args (lm_pair a c) g k f mz" "o") " -> " (task "lra_ex (lm_pair a c)"))
			(open `(Lsyl ,(at-trees 'lraArgs '(2 a . c) 'g 'k 'f 0 'i 'o 'n 's) Lid)
				(list '(e1 j1 p1) `(Lsyl lraDoCall (iand (iand ,(fst (fst 'anr)) ,(snd (snd (fst 'anr)))) (iand ,(fst (snd (fst 'anr))) ,(snd 'anr)))))))

		# -- What needs a value first. An item that waits for it says a TEXT, that a body fills a hole, and what this body DOES
		(define text (fst (fst 'anr)))
		(define plug (fst (snd (fst 'anr))))
		(define does (snd (snd (fst 'anr))))
		(define behind (snd 'anr))
		(define name-set (the '(lt_add n y) '(lnAddSet xSetS xSetS)))
		# (NAME SETS SIDE OF ITEM TAG TREES INVERSE NAMES BODY TEXT): with SIDE, the task OF goes on as ITEM when the value of `a` is there. It and
		# TREES are for the environment, the continuation, the first free name and the name of the value; TEXT is from what the item says
		(define (none side p) p)
		(define (both side p) `(iand ,side ,p))
		(define (name-item t) (λ (g k f v) (str "lra_name y (" t ") " g " " k " " f " " v)))
		(define (name-trees t) (λ (g k f v) (list 'y t g k f v)))
		(define (name-body g f v) `(5 ,f (15 6 ,g . ,v) . j3))
		(define items
			(list
				(list "If" '(b c) "mz = mz" none "lra_ex (lt_l4 lt_if a b c)" (λ (g k f v) (str "lra_arms b c " g " " k " " f " " v))
					(λ (g k f v) `(2 (b . c) ,g ,k ,f . ,v)) (λ (g k f v) (list 'b 'c g k f v)) 'lraArms '(a3 e3 j3 h3)
					(λ (g f v) `(5 ,f (15 5 . ,v) 7 ,f j3 . h3)) (λ (p) p))
				(list "Seq" '(b) "mz = mz" none "lra_ex (lt_l3 lt_seq a b)" (λ (g k f v) (str "lra_do (lra_ex b) " g " " k " " f))
					(λ (g k f v) `(0 (0 . b) ,g ,k . ,f)) (λ (g k f v) (list '(0 . b) g k f)) 'lraDo '(e3 j3) (λ (g f v) 'j3) (λ (p) `(Lsyl lraExOf ,p)))
				(list "Let" '(y b) "lt_free y" both "lra_ex (lt_l4 lt_letWord y a b)" (name-item "lra_ex b")
					(λ (g k f v) `(3 (y 0 . b) ,g ,k ,f . ,v)) (name-trees '(0 . b)) 'lraName '(e3 j3) name-body (λ (p) `(Lsyl ,(at-trees 'lraExOf name-set 'b 'e3) ,p)))
				(list "Value" '(y c d) #"(lt_defines c y a /\ ~ lt_isLambda a) /\ (lt_free y /\ ~ y ec. lt_taken n)" both "lra_fm (lm_pair c d)" (name-item "lra_fm d")
					(λ (g k f v) `(3 (y 1 . d) ,g ,k ,f . ,v)) (name-trees '(1 . d)) 'lraName '(e3 j3) name-body (λ (p) `(Lsyl ,(at-trees 'lraFmOf name-set 'd 'e3) ,p)))))
		(define (cat . l) (string->symbol (foldr string-append "" l)))
		(define (add-ways F row)
			(lets ((at (λ (i) (list-ref row i))) (name (at 0)) (binders (λ (own) (list '(P B class) (append (at 1) (append '(a g k f i o n s) (append own '(set)))))))
					(with (at 3)) (item (at 5)) (tree (at 6)) (trees (at 7)) (inverse (at 8)) (names (at 9)) (body (at 10)) (is (at 11)))
				(add-theorem
					(add-theorem F (cat "lraWay" name) (binders '(x j))
						(str "((" (at 2) ") /\\ lra_op n s a g x i j) /\\ lraSays P B (lraAt (pr (" (item "g" "k" "(ms f)" "f") ") j) (lra_let f x o) n s) -> " (task (at 4)))
						(open `(Lsyl ,(apply at-trees (cons inverse (append (trees 'g 'k f1 'f) (list 'j in-let 'n 's)))) anr)
							(list (append names '(p3))
								(open `(Lsyl lraOpSays (iand ,(down (snd 'anl)) ,behind))
									(list '(e2)
										`(Lsyl ,(cat "lraDo" name) (iand (iand ,(with (downs 2 (fst 'anl)) (fst 'anr)) (iand ,(down (is text)) ,(down does)))
											(iand (Lsyl ,(at-trees 'lraPlugLet 'f 'x 'o (body 'g f1 'f) 'p3) ,(down plug)) ,behind))))))))
					(cat "lraWay" name "Frame") (binders '(z))
					(str "(" (at 2) ") /\\ lraSays P B (lraAt (pr (lra_do (lra_ex a) g f (ms f)) (pr (lra_rest z " rest-types " (" (item "u1" "u2" "(Tb1 u1)" "mz")
						")) i)) (lra_frame o f z (lra_two2 g k)) n s) -> " (task (at 4)))
					(open `(Lsyl ,(at-trees 'lraDo '(0 . a) 'g 'f f1 `((4 z ,types . ,(tree 1 2 3 0)) . i) `(1 (f 15 4 z . ,two) . o) 'n 's) anr)
						(list '(e2 m2 p2)
							(open `(Lsyl ,(apply at-trees (cons inverse (append (trees 1 2 3 0) (list `((7 z ,types . p2) . i) 0 'n 's))))
									(Lsyl ,(at-trees 'lraRest 'z types (tree 1 2 3 0) 'i 'p2 'n 's) ,behind))
								(list (append names '(w3))
									(let ((closed `(Lsyl ,(at-trees 'lraClosed 'z types 'p2 'i 'w3 'n 's (body 1 3 0)) (iand ,plug ,behind))))
										`(Lsyl ,(cat "lraDo" name "Frame")
											(iand (iand ,(with (downs 2 'anl) `(iand (Lsyl lraExOf ,(down text)) ,(down does))) (iand ,(fst closed) (iand ,(is text) ,does)))
												(iand (Lsyl ,(at-trees 'lraPlugLet 'f `(15 4 z . ,two) 'o 'm2 'p2) ,(down plug)) ,(snd closed))))))))))))
		(define F (fold add-ways F items))

		# -- What is left of a call
		(define call "lra_args (lm_pair a d) g k f w")
		(theorem F lraWayArg ((P B class) (a d g k f w i o n s x j set))
			(str "lra_op n s a g x i j /\\ lraSays P B (lraAt (pr (lra_args d g k (ms f) (pr w f)) j) (lra_let f x o) n s) -> " (says call "o"))
			(open `(Lsyl ,(at-trees 'lraArgs 'd 'g 'k f1 '(w . f) 'j in-let 'n 's) anr)
				(list '(e3 j3 p3)
					(open `(Lsyl lraOpSays (iand ,(down 'anl) ,behind))
						(list '(e2) `(Lsyl lraDoArg (iand (iand ,(fst 'anr) (iand ,(down text) ,(down does)))
							(iand (Lsyl ,(at-trees 'lraPlugLet 'f 'x 'o 'j3 'p3) ,(down plug)) ,behind))))))))
		(theorem F lraWayArgFrame ((P B class) (a d g k f w i o n s z y q r set))
			(str "lpg_saves g k w y q r /\\ lraSays P B (lraAt (pr (lra_do (lra_ex a) g f (ms f)) (pr (lra_rest z (lpg_rest q) (lra_args d u1 u2 q (pr r mz))) i)) "
				"(lra_frame o f z y) n s) -> " (says call "o"))
			(let ((left '(1 d 1 2 q r . 0)))
				(open `(Lsyl ,(at-trees 'lraDo '(0 . a) 'g 'f f1 `((4 z ,types . ,left) . i) '(1 (f 15 4 z . y) . o) 'n 's) anr)
					(list '(e2 m2 p2)
						(open `(Lsyl ,(at-trees 'lraArgs 'd 1 2 'q '(r . 0) `((7 z ,types . p2) . i) 0 'n 's) (Lsyl ,(at-trees 'lraRest 'z types left 'i 'p2 'n 's) ,behind))
							(list '(e3 j3 w3)
								(let ((closed `(Lsyl ,(at-trees 'lraClosed 'z types 'p2 'i 'w3 'n 's 'j3) (iand ,plug ,behind))))
									`(Lsyl lraDoArgFrame (iand (iand (iand (iand ,(downs 2 'anl) ,(fst closed)) (iand (Lsyl lraExOf ,(down text)) ,(down does))) (iand ,text ,does))
										(iand (Lsyl ,(at-trees 'lraPlugLet 'f '(15 4 z . y) 'o 'm2 'p2) ,(down plug)) ,(snd closed)))))))))))

		# -- A value that is there: 1 of 2 bodies, or a name for it
		(theorem F lraWayArms ((P B class) (c e g k f x i o n s set))
			(str "lraSays P B (lraAt (pr (lra_do (lra_ex e) g k (ms f)) (pr (lra_do (lra_ex c) g k (ms f)) i)) (lra_one f (lra_let f (ll_isFalse x) o)) n s) -> "
				(says "lra_arms c e g k f x" "o"))
			(let ((value '(1 (f 15 5 . x) . o)))
				(open `(Lsyl ,(at-trees 'lraDo '(0 . e) 'g 'k f1 `((0 (0 . c) g k . ,f1) . i) `(2 f . ,value) 'n 's) Lid)
					(list '(e1 h1 p1)
						(open `(Lsyl ,(at-trees 'lraDo '(0 . c) 'g 'k f1 'i 'p1 'n 's) ,behind)
							(list '(e2 j2 p2)
								`(Lsyl lraArmsIn (iand (iand (iand (Lsyl lraExOf ,text) (Lsyl lraExOf ,(down text)))
										(iand (Lsyl ,(at-trees 'lraPlugLet 'f '(15 5 . x) 'o '(7 f h1 . j2) 'p2)
												(Lsyl ,(at-trees 'lraPlugTwo 'f 'h1 value 'j2 'p2)
													(mpbid (Lsyl lraPlugC (iand (Lsyl ,(at-trees 'lraPlugOne 'f value 'h1 'p1) ,(down plug)) (iand ,refl ,refl))) ,plug)))
											(iand ,does ,(down does))))
									,behind))))))))
		(theorem F lraWayName ((P B class) (y t g k f v i o n s set))
			(str "lraSays P B (lraAt (pr (lra_do t f k (ms f)) (pr (lra_leave n s) i)) (lra_let f (ll_bind g v) o) (lt_add n y) (lpr_args (lm_qArg y lm_qEnd) s)) -> "
				(says "lra_name y t g k f v" "o"))
			(let ((scope '((0 2 y 0 . 0) . s)))
				(open `(Lsyl ,(at-trees 'lraDo 't 'f 'k f1 '((6 n . s) . i) '(1 (f 15 6 g . v) . o) name-set scope) Lid)
					(list '(e1 j1 p1)
						`(Lsyl lraNameIn (iand (iand ,text (iand (Lsyl ,(at-trees 'lraPlugLet 'f '(15 6 g . v) 'o 'j1 'p1) ,plug) ,does))
							(Lsyl ,(at-trees 'lraLeave 'n 's 'i 'p1 name-set scope) ,behind)))))))

		# -- A group
		(define both-set (the '(lt_both n v) '(lnBothSet xSetS xSetS)))
		(define group-set '((2 (r . a) n . v) . s))
		(define F
			(fold (over-classes '(P B)) F
				(list (list 'lraGroupGood '(r d n v s i q o)
					"lra_lams d mz r v i q /\\ lraSays P B (lraAt q o (lt_both n v) (lra_group r d n v s)) -> lraGroupHas P B r d n v s i o"))))
		(theorem F lraGroupTask ((n t a v c z e set))
			#"(lra_groups n t a v c /\ (lraNamed v z /\ lt_lambdas (lt_both n v) a z)) /\ lraTask (lt_both n v) c e -> lraTask n t (lm_rec z e)"
			(let ((moved (λ (c) `(mpbid (Lsyl lraTaskC (iand ,refl (iand ,c ,refl))) ,(down 'anr))))
					(back (λ (t p) `(mpbird (Lsyl lraTaskC (iand ,refl (iand ,t ,refl))) ,p))) (parts (down (snd 'anl))))
				(with-dummies (x1) (open (fst 'anl)
					(list '(b1)
						(back (fst 'anr)
							`(Lsyl (lraTaskEx ,(tset (form "#letrec" 'a 'b1)))
								(Lsyl lraRec (iand ,(fst parts) (iand ,(snd parts) (Lsyl ,(at-trees 'lraExOf both-set 'b1 'e) ,(moved (snd 'anr)))))))))
					(list '(d1 g1)
						(back (fst (fst 'anr))
							`(Lsyl (lraTaskFm xSetS)
								(Lsyl lraGroupForms (iand (iand ,(fst parts) ,(snd 'anr)) (iand ,(snd parts) (Lsyl ,(at-trees 'lraFmOf both-set 'g1 'e) ,(moved (snd (fst 'anr))))))))))))))
		(theorem F lraWayGroup ((P B class) (t a r v c j g k f i o n s set))
			(str "(lra_groups n t a v c /\\ lra_lams a mz r v (pr (lra_do c f k (ms f)) (pr (lra_leave n s) i)) j) /\\ "
				"lraSays P B (lraAt j (lra_let f (ll_rec r g) o) (lt_both n v) (lra_group r a n v s)) -> " (task "t"))
			(let ((in-group '(1 (f 15 3 r . g) . o)))
				(open `(Lsyl ,(at-trees 'lraGroupGood 'r 'a 'n 'v 's `((0 c f k . ,f1) (6 n . s) . i) 'j in-group) (iand ,(snd 'anl) anr))
					(list '(z1)
						(open `(Lsyl ,(at-trees 'lraDo 'c 'f 'k f1 '((6 n . s) . i) in-group both-set group-set) ,behind)
							(list '(e1 j1 p1)
								`(Lsyl lraDoGroup (iand
									(iand (Lsyl lraGroupTask (iand (iand ,(downs 2 (fst 'anl)) ,(down (fst (fst 'anr)))) ,text)) (iand ,(down (fst 'anr)) ,does))
									(iand (Lsyl ,(at-trees 'lraPlugLet 'f '(15 3 r . g) 'o 'j1 'p1) ,plug)
										(Lsyl ,(at-trees 'lraLeave 'n 's 'i 'p1 both-set group-set) ,behind))))))))))

		# -- A lambda
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define body-types (the 'lpd_body (cons-set (tset '(4 . 0)) (cons-set (tset '(5 . 0)) (num-set 0)))))
		(def F local lraBodyAs ((P B K C Q R D N S E J class)) wff
			#"(lpg_takes Q C R /\ lt_expr N D E) /\ (lpg_block P K lpd_body J /\ lraDoes P B (lpr_args R S) E mz u1 u2 J)")
		(theorem F lraBodyAsC ((P B K C Q R D N S E J F L class)) #"E = F /\ J = L -> (lraBodyAs P B K C Q R D N S E J <-> lraBodyAs P B K C Q R D N S F L)" (proof (by congr)))
		(theorem F lraBodyBy ((P B K C Q R D N S class) (e j set)) #"lraBodyAs P B K C Q R D N S e j -> lraBody P B K C Q R D N S"
			`(!! xPut e1 xSetS (!! xPut j1 xSetS (mpbird (Lsyl lraBodyAsC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lraWayBody ((P B class) (z c q r t d i o n s set))
			(str #"(pr z (lra_read c q d (lt_both n t) s) e. B /\ lpg_takes q c r) /\ "
				"lraSays P B (lraAt (pr (lra_do (lra_ex d) mz u1 u2) (pr (lra_leave n s) (pr (lra_end z lpd_body o) i))) mz (lt_both n t) (lpr_args r s)) -> "
				"lraBody P B z c q r d (lt_both n t) s /\\ " (says "lra_body z c q r t d" "o"))
			(let ((names (the '(lt_both n t) '(lnBothSet xSetS xSetS))) (scope '((0 . r) . s)) (end `(7 z ,body-types . o)))
				(open `(Lsyl ,(at-trees 'lraDo '(0 . d) 0 1 2 `((6 n . s) ,end . i) 0 names scope) anr)
					(list '(e1 j1 w1)
						(let*
							((closed `(Lsyl ,(at-trees 'lraClosed 'z body-types 'o 'i 'w1 'n 's 'j1)
										(iand ,plug (Lsyl ,(at-trees 'lraLeave 'n 's (cons end 'i) 'w1 names scope) ,behind))))
								(is `(Lsyl lraBodyBy (iand (iand ,(down (snd 'anl)) (Lsyl ,(at-trees 'lraExOf names 'd 'e1) ,text)) (iand ,(fst closed) ,does)))))
							`(iand ,is (Lsyl lraBodyIn (iand (iand ,(down (fst 'anl)) ,is) ,(snd closed)))))))))
	))
