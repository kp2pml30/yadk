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
		(theorem F lraBlockC ((P B T J K class)) #"J = K -> (lpg_block P B T J <-> lpg_block P B T K)" (proof (by congr)))
		(define closed-goes #"lra_plug mz j w /\ lraSays P B (lraAt (pr (lra_end z v p) i) w n s) -> lpg_block P z v j /\ lraSays P B (lraAt i p n s)")
		(theorem F lraClosed ((P B class) (z v p i w n s j set)) closed-goes
			(open '(Lsyl lraEnd anr) (list '(j2)
				(let ((is (at-of (meet '(4 . j) '(4 . j2) (tr (sym (down '(Lsyl lraPlugHole anl))) (fst (fst 'anr)))))))
					`(iand (mpbird (Lsyl lraBlockC ,(is 'j)) ,(snd (fst 'anr))) ,(snd 'anr))))))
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
			(lets ((at (λ (i) (list-ref row i))) (name (at 0)) (binders (list '(P B class) (append (at 1) '(a g k f i o n s x j z set))))
					(with (at 3)) (item (at 5)) (tree (at 6)) (trees (at 7)) (inverse (at 8)) (names (at 9)) (body (at 10)) (is (at 11)))
				(add-theorem
					(add-theorem F (cat "lraWay" name) binders
						(str "((" (at 2) ") /\\ lra_op n s a g x i j) /\\ lraSays P B (lraAt (pr (" (item "g" "k" "(ms f)" "f") ") j) (lra_let f x o) n s) -> " (task (at 4)))
						(open `(Lsyl ,(apply at-trees (cons inverse (append (trees 'g 'k f1 'f) (list 'j in-let 'n 's)))) anr)
							(list (append names '(p3))
								(open `(Lsyl lraOpSays (iand ,(down (snd 'anl)) ,behind))
									(list '(e2)
										`(Lsyl ,(cat "lraDo" name) (iand (iand ,(with (downs 2 (fst 'anl)) (fst 'anr)) (iand ,(down (is text)) ,(down does)))
											(iand (Lsyl ,(at-trees 'lraPlugLet 'f 'x 'o (body 'g f1 'f) 'p3) ,(down plug)) ,behind))))))))
					(cat "lraWay" name "Frame") binders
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
	))
