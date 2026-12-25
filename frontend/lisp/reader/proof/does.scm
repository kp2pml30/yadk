# What the second loop has written for a task, form by form, is a body for its text: what a state says before a step, from what the next one says
(define-library (frontend lisp reader proof does)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp reader proof tasks) form)
		(prefix (only (frontend lisp reader proof tasks) F) frontend/lisp/reader/proof/tasks:)
		(prefix (only (frontend lisp push orders) F) frontend/lisp/push/orders:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/does"))
		(import-unit F frontend/lisp/reader/proof/tasks:F)
		(import-unit F frontend/lisp/push/orders:F)

		# -- A task from its text; and a body, a rest of a call and an op in 1 scope
		(theorem F lraTaskEx ((N D E class) (hd #"xSet D")) #"lt_expr N D E -> lraTask N (lra_ex D) E"
			`(orld (!! xPut d1 hd (iand (sylc xPairEq ,refl ,(sym 'anr)) (mpbird (Lsyl lraExprC (iand ,refl (iand anr ,refl))) anl)))))
		(theorem F lraTaskFm ((N D E class) (hd #"xSet D")) #"lraForms N D E -> lraTask N (lra_fm D) E"
			`(orrd (!! xPut d1 hd (iand (sylc xPairEq ,refl ,(sym 'anr)) (mpbird (Lsyl lraFormsC (iand ,refl (iand anr ,refl))) anl)))))
		(def F local lraDoesAt ((P B S E G K F J T class)) wff #"lraFun B /\ lraScope B S T -> lpg_expr P (lraMap B) E T G K F J")
		(theorem F lraDoesAtC ((P B S E G K F J T U class)) #"T = U -> (lraDoesAt P B S E G K F J T <-> lraDoesAt P B S E G K F J U)" (proof (by congr)))
		(theorem F lraDoesSet ((P B S E G K F J class) (t set)) #"lraDoes P B S E G K F J -> lraDoesAt P B S E G K F J t" (use-all '(t1) '(t) 'lraDoesAtC))
		(define (at-class name c) `(!! opsUse t1 (La1i ht) (mpbid (Lsyl ,c anr) (Lsyl ,name anl))))
		(theorem F lraDoesOf ((P B S E G K F J T class) (ht #"xSet T")) #"lraDoes P B S E G K F J /\ (lraFun B /\ lraScope B S T) -> lpg_expr P (lraMap B) E T G K F J"
			`(Lmpd anr (Lsyl ,(at-class 'lraDoesSet 'lraDoesAtC) anl)))
		(def F local lraDoesRestAt ((P B S E G K F W J T class)) wff #"lraFun B /\ lraScope B S T -> lpg_spine P (lraMap B) E T G K F W J")
		(theorem F lraDoesRestAtC ((P B S E G K F W J T U class)) #"T = U -> (lraDoesRestAt P B S E G K F W J T <-> lraDoesRestAt P B S E G K F W J U)" (proof (by congr)))
		(theorem F lraDoesRestSet ((P B S E G K F W J class) (t set)) #"lraDoesRest P B S E G K F W J -> lraDoesRestAt P B S E G K F W J t" (use-all '(t1) '(t) 'lraDoesRestAtC))
		(theorem F lraDoesRestOf ((P B S E G K F W J class) (t set)) #"lraDoesRest P B S E G K F W J /\ (lraFun B /\ lraScope B S t) -> lpg_spine P (lraMap B) E t G K F W J"
			'(Lmpd anr (Lsyl lraDoesRestSet anl)))
		(def F local lraGivesAt ((B S E G X T class)) wff #"lraFun B /\ lraScope B S T -> lpg_op (lraMap B) T E G X")
		(theorem F lraGivesAtC ((B S E G X T U class)) #"T = U -> (lraGivesAt B S E G X T <-> lraGivesAt B S E G X U)" (proof (by congr)))
		(theorem F lraGivesSet ((B S E G X class) (t set)) #"lraGives B S E G X -> lraGivesAt B S E G X t" (use-all '(t1) '(t) 'lraGivesAtC))
		(theorem F lraGivesOf ((B S E G X class) (t set)) #"lraGives B S E G X /\ (lraFun B /\ lraScope B S t) -> lpg_op (lraMap B) t E G X"
			'(Lmpd anr (Lsyl lraGivesSet anl)))
		(theorem F lraTwoSet ((g k set)) #"xSet (lra_two2 g k)"
			`(smSetSet (smSetSet ,(num-set 0) (xSetP ,(num-set 1) xSetS)) (xSetP ,(num-set 2) xSetS)))

		# -- A task T, whose body is J, in front of the state U: (NAME SETS SIDE T J TREES TASK DOES). SIDE is of the set E, the task's text, which
		# TASK proves from SIDE, as DOES the body from it and from a scope
		(define goes-on #"/\ lraSays P B (lraAt u p n s)")
		(define f1 (the '(ms f) 'smMsSet))
		(define f2 (the '(ms (ms f)) '(lpqMsSet smMsSet)))
		(define two (the '(lra_two2 g k) 'lraTwoSet))
		(define (add-does F row)
			(lets ((name (list-ref row 0)) (names (list-ref row 1)) (trees (list-ref row 5)))
				(add-theorem F name (list '(P B class) (append names '(g k f u o n s p set)))
					(str "(" (list-ref row 2) ") /\\ (lra_plug o (" (list-ref row 4) ") p " goes-on ") -> lraSays P B (lraAt (pr (lra_do (" (list-ref row 3) ") g k f) u) o n s)")
					`(Lsyl (lraDoInAt ,(tset (car trees)) xSetS xSetS xSetS xSetS xSetS xSetS xSetS ,(tset (cadr trees)) ,(tset (caddr trees)) xSetS)
						(iand (iand (Lsyl ,(list-ref row 6) anl) (iand ,(fst 'anr) (!! iald t1 (exp (Lsyl ,(list-ref row 7) (anim1 anl)))))) ,(snd 'anr))))))
		# from (SIDE /\ a scope): the op, the body or the rest that the part P of SIDE says
		(define (side p) `(Lsyl ,p anl))
		(define (op p) `(Lsyl lraGivesOf (iand ,(side p) anr)))
		(define (body p) `(Lsyl (lraDoesOf xSetS) (iand ,(side p) anr)))
		(define (rest p) `(Lsyl lraDoesRestOf (iand ,(side p) anr)))
		# the same in the scope of a #let
		(define F (fold (over-classes '(B)) F (list (list 'lraScopeInArgs '(q s t) "lraScope B s t -> lraScope B (lpr_args q s) (lpr_args q t)"))))
		(define (inner p) `(Lsyl (lraDoesOf ,(tset '((0 2 y 0 . 0) . t1))) (iand ,(side p) (Lsyl (anim2 (lraScopeInArgsAt ,(tset '(2 y 0 . 0)) xSetS xSetS)) anr))))
		(define eqs-2 `(iand ,refl ,refl))
		# a body for the 1st name behind those of a frame, as it is written
		(define (from-4 p) `(mpbid (La1i (ax_mp ,(suc 3) lraFromC)) ,p))
		(theorem F lraFromC ((P M E S G K F I J class)) #"F = I -> (lpg_expr P M E S G K F J <-> lpg_expr P M E S G K I J)" (proof (by congr)))
		(define both '(iand xSetS xSetS))
		(define rest-types "(lpg_rest (Tb1 u1))")
		(define frame-text "yb_let f (ll_frame z (lra_two2 g k)) m")
		(define frame-tree `(5 f (15 4 z . ,two) . m))
		(define F
			(fold add-does F
				(list
					(list 'lraDoOp '(a e x) "lt_expr n a e /\\ lraGives B s e g x" "lra_ex a" "yb_let f x (ll_return k f)" '((0 . a) e (5 f x 13 k . f))
						'(Lsyl (lraTaskEx xSetS) anl) `(Lsyl lpbOp ,(op 'anr)))
					(list 'lraDoCut '(t e z j) (str "lraTask n t e /\\ (lpg_block P z " rest-types " j /\\ lraDoes P B s e u1 u2 (Tb1 u1) j)") "t"
						"yb_let f (ll_frame z (lra_two2 g k)) (yb_let (ms f) (ll_const lm_nil) (ll_return f (ms f)))"
						`(t e (5 f (15 4 z . ,two) 5 ,f1 (15 0 0 . 0) 13 f . ,f1))
						'anl `(Lsyl (lpbCutAt xSetS xSetS xSetS xSetS xSetS xSetS xSetS smMsSet lraTwoSet) (iand (iand ,(side (fst 'anr)) ,eqs-2) ,(body (snd 'anr)))))
					(list 'lraDoCall '(a d e j) "lraSpine n (lm_pair a d) e /\\ lraDoesRest P B s e g k f mz j" "lra_ex (lm_pair a d)" "j"
						'((0 2 a . d) (5 . e) j) `(Lsyl (lraTaskEx ,(tset '(2 a . d))) (Lsyl lraCall anl)) `(Lsyl lpbCall ,(rest 'anr)))
					(list 'lraDoIf '(a b c e2 e3 e4 x j h)
						"(lt_expr n a e2 /\\ lraGives B s e2 g x) /\\ ((lt_expr n b e3 /\\ lt_expr n c e4) /\\ (lraDoes P B s e3 g k (ms (ms f)) j /\\ lraDoes P B s e4 g k (ms (ms f)) h))"
						"lra_ex (lt_l4 lt_if a b c)" "yb_let f x (lpg_choose f (ms f) j h)"
						`((0 . ,(form "#if" 'a 'b 'c)) (4 e2 e3 . e4) (5 f x 5 ,f1 (15 5 . f) 7 ,f1 h . j))
						`(Lsyl (lraTaskEx ,(tset (form "#if" 'a 'b 'c))) (Lsyl lraIf (iand ,(fst 'anl) ,(fst 'anr))))
						`(Lsyl (lpbIfAt xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS smMsSet (lpqMsSet smMsSet) xSetS xSetS)
							(iand (iand ,(op (snd 'anl)) ,eqs-2) (iand ,(body (fst (snd 'anr))) ,(body (snd (snd 'anr)))))))
					(list 'lraDoIfFrame '(a b c e2 e3 e4 z m j h)
						(str "(lt_expr n a e2 /\\ lraDoes P B s e2 g f (ms f) m) /\\ (lpg_block P z " rest-types " (lpg_choose mz (Tb1 u1) j h) /\\ "
							"((lt_expr n b e3 /\\ lt_expr n c e4) /\\ (lraDoes P B s e3 u1 u2 (ms (Tb1 u1)) j /\\ lraDoes P B s e4 u1 u2 (ms (Tb1 u1)) h)))")
						"lra_ex (lt_l4 lt_if a b c)" frame-text `((0 . ,(form "#if" 'a 'b 'c)) (4 e2 e3 . e4) ,frame-tree)
						`(Lsyl (lraTaskEx ,(tset (form "#if" 'a 'b 'c))) (Lsyl lraIf (iand ,(fst 'anl) ,(fst (snd 'anr)))))
						`(Lsyl (lpbIfFrameAt xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS smMsSet lraTwoSet)
							(iand (iand ,(side (fst 'anr)) ,eqs-2)
								(iand ,(body (snd 'anl)) (iand ,(from-4 (body (fst (snd (snd 'anr))))) ,(from-4 (body (snd (snd (snd 'anr))))))))))
					(list 'lraDoSeq '(a b e2 e3 x j) "(lt_expr n a e2 /\\ lraGives B s e2 g x) /\\ (lt_expr n b e3 /\\ lraDoes P B s e3 g k (ms f) j)"
						"lra_ex (lt_l3 lt_seq a b)" "yb_let f x j" `((0 . ,(form "#seq" 'a 'b)) (8 e2 . e3) (5 f x . j))
						`(Lsyl (lraTaskEx ,(tset (form "#seq" 'a 'b))) (Lsyl lraSeq (iand ,(fst 'anl) ,(fst 'anr))))
						`(Lsyl (lpbSeqAt xSetS xSetS xSetS xSetS xSetS xSetS xSetS smMsSet xSetS) (iand (iand ,(op (snd 'anl)) ,refl) ,(body (snd 'anr)))))
					(list 'lraDoSeqFrame '(a b e2 e3 z m j)
						(str "(lt_expr n a e2 /\\ lraDoes P B s e2 g f (ms f) m) /\\ (lpg_block P z " rest-types " j /\\ (lt_expr n b e3 /\\ lraDoes P B s e3 u1 u2 (Tb1 u1) j))")
						"lra_ex (lt_l3 lt_seq a b)" frame-text `((0 . ,(form "#seq" 'a 'b)) (8 e2 . e3) ,frame-tree)
						`(Lsyl (lraTaskEx ,(tset (form "#seq" 'a 'b))) (Lsyl lraSeq (iand ,(fst 'anl) ,(fst (snd 'anr)))))
						`(Lsyl (lpbSeqFrameAt xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS smMsSet lraTwoSet)
							(iand (iand ,(side (fst 'anr)) ,eqs-2) (iand ,(body (snd 'anl)) ,(body (snd (snd 'anr))))))))))

		# -- A body behind a new name, by `#let` or by a definition of the text
		(define (sets n) (map (λ (i) 'xSetS) (iota 0 1 n)))
		(define let-scope "(lpr_args (lm_qArg y lm_qEnd) s)")
		(define let-task '(5 7 (2 (2 y 0 . 0) . e3) 7 e2 6 . 0))
		(define let-body `(5 f x 5 ,f1 (15 6 g . f) . j))
		(define let-does
			`(Lsyl (lpbLetAt ,@(sets 8) smMsSet (lpqMsSet smMsSet) xSetS) (iand (iand ,(op (snd (snd 'anl))) ,eqs-2) ,(inner (snd 'anr)))))
		(define let-frame-does
			`(Lsyl (lpbLetFrameAt ,@(sets 10) smMsSet lraTwoSet)
				(iand (iand ,(side (fst 'anr)) ,eqs-2) (iand ,(body (snd (snd 'anl))) ,(from-4 (inner (snd (snd 'anr))))))))
		(define let-text "yb_let f x (yb_let (ms f) (ll_bind g f) j)")
		(define goes-in (str "lraDoes P B " let-scope " e3 (ms f) k (ms (ms f)) j"))
		(define op-in "(lt_expr n a e2 /\\ lraGives B s e2 g x)")
		(define does-in "(lt_expr n a e2 /\\ lraDoes P B s e2 g f (ms f) m)")
		(define frame-in (str "lpg_block P z " rest-types " (yb_let (Tb1 u1) (ll_bind u1 mz) j)"))
		(define frame-goes (str "lraDoes P B " let-scope " e3 (Tb1 u1) u2 (ms (Tb1 u1)) j"))
		(define new-name #"((lt_defines c y a /\ ~ lt_isLambda a) /\ (lt_free y /\ ~ y ec. lt_taken n))")
		(define (value-task behind) `(Lsyl (lraTaskFm ,(tset '(2 c . d))) (Lsyl lraValue (iand (iand ,(fst 'anl) ,(fst (snd 'anl))) ,behind))))
		(define (let-text-of behind) `(Lsyl (lraTaskEx ,(tset (form "#let" 'y 'a 'b))) (Lsyl leLetIn (iand ,(fst 'anl) (iand ,(fst (snd 'anl)) ,behind)))))
		(define F
			(fold add-does F
				(list
					(list 'lraDoLet '(y a b e2 e3 x j) (str "(lt_free y /\\ " op-in ") /\\ (lt_expr (lt_add n y) b e3 /\\ " goes-in ")") "lra_ex (lt_l4 lt_letWord y a b)" let-text
						`((0 . ,(form "#let" 'y 'a 'b)) ,let-task ,let-body) (let-text-of (fst 'anr)) let-does)
					(list 'lraDoLetFrame '(y a b e2 e3 z m j) (str "(lt_free y /\\ " does-in ") /\\ (" frame-in " /\\ (lt_expr (lt_add n y) b e3 /\\ " frame-goes "))")
						"lra_ex (lt_l4 lt_letWord y a b)" frame-text `((0 . ,(form "#let" 'y 'a 'b)) ,let-task ,frame-tree) (let-text-of (fst (snd 'anr))) let-frame-does)
					(list 'lraDoValue '(y a c d e2 e3 x j) (str "(" new-name " /\\ " op-in ") /\\ (lraForms (lt_add n y) d e3 /\\ " goes-in ")") "lra_fm (lm_pair c d)" let-text
						`((1 2 c . d) ,let-task ,let-body) (value-task (fst 'anr)) let-does)
					(list 'lraDoValueFrame '(y a c d e2 e3 z m j) (str "(" new-name " /\\ " does-in ") /\\ (" frame-in " /\\ (lraForms (lt_add n y) d e3 /\\ " frame-goes "))")
						"lra_fm (lm_pair c d)" frame-text `((1 2 c . d) ,let-task ,frame-tree) (value-task (fst (snd 'anr))) let-frame-does))))

		# -- The end of the text
		(define F (fold (over-classes '(B)) F (list (list 'lraAtVar '(s x i j) "lraFun B /\\ lra_at s x i j -> lraVar B s x i j"))))
		(define main (cadr (form "main")))
		(define main-var '(15 1 g i . j))
		(define F
			(fold add-does F
				(list (list 'lraDoMain '(i j) "lt_main e. n /\\ lra_at s lt_main i j" "lra_fm lm_nil" "yb_let f (ll_var g i j) (ll_return k f)"
					`((1 0 . 0) (0 . ,main) (5 f ,main-var 13 k . f)) `(Lsyl (lraTaskFm ,(tset '(0 . 0))) (Lsyl lraNoForms anl))
					`(Lsyl (lpbOpAt ,(tset `(0 . ,main)) ,@(sets 4) ,(tset main-var)) (Lsyl (lwlOpVarAt xSetS ,(tset main) ,@(sets 3) ,(tset main-var))
						(iand (Lmpd ,(snd 'anr) (Lsyl lraVarOf (Lsyl (lraAtVarAt xSetS ,(tset main) xSetS xSetS) (iand ,(fst 'anr) ,(side 'anr))))) ,refl)))))))

		# -- A group: each of its lambdas is one of the list D, all of which were read
		(def F local lraAll ((D R class) (dummy i w x set)) wff #"A. i A. w (pr i w e. R -> E. x lra_which D x i)")
		(def F local lraAllAt ((D R I W class) (dummy x set)) wff #"pr I W e. R -> E. x lra_which D x I")
		(theorem F lraAllC ((D R I W J V class)) #"I = J /\ W = V -> (lraAllAt D R I W <-> lraAllAt D R J V)" (proof (by congr)))
		(theorem F lraAllOf ((D R class) (i n b set)) #"lraAll D R -> lraAllAt D R i (pr n b)" (use-all '(i1 w1) '(i (n . b)) 'lraAllC))
		(theorem F lraGroupIs ((B class) (r d n v s g u set))
			#"(lraFun B /\ lraScope B (lra_group r d n v s) (lpr_group r g u)) /\ (lraMates B r d n v s g /\ lraAll d r) -> lpg_group (lraMap B) u r g"
			`(!! iald i1 (!! iald n1 (!! iald b1 (exp ,(open `(Lmpd anr (Lsyl lraAllOf ,(snd (snd 'anl)))) (list '(x1)
				(open `(Lmpd anr (Lsyl lraMatesOf ,(down (fst (snd 'anl))))) (list '(c2 b2 q1 t1 a1 e1)
					(let ((same `(!! xInjD xSetS xSetS xSetS xSetS (mpbid (Lsyl lwxOnlyOf ,(fst (fst 'anr))) ,(snd (up 2))))))
						`(!! xPut q2 xSetS (!! xPut e2 xSetS
							(mpbird (Lsyl lpiOnlyC (iand ,refl (iand ,(downs 2 (snd same))
									(sylc xPairEq ,(downs 2 (fst same)) (sylc xPairEq ,(at 2 1) (sylc xPairEq ,(at 2 2) ,refl))))))
								,(downs 2 `(Lsyl (lraOnlyAt xSetS ,(tset '(c2 q1 e1 (1 r . g) . u)))
									(iand ,(fst (fst (up 3)))
										(Lsyl (lraMateIsAt ,@(sets 11) ,(tset '((1 r . g) . u))) (iand ,(fst (snd 'anr)) (iand ,(snd (snd 'anr)) ,(snd (fst (up 3))))))))))))))))))))))
		(define inner-scope `(Lsyl lraScopeInGroup (iand (iand ,(side (fst (fst 'anr))) ,(side (fst (snd (fst 'anr))))) ,(snd 'anr))))
		(define F
			(fold add-does F
				(list (list 'lraDoGroup '(r d v z e j t)
					(str "lraTask n t (lm_rec z e) /\\ (((lraNamed v z /\\ lt_lambdas (lt_both n v) d z) /\\ (lraMates B r d n v s z /\\ lraAll d r)) /\\ "
						"lraDoes P B (lra_group r d n v s) e f k (ms f) j)")
					"t" "yb_let f (ll_rec r g) j" '(t (3 z . e) (5 f (15 3 r . g) . j)) 'anl
					`(Lsyl (lpbRecAt ,@(sets 7) smMsSet xSetS)
						(iand (iand (Lsyl lraGroupIs (iand (iand ,(fst 'anr) ,inner-scope) ,(side (snd (fst 'anr))))) ,refl)
							(Lsyl (lraDoesOf ,(tset '((1 r . z) . t1))) (iand ,(side (snd 'anr)) (iand ,(fst 'anr) ,inner-scope)))))))))

		# -- What is left of a call, L: rows as those of a task
		(define (add-rest F row)
			(lets ((name (list-ref row 0)) (names (list-ref row 1)) (trees (list-ref row 5)))
				(add-theorem F name (list '(P B class) (append names '(g k f w u o n s p set)))
					(str "(" (list-ref row 2) ") /\\ (lra_plug o (" (list-ref row 4) ") p " goes-on ") -> lraSays P B (lraAt (pr (lra_args (" (list-ref row 3) ") g k f w) u) o n s)")
					`(Lsyl (lraArgsInAt ,(tset (car trees)) ,@(sets 8) ,(tset (cadr trees)) ,(tset (caddr trees)) xSetS)
						(iand (iand (Lsyl ,(list-ref row 6) anl) (iand ,(fst 'anr) (!! iald t1 (exp (Lsyl ,(list-ref row 7) (anim1 anl)))))) ,(snd 'anr))))))
		(define F
			(fold add-rest F
				(list
					(list 'lraDoEnd '(h r) "lpg_order w mz (pr h r)" "lm_nil" "ll_apply h r k" '((0 . 0) (6 . 0) (14 h r . k)) '(La1i lraNil) `(Lsyl lpbEnd ,(side 'Lid)))
					(list 'lraDoArg '(a d e2 e3 x j) "(lt_expr n a e2 /\\ lraGives B s e2 g x) /\\ (lraSpine n d e3 /\\ lraDoesRest P B s e3 g k (ms f) (pr w f) j)"
						"lm_pair a d" "yb_let f x j" '((2 a . d) (7 e2 . e3) (5 f x . j)) `(Lsyl lraArg (iand ,(fst 'anl) ,(fst 'anr)))
						`(Lsyl (lpbArgAt ,@(sets 8) smMsSet xSetS) (iand (iand ,(op (snd 'anl)) ,refl) ,(rest (snd 'anr)))))
					(list 'lraDoArgFrame '(a d e2 e3 z y q r m j)
						(str "((lpg_saves g k w y q r /\\ lpg_block P z (lpg_rest q) j) /\\ (lt_expr n a e2 /\\ lraDoes P B s e2 g f (ms f) m)) /\\ "
							"(lraSpine n d e3 /\\ lraDoesRest P B s e3 u1 u2 q (pr r mz) j)")
						"lm_pair a d" "yb_let f (ll_frame z y) m" '((2 a . d) (7 e2 . e3) (5 f (15 4 z . y) . m)) `(Lsyl lraArg (iand ,(fst (snd 'anl)) ,(fst 'anr)))
						`(Lsyl (lpbArgFrameAt ,@(sets 7) smMsSet ,@(sets 6))
							(iand (iand ,(side (fst 'anl)) ,refl) (iand ,(body (snd (snd 'anl))) ,(rest (snd 'anr)))))))))
	))
