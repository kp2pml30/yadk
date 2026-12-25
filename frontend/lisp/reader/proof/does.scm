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
		(define (inner p) `(Lsyl (lraDoesOf ,(tset '((0 2 x 0 . 0) . t1))) (iand ,(side p) (Lsyl (anim2 lraScopeInArgs) anr))))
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
	))
