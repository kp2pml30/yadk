# A good body by each rule of `lpg_rule`. A name that a rule counts from F on is a variable of its own, equal to it
(define-library (frontend lisp push builds)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp push intro) close-0 close-1 close-2)
		(only (frontend lisp push over) over-classes)
		(only (frontend sx source tac) tset)
		(prefix (only (frontend lisp push rules) F) frontend/lisp/push/rules:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/builds"))
		(import-unit F frontend/lisp/push/rules:F)
		# a rule R with 3 premises
		(def F local lpbStep3 ((R class) (a b e y set) (dummy i set)) wff #"A. i ((a es. i /\ (b es. i /\ e es. i)) -> iterEdge i y R)")
		(theorem F lpbIn3 ((R class) (a b e set) (bound y i set))
			#"(sx_ind R a /\ (sx_ind R b /\ sx_ind R e)) /\ lpbStep3 R a b e y -> sx_ind R y"
			(let ((least (λ (k p) `(sylc sx_inLeast ,(at 7 k) (sylc sx_lcDown ,p ,(at 7 7))))) (last `(sylc ws_inclTr ,(fst (at 7 5)) ,(fst (at 7 6)))))
				`(!! opsUse c1 (Lsyl (bi1i (!! sx_indS c1)) ,(fst 'anl))
					(!! opsUse c2 (Lsyl (bi1i (!! sx_indS c2)) ,(down (fst (snd 'anl))))
						(!! opsUse c3 (Lsyl (bi1i (!! sx_indS c3)) ,(downs 2 (snd (snd 'anl))))
							(!! opsUse u1 (La1i (! ws_hull2 c1 c2 u1))
								(!! opsUse v1 (La1i (! ws_hull2 u1 c3 v1))
									(!! opsUse d1 (La1i (! hullExists v1 y d1))
										(Lsyl (!! sx_indOf d1)
											(iand ,(snd (at 6 6))
												(!! iald i (exp
													(Lmpd
														(Lmpd
															(iand ,(least 1 `(sylc ws_inclTr ,(fst (at 7 4)) ,last))
																(iand ,(least 2 `(sylc ws_inclTr ,(snd (at 7 4)) ,last)) ,(least 3 `(sylc ws_inclTr ,(snd (at 7 5)) ,(fst (at 7 6))))))
															(Lsyl (!! eal i) ,(snd (up 7))))
														(sylc sx_lcAt ,(at 7 7) ,(snd (at 7 6))))))))))))))))
		(theorem F lpbClose ((G wff) (R X Z W Y class) (bound x z w y i set)
				(h #"(((((G /\ x = X) /\ z = Z) /\ w = W) /\ y = Y) /\ (x es. i /\ (z es. i /\ w es. i))) -> iterEdge i y R"))
			#"(G /\ (sx_ind R X /\ (sx_ind R Z /\ sx_ind R W))) /\ xSet Y -> sx_ind R Y"
			(let ((is (λ (k p) `(mpbird (Lsyl sx_indCong ,(at 4 k)) ,p))) (premises (snd (fst (up 4)))))
				`(!! opsUse x (Lsyl sx_indSet ,(fst (snd 'anl)))
					(!! opsUse z (Lsyl sx_indSet ,(down (fst (snd (snd 'anl)))))
						(!! opsUse w (Lsyl sx_indSet ,(downs 2 (snd (snd (snd 'anl)))))
							(!! opsUse y ,(downs 3 'anr)
								(mpbid (Lsyl sx_indCong anr)
									(Lsyl (!! lpbIn3 y i)
										(iand (iand ,(is 1 (fst premises)) (iand ,(is 2 (fst (snd premises))) ,(is 3 (snd (snd premises)))))
											(!! iald i (exp (Lsyl h
												(iand (iand (iand (iand (iand ,(fst (fst (up 5))) ,(at 5 1)) ,(at 5 2)) ,(at 5 3)) ,(at 5 4)) anr)))))))))))))
		(theorem F lpbRestC ((A B class)) #"A = B -> lpg_rest A = lpg_rest B" (proof (by congr)))
		(define step '(:steps (by decide lpg_op lpg_group lpg_order lpg_saves lpg_block lpg_rest (sets lpqMsSet) (same lpqOpC lpqGroupC lpqOrderC lpqSavesC lpqBlockC lpbRestC))))
		(define (node-e e j) `(0 ((,e . s) g . k) f . ,j))
		(define (node-a e j) `(1 ((,e . s) g . k) (f . l) . ,j))
		(define goes " -> lpqStep P M i y")
		(define (with-1 side x y) (str "((((" side " /\\ x = " x ") /\\ z = " x ") /\\ y = " y ") /\\ x es. i) /\\ z es. i" goes))
		(define (with-2 side x z y) (str "((((" side " /\\ x = " x ") /\\ z = " z ") /\\ y = " y ") /\\ x es. i) /\\ z es. i" goes))

		(define op-node "lpg_isE e s g k f (yb_let f o (ll_return k f))")
		(theorem F lpbOpStep ((P M class) (e s g k f o y i set)) (str "lpg_op M s e g o /\\ y = " op-node goes) step)
		(define op-goes "lpg_op M s e g o -> lpg_expr P M e s g k f (yb_let f o (ll_return k f))")
		(theorem F lpbOp ((P M class) (e s g k f o set)) op-goes
			(close-0 'lpqAt 'lpbOpStep (node-e 'e '(5 f o 13 k . f))))
		(theorem F lpbCallStep ((P M class) (e s g k f j x z y i set))
			(with-1 "mz = mz" "lpg_isA e s g k f mz j" "lpg_isE (lm_call e) s g k f j") step)
		(define call-goes "lpg_spine P M e s g k f mz j -> lpg_expr P M (lm_call e) s g k f j")
		(theorem F lpbCall ((P M class) (e s g k f j set)) call-goes
			(close-1 'lpqAt 'lpbCallStep (node-e '(5 . e) 'j) refl 'Lid))

		(define if-side "lpg_op M s a g o /\\ (n = ms f /\\ m = ms n)")
		(theorem F lpbIfStep ((P M class) (a b c s g k f o n m j h x z y i set))
			(with-2 (str "(" if-side ")") "lpg_isE b s g k m j" "lpg_isE c s g k m h" "lpg_isE (lm_if a b c) s g k f (yb_let f o (lpg_choose f n j h))") step)
		(define if-goes
			(str "(" if-side ") /\\ (lpg_expr P M b s g k m j /\\ lpg_expr P M c s g k m h) -> lpg_expr P M (lm_if a b c) s g k f (yb_let f o (lpg_choose f n j h))"))
		(theorem F lpbIf ((P M class) (a b c s g k f o n m j h set)) if-goes
			(close-2 'lpqAt 'lpbIfStep (node-e '(4 a b . c) '(5 f o 5 n (15 5 . f) 7 n h . j)) 'anl (fst 'anr) (snd 'anr)))

		(define frame-side "lpg_block P n (lpg_rest (Tb1 u1)) (lpg_choose mz (Tb1 u1) j h) /\\ (r = ms f /\\ p = yb_set (yb_set mz u1 g) u2 k)")
		(define frame-node "lpg_isE (lm_if a b c) s g k f (yb_let f (ll_frame n p) m)")
		(theorem F lpbIfFrameStep ((P M class) (a b c s g k f n j h m r p x z w y i set))
			(str "(((((" frame-side ") /\\ x = lpg_isE a s g f r m) /\\ z = lpg_isE b s u1 u2 u4 j) /\\ w = lpg_isE c s u1 u2 u4 h) /\\ y = " frame-node
				") /\\ (x es. i /\\ (z es. i /\\ w es. i))" goes) step)
		(define if-frame-goes
			(str "(" frame-side ") /\\ (lpg_expr P M a s g f r m /\\ (lpg_expr P M b s u1 u2 u4 j /\\ lpg_expr P M c s u1 u2 u4 h)) -> lpg_expr P M (lm_if a b c) s g k f (yb_let f (ll_frame n p) m)"))
		(theorem F lpbIfFrame ((P M class) (a b c s g k f n j h m r p set)) if-frame-goes
			`(Lsyl (!! lpbClose x1 z1 w1 y1 i1 (Lsyl (bi2i lpqAt) lpbIfFrameStep)) (iand Lid (La1i ,(tset (node-e '(4 a b . c) '(5 f (15 4 n . p) . m)))))))

		(define seq-side "lpg_op M s a g o /\\ n = ms f")
		(theorem F lpbSeqStep ((P M class) (a b s g k f o n j x z y i set))
			(with-1 (str "(" seq-side ")") "lpg_isE b s g k n j" "lpg_isE (lm_seq a b) s g k f (yb_let f o j)") step)
		(define seq-goes (str "(" seq-side ") /\\ lpg_expr P M b s g k n j -> lpg_expr P M (lm_seq a b) s g k f (yb_let f o j)"))
		(theorem F lpbSeq ((P M class) (a b s g k f o n j set)) seq-goes
			(close-1 'lpqAt 'lpbSeqStep (node-e '(8 a . b) '(5 f o . j)) 'anl 'anr))
		(define seq-frame-side "lpg_block P n (lpg_rest (Tb1 u1)) j /\\ (r = ms f /\\ p = yb_set (yb_set mz u1 g) u2 k)")
		(theorem F lpbSeqFrameStep ((P M class) (a b s g k f n j m r p x z y i set))
			(with-2 (str "(" seq-frame-side ")") "lpg_isE a s g f r m" "lpg_isE b s u1 u2 (Tb1 u1) j" "lpg_isE (lm_seq a b) s g k f (yb_let f (ll_frame n p) m)") step)
		(define seq-frame-goes
			(str "(" seq-frame-side ") /\\ (lpg_expr P M a s g f r m /\\ lpg_expr P M b s u1 u2 (Tb1 u1) j) -> lpg_expr P M (lm_seq a b) s g k f (yb_let f (ll_frame n p) m)"))
		(theorem F lpbSeqFrame ((P M class) (a b s g k f n j m r p set)) seq-frame-goes
			(close-2 'lpqAt 'lpbSeqFrameStep (node-e '(8 a . b) '(5 f (15 4 n . p) . m)) 'anl (fst 'anr) (snd 'anr)))

		(theorem F lpbRecStep ((P M class) (e s g k f r t n j x z y i set))
			(with-1 "(lpg_group M s r t /\\ n = ms f)" "lpg_isE e (lpr_group r t s) f k n j" "lpg_isE (lm_rec t e) s g k f (yb_let f (ll_rec r g) j)") step)
		(define rec-goes #"(lpg_group M s r t /\ n = ms f) /\ lpg_expr P M e (lpr_group r t s) f k n j -> lpg_expr P M (lm_rec t e) s g k f (yb_let f (ll_rec r g) j)")
		(theorem F lpbRec ((P M class) (e s g k f r t n j set)) rec-goes
			(close-1 'lpqAt 'lpbRecStep (node-e '(3 t . e) '(5 f (15 3 r . g) . j)) 'anl 'anr))

		(define scope "(lpr_args (lm_qArg x lm_qEnd) s)")
		(define let-side "lpg_op M s a g o /\\ (n = ms f /\\ m = ms n)")
		(define let-body (str "lpg_isE b " scope " n k m j"))
		(theorem F lpbLetStep ((P M class) (x a b s g k f o n m j w z y i set))
			(str "((((((" let-side ") /\\ w = " let-body ") /\\ z = " let-body ") /\\ y = lpg_isE (lt_let x a b) s g k f (yb_let f o (yb_let n (ll_bind g f) j))) /\\ w es. i) /\\ z es. i)" goes) step)
		(define let-goes (str "(" let-side ") /\\ lpg_expr P M b " scope " n k m j -> lpg_expr P M (lt_let x a b) s g k f (yb_let f o (yb_let n (ll_bind g f) j))"))
		(define (let-tree x a b) `(5 7 (2 (2 ,x 0 . 0) . ,b) 7 ,a 6 . 0))
		(theorem F lpbLet ((P M class) (x a b s g k f o n m j set)) let-goes
			(close-1 'lpqAt 'lpbLetStep (node-e (let-tree 'x 'a 'b) '(5 f o 5 n (15 6 g . f) . j)) 'anl 'anr))
		(define let-frame-side "lpg_block P n (lpg_rest (Tb1 u1)) (yb_let (Tb1 u1) (ll_bind u1 mz) j) /\\ (r = ms f /\\ p = yb_set (yb_set mz u1 g) u2 k)")
		(theorem F lpbLetFrameStep ((P M class) (x a b s g k f n j m r p w z y i set))
			(str "((((((" let-frame-side ") /\\ w = lpg_isE a s g f r m) /\\ z = lpg_isE b " scope " (Tb1 u1) u2 u4 j) /\\ "
				"y = lpg_isE (lt_let x a b) s g k f (yb_let f (ll_frame n p) m)) /\\ w es. i) /\\ z es. i)" goes) step)
		(define let-frame-goes
			(str "(" let-frame-side ") /\\ (lpg_expr P M a s g f r m /\\ lpg_expr P M b " scope " (Tb1 u1) u2 u4 j) -> lpg_expr P M (lt_let x a b) s g k f (yb_let f (ll_frame n p) m)"))
		(theorem F lpbLetFrame ((P M class) (x a b s g k f n j m r p set)) let-frame-goes
			(close-2 'lpqAt 'lpbLetFrameStep (node-e (let-tree 'x 'a 'b) '(5 f (15 4 n . p) . m)) 'anl (fst 'anr) (snd 'anr)))
		(define cut-body "(yb_let f (ll_frame n p) (yb_let r (ll_const lm_nil) (ll_return f r)))")
		(theorem F lpbCutStep ((P M class) (e s g k f n j r p x z y i set))
			(with-1 (str "(" seq-frame-side ")") "lpg_isE e s u1 u2 (Tb1 u1) j" (str "lpg_isE e s g k f " cut-body)) step)
		(define cut-goes (str "(" seq-frame-side ") /\\ lpg_expr P M e s u1 u2 (Tb1 u1) j -> lpg_expr P M e s g k f " cut-body))
		(theorem F lpbCut ((P M class) (e s g k f n j r p set)) cut-goes
			(close-1 'lpqAt 'lpbCutStep (node-e 'e '(5 f (15 4 n . p) 5 r (15 0 0 . 0) 13 f . r)) 'anl 'anr))

		(theorem F lpbEndStep ((P M class) (s g k f l h r y i set))
			(str "lpg_order l mz (pr h r) /\\ y = lpg_isA lm_end s g k f l (ll_apply h r k)" goes) step)
		(define end-goes "lpg_order l mz (pr h r) -> lpg_spine P M lm_end s g k f l (ll_apply h r k)")
		(theorem F lpbEnd ((P M class) (s g k f l h r set)) end-goes
			(close-0 'lpqAt 'lpbEndStep (node-a '(6 . 0) '(14 h r . k))))
		(theorem F lpbArgStep ((P M class) (e a s g k f l o n j x z y i set))
			(with-1 "(lpg_op M s e g o /\\ n = ms f)" "lpg_isA a s g k n (pr l f) j" "lpg_isA (lm_arg e a) s g k f l (yb_let f o j)") step)
		(define arg-goes #"(lpg_op M s e g o /\ n = ms f) /\ lpg_spine P M a s g k n (pr l f) j -> lpg_spine P M (lm_arg e a) s g k f l (yb_let f o j)")
		(theorem F lpbArg ((P M class) (e a s g k f l o n j set)) arg-goes
			(close-1 'lpqAt 'lpbArgStep (node-a '(7 e . a) '(5 f o . j)) 'anl 'anr))
		(define saved-side "(lpg_saves g k l p q r /\\ lpg_block P n (lpg_rest q) j) /\\ c = ms f")
		(theorem F lpbArgFrameStep ((P M class) (e a s g k f l c j m n p q r x z y i set))
			(with-2 (str "(" saved-side ")") "lpg_isE e s g f c m" "lpg_isA a s u1 u2 q (pr r mz) j" "lpg_isA (lm_arg e a) s g k f l (yb_let f (ll_frame n p) m)") step)
		(define arg-frame-goes
			(str "(" saved-side ") /\\ (lpg_expr P M e s g f c m /\\ lpg_spine P M a s u1 u2 q (pr r mz) j) -> lpg_spine P M (lm_arg e a) s g k f l (yb_let f (ll_frame n p) m)"))
		(theorem F lpbArgFrame ((P M class) (e a s g k f l c j m n p q r set)) arg-frame-goes
			(close-2 'lpqAt 'lpbArgFrameStep (node-a '(7 e . a) '(5 f (15 4 n . p) . m)) 'anl (fst 'anr) (snd 'anr)))

		# -- The same for classes that are sets: `lpbOp` as `lpbOpAt`
		(define F
			(fold (over-classes '(P M)) F
				(list (list 'lpbOp '(e s g k f o) op-goes) (list 'lpbCall '(e s g k f j) call-goes) (list 'lpbIf '(a b c s g k f o n m j h) if-goes)
					(list 'lpbIfFrame '(a b c s g k f n j h m r p) if-frame-goes) (list 'lpbRec '(e s g k f r t n j) rec-goes)
					(list 'lpbEnd '(s g k f l h r) end-goes) (list 'lpbArg '(e a s g k f l o n j) arg-goes)
					(list 'lpbSeq '(a b s g k f o n j) seq-goes) (list 'lpbSeqFrame '(a b s g k f n j m r p) seq-frame-goes)
					(list 'lpbLet '(x a b s g k f o n m j) let-goes) (list 'lpbLetFrame '(x a b s g k f n j m r p) let-frame-goes) (list 'lpbCut '(e s g k f n j r p) cut-goes)
					(list 'lpbArgFrame '(e a s g k f l c j m n p q r) arg-frame-goes))))))
