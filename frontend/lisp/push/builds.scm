# A good body by each rule of `lpg_rule`. A name that a rule counts from F on is a variable of its own, equal to it
(define-library (frontend lisp push builds)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(frontend sx text terms)
		(only (frontend lisp push intro) close-0 close-1 close-2)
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
		(define step '(:steps (by decide lpg_op lpg_group lpg_order lpg_saves lpg_rest (sets lpqMsSet) (same lpqOpC lpqGroupC lpqOrderC lpqSavesC lpbRestC))))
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

		(define frame-side "pr n (pr (lpg_rest (Tb1 u1)) (lpg_choose mz (Tb1 u1) j h)) e. P /\\ (r = ms f /\\ p = yb_set (yb_set mz u1 g) u2 k)")
		(define frame-node "lpg_isE (lm_if a b c) s g k f (yb_let f (ll_frame n p) m)")
		(theorem F lpbIfFrameStep ((P M class) (a b c s g k f n j h m r p x z w y i set))
			(str "(((((" frame-side ") /\\ x = lpg_isE a s g f r m) /\\ z = lpg_isE b s u1 u2 u4 j) /\\ w = lpg_isE c s u1 u2 u4 h) /\\ y = " frame-node
				") /\\ (x es. i /\\ (z es. i /\\ w es. i))" goes) step)
		(define if-frame-goes
			(str "(" frame-side ") /\\ (lpg_expr P M a s g f r m /\\ (lpg_expr P M b s u1 u2 u4 j /\\ lpg_expr P M c s u1 u2 u4 h)) -> lpg_expr P M (lm_if a b c) s g k f (yb_let f (ll_frame n p) m)"))
		(theorem F lpbIfFrame ((P M class) (a b c s g k f n j h m r p set)) if-frame-goes
			`(Lsyl (!! lpbClose x1 z1 w1 y1 i1 (Lsyl (bi2i lpqAt) lpbIfFrameStep)) (iand Lid (La1i ,(tset (node-e '(4 a b . c) '(5 f (15 4 n . p) . m)))))))

		(theorem F lpbRecStep ((P M class) (e s g k f r t n j x z y i set))
			(with-1 "(lpg_group M s r t /\\ n = ms f)" "lpg_isE e (lpr_group r t s) f k n j" "lpg_isE (lm_rec t e) s g k f (yb_let f (ll_rec r g) j)") step)
		(define rec-goes #"(lpg_group M s r t /\ n = ms f) /\ lpg_expr P M e (lpr_group r t s) f k n j -> lpg_expr P M (lm_rec t e) s g k f (yb_let f (ll_rec r g) j)")
		(theorem F lpbRec ((P M class) (e s g k f r t n j set)) rec-goes
			(close-1 'lpqAt 'lpbRecStep (node-e '(3 t . e) '(5 f (15 3 r . g) . j)) 'anl 'anr))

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
		(define rec-side "(lpg_group M s r t /\\ lpg_op M (lpr_group r t s) e f o) /\\ (n = ms f /\\ m = ms n)")
		(theorem F lpbArgRecStep ((P M class) (e a s g k f l o r t n m j x z y i set))
			(with-1 (str "(" rec-side ")") "lpg_isA a s g k m (pr l n) j" "lpg_isA (lm_arg (lm_rec t e) a) s g k f l (yb_let f (ll_rec r g) (yb_let n o j))") step)
		(define arg-rec-goes (str "(" rec-side ") /\\ lpg_spine P M a s g k m (pr l n) j -> lpg_spine P M (lm_arg (lm_rec t e) a) s g k f l (yb_let f (ll_rec r g) (yb_let n o j))"))
		(theorem F lpbArgRec ((P M class) (e a s g k f l o r t n m j set)) arg-rec-goes
			(close-1 'lpqAt 'lpbArgRecStep (node-a '(7 (3 t . e) . a) '(5 f (15 3 r . g) 5 n o . j)) 'anl 'anr))
		(define saved-side "(lpg_saves g k l p q r /\\ pr n (pr (lpg_rest q) j) e. P) /\\ c = ms f")
		(theorem F lpbArgFrameStep ((P M class) (e a s g k f l c j m n p q r x z y i set))
			(with-2 (str "(" saved-side ")") "lpg_isE e s g f c m" "lpg_isA a s u1 u2 q (pr r mz) j" "lpg_isA (lm_arg e a) s g k f l (yb_let f (ll_frame n p) m)") step)
		(define arg-frame-goes
			(str "(" saved-side ") /\\ (lpg_expr P M e s g f c m /\\ lpg_spine P M a s u1 u2 q (pr r mz) j) -> lpg_spine P M (lm_arg e a) s g k f l (yb_let f (ll_frame n p) m)"))
		(theorem F lpbArgFrame ((P M class) (e a s g k f l c j m n p q r set)) arg-frame-goes
			(close-2 'lpqAt 'lpbArgFrameStep (node-a '(7 e . a) '(5 f (15 4 n . p) . m)) 'anl (fst 'anr) (snd 'anr)))

		# -- The same for classes that are sets: `lpbOp` as `lpbOpAt`
		(define (set-name v) (string->symbol (str v "1")))
		# STMT with the names VS for the sets
		(define (over-sets vs stmt)
			(let ((word (λ (w) (let ((v (string->symbol (list->string w)))) (string->list (str (if (memq v vs) (set-name v) v)))))))
				(let loop ((l (string->list stmt)) (w '()) (out '()))
					(let ((done (λ () (if (null? w) out (append (reverse (word (reverse w))) out)))))
						(cond
							((null? l) (list->string (reverse (done))))
							((memq (car l) '(#\space #\( #\))) (loop (cdr l) '() (cons (car l) (done))))
							(else (loop (cdr l) (cons (car l) w) out)))))))
		(define (add u name binders stmt proof) (put u 'decls (cons (list 'theorem name 'local (assert-text "theorem" name binders stmt) (cons proof binders)) (get u 'decls '()))))
		(define (over-classes u row)
			(lets ((name (car row)) (vs (cadr row)) (stmt (caddr row)) (n (length vs)) (cong (string->symbol (str name "C")))
					(classes (map (λ (v) (list v 'class)) (append '(P M) vs))) (hyp (λ (v) (string->symbol (str "h" v))))
					(all-eqs (foldr (λ (v s) (let ((e (str (set-name v) " = " v))) (if s (str e " /\\ (" s ")") e))) #false vs)))
				(add
					(add u cong (append classes (map (λ (v) (list (set-name v) 'set)) vs)) (str all-eqs " -> ((" (over-sets vs stmt) ") <-> (" stmt "))") '(:steps (by congr)))
					(string->symbol (str name "At")) (append classes (map (λ (v) (list (hyp v) (str "xSet " v))) vs)) stmt
					(list 'ax_mp 'tru
						(foldr (λ (v p) `(!! opsUse ,(set-name v) (La1i ,(hyp v)) ,p))
							`(mpbid (Lsyl ,cong ,(let loop ((i 1)) (if (= i n) (at n i) `(iand ,(at n i) ,(loop (+ i 1)))))) (La1i ,name))
							vs)))))
		(define F
			(fold over-classes F
				(list (list 'lpbOp '(e s g k f o) op-goes) (list 'lpbCall '(e s g k f j) call-goes) (list 'lpbIf '(a b c s g k f o n m j h) if-goes)
					(list 'lpbIfFrame '(a b c s g k f n j h m r p) if-frame-goes) (list 'lpbRec '(e s g k f r t n j) rec-goes)
					(list 'lpbEnd '(s g k f l h r) end-goes) (list 'lpbArg '(e a s g k f l o n j) arg-goes)
					(list 'lpbArgRec '(e a s g k f l o r t n m j) arg-rec-goes) (list 'lpbArgFrame '(e a s g k f l c j m n p q r) arg-frame-goes))))))
