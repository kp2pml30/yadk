# What makes a body fine, and under which names an item of the second loop gives a fine one
(define-library (frontend lisp reader proof fits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp push intro) close-0 close-1 close-2)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp reader proof scopes) step-at)
		(only (frontend lisp reader proof fines) env cont value)
		(prefix (only (frontend lisp reader proof saved) F) frontend/lisp/reader/proof/saved:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/fits"))
		(import-unit F frontend/lisp/reader/proof/saved:F)

		# -- The rules of `blv_fine`
		(def F local lrgFineStep ((W class) (i y set) (dummy n g f k j t x l e set)) wff
			(flat #"E. n E. g E. f E. k E. t (((paLT n blv_mostNames /\ blv_fits W g f t) /\ blv_isFine (ms n) (yb_set g n t) k e. i) /\ y = blv_isFine n g (yb_let n f k)) \/
				E. n E. g E. x E. k E. j ((pr x (yb_bv u1) e. g /\ (blv_isFine n g k e. i /\ blv_isFine n g j e. i)) /\ y = blv_isFine n g (yb_branch x k j)) \/
				E. n E. g E. k E. x ((pr k ll_cont e. g /\ pr x ll_value e. g) /\ y = blv_isFine n g (ll_return k x)) \/
				E. n E. g E. x E. l E. k E. e (((pr k ll_cont e. g /\ pr x ll_value e. g) /\ (blv_isFew e /\ blv_values g e l)) /\ y = blv_isFine n g (ll_apply x l k))"))
		(theorem F lrgFineStepC ((W class) (i y j x set)) #"i = j /\ y = x -> (lrgFineStep W i y <-> lrgFineStep W j x)" (proof (by congr)))
		(theorem F lrgFineAt ((W class) (i y set)) #"iterEdge i y (blv_fineRule W) <-> lrgFineStep W i y"
			(with-dummies (n1 n2 n3 n4 n5 n6 n7 n8 n9) (step-at 'lrgFineStepC)))
		(define decided '(:steps (by decide blv_fits blv_values blv_isFew blv_mostNames (sets lpqMsSet))))
		# X is Y, in 1 of the names
		(define (named names cong p) (foldr (λ (x p) `(!! xPut ,x xSetS ,p))
			`(mpbird (Lsyl ,cong ,(let loop ((i 1)) (if (= i (length names)) (at (length names) i) `(iand ,(at (length names) i) ,(loop (+ i 1)))))) ,(downs (length names) p)) names))
		(define (member-of is p) `(sylc xElL ,is (Lsyl sx_elOf (Lsyl (bi2i mMember) ,p))))
		(def F local lrgLetAt ((W I Y N G F K T class)) wff
			#"((paLT N blv_mostNames /\ blv_fits W G F T) /\ blv_isFine (ms N) (yb_set G N T) K e. I) /\ Y = blv_isFine N G (yb_let N F K)")
		(theorem F lrgLetAtC ((W I Y N G F K T M C E J S class))
			#"N = M /\ (G = C /\ (F = E /\ (K = J /\ T = S))) -> (lrgLetAt W I Y N G F K T <-> lrgLetAt W I Y M C E J S)" (proof (by congr)))
		(theorem F lrgFineLetStep ((W class) (n c f k t x1 z1 y i set))
			(flat #"(((((paLT n blv_mostNames /\ blv_fits W c f t) /\ x1 = blv_isFine (ms n) (yb_set c n t) k) /\ z1 = blv_isFine (ms n) (yb_set c n t) k) /\
				y = blv_isFine n c (yb_let n f k)) /\ x1 es. i) /\ z1 es. i -> lrgFineStep W i y")
			(with-dummies (o1 o2 o3 o4)
				`(orld (orld (orld ,(named '(n1 c1 f1 k1 t1) 'lrgLetAtC `(iand (iand ,(up 5) ,(member-of (at 5 1) (at 5 4))) ,(at 5 3))))))))
		(def F local lrgApplyAt ((Y N G X L K E class)) wff
			#"((pr K ll_cont e. G /\ pr X ll_value e. G) /\ (blv_isFew E /\ blv_values G E L)) /\ Y = blv_isFine N G (ll_apply X L K)")
		(theorem F lrgApplyAtC ((Y N G X L K E M C Z I J S class))
			#"N = M /\ (G = C /\ (X = Z /\ (L = I /\ (K = J /\ E = S)))) -> (lrgApplyAt Y N G X L K E <-> lrgApplyAt Y M C Z I J S)" (proof (by congr)))
		(theorem F lrgFineLet ((W class) (n c f k t set))
			#"(paLT n blv_mostNames /\ blv_fits W c f t) /\ blv_fine W (ms n) (yb_set c n t) k -> blv_fine W n c (yb_let n f k)"
			(close-1 'lrgFineAt 'lrgFineLetStep '((n . c) 5 n f . k) 'anl 'anr))
		(theorem F lrgFineBranchStep ((W class) (n c x k j x1 z1 y i set))
			(flat #"((((pr x (yb_bv u1) e. c /\ x1 = blv_isFine n c k) /\ z1 = blv_isFine n c j) /\ y = blv_isFine n c (yb_branch x k j)) /\ x1 es. i) /\ z1 es. i ->
				lrgFineStep W i y") decided)
		(theorem F lrgFineBranch ((W class) (n c x k j set)) #"pr x (yb_bv u1) e. c /\ (blv_fine W n c k /\ blv_fine W n c j) -> blv_fine W n c (yb_branch x k j)"
			(close-2 'lrgFineAt 'lrgFineBranchStep '((n . c) 7 x k . j) 'anl (fst 'anr) (snd 'anr)))
		(theorem F lrgFineReturnStep ((W class) (n c k x y i set))
			#"(pr k ll_cont e. c /\ pr x ll_value e. c) /\ y = blv_isFine n c (ll_return k x) -> lrgFineStep W i y" decided)
		(theorem F lrgFineReturn ((W class) (n c k x set)) #"pr k ll_cont e. c /\ pr x ll_value e. c -> blv_fine W n c (ll_return k x)"
			(close-0 'lrgFineAt 'lrgFineReturnStep '((n . c) 13 k . x)))
		(theorem F lrgFineApplyStep ((W class) (n c k x l e y i set))
			#"((pr k ll_cont e. c /\ pr x ll_value e. c) /\ (blv_isFew e /\ blv_values c e l)) /\ y = blv_isFine n c (ll_apply x l k) -> lrgFineStep W i y"
			(with-dummies (o1 o2 o3) `(orrd ,(named '(n1 c1 x1 l1 k1 e1) 'lrgApplyAtC 'Lid))))
		(theorem F lrgFineApply ((W class) (n c k x l e set))
			#"(pr k ll_cont e. c /\ pr x ll_value e. c) /\ (blv_isFew e /\ blv_values c e l) -> blv_fine W n c (ll_apply x l k)"
			(close-0 'lrgFineAt 'lrgFineApplyStep '((n . c) 14 x l . k)))

		# -- The names that wait are V, and the next free one is not above 64 and their number
		(def F local lrgWaits ((C V F class) (dummy m set)) wff #"E. m ((lrgVals C V m /\ pNat m) /\ ~ paLT (pAdd u40 m) F)")
		# the item X may begin with the names C, the next one F
		(def F local lrgReady ((X C F class) (dummy t g k f l v h j a set)) wff
			(flat #"E. t E. g E. k E. f (X = lra_do t g k f /\ (F = f /\ (lrgHold C g k f /\ paLT f u200))) \/
				E. l E. g E. k E. f E. v (X = lra_args l g k f v /\ (F = f /\ (lrgHold C g k f /\ lrgWaits C v f))) \/
				E. h E. j E. g E. k E. f E. v (X = lra_arms h j g k f v /\ ((F = f /\ (lrgHold C g k f /\ paLT f u100)) /\ pr v ll_value e. C)) \/
				E. a E. t E. g E. k E. f E. v (X = lra_name a t g k f v /\ ((F = f /\ (lrgHold C g k f /\ paLT f u100)) /\ pr v ll_value e. C))"))
		(def F local lrgWork ((X class) (dummy t g k f l v h j a set)) wff
			(flat #"E. t E. g E. k E. f X = lra_do t g k f \/ E. l E. g E. k E. f E. v X = lra_args l g k f v \/
				E. h E. j E. g E. k E. f E. v X = lra_arms h j g k f v \/ E. a E. t E. g E. k E. f E. v X = lra_name a t g k f v"))
		(theorem F lrgHoldC ((C D G K F A B E class)) #"C = D /\ (G = A /\ (K = B /\ F = E)) -> (lrgHold C G K F <-> lrgHold D A B E)" (proof (by congr)))
		(theorem F lrgWaitsC ((C D V F A E class)) #"C = D /\ (V = A /\ F = E) -> (lrgWaits C V F <-> lrgWaits D A E)" (proof (by congr)))
		(theorem F lrgReadyC ((X C F Y D E class)) #"X = Y /\ (C = D /\ F = E) -> (lrgReady X C F <-> lrgReady Y D E)" (proof (by congr)))
		(theorem F lrgWorkC ((X Y class)) "X = Y -> (lrgWork X <-> lrgWork Y)" (proof (by congr)))
		(define opened '(:steps (by decide lrgHold lrgWaits lra_op (sets lpqMsSet) (same lrgHoldC lrgWaitsC))))
		(theorem F lrgReadyDo ((C class) (x t g k f h set)) #"x = lra_do t g k f /\ lrgReady x C h -> h = f /\ (lrgHold C g k f /\ paLT f u200)" opened)
		(theorem F lrgReadyArgs ((C class) (x l g k f v h set)) #"x = lra_args l g k f v /\ lrgReady x C h -> h = f /\ (lrgHold C g k f /\ lrgWaits C v f)" opened)
		(theorem F lrgReadyArms ((C class) (x c e g k f v h set))
			#"x = lra_arms c e g k f v /\ lrgReady x C h -> (h = f /\ (lrgHold C g k f /\ paLT f u100)) /\ pr v ll_value e. C" opened)
		(theorem F lrgReadyName ((C class) (x a t g k f v h set))
			#"x = lra_name a t g k f v /\ lrgReady x C h -> (h = f /\ (lrgHold C g k f /\ paLT f u100)) /\ pr v ll_value e. C" opened)
		(theorem F lrgLower ((F class)) #"pNat F /\ paLT F u100 -> paLT F u200" (proof (by lia :cert ((0 1)))))
		# (NAME SETS STATEMENT PROOF): a theorem for each of the CLASSES, and NAMEAt for all of its sets
		(define (add-over classes)
			(λ (F item)
				((over-classes classes)
					(add-theorem F (car item) (append (map (λ (c) (list c 'class)) classes) (list (append (cadr item) '(set)))) (caddr item) (cadddr item)) item)))
		(define F
			(fold (add-over '(C)) F
				(list
					(list 'lrgDoReady '(t g k f) #"lrgHold C g k f /\ paLT f u200 -> lrgReady (lra_do t g k f) C f" opened)
					(list 'lrgArgsReady '(l g k f v) #"lrgHold C g k f /\ lrgWaits C v f -> lrgReady (lra_args l g k f v) C f" opened)
					(list 'lrgArmsReady '(c e g k f v) #"(lrgHold C g k f /\ paLT f u100) /\ pr v ll_value e. C -> lrgReady (lra_arms c e g k f v) C f" opened)
					(list 'lrgNameReady '(x t g k f v) #"(lrgHold C g k f /\ paLT f u100) /\ pr v ll_value e. C -> lrgReady (lra_name x t g k f v) C f" opened))))
		(define F
			(fold (add-over '()) F
				(list
					(list 'lrgDoWork '(t g k f) "mz = mz -> lrgWork (lra_do t g k f)" opened)
					(list 'lrgArgsWork '(l g k f v) "mz = mz -> lrgWork (lra_args l g k f v)" opened)
					(list 'lrgArmsWork '(c e g k f v) "mz = mz -> lrgWork (lra_arms c e g k f v)" opened)
					(list 'lrgNameWork '(x t g k f v) "mz = mz -> lrgWork (lra_name x t g k f v)" opened))))
		# the 4 ways that a task needs a value, the proof IS that the item is this one, and what makes it: ARMS, DO and NAME
		(define (ways told same arms do name)
			(let ((way (λ (is lemma . parts) `(mpbird (Lsyl ,@(same is)) (Lsyl (,(car lemma) ,@(map tset parts)) ,(cadr lemma))))))
				(open told
					(list '(b1 c1) (way (snd 'anr) arms 'b1 'c1 'g 'k 'f 'v))
					(list '(b1) (way (snd 'anr) do '(0 . b1) 'g 'k 'f))
					(list '(x1 b1) (way (snd 'anr) name 'x1 '(0 . b1) 'g 'k 'f 'v))
					(list '(e1 x1 d1) (way (snd (snd 'anr)) name 'x1 '(1 . d1) 'g 'k 'f 'v)))))
		(define F
			(fold (add-over '(C)) F
				(list
					(list 'lrgWithReady '(n t a g k f v x)
						#"lra_with n t a g k f v x /\ ((lrgHold C g k f /\ paLT f u100) /\ pr v ll_value e. C) -> lrgReady x C f"
						(let ((held (fst (snd 'anl))))
							(ways 'anl (λ (is) `(lrgReadyC (iand ,is (iand ,refl ,refl)))) `(lrgArmsReadyAt ,(snd 'anl))
								`(lrgDoReadyAt (iand ,(fst held) (Lsyl lrgLower (iand ,(fst (fst (fst held))) ,(snd held))))) `(lrgNameReadyAt ,(snd 'anl))))))))
		(theorem F lrgWithWork ((n t a g k f v x set)) "lra_with n t a g k f v x -> lrgWork x"
			(ways 'Lid (λ (is) `(lrgWorkC ,is)) `(lrgArmsWorkAt ,refl) `(lrgDoWorkAt ,refl) `(lrgNameWorkAt ,refl)))
	))
