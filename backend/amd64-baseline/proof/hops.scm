# The 2 jumps of the bottom: their steps read back, and the environment and the types after them are sets
(define-library (backend amd64-baseline proof hops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up fst snd num)
		(prefix (only (backend amd64-bootstrap proof sim det) F) backend/amd64-bootstrap/proof/sim/det:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/hops"))
		(import-unit F backend/amd64-bootstrap/proof/sim/det:F)
		# part I of a context of D + 1 parts, from 1
		(define (hh d i) (if (= i 1) (up d) (at d (- i 1))))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		(define (app h . hs) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(Lsyl ,h ,(car hs)) (cdr hs)))
		# CTX -> Q from PATH of CTX -> E. VS M and K of CTX /\ M -> Q, VS not in CTX or Q
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))

		# -- The environment of the arguments is a set

		# a member of a member of `q` is in `U`
		(theorem F abj_memIn ((q U w p set) (bound y z set))
			#"A. y (E. z (y es. z /\ z es. q) -> y es. U) -> w es. p -> p es. q -> w es. U"
			'(!! get y @ exp @ exp @ exp @ sylc memberFlip (Lsyl eqcom an3l) @ Lmpd
				(Lsyl (!! put z @ exp @ iand (sylc memberFrom anl anrl) (sylc memberFlip anl anrr))
					(iand (sylc memberFlip an3l anlr) anr)) anllr))
		# the components of a pair in `q` are 2 levels on
		(theorem F abj_partsIn ((t a p q U V set) (bound y z set))
			#"zOp t a p -> A. y (E. z (y es. z /\ z es. q) -> y es. U) -> A. y (E. z (y es. z /\ z es. U) -> y es. V) -> p es. q -> t es. V /\ a es. V"
			'(!! eex s2 @ !! eex w2 @ exp @ exp @ exp @ iand
				(Lmpd (Lmpd anr (Lmpd (Lsyl upLeft (Lsyl anr an3l)) (Lsyl abj_memIn anllr)))
					(Lmpd (Lsyl upLeft (Lsyl anll an3l)) (Lsyl abj_memIn anlr)))
				(Lmpd (Lmpd anr (Lmpd (Lsyl upRight (Lsyl anr an3l)) (Lsyl abj_memIn anllr)))
					(Lmpd (Lsyl upRight (Lsyl anlr an3l)) (Lsyl abj_memIn anlr)))))
		# the pair of a member, and the pair of a pair in it
		(theorem F abj_pairIn ((a i x set) (bound y set)) #"pr i x e. a -> E. y (zOp i x y /\ y es. a)"
			'(Lsyl (!! eximi y (iand (Lsyl (bi2i xOp) anl) (Lsyl (bi1i mMember) anr))) (bi1i (!! df_clel y))))
		(theorem F abj_pairIn2 ((h i t x set) (bound w y set))
			#"pr i (pr t x) e. h -> E. w E. y (zOp t x w /\ (zOp i w y /\ y es. h))"
			(let ((eq `(Lsyl xEq2 (opsSym (Lsyl (bi1i xOp) anr)))))
				`(Lmpd (La1i (! orderedPairExists t x w)) @ !! eximd w @ exp @
					Lsyl (!! alanex y) (iand (Lsyl (!! ax_5 y) anr) (Lsyl (!! abj_pairIn y) (sylc xElL ,eq anl))))))
		(theorem F abj_argsBit ((t a g set) (bound i v x set))
			#"t ec. yb_args g a -> E. i E. v E. x (zOp i v t /\ (pr i x e. a /\ pr x v e. g))"
			'(Lsyl (!! eximi i (!! eximi v (Lsyl (!! alanex x) (iand (Lsyl (!! ax_5 x) anl) anr)))) (bi1i (!! relationBit i v))))
		# the pairs of the arguments are in the 2nd power set of the 3rd union of `{a, g}`
		(theorem F abj_argsIn ((a g T X1 X2 X3 P1 P2 set) (bound t y w set))
			#"upair a g T -> A. y (E. w (y es. w /\ w es. T) -> y es. X1) -> A. y (E. w (y es. w /\ w es. X1) -> y es. X2) -> A. y (E. w (y es. w /\ w es. X2) -> y es. X3) -> iPowerBound X3 P1 -> iPowerBound P1 P2 -> A. t (t ec. yb_args g a -> t es. P2)"
			(let* ((h (λ (i) (hh 9 i)))
					(un `(Lsyl (!! abj_memIn y w) ,(h 2)))
					(y1x1 `(Lmpd (Lsyl upLeft ,(h 1)) (Lmpd ,(snd (h 9)) ,un)))
					(y2x1 `(Lmpd (Lsyl upRight ,(h 1)) (Lmpd ,(snd (h 10)) ,un)))
					(in (λ (z yx) `(Lmpd ,yx (Lmpd ,(h 4) (Lmpd ,(h 3) (Lsyl (!! abj_partsIn y w) ,z))))))
					(left (in (fst (h 9)) y1x1))
					(right (in (fst (h 10)) y2x1))
					(k3 `(Lmpd ,(fst (h 8)) (bsOp ,(h 5) ,(h 6) ,(fst left) ,(snd right))))
					(k2 (drop `(Lsyl (!! abj_pairIn y2) ,(snd (snd (hh 8 8)))) '(y2) k3))
					(k1 (drop `(Lsyl (!! abj_pairIn y1) ,(fst (snd (hh 7 8)))) '(y1) k2)))
				(exps 5 `(!! iald t @ exp ,(drop `(Lsyl (!! abj_argsBit i v x) ,(hh 6 7)) '(i v x) k1)))))
		(theorem F pub abj_argsSet ((a g set)) #"xSet (yb_args g a)"
			`(ax_mp tru @ !! opsUse T (La1i (! pairExists a g T)) @ !! opsUse X1 (La1i (! ax_un X1 y w T)) @
				!! opsUse X2 (La1i (! ax_un X2 y w X1)) @ !! opsUse X3 (La1i (! ax_un X3 y w X2)) @
				!! opsUse P1 (La1i (! powerBound X3 P1)) @ !! opsUse P2 (La1i (! powerBound P1 P2)) @
				Lsyl (!! bsSep s t) ,(apply app (cons `(!! abj_argsIn t y w) (map (λ (i) (at 6 i)) '(1 2 3 4 5 6))))))

		# -- The types of an environment are a set

		(theorem F abj_typesBit ((t h set) (bound i tt x set))
			#"t ec. yb_types h -> E. i E. tt E. x (zOp i tt t /\ pr i (pr tt x) e. h)"
			'(Lsyl (!! eximi i (!! eximi tt (Lsyl (!! alanex x) (iand (Lsyl (!! ax_5 x) anl) anr)))) (bi1i (!! relationBit i tt))))
		# they are in the 2nd power set of a union of the 2nd and the 4th union of the environment
		(theorem F abj_typesIn ((h T2 X1 X2 X3 X4 S P1 P2 set) (bound t y z set))
			#"A. y (E. z (y es. z /\ z es. h) -> y es. X1) -> A. y (E. z (y es. z /\ z es. X1) -> y es. X2) -> A. y (E. z (y es. z /\ z es. X2) -> y es. X3) -> A. y (E. z (y es. z /\ z es. X3) -> y es. X4) -> upair X2 X4 T2 -> A. y (E. z (y es. z /\ z es. T2) -> y es. S) -> iPowerBound S P1 -> iPowerBound P1 P2 -> A. t (t ec. yb_types h -> t es. P2)"
			(let* ((k (λ (i) (hh 10 i)))
					(zz (snd (k 11)))
					(in (λ (z pq unU unq) `(Lmpd ,pq (Lmpd ,unU (Lmpd ,unq (Lsyl (!! abj_partsIn y z) ,z))))))
					(in1 (in (fst zz) (snd zz) (k 2) (k 1)))
					(in2 (in (fst (k 11)) (snd in1) (k 4) (k 3)))
					(un (λ (lr hi) `(Lmpd (Lsyl ,lr ,(k 5)) (Lmpd ,hi (Lsyl (!! abj_memIn y z) ,(k 6))))))
					(k2 `(Lmpd ,(fst (k 10)) (bsOp ,(k 7) ,(k 8) ,(un 'upLeft (fst in1)) ,(un 'upRight (fst in2)))))
					(k1 (drop `(Lsyl (!! abj_pairIn2 w y2) ,(snd (hh 9 10))) '(w y2) k2)))
				(exps 7 `(!! iald t @ exp ,(drop `(Lsyl (!! abj_typesBit i tt x) ,(hh 8 9)) '(i tt x) k1)))))
		(theorem F abj_typesOf ((h set)) #"xSet (yb_types h)"
			`(ax_mp tru @ !! opsUse X1 (La1i (! ax_un X1 y z h)) @ !! opsUse X2 (La1i (! ax_un X2 y z X1)) @
				!! opsUse X3 (La1i (! ax_un X3 y z X2)) @ !! opsUse X4 (La1i (! ax_un X4 y z X3)) @
				!! opsUse T2 (La1i (! pairExists X2 X4 T2)) @ !! opsUse S (La1i (! ax_un S y z T2)) @
				!! opsUse P1 (La1i (! powerBound S P1)) @ !! opsUse P2 (La1i (! powerBound P1 P2)) @
				Lsyl (!! bsSep s t) ,(apply app (cons `(!! abj_typesIn t y z) (map (λ (i) (at 8 i)) '(1 2 3 4 5 6 7 8))))))
		(theorem F abj_typesCg ((A B class)) #"A = B -> (xSet (yb_types A) <-> xSet (yb_types B))" '(:steps (by congr)))
		(theorem F pub abj_typesSet ((G class)) #"xSet G -> xSet (yb_types G)"
			'(!! opsUse s Lid (mpbid (Lsyl abj_typesCg anr) (La1i abj_typesOf))))

		# -- The steps of the 2 jumps

		(theorem F abj_hopCg ((M G K J T S class)) #"K = J -> (pr (yb_state M G K) T e. S <-> pr (yb_state M G J) T e. S)" '(:steps (by congr)))
		(theorem F abj_hopPairCg ((A B C D class)) #"A = B /\ C = D -> pr A C = pr B D" '(:steps (by congr)))
		# from the parts of the step, `e` and `r`, and those that LEM gives
		(define (hop lem names)
			(let ((next (snd (fst (snd 'anr)))) (ok (fst (fst (snd 'anr)))))
				`(Lmpd (Lsyl (!! abpD_stepE e r) anr) (!! opsElim e (!! opsElim r (exp
					(Lmpd (Lsyl ,lem (iand ,(fst 'anl) ,(snd 'anr)))
						,(foldr (λ (x k) `(!! eximd ,x ,k))
							`(exp (iand (mEqTrd ,(fst (snd 'anl)) (Lsyl abj_hopPairCg (iand ,(fst 'anr) ,next))) (iand ,ok ,(snd (snd 'anr)))))
							names))))))))
		(define (at-set tag lem) `(!! opsUse k (La1i (xSetP ,(num tag) (xSetP xSetS xSetS)))(Lsyl ,lem (iand anr (mpbird (Lsyl abj_hopCg anr) anl)))))
		(theorem F abj_hopTo ((P L class) (m g k b a t set) (bound j set))
			#"k = yb_jump b a /\ pr (yb_state m g k) t e. yb_step P L -> E. j (t = pr mz (yb_state m (yb_args g a) j) /\ (yb_argsOk g a /\ pr b (pr (yb_types (yb_args g a)) j) e. P))"
			(hop '(!! abpD_jumpE j) '(j)))
		(theorem F pub abj_stepJump ((P L class) (m g b a t set) (bound j set))
			#"pr (yb_state m g (yb_jump b a)) t e. yb_step P L -> E. j (t = pr mz (yb_state m (yb_args g a) j) /\ (yb_argsOk g a /\ pr b (pr (yb_types (yb_args g a)) j) e. P))"
			(at-set 8 '(!! abj_hopTo j)))
		(theorem F abj_hopInd ((P L class) (m g k c a t set) (bound j w set))
			#"k = yb_jumpInd c a /\ pr (yb_state m g k) t e. yb_step P L -> E. j E. w (t = pr mz (yb_state m (yb_args g a) j) /\ (yb_argsOk g a /\ (yb_at g c (yb_code (yb_types (yb_args g a))) w /\ yb_blockAt P L (yb_types (yb_args g a)) w j)))"
			(hop '(!! abpD_jumpIndE j w) '(j w)))
		(theorem F pub abj_stepJumpInd ((P L class) (m g c a t set) (bound j w set))
			#"pr (yb_state m g (yb_jumpInd c a)) t e. yb_step P L -> E. j E. w (t = pr mz (yb_state m (yb_args g a) j) /\ (yb_argsOk g a /\ (yb_at g c (yb_code (yb_types (yb_args g a))) w /\ yb_blockAt P L (yb_types (yb_args g a)) w j)))"
			(at-set 9 '(!! abj_hopInd j w)))
))
