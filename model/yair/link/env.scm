# The proofs of the 2 first are those of `abp_sjSetArgs` and `abp_sjSetTypes` of backend/amd64-bootstrap/proof/sitejump.scm
(define-library (model yair link env)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(prefix (only (model yair link open) F) model/yair/link/open:))
	(export F)
	(begin
		(define F (unit "model/yair/link/env"))
		(import-unit F model/yair/link/open:F)
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		(define (hh d i) (if (= i 1) (up d) (at d (- i 1))))
		# CTX -> Q from PATH of CTX -> E. VS M and K of CTX /\ M -> Q, VS not in CTX or Q
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))
		# CTX -> Q from PATH of CTX -> E. VS M and K of CTX /\ M -> Q, VS not in CTX or Q
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))
		# a member of a member of `q` is in `U`
		(theorem F ylvUnAt ((q U w p set) (bound y z set))
			#"A. y (E. z (y es. z /\ z es. q) -> y es. U) -> w es. p -> p es. q -> w es. U"
			'(!! get y @ exp @ exp @ exp @ sylc memberFlip (Lsyl eqcom an3l) @ Lmpd
				(Lsyl (!! put z @ exp @ iand (sylc memberFrom anl anrl) (sylc memberFlip anl anrr))
					(iand (sylc memberFlip an3l anlr) anr)) anllr))
		# the components of a pair in `q` are 2 levels on
		(theorem F ylvIn ((t a p q U V set) (bound y z set))
			#"zOp t a p -> A. y (E. z (y es. z /\ z es. q) -> y es. U) -> A. y (E. z (y es. z /\ z es. U) -> y es. V) -> p es. q -> t es. V /\ a es. V"
			'(!! eex s2 @ !! eex w2 @ exp @ exp @ exp @ iand
				(Lmpd (Lmpd anr (Lmpd (Lsyl upLeft (Lsyl anr an3l)) (Lsyl ylvUnAt anllr)))
					(Lmpd (Lsyl upLeft (Lsyl anll an3l)) (Lsyl ylvUnAt anlr)))
				(Lmpd (Lmpd anr (Lmpd (Lsyl upRight (Lsyl anr an3l)) (Lsyl ylvUnAt anllr)))
					(Lmpd (Lsyl upRight (Lsyl anlr an3l)) (Lsyl ylvUnAt anlr)))))
		# a member of a set is in a pair of it
		(theorem F ylvPrIn ((a i x set) (bound y set)) #"pr i x e. a -> E. y (zOp i x y /\ y es. a)"
			'(Lsyl (!! eximi y (iand (Lsyl (bi2i xOp) anl) (Lsyl (bi1i mMember) anr))) (bi1i (!! df_clel y))))
		# the pair of a pair in a set, and the pair of it with a name
		(theorem F ylvPrIn2 ((h i t x set) (bound w y set))
			#"pr i (pr t x) e. h -> E. w E. y (zOp t x w /\ (zOp i w y /\ y es. h))"
			(let ((eq `(Lsyl xEq2 (opsSym (Lsyl (bi1i xOp) anr)))))
				`(Lmpd (La1i (! orderedPairExists t x w)) @ !! eximd w @ exp @
					Lsyl (!! alanex y) (iand (Lsyl (!! ax_5 y) anr) (Lsyl (!! ylvPrIn y) (sylc xElL ,eq anl))))))
		(theorem F ylvArgsBit ((t a g set) (bound i v x set))
			#"t ec. yb_args g a -> E. i E. v E. x (zOp i v t /\ (pr i x e. a /\ pr x v e. g))"
			'(Lsyl (!! eximi i (!! eximi v (Lsyl (!! alanex x) (iand (Lsyl (!! ax_5 x) anl) anr)))) (bi1i (!! relationBit i v))))
		(theorem F ylvTypesBit ((t h set) (bound i tt x set))
			#"t ec. yb_types h -> E. i E. tt E. x (zOp i tt t /\ pr i (pr tt x) e. h)"
			'(Lsyl (!! eximi i (!! eximi tt (Lsyl (!! alanex x) (iand (Lsyl (!! ax_5 x) anl) anr)))) (bi1i (!! relationBit i tt))))
		# the pairs of the arguments are in the 2nd power set of the 3rd union of `{a, g}`
		(theorem F ylvArgsIn ((a g T X1 X2 X3 P1 P2 set) (bound t y w set))
			#"upair a g T -> A. y (E. w (y es. w /\ w es. T) -> y es. X1) -> A. y (E. w (y es. w /\ w es. X1) -> y es. X2) -> A. y (E. w (y es. w /\ w es. X2) -> y es. X3) -> iPowerBound X3 P1 -> iPowerBound P1 P2 -> A. t (t ec. yb_args g a -> t es. P2)"
			(let* ((h (λ (i) (hh 9 i)))
					(un `(Lsyl (!! ylvUnAt y w) ,(h 2)))
					(y1x1 `(Lmpd (Lsyl upLeft ,(h 1)) (Lmpd ,(snd (h 9)) ,un)))
					(y2x1 `(Lmpd (Lsyl upRight ,(h 1)) (Lmpd ,(snd (h 10)) ,un)))
					(in (λ (z yx) `(Lmpd ,yx (Lmpd ,(h 4) (Lmpd ,(h 3) (Lsyl (!! ylvIn y w) ,z))))))
					(left (in (fst (h 9)) y1x1))
					(right (in (fst (h 10)) y2x1))
					(k3 `(Lmpd ,(fst (h 8)) (bsOp ,(h 5) ,(h 6) ,(fst left) ,(snd right))))
					(k2 (drop `(Lsyl (!! ylvPrIn y2) ,(snd (snd (hh 8 8)))) '(y2) k3))
					(k1 (drop `(Lsyl (!! ylvPrIn y1) ,(fst (snd (hh 7 8)))) '(y1) k2)))
				(exps 5 `(!! iald t @ exp ,(drop `(Lsyl (!! ylvArgsBit i v x) ,(hh 6 7)) '(i v x) k1)))))
		# the types of the names are in the 2nd power set of a union of the 2nd and the 4th union of the arguments
		(theorem F ylvTypesIn ((h T2 X1 X2 X3 X4 S P1 P2 set) (bound t y z set))
			#"A. y (E. z (y es. z /\ z es. h) -> y es. X1) -> A. y (E. z (y es. z /\ z es. X1) -> y es. X2) -> A. y (E. z (y es. z /\ z es. X2) -> y es. X3) -> A. y (E. z (y es. z /\ z es. X3) -> y es. X4) -> upair X2 X4 T2 -> A. y (E. z (y es. z /\ z es. T2) -> y es. S) -> iPowerBound S P1 -> iPowerBound P1 P2 -> A. t (t ec. yb_types h -> t es. P2)"
			(let* ((k (λ (i) (hh 10 i)))
					(zz (snd (k 11)))
					(in (λ (z pq unU unq) `(Lmpd ,pq (Lmpd ,unU (Lmpd ,unq (Lsyl (!! ylvIn y z) ,z))))))
					(in1 (in (fst zz) (snd zz) (k 2) (k 1)))
					(in2 (in (fst (k 11)) (snd in1) (k 4) (k 3)))
					(un (λ (lr hi) `(Lmpd (Lsyl ,lr ,(k 5)) (Lmpd ,hi (Lsyl (!! ylvUnAt y z) ,(k 6))))))
					(k2 `(Lmpd ,(fst (k 10)) (bsOp ,(k 7) ,(k 8) ,(un 'upLeft (fst in1)) ,(un 'upRight (fst in2)))))
					(k1 (drop `(Lsyl (!! ylvPrIn2 w y2) ,(snd (hh 9 10))) '(w y2) k2)))
				(exps 7 `(!! iald t @ exp ,(drop `(Lsyl (!! ylvTypesBit i tt x) ,(hh 8 9)) '(i tt x) k1)))))
		(define (app h . hs) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(Lsyl ,h ,(car hs)) (cdr hs)))
		(theorem F pub yl_argsSet ((g a set)) #"xSet (yb_args g a)"
			`(ax_mp tru @ !! opsUse T (La1i (! pairExists a g T)) @ !! opsUse X1 (La1i (! ax_un X1 y w T)) @
				!! opsUse X2 (La1i (! ax_un X2 y w X1)) @ !! opsUse X3 (La1i (! ax_un X3 y w X2)) @
				!! opsUse P1 (La1i (! powerBound X3 P1)) @ !! opsUse P2 (La1i (! powerBound P1 P2)) @
				Lsyl (!! bsSep s t) ,(apply app (cons `(!! ylvArgsIn t y w) (map (λ (i) (at 6 i)) '(1 2 3 4 5 6))))))
		(theorem F pub yl_typesSet ((h set)) #"xSet (yb_types h)"
			`(ax_mp tru @ !! opsUse X1 (La1i (! ax_un X1 y z h)) @ !! opsUse X2 (La1i (! ax_un X2 y z X1)) @
				!! opsUse X3 (La1i (! ax_un X3 y z X2)) @ !! opsUse X4 (La1i (! ax_un X4 y z X3)) @
				!! opsUse T2 (La1i (! pairExists X2 X4 T2)) @ !! opsUse S (La1i (! ax_un S y z T2)) @
				!! opsUse P1 (La1i (! powerBound S P1)) @ !! opsUse P2 (La1i (! powerBound P1 P2)) @
				Lsyl (!! bsSep s t) ,(apply app (cons `(!! ylvTypesIn t y z) (map (λ (i) (at 8 i)) '(1 2 3 4 5 6 7 8))))))
		# as `abp_setSet` of backend/amd64-bootstrap/proof/bottom.scm
		(theorem F pub yl_setSet ((G A V class) (hg #"xSet G") (hp #"xSet (pr A V)")) #"xSet (yb_set G A V)"
			(let ((tp '(Lsyl (bi1i xOp) (Lsyl anl (Lsyl anr anl)))))
				`(ax_mp tru @ !! opsUse g (La1i hg) @ !! opsUse k (La1i hp) @ !! opsUse q (La1i (!! insertExists q)) @
					Lsyl (!! bsSep s t) @ !! iald t @ exp @ mpbird (Lsyl (! insertAt g k q t) ,(at 4 3)) @
					Lmpd (Lsyl (bi1i (!! relationBit a b)) ,(at 4 4)) @ Lcom12 @ !! eex a @ !! eex b @ Lcom12 @ exp @ Lmpd (Lsyl anr anr) @ eord
					(exp @ orrd @ Lsyl (bi1i mSetEq) @ mEqTrd ,tp @ mEqTrd (sylc xPairEq (Lsyl anl anr) (Lsyl anr anr)) (opsSym ,(at 6 2)))
					(exp @ orld @ Lsyl (bi1i mMember) @ Lsyl (!! eex x @ mpbid (Lsyl xClel @ Lsyl (bi1i mSetEq) anl) anr) @
						Lsyl (bi1i (!! df_clel x)) @ sylc xElL (opsSym ,tp) @ sylc xElR (opsSym ,(at 6 1)) (Lsyl anr anr)))))

		(theorem F ylFunAt ((G class) (bound i x y set)) #"yl_fun G <-> A. i A. x A. y (pr i x e. G -> pr i y e. G -> x = y)" '(ibii Lid Lid))
		(theorem F ylFunS ((G class) (a b c set)) #"yl_fun G -> pr a b e. G -> pr a c e. G -> b = c"
			(let ((e (λ (p) `(Lsyl ylElL (Lsyl ,p (bi2i mSetEq))))))
				`(Lsyl (!! get y (bi1d (imeq2d (imeqd ,(e 'xEq2) (Lsyl Teqeq2 (bi2i mSetEq))))))
					(Lsyl (!! get x (bi1d (!! aleqd y (imeqd ,(e 'xEq2) (imeq2d (Lsyl Teqeq1 (bi2i mSetEq)))))))
						(Lsyl (!! get i (bi1d (!! aleqd x @ !! aleqd y (imeqd ,(e 'xEq1) (imeq1d ,(e 'xEq1)))))) (bi1i (!! ylFunAt i x y)))))))
		(theorem F ylFunE ((G A X Y class) (ha #"xSet A") (hx #"xSet X") (hy #"xSet Y"))
			#"yl_fun G /\ (pr A X e. G /\ pr A Y e. G) -> X = Y"
			(wits '((i ha) (x hx) (y hy))
				(let ((in (λ (v p) `(sylc xElL ,(cong2 `(opsSym ,(at 3 1)) `(opsSym ,(at 3 v))) ,p))))
					`(mEqTrd (opsSym ,(at 3 2)) @ mEqTrd
						(Lmpd ,(in 3 (snd (snd (up 3)))) @ Lmpd ,(in 2 (fst (snd (up 3)))) @ Lsyl ylFunS ,(fst (up 3))) ,(at 3 3)))))
		(theorem F ylSetE ((G A V I X class) (hi #"xSet I") (hx #"xSet X")) #"pr I X e. yb_set G A V -> I = A /\ X = V \/ ~ I = A /\ pr I X e. G"
			(uses '(a v) '(!! xRelE a v hi hx)
				`(mpbid (oreqd (aneqd (Lsyl Teqeq1 ,(fst (fst 'anr))) (Lsyl Teqeq1 ,(snd (fst 'anr))))
						(aneqd (noteqd (Lsyl Teqeq1 ,(fst (fst 'anr)))) (Lsyl ylElL ,(cong2 (fst (fst 'anr)) (snd (fst 'anr))))))
					,(snd 'anr))))
		(theorem F ylSetI ((G A V I X class) (hi #"xSet I") (hx #"xSet X")) #"I = A /\ X = V \/ ~ I = A /\ pr I X e. G -> pr I X e. yb_set G A V"
			`(Lsyl (!! xRelI a v hi hx)
				,(put-as 'a 'hi (put-as 'v 'hx
					`(iand (iand ,(at 2 1) ,(at 2 2))
						(mpbird (oreqd (aneqd (Lsyl Teqeq1 ,(at 2 1)) (Lsyl Teqeq1 ,(at 2 2)))
								(aneqd (noteqd (Lsyl Teqeq1 ,(at 2 1))) (Lsyl ylElL ,(cong2 (at 2 1) (at 2 2)))))
							,(up 2)))))))
		(theorem F pub yl_funSet ((G A V class)) #"yl_fun G -> yl_fun (yb_set G A V)"
			`(Lsyl (bi2i (!! ylFunAt i x y)) @ !! iald i @ !! iald x @ !! iald y @ exp @ exp
				,(let ((no (λ (p q) `(sylc absurd ,p ,q))))
					(split `(Lsyl (ylSetE xSetS xSetS) ,(at 2 1))
						(split `(Lsyl (ylSetE xSetS xSetS) ,(at 3 2)) (to (snd (at 4 3)) (snd 'anr)) (no (fst 'anr) (fst (at 4 3))))
						(split `(Lsyl (ylSetE xSetS xSetS) ,(at 3 2)) (no (fst (at 4 3)) (fst 'anr))
							`(Lmpd ,(snd 'anr) (Lmpd ,(snd (at 4 3)) (Lsyl ylFunS ,(up 4)))))))))
		(theorem F ylArgsE ((g a i v set) (bound x set)) #"pr i v e. yb_args g a -> E. x (pr i x e. a /\ pr x v e. g)"
			(uses2 '(j w) '(!! xRelE j w xSetS xSetS) '(y)
				(put-as 'x 'xSetS
					`(iand (sylc xElL ,(cong2 (fst (at 3 1)) '(opsSym anr)) ,(fst (at 3 2)))
						(sylc xElL ,(cong2 '(opsSym anr) (snd (at 3 1))) ,(snd (at 3 2)))))))
		(theorem F ylOkS ((g a i b c set)) #"yb_argsOk g a -> pr i b e. a -> pr i c e. a -> b = c"
			(with-dummies (i1 x1 y1 v1) '(Lsyl (Lsyl ylFunS Lid) anr)))
		(theorem F pub yl_funArgs ((g a set)) #"yl_fun g -> yb_argsOk g a -> yl_fun (yb_args g a)"
			`(exp @ Lsyl (bi2i (!! ylFunAt i x y)) @ !! iald i @ !! iald x @ !! iald y @ exp @ exp
				,(uses '(b) `(Lsyl (!! ylArgsE b) ,(at 2 1))
					(uses '(c) `(Lsyl (!! ylArgsE c) ,(at 3 2))
						`(Lmpd ,(snd 'anr) @ Lmpd
							(sylc xElL (Lsyl xEq1 (Lmpd ,(fst 'anr) @ Lmpd ,(fst (at 2 1)) @ Lsyl ylOkS ,(snd (up 4)))) ,(snd (at 2 1)))
							(Lsyl ylFunS ,(fst (up 4))))))))
		(theorem F ylTypesIn ((G A O P class) (i t set) (bound x y set) (ho #"xSet O") (hp #"xSet P"))
			#"E. x yb_at (yo_newArgs G A O) i t x -> E. y yb_at (yo_newArgs G A P) i t y"
			(let ((PV '(xSetP xSetS xSetS)) (N1 (num 1)))
				`(!! eex x
					,(split `(ylSetE xSetS ,PV)
						(put-as 'y `(xSetP ,N1 hp)
							`(Lsyl (ylSetI xSetS ,PV) (orld (iand ,(fst (at 2 1))
								,(cong2 (fst `(xInjD xSetS xSetS (xSetP ,(num 2) ,(num 0)) (xSetP ,N1 ho) ,(snd (at 2 1)))) 'anr)))))
						(put-as 'y 'xSetS
							`(Lsyl (ylSetI xSetS ,PV) (orrd (iand ,(fst (at 2 1)) (sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) ,(snd (at 2 1)))))))))))
		(theorem F pub yl_typesNew ((G A O P class) (ho #"xSet O") (hp #"xSet P")) #"yb_types (yo_newArgs G A O) = yb_types (yo_newArgs G A P)"
			'(ax_mp tru @ !! mAbsCond p @ !! exeqd i @ !! exeqd t @ aneq2d @ La1i @ ibii (!! ylTypesIn x y ho hp) (!! ylTypesIn y x hp ho)))))
