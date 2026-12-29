(define-library (model yair link step)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(model yair link tac)
		(prefix (only (model yair link env) F) model/yair/link/env:))
	(export F V vars inj iands state-eq step-cases jump-case new-case is-new clash)
	(begin
		(define F (unit "model/yair/link/step"))
		(import-unit F model/yair/link/env:F)
		(def F yl_has ((P B class) (dummy x set)) wff #"E. x pr B x e. P")
		(def F yl_sub ((dummy x y a f i set)) class
			#"relationClass x y (E. a E. f E. i (x = yb_let a f y \/ x = yb_do f y \/ x = yb_branch a y i \/ x = yb_branch a i y))")
		(def F yl_body ((k set) (dummy j b set)) wff #"A. j A. b (io_chain k yl_sub j -> ~ (j = yl_out b \/ j = yl_wait b))")
		(def F yl_plain ((P class) (dummy b s k set)) wff #"A. b A. s A. k (pr b (pr s k) e. P -> yl_body k)")
		(def F yl_uses ((K G B class) (dummy x j a c r s d set)) wff
			#"E. x E. j K = yb_let x (yb_addr B) j \/ E. j K = yb_do (yb_addr B) j \/ E. a K = yb_jump B a \/ E. c E. a (K = yb_jumpInd c a /\ yb_at G c (yb_code (yb_types (yb_args G a))) B) \/ E. r E. s E. a E. c E. d K = yo_new r s B a c d \/ E. r E. s E. j E. a E. d K = yo_new r s j a B d")
		(def F yl_match ((A B M class) (dummy b s q p set)) wff
			#"A. b A. s A. q (yl_has B b -> pr b (pr s q) e. A -> E. p (pr b (pr s p) e. B /\ pr p (pr s q) e. M))")
		(def F yl_after ((K R class) (dummy h m g p set)) wff
			#"R = mz \/ E. h E. m E. g E. p ((R = yo_state h m g p /\ pr K p e. yl_sub) /\ yl_fun g)")
		(def F yl_ends ((K R O M class) (dummy h m g p q set)) wff
			#"O = R /\ yl_after K R \/ E. h E. m E. g E. p E. q ((R = yo_state h m g q /\ O = yo_state h m g p) /\ (yl_fun g /\ pr p (pr (yb_types g) q) e. M))")
		# what `yo_step` says of the state after with its event
		(def F local yoCase ((P H M G K E R class) (dummy x f j i v n c a b w set)) wff
			#"E. x E. f E. j E. v E. n E. i (yo_op P f H M G v i n E /\ (K = yb_let x f j /\ (~ v = mz /\ R = yo_state i n (yb_set G x v) j) \/ K = yb_do f j /\ (v = mz /\ R = yo_state i n G j))) \/ E. c E. w (K = linux_amd64_exit c /\ (yb_at G c (yb_bv u40) w /\ (E = linux_amd64_exitEvent w /\ R = mz))) \/ E = mz /\ (E. c E. i E. j (K = yb_branch c i j /\ (yb_at G c (yb_bv u1) u1 /\ R = yo_state H M G i \/ yb_at G c (yb_bv u1) mz /\ R = yo_state H M G j)) \/ E. a E. j ((yb_argsOk G a /\ R = yo_state H M (yb_args G a) j) /\ (E. b (K = yb_jump b a /\ yo_enters P b (yb_args G a) j) \/ E. c E. b (K = yb_jumpInd c a /\ (yb_at G c (yb_code (yb_types (yb_args G a))) b /\ yo_enters P b (yb_args G a) j)))) \/ yo_newStep P H M G K R)")
		(define F (congr-lemmas (own-congr F '((yb_args 2 #f) (yb_types 1 #f) (yb_code 1 #f))) '((yoCase 7 #t) (yl_fun 1 #t) (yl_after 2 #t) (yl_has 2 #t) (yl_uses 3 #t))))

		(define V 'xSetS)
		(define (vars n) (apply pS (map (λ (_) V) (iota 0 1 n))))
		(define (inj a b c d e) (list 'xInjD a b c d e))
		(define (iands . ps) (let ((r (reverse ps))) (fold (λ (q p) (list 'iand p q)) (car r) (cdr r))))
		(define (state-eq h m g k) (cong2 h (cong2 m (cong2 g k))))

		(theorem F yoStepE ((P T class) (h m g k set) (bound e r set) (ht #"xSet T"))
			#"pr (yo_state h m g k) T e. yo_step P -> E. e E. r (T = pr e r /\ yoCase P h m g k e r)"
			(named (uses2 '(s1 t1) `(!! xRelE s1 t1 ,(vars 4) ht) '(h1 m1 g1 k1 e1 r1)
				(let* ((s (inj V (vars 3) V (vars 3) `(mEqTrd (opsSym ,(fst (at 4 1))) ,(fst (fst (at 4 2)))))) (m (inj V (vars 2) V (vars 2) (snd s)))
						(g (inj V V V V (snd m))))
					(put-as 'e V (put-as 'r V
						`(iand (mEqTrd (opsSym ,(snd (at 4 1))) (mEqTrd ,(snd (fst (at 4 2))) (opsSym ,(cong2 (at 4 3) (at 4 4)))))
							(mpbird (Lsyl congr_yoCase ,(iands same (fst s) (fst m) (fst g) (snd g) (at 4 3) (at 4 4))) ,(snd (at 4 2))))))))))
		(theorem F yoStepI ((P class) (h m g k e r set)) #"yoCase P h m g k e r -> pr (yo_state h m g k) (pr e r) e. yo_step P"
			(named `(Lsyl (!! xRelI s1 t1 ,(vars 4) ,(vars 2))
				,(put-as 's1 (vars 4) (put-as 't1 (vars 2)
					`(iand (iand ,(at 2 1) ,(at 2 2))
						,(foldr (λ (x b) (put-as x V b))
							`(iand (iand ,(to (at 8 1) (state-eq (at 8 3) (at 8 4) (at 8 5) (at 8 6))) ,(to (at 8 2) (cong2 (at 8 7) (at 8 8))))
								(mpbird (Lsyl congr_yoCase ,(iands same (at 8 3) (at 8 4) (at 8 5) (at 8 6) (at 8 7) (at 8 8))) ,(up 8)))
							'(h1 m1 g1 k1 e1 r1))))))))

		# The cases of `yoCase` from P: each with what it adds to the context, JUMPS and NEW are eliminations
		(define (jump-case jump ind)
			(el-ex '(a1 j1) (el-and (el-or (el-ex '(b1) (leaf jump)) (el-ex '(c1 b1) (leaf ind))))))
		(define (new-case body) (el-ex '(r1 s1 j1 a1 c1 d1 y1 z1 k1 l1) (leaf body)))
		(define (step-cases p let do exit branch jumps new)
			(el p
				(el-or
					(el-ex '(x1 f1 j1 v1 n1 i1) (el-and (el-or (leaf let) (leaf do))))
					(el-ex '(c1 w1) (leaf exit))
					(el-and
						(el-or (el-ex '(c1 i1 j1) (leaf branch))
							jumps
							new)))))
		(define is-new (fst (fst (fst (fst 'anr)))))
		(define (clash i j p q) `(xTag ,(num i) ,(num j) ,(ne i j) ,p ,q))

		(theorem F pub yl_stepNone ((P class) (h m g k b t set) (Q wff))
			#"(k = yl_out b \/ k = yl_wait b) /\ pr (yo_state h m g k) t e. yo_step P -> Q"
			(named (uses '(e r) '(Lsyl (!! yoStepE e r xSetS) anr)
				(let ((none
							(λ (i)
								(let ((c (λ (d j p) (clash i j (at d 2) p))))
									(step-cases (snd (at 2 1)) (c 4 5 (fst 'anr)) (c 4 6 (fst 'anr)) (c 3 4 (fst 'anr)) (c 4 7 (fst 'anr))
										(jump-case (c 5 8 (fst 'anr)) (c 5 9 (fst 'anr))) (new-case (c 4 12 is-new)))))))
					(split (fst (up 1)) (none 13) (none 14))))))

		# A step has a body for each name it uses
		(theorem F yoHasC ((P B C class)) #"B = C -> yl_has P B -> yl_has P C" (named '(bi1d (Lsyl congr_yl_has (iand (La1i mEqId) Lid)))))
		(theorem F yoHasI ((P B X class) (hx #"xSet X")) #"pr B X e. P -> yl_has P B"
			(put-as 'x 'hx '(sylc xElL (Lsyl xEq2 (opsSym anr)) anl)))
		(theorem F yoTypesSetC ((G class) (hg #"xSet G")) #"xSet (yb_types G)"
			(named `(ax_mp tru ,(wits '((g hg) (t yl_typesSet)) `(Lsyl (!! iex t) (mEqTrd ,(at 2 2) (Lsyl ylc_yb_types ,(at 2 1))))))))
		(theorem F yoEntersHas ((P B G K class) (hg #"xSet G") (hk #"xSet K")) #"yo_enters P B G K -> yl_has P B" '(yoHasI (xSetP (yoTypesSetC hg) hk)))
		(theorem F ylAnd2 ((A B G Q wff) (h #"A -> G /\ B -> Q")) #"A /\ B -> G -> Q" '(exp @ sylc h (Lsyl anl anl) (iand anr (Lsyl anr anl))))
		(theorem F yoAddrHas ((P F H M G V H2 M2 E class) (b set)) #"F = yb_addr b /\ yo_op P F H M G V H2 M2 E -> yl_has P b"
			(let*
				((no (λ (t d) (leaf (clash 0 t (fst (up d)) (fst 'anr)))))
					# at depth 2, the rests of `yb_addr b` and of the other op of the tag 0
					(rest (λ (more) (snd (inj (num 0) (pS (num 1) V) (num 0) more (tr2 (fst (up 2)) (fst 'anr)))))))
				(named
					(el 'anr
						(el-or
							(el-and2
								(el-or
									(el-or
										(el-ex '(b1 s1 k1)
											(leaf `(Lmpd (Lsyl (yoHasI ,(vars 2)) ,(fst (snd 'anr)))
												(Lsyl yoHasC (opsSym ,(snd (inj (num 1) V (num 1) V (rest (pS (num 1) V)))))))))
										(no 11 2)
										(el-ex '(a1 x1)
											(el-and (el-or (no 10 3) (el-ex '(k1) (no 10 3)) (el-ex '(s1 b1) (no 10 3)) (el-ex '(c1 y1 z1) (no 10 3)))))
										(el-ex '(a1 s1 b1) (no 10 2)))
									(el-ex '(n1 x1) (leaf (clash 1 0 same (rest (pS (num 0) V V)))))
									(el-ex '(n1 z1)
										(el-and
											(el-or (el-ex '(a1 b1 w1 x1 y1) (el-and (apply el-or (map (λ (_) (no 1 4)) (iota 0 1 7)))))
												(el-ex '(a1 k1 w1 x1) (el-and (el-or (no 1 4) (no 1 4) (no 1 4) (no 1 4))))
											(el-ex '(a1 b1 w1 x1 y1) (el-and (apply el-or (map (λ (_) (no 1 4)) (iota 0 1 9)))))
											(el-ex '(a1 k1 w1 x1) (el-and (el-or (no 1 4) (no 1 4)))))))))
							(el-and2
								(el-ex '(a1 o1 k1 r1 b1 s1 d1)
									(el-and
										(el-or
											(el-and
												(el-or (no 10 4) (no 10 4) (el-ex '(i1 p1 x1) (el-and (el-or (no 10 5) (el-ex '(n1) (no 10 5)))))))
											(el-and (el-ex '(i1 p1 c1 x1) (el-and (el-or (no 10 5) (el-ex '(n1 e1) (no 10 5))))))))))
							(el-and2
								(el-or (el-and2 (el-ex '(a1 p1 k1 b1 x1) (el-and (el-or (no 2 4) (no 2 4) (no 2 4)))))
									(el-or
										(el-ex '(n1 c1 r1)
											(el-and (el-or (el-ex '(f1 a1 x1 p1) (el-and (el-or (el-or (no 4 4) (no 4 4)) (el-or (no 4 4) (el-ex '(k1 j1 y1) (el-and (no 4 5)))))))
												(no 4 3))))
										(el-ex '(f1 a1 n1 x1 p1 c1 r1) (el-and (el-or (no 16 3) (no 16 3))))))))))))

		(define addr-set (pS (num 0) (num 1) V))
		(theorem F yoIndTo ((g c a b c1 a1 b1 set))
			#"(yl_fun g /\ (c = c1 /\ a = a1)) /\ (yb_at g c (yb_code (yb_types (yb_args g a))) b /\ yb_at g c1 (yb_code (yb_types (yb_args g a1))) b1) -> b = b1"
			(named (let ((T `(xSetP ,(num 1) (yoTypesSetC yl_argsSet))))
				(snd (inj T V T V
					`(Lsyl (ylFunE xSetS (xSetP ,T xSetS) (xSetP ,T xSetS))
						(iand ,(fst 'anl)
							(iand ,(fst 'anr)
								(sylc xElL
									(opsSym ,(cong2 (fst (snd 'anl)) `(Lsyl xEq1 (Lsyl ylc_yb_code (Lsyl ylc_yb_types (Lsyl ylc_yb_args (iand (La1i mEqId) ,(snd (snd 'anl)))))))))
									,(snd 'anr))))))))))
		(theorem F yoNewArgsSet ((g a o set)) #"xSet (yo_newArgs g a o)" `(yl_setSet yl_argsSet ,(pS (num 1) (pS (num 2) (num 0)) (num 1) V)))
		(theorem F yoNewArgsSet0 ((g a set)) #"xSet (yo_newArgs g a mz)" `(yl_setSet yl_argsSet ,(pS (num 1) (pS (num 2) (num 0)) (num 1) (num 0))))
		(define has-types '(yoEntersHas yl_argsSet xSetS))
		(define new-types '(yoEntersHas yoNewArgsSet0 xSetS))
		# the rests of the bodies LP = <I, ..> and P = <I, ..> of sets by XS
		(define (rest i xs ys p q) (snd (inj (num i) xs (num i) ys (tr2 p q))))
		(define new-set (pS V V (vars 2) V V))
		(theorem F yoUses ((P class) (h m g k e r b set)) #"(yl_fun g /\ yl_uses k g b) /\ yoCase P h m g k e r -> yl_has P b"
			(let*
				((step
						# TAG with the equation LK of the context at 1, at depth 1 + D; HIT proves the goal in the case of that tag
						(λ (tag lk hit)
							(let ((c (λ (t d p) (if (= t tag) hit (clash tag t (lk (at (+ d 1) 1)) p)))))
								(step-cases (snd 'anl) (c 5 2 (fst 'anr)) (c 6 2 (fst 'anr)) (c 4 1 (fst 'anr)) (c 7 2 (fst 'anr))
									(jump-case (c 8 3 (fst 'anr)) (c 9 3 (fst 'anr))) (new-case (c 12 2 is-new))))))
					(op (λ (eq) `(Lsyl yoAddrHas (iand (opsSym ,eq) ,(at 3 2)))))
					(to-b (λ (has eq p) `(Lmpd (Lsyl ,has ,p) (Lsyl yoHasC (opsSym ,eq)))))
					(new (λ (d) (rest 12 new-set new-set (at d 1) is-new)))
					(targets (λ (d) (snd (inj V (pS V (vars 2) V V) V (pS V (vars 2) V V) (new d)))))
					(pairs (λ (d) (inj (vars 2) (vars 2) (vars 2) (vars 2) (snd (inj V (pS (vars 2) V V) V (pS (vars 2) V V) (targets d)))))))
				(named
					(el (snd (fst 'Lid))
						(el-or
							(el-ex '(x2 j2)
								(leaf (step 5 (λ (p) p)
									(op (fst (inj addr-set V V V (snd (inj V (pS addr-set V) V (vars 2) (rest 5 (pS V addr-set V) (vars 3) (at 3 1) (fst 'anr))))))))))
							(el-ex '(j2) (leaf (step 6 (λ (p) p) (op (fst (inj addr-set V V V (rest 6 (pS addr-set V) (vars 2) (at 3 1) (fst 'anr))))))))
							(el-ex '(a2)
								(leaf (step 8 (λ (p) p) (to-b has-types (fst (inj V V V V (rest 8 (vars 2) (vars 2) (at 4 1) (fst 'anr)))) (snd 'anr)))))
							(el-ex '(c2 a2)
								(leaf (step 9 fst
									(let ((e (inj V V V V (rest 9 (vars 2) (vars 2) (fst (at 4 1)) (fst 'anr)))))
										(to-b has-types
											`(Lsyl yoIndTo (iand (iand ,(fst (fst (up 4))) ,e) (iand ,(snd (at 4 1)) ,(fst (snd 'anr)))))
											(snd (snd 'anr)))))))
							(el-ex '(r2 s2 a2 c2 d2)
								(leaf (step 12 (λ (p) p) (to-b new-types (fst (inj V V V V (fst (pairs 3)))) (snd (snd (fst (fst 'anr))))))))
							(el-ex '(r2 s2 j2 a2 d2)
								(leaf (step 12 (λ (p) p) (to-b has-types (fst (inj V V V V (snd (pairs 3)))) (snd (snd (fst 'anr))))))))))))
		(theorem F pub yl_stepUses ((P class) (h m g k b t set)) #"(yl_fun g /\ yl_uses k g b) /\ pr (yo_state h m g k) t e. yo_step P -> yl_has P b"
			(uses '(e r) '(Lsyl (!! yoStepE e r xSetS) anr) `(Lsyl yoUses (iand ,(fst (up 1)) ,(snd 'anr)))))))
