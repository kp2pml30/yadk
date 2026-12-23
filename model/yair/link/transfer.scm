(define-library (model yair link transfer)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(model yair link tac)
		(only (model yair link step) V vars inj iands state-eq step-cases jump-case new-case is-new clash)
		(prefix (only (model yair link step) F) model/yair/link/step:))
	(export F)
	(begin
		(define F (unit "model/yair/link/transfer"))
		(import-unit F model/yair/link/step:F)
		(define F (congr-lemmas F '((yo_makes 5 #t) (yo_newArgs 3 #f))))

		# A step of `A` from what `B` has too is one of `B`
		(theorem F yoAllUses ((B class) (k g c set) (bound b set)) #"A. b (yl_uses k g b -> yl_has B b) -> yl_uses k g c -> yl_has B c"
			(named '(!! get b (bi1d (imeqd (Lsyl congr_yl_uses (iand (La1i mEqId) (iand (La1i mEqId) (bi2i mSetEq))))
				(Lsyl congr_yl_has (iand (La1i mEqId) (bi2i mSetEq))))))))
		(theorem F yoAllAddr ((B F class) (c set) (bound b set)) #"A. b (F = yb_addr b -> yl_has B b) -> F = yb_addr c -> yl_has B c"
			(named '(!! get b (bi1d (imeqd (Lsyl Teqeq2 (Lsyl xEq2 (Lsyl xEq2 (bi2i mSetEq))))
				(Lsyl congr_yl_has (iand (La1i mEqId) (bi2i mSetEq))))))))
		(theorem F yoMatchAt ((A B M class) (bound b s q p set))
			#"yl_match A B M <-> A. b A. s A. q (yl_has B b -> pr b (pr s q) e. A -> E. p (pr b (pr s p) e. B /\ pr p (pr s q) e. M))"
			'(ibii Lid Lid))
		(theorem F yoMatchS ((A B M class) (a t r set) (bound p set))
			#"yl_match A B M -> yl_has B a -> pr a (pr t r) e. A -> E. p (pr a (pr t p) e. B /\ pr p (pr t r) e. M)"
			(let ((e (λ (p) `(Lsyl ylElL ,p))) (s '(bi2i mSetEq)))
				(named `(Lsyl (!! get q (bi1d (imeq2d (imeqd ,(e `(Lsyl xEq2 (Lsyl xEq2 ,s))) (!! exeqd p (aneq2d ,(e `(Lsyl xEq2 (Lsyl xEq2 ,s)))))))))
					(Lsyl (!! get s (bi1d (!! aleqd q (imeq2d (imeqd ,(e `(Lsyl xEq2 (Lsyl xEq1 ,s)))
							(!! exeqd p (aneqd ,(e `(Lsyl xEq2 (Lsyl xEq1 ,s))) ,(e `(Lsyl xEq2 (Lsyl xEq1 ,s))))))))))
						(Lsyl (!! get b (bi1d (!! aleqd s (!! aleqd q (imeqd (Lsyl congr_yl_has (iand (La1i mEqId) ,s))
								(imeqd ,(e `(Lsyl xEq1 ,s)) (!! exeqd p (aneq1d ,(e `(Lsyl xEq1 ,s))))))))))
							(bi1i (!! yoMatchAt b s q p))))))))
		(theorem F yoMatchE ((A B M S class) (a r set) (bound p set) (hs #"xSet S"))
			#"yl_match A B M /\ (yl_has B a /\ pr a (pr S r) e. A) -> E. p (pr a (pr S p) e. B /\ pr p (pr S r) e. M)"
			(wits '((t hs))
				`(mpbid (!! exeqd p (aneqd (Lsyl ylElL (Lsyl xEq2 (Lsyl xEq1 anr))) (Lsyl ylElL (Lsyl xEq2 (Lsyl xEq1 anr)))))
					(Lmpd (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) ,(snd (snd 'anl)))
						(Lmpd ,(fst (snd 'anl)) (Lsyl (!! yoMatchS p) ,(fst 'anl)))))))
		(theorem F yoAddrAs ((B F V class) (b s set) (bound p k set))
			#"E. p (F = yb_addr b /\ (pr b (pr s p) e. B /\ V = pr (yb_code s) b)) -> E. k (F = yb_addr b /\ (pr b (pr s k) e. B /\ V = pr (yb_code s) b))"
			`(!! eex p ,(put-as 'k V '(iand (Lsyl anl anl) (iand (sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) (Lsyl anl (Lsyl anr anl))) (Lsyl anr (Lsyl anr anl)))))))
		(theorem F yoAddrIn ((A B M F V class) (b s set) (bound b0 p k q set))
			#"yl_match A B M /\ A. b0 (F = yb_addr b0 -> yl_has B b0) -> E. k (F = yb_addr b /\ (pr b (pr s k) e. A /\ V = pr (yb_code s) b)) -> E. q (F = yb_addr b /\ (pr b (pr s q) e. B /\ V = pr (yb_code s) b))"
			(case-ex '(k)
				(uses '(p)
					`(Lsyl (!! yoMatchE p xSetS)
						(iand ,(fst (up 1)) (iand (Lmpd ,(fst 'anr) (Lsyl (!! yoAllAddr b0) ,(snd (up 1)))) ,(fst (snd 'anr)))))
					(put-as 'q V `(iand ,(fst (at 3 1)) (iand (sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))) ,(fst (at 3 2))) ,(snd (snd (at 3 1)))))))))
		(theorem F yoAddrTo ((A B M F V class) (bound b0 b s k p q set))
			#"yl_match A B M /\ A. b0 (F = yb_addr b0 -> yl_has B b0) -> E. b E. s E. k (F = yb_addr b /\ (pr b (pr s k) e. A /\ V = pr (yb_code s) b)) -> E. b E. s E. k (F = yb_addr b /\ (pr b (pr s k) e. B /\ V = pr (yb_code s) b))"
			'(!! eximd b (!! eximd s (syl6 (!! yoAddrAs q k) (!! yoAddrIn b0 p k q)))))
		(theorem F yoOpTo ((A B M F H M1 G V I N E class) (bound b set))
			#"(yl_match A B M /\ A. b (F = yb_addr b -> yl_has B b)) /\ yo_op A F H M1 G V I N E -> yo_op B F H M1 G V I N E"
			(named '(imp (orim1d (orim1d (anim1d (orim1d (orim1d (orim1d (orim1d (orim1d (!! yoAddrTo b b1 s1 k1 p1 r1))))))))))))
		# the end of a step in `B`, where the state after is the same
		(theorem F yoSame ((B M class) (h m g k e r set) (bound o set))
			#"yoCase B h m g k e r /\ yl_after k r -> E. o (yoCase B h m g k e o /\ yl_ends k r o M)"
			(named (put-as 'o V
				`(iand (mpbird (Lsyl congr_yoCase ,(iands same same same same same same 'anr)) ,(fst (up 1))) (orld (iand anr ,(snd (up 1))))))))
		(theorem F yoSubAt ((x y set) (bound a f i set))
			#"iterEdge x y yl_sub <-> E. a E. f E. i (x = yb_let a f y \/ x = yb_do f y \/ x = yb_branch a y i \/ x = yb_branch a i y)"
			(let ((x '(Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anl))) (y '(Lsyl (bi2i mSetEq) anr)))
				(let ((is (λ (r) `(bitrd ,x (Lsyl Teqeq2 (Lsyl xEq2 ,r))))))
					(named `(!! relationAt u v @ exp @ !! exeqd a @ !! exeqd f @ !! exeqd i @ oreqd
						(oreqd (oreqd ,(is `(Lsyl xEq2 (Lsyl xEq2 ,y))) ,(is `(Lsyl xEq2 ,y))) ,(is `(Lsyl xEq2 (Lsyl xEq1 ,y))))
						,(is `(Lsyl xEq2 (Lsyl xEq2 ,y))))))))
		(theorem F yoSubI ((x y set) (bound a f i set))
			#"E. a E. f E. i (x = yb_let a f y \/ x = yb_do f y \/ x = yb_branch a y i \/ x = yb_branch a i y) -> pr x y e. yl_sub"
			'(Lsyl (bi1i xEdge) (bi2i (!! yoSubAt a f i))))
		(theorem F yoSubLet ((k a f j set)) #"k = yb_let a f j -> pr k j e. yl_sub"
			`(Lsyl (!! yoSubI a1 f1 i1) ,(put-as 'a1 V (put-as 'f1 V (put-as 'i1 (num 0)
				(dis 0 4 `(mEqTrd ,(up 3) (Lsyl xEq2 ,(cong2 `(opsSym ,(at 3 1)) `(Lsyl xEq1 (opsSym ,(at 3 2))))))))))))
		(theorem F yoSubDo ((k f j set)) #"k = yb_do f j -> pr k j e. yl_sub"
			`(Lsyl (!! yoSubI a1 f1 i1) ,(put-as 'a1 (num 0) (put-as 'f1 V (put-as 'i1 (num 0) (dis 1 4 `(mEqTrd ,(up 3) (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(at 3 2)))))))))))
		(theorem F yoSubL ((k c i j set)) #"k = yb_branch c i j -> pr k i e. yl_sub"
			`(Lsyl (!! yoSubI a1 f1 i1) ,(put-as 'a1 V (put-as 'f1 (num 0) (put-as 'i1 V
				(dis 2 4 `(mEqTrd ,(up 3) (Lsyl xEq2 ,(cong2 `(opsSym ,(at 3 1)) `(Lsyl xEq2 (opsSym ,(at 3 3))))))))))))
		(theorem F yoSubR ((k c i j set)) #"k = yb_branch c i j -> pr k j e. yl_sub"
			`(Lsyl (!! yoSubI a1 f1 i1) ,(put-as 'a1 V (put-as 'f1 (num 0) (put-as 'i1 V
				(dis 3 4 `(mEqTrd ,(up 3) (Lsyl xEq2 ,(cong2 `(opsSym ,(at 3 1)) `(Lsyl xEq1 (opsSym ,(at 3 3))))))))))))
		(theorem F yoFunC ((G H class)) #"G = H -> yl_fun G -> yl_fun H" (named '(bi1d congr_yl_fun)))
		(theorem F yoAfterI ((k p r set) (H M G class) (hh #"xSet H") (hm #"xSet M") (hg #"xSet G"))
			#"(r = yo_state H M G p /\ pr k p e. yl_sub) /\ yl_fun G -> yl_after k r"
			(named `(orrd ,(put-as 'h1 'hh (put-as 'm1 'hm (put-as 'g1 'hg (put-as 'p1 V
				`(iand
					(iand (mEqTrd ,(fst (fst (up 4))) (opsSym ,(state-eq (at 4 1) (at 4 2) (at 4 3) (at 4 4)))) (sylc xElL (Lsyl xEq2 (opsSym ,(at 4 4))) ,(snd (fst (up 4)))))
					(sylc yoFunC (opsSym ,(at 4 3)) ,(snd (up 4)))))))))))
		(theorem F yoEndsI ((k p q r o set) (H M G N class) (hh #"xSet H") (hm #"xSet M") (hg #"xSet G"))
			#"(r = yo_state H M G q /\ o = yo_state H M G p) /\ (yl_fun G /\ pr p (pr (yb_types G) q) e. N) -> yl_ends k r o N"
			(named `(orrd ,(put-as 'h1 'hh (put-as 'm1 'hm (put-as 'g1 'hg (put-as 'p1 V (put-as 'q1 V
				(let ((st (λ (p b) `(mEqTrd ,p (opsSym ,(state-eq (at 5 1) (at 5 2) (at 5 3) b))))))
					`(iand (iand ,(st (fst (fst (up 5))) (at 5 5)) ,(st (snd (fst (up 5))) (at 5 4)))
						(iand (sylc yoFunC (opsSym ,(at 5 3)) ,(fst (snd (up 5))))
							(sylc xElL (opsSym ,(cong2 (at 5 4) (cong2 `(Lsyl congr_yb_types ,(at 5 3)) (at 5 5)))) ,(snd (snd (up 5)))))))))))))))
		(theorem F yoMakesAs ((h m g y z a k r set) (bound o i p j set))
			#"E. o E. i (yo_makes h y z o i /\ r = yo_state i m (yo_newArgs g a o) k) -> E. p E. j (yo_makes h y z p j /\ r = yo_state j m (yo_newArgs g a p) k)"
			(named (el-ex '(o i) (put-as 'p V (put-as 'j V
				(let ((o '(opsSym (Lsyl anr anl))) (i '(opsSym anr)))
					`(iand (mpbid (Lsyl congr_yo_makes ,(iands same same same o i)) ,(fst (up 2)))
						(mEqTrd ,(snd (up 2)) ,(state-eq i same `(Lsyl congr_yo_newArgs ,(iands same same o)) same)))))))))
		# of a context G /\ ..: the match, the environment, and `yl_has` from a use
		(define (match d) (fst (fst (fst (up d)))))
		(define (fun d) (snd (fst (fst (up d)))))
		(define (has d use) `(Lmpd ,use (Lsyl (!! yoAllUses b) ,(snd (fst (up d))))))
		# <p, <types, q>> of a name at depth D, from that it is used and its entry in A
		(define (target d p types use enters body)
			(uses (list p) `(Lsyl (!! yoMatchE ,p (yoTypesSetC ,types)) (iand ,(match d) (iand ,(has d use) ,enters))) body))
		(define args-set 'yl_argsSet)
		(define (args-fun d ok) `(sylc yl_funArgs ,(fun d) ,ok))
		(theorem F yoCaseNew ((A B M class) (h m g k e r set) (bound b o set))
			#"((yl_match A B M /\ yl_fun g) /\ A. b (yl_uses k g b -> yl_has B b)) /\ (e = mz /\ yo_newStep A h m g k r) -> E. o (yoCase B h m g k e o /\ yl_ends k r o M)"
			(let*
				((c1 (λ (d) (fst (fst (fst (at d 2)))))) (c2 (λ (d) (snd (fst (fst (at d 2)))))) (c3 (λ (d) (snd (fst (at d 2))))))
				(named (note (fst 'anr) (el (snd (snd 'anl)) (new-case
						(target 2 'p1 'yoNewArgsSet0 (dis 4 6 (ex '(r1 s1 a1 c1 d1) (fst (c1 2)))) (snd (c2 2))
							(target 3 'p2 args-set (dis 5 6 (ex '(r1 s1 j1 a1 d1) (fst (c1 3)))) (snd (c3 3))
								(let ((in-b (λ (d i end)
											(dis 2 3 `(iand ,(at d 1)
												,(dis 2 3 (ex '(r1 s1 j1 a1 c1 d1 y1 z1 p1 p2)
													`(iand (iand (iand ,(c1 d) (iand ,(fst (c2 d)) ,(fst (at d 3)))) (iand ,(fst (c3 d)) ,(fst (at d 4)))) ,(dis i 2 end)))))))))
									`(Lmpd ,(snd (at 4 2))
										(eord
											(syl5 (!! yoMakesAs o1 h2 o2 h3) ,(case-ex '(o2 h3)
												(put-as 'o (pS V V 'yoNewArgsSet V)
													`(iand ,(in-b 6 0 `(Lsyl (!! yoMakesAs o2 h3 o1 h2) ,(ex '(o2 h3) `(iand ,(fst (at 6 5)) anr))))
														(Lsyl (yoEndsI ,V ,V yoNewArgsSet)
															(iand (iand ,(snd (at 6 5)) anr)
																(iand (Lsyl yl_funSet ,(args-fun 6 (fst (fst (c2 6)))))
																	(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (La1i (yl_typesNew ,(num 0) ,V)))) ,(snd (at 6 3))))))))))
											(exp ,(put-as 'o (pS V V args-set V)
													`(iand ,(in-b 6 1 `(iand ,(fst (at 6 5)) anr))
														(Lsyl (yoEndsI ,V ,V ,args-set)
															(iand (iand ,(snd (at 6 5)) anr) (iand ,(args-fun 6 (fst (c3 6))) ,(snd (at 6 4)))))))))))))))))))
		(theorem F yoCaseJump ((A B M class) (h m g k e r set) (bound b o a1 j1 b1 c1 set))
			#"E. a1 E. j1 ((yb_argsOk g a1 /\ r = yo_state h m (yb_args g a1) j1) /\ (E. b1 (k = yb_jump b1 a1 /\ yo_enters A b1 (yb_args g a1) j1) \/ E. c1 E. b1 (k = yb_jumpInd c1 a1 /\ (yb_at g c1 (yb_code (yb_types (yb_args g a1))) b1 /\ yo_enters A b1 (yb_args g a1) j1)))) -> ((yl_match A B M /\ yl_fun g) /\ A. b (yl_uses k g b -> yl_has B b)) /\ e = mz -> E. o (yoCase B h m g k e o /\ yl_ends k r o M)"
			(let
				# to a block with the entry EN in A, at depth 3; IN-B proves the case with the entry in B
				((jump (λ (use en in-b)
						(target 3 'p1 args-set use en
							(put-as 'o (pS V V args-set V)
								`(iand
									,(dis 2 3 `(iand ,(at 5 1) ,(dis 1 3 (ex '(a1 p1) `(iand (iand ,(fst (at 5 2)) anr) ,in-b)))))
									(Lsyl (yoEndsI ,V ,V ,args-set)
										(iand (iand ,(snd (at 5 2)) anr) (iand ,(args-fun 5 (fst (at 5 2))) ,(snd (at 5 4)))))))))))
				(named (list 'syl5 '(iand Lid anr) (jump-case
						(jump (dis 2 6 (ex '(a1) (fst 'anr))) (snd 'anr) (dis 0 2 (ex '(b1) `(iand ,(fst (at 5 3)) ,(fst (at 5 4))))))
						(jump (dis 3 6 (ex '(c1 a1) `(iand ,(fst 'anr) ,(fst (snd 'anr))))) (snd (snd 'anr))
							(dis 1 2 (ex '(c1 b1) `(iand ,(fst (at 5 3)) (iand ,(fst (snd (at 5 3))) ,(fst (at 5 4))))))))))))
		(theorem F yoCaseTo ((A B M class) (h m g k e r set) (bound b o set))
			#"((yl_match A B M /\ yl_fun g) /\ A. b (yl_uses k g b -> yl_has B b)) /\ yoCase A h m g k e r -> E. o (yoCase B h m g k e o /\ yl_ends k r o M)"
			(let*
				((op (λ (use)
						`(Lsyl (!! yoOpTo b2)
							(iand (iand ,(match 2) (!! iald b2 @ exp ,(has 3 use))) ,(at 2 1)))))
					(same-end (λ (case after) `(Lsyl (!! yoSame o) (iand ,case ,after))))
					(op-case (λ (use i after) (same-end (dis 0 3 (ex '(x1 f1 j1 v1 n1 i1) `(iand ,(op use) ,(dis i 2 'anr)))) after))))
				(named
					(step-cases 'anr
						(op-case (dis 0 6 (ex '(x1 j1) `(mEqTrd ,(fst (at 3 2)) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq1 anr)))))) 0
							`(Lsyl (yoAfterI ,V ,V (yl_setSet ,V ,(vars 2)))
								(iand (iand ,(snd (snd 'anr)) (Lsyl yoSubLet ,(fst 'anr))) (Lsyl yl_funSet ,(fun 2)))))
						(op-case (dis 1 6 (ex '(j1) `(mEqTrd ,(fst (at 3 2)) (Lsyl xEq2 (Lsyl xEq1 anr))))) 1
							`(Lsyl (yoAfterI ,V ,V ,V) (iand (iand ,(snd (snd 'anr)) (Lsyl yoSubDo ,(fst 'anr))) ,(fun 2))))
						(same-end (dis 1 3 (ex '(c1 w1) 'anr)) `(orld ,(snd (snd (snd 'anr)))))
						(same-end (dis 2 3 `(iand ,(at 2 1) ,(dis 0 3 (ex '(c1 i1 j1) 'anr))))
							(split (snd 'anr)
								`(Lsyl (yoAfterI ,V ,V ,V) (iand (iand ,(snd 'anr) (Lsyl yoSubL ,(fst (at 3 2)))) ,(fun 3)))
								`(Lsyl (yoAfterI ,V ,V ,V) (iand (iand ,(snd 'anr) (Lsyl yoSubR ,(fst (at 3 2)))) ,(fun 3)))))
						`(syl5 (iand ,(fst 'anl) anr) (!! yoCaseJump b o))
						(leaf `(Lsyl (!! yoCaseNew b o) (iand ,(fst (up 2)) (iand ,(at 2 1) anr))))))))
		(theorem F pub yl_stepTo ((A B M class) (h m g k e r set) (bound b o set))
			#"((yl_match A B M /\ yl_fun g) /\ A. b (yl_uses k g b -> yl_has B b)) /\ pr (yo_state h m g k) (pr e r) e. yo_step A -> E. o (pr (yo_state h m g k) (pr e o) e. yo_step B /\ yl_ends k r o M)"
			(let ((e (inj V V V V (fst 'anr))))
				(named (uses '(e1 r1) '(Lsyl (!! yoStepE e1 r1 (xSetP xSetS xSetS)) anr)
					`(Lsyl (!! eximi o (iand (Lsyl yoStepI anl) anr)) (Lsyl (!! yoCaseTo b o)
						(iand ,(fst (up 1)) (mpbird (Lsyl congr_yoCase ,(iands same same same same same (fst e) (snd e))) ,(snd 'anr)))))))))))
