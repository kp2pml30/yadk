# A step of the program next to that of its ghost
(define-library (backend collector proof forget)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof opinv) el el-ex el-and el-or leaf inj)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym)
		(only (backend collector proof pure) apart)
		(prefix (only (backend collector proof opsim) F) backend/collector/proof/opsim:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/forget"))
		(import-unit F backend/collector/proof/opsim:F)
		(define str string-append)
		(define Z (num 0))

		# --Environments as maps
		(theorem F cgf_mapAt ((G class) (bound y v u set)) #"abp_ybMap G -> pr y v e. G -> pr y u e. G -> v = u" (inst '(y v u)))
		(theorem F cgf_mapSet ((G class) (x w set)) #"abp_ybMap G -> abp_ybMap (yb_set G x w)"
			(let ((parts (λ (p) `(mpbid (La1i (obl_setAt ,V ,V)) ,p))))
				(all '(y v u) `(exp (exp (Lmpd ,(parts 'anlr) (eord
					(exp (Lmpd ,(parts (at 3 2)) (eord
						(exp (mEqTrd ,(snd 'anlr) ,(sym (snd 'anr))))
						(exp (sylc absurd ,(fst 'anr) ,(fst 'anlr))))))
					(exp (Lmpd ,(parts (at 3 2)) (eord
						(exp (sylc absurd ,(fst 'anlr) ,(fst 'anr)))
						(exp ,(mps '(!! cgf_mapAt y v u) (up 4) (snd 'anlr) (snd 'anr)))))))))))))
		(theorem F cgf_argsE ((G X class) (bound i x y v set))
			#"yb_argsOk G X -> A. i A. x (pr i x e. X -> E. v pr x v e. G) /\ A. i A. x A. y (pr i x e. X -> pr i y e. X -> x = y)" 'Lid)
		(theorem F cgf_oneArg ((G X class) (bound i x y v set)) #"yb_argsOk G X -> pr i x e. X -> pr i y e. X -> x = y"
			`(Lsyl ,(inst '(i x y)) (Lsyl anr (!! cgf_argsE i x y v))))
		(theorem F cgf_mapArgs ((G X class)) #"yb_argsOk G X /\ abp_ybMap G -> abp_ybMap (yb_args G X)"
			(all '(i v u) `(exp (exp (Lmpd (Lsyl (!! cgf_afterE x) anlr) ,(elim '(x) `(Lmpd (Lsyl (!! cgf_afterE y) ,(at 3 2)) ,(elim '(y)
				(mps '(!! cgf_mapAt x v u) (pth (up 4) 'anr) (snd 'anlr)
					`(sylc xElL (Lsyl xEq1 ,(sym (mps '(!! cgf_oneArg i x y w) (pth (up 4) 'anl) (fst 'anlr) (fst 'anr)))) ,(snd 'anr)))))))))))

		# --The block that a jump enters
		(theorem F cgf_entersSame ((A P B G T K class)) #"cgf_env A G T -> (yo_enters P B G K <-> yo_enters P B T K)"
			(congr 'congr_wcel `(sylc xPairEq ,same (sylc xPairEq cgf_envTypes ,same)) same))
		(define types-set '(ax_mp abj_argsSet abj_typesSet))
		(theorem F cgf_codeAt ((A class) (g t c a b set))
			#"cgf_env A g t -> yb_at g c (yb_code (yb_types (yb_args g a))) b -> yb_at t c (yb_code (yb_types (yb_args t a))) b"
			`(exp (mpbid ,(congr 'congr_yb_at same same '(Lsyl xEq2 (Lsyl cgf_envTypes (Lsyl cgf_envArgs anl))) same)
				,(mps `(cgf_envOther (xSetP ,(num 1) ,types-set) ,V) `(iand anl (La1i (cgf_codeNe ,types-set))) 'anr))))

		# --States
		(def F cgf_states ((A E class) (a b set) (dummy h m g k i n t set)) wff
			#"a = mz /\ b = mz \/ E. h E. m E. g E. k E. i E. n E. t (cgf_near A E h m g i n t /\ (a = yo_state h m g k /\ b = yo_state i n t k))")
		(def F cgf_makes ((A class) (dummy h m g r b j x c d set)) wff
			#"E. h E. m E. g E. r E. b E. j E. x E. c E. d A = yo_state h m g (yo_new r b j x c d)")
		(def F cgf_fits ((b set) (dummy i n t k set)) wff #"A. i A. n A. t A. k (b = yo_state i n t k -> obl_fitsEnv t)")
		(define F (congr-lemmas F '((cgf_near 8 #t) (cgf_makes 1 #t))))
		(theorem F cgf_fitsIs ((b set) (bound i n t k set)) #"cgf_fits b -> b = yo_state i n t k -> obl_fitsEnv t" (inst '(i n t k)))
		(define new-names '(r b j x c d))
		(theorem F cgf_makesAt ((A class) (bound h m g r b j x c d set))
			#"E. r E. b E. j E. x E. c E. d A = yo_state h m g (yo_new r b j x c d) -> cgf_makes A" (ex '(h m g) 'Lid))
		(theorem F cgf_makesOf ((A class) (h m g set) (bound r b j x c d set))
			#"E. r E. b E. j E. x E. c E. d A = yo_state h m g (yo_new r b j x c d) -> cgf_makes A"
			(of-names `((h1 ,V) (m1 ,V) (g1 ,V))
				`(imp ,(foldr (λ (x t) `(ex ,x ,t)) '(= A (yo_state h1 m1 g1 (yo_new r b j x c d))) new-names) (cgf_makes A))
				'(!! cgf_makesAt h1 m1 g1 r b j x c d)))
		(theorem F cgf_makesI ((h m g k set) (bound r b j x c d set))
			#"E. r E. b E. j E. x E. c E. d k = yo_new r b j x c d -> cgf_makes (yo_state h m g k)"
			`(Lsyl (!! cgf_makesOf r b j x c d) ,(foldr (λ (x p) `(!! eximi ,x ,p)) (congr 'congr_yo_state same same same 'Lid) new-names)))
		(theorem F cgf_statesI ((A W G T K class) (r s h m i n set) (hG #"xSet G") (hT #"xSet T") (hK #"xSet K"))
			#"cgf_near A W h m G i n T /\ (r = yo_state h m G K /\ s = yo_state i n T K) -> cgf_states A W r s"
			(named `(orrd ,(put-names '() `((h1 ,V) (m1 ,V) (g1 hG) (k1 hK) (i1 ,V) (n1 ,V) (t1 hT)) (λ (lf eq)
				(lf '(and (cgf_near A W h1 m1 g1 i1 n1 t1) (and (= r (yo_state h1 m1 g1 k1)) (= s (yo_state i1 n1 t1 k1)))) 'Lid))))))
		(theorem F cgf_statesEnd ((A W class) (r s set)) #"r = mz /\ s = mz -> cgf_states A W r s" (named '(orld Lid)))
		(define (of-step a) (str "E. r (pr " a #" (pr e r) e. yo_step P /\ cgf_states A W r s)"))
		(define (step-to e r) `(sylc xElL (Lsyl xEq2 (sylc xPairEq ,e ,r))))
		# a step of the program to a state next to that of the ghost, s; and to the end
		(theorem F cgf_did ((P A W B E G T K class) (e s h m i n set) (bound r set) (hE #"xSet E") (hG #"xSet G") (hT #"xSet T") (hK #"xSet K"))
			(str #"(e = E /\ s = yo_state i n T K) /\ (pr B (pr E (yo_state h m G K)) e. yo_step P /\ cgf_near A W h m G i n T) -> " (of-step "B"))
			`(!! xPut r ,(pS V V 'hG 'hK) (iand
				,(append (step-to (sym (pth 'anl 'anl 'anl)) (sym 'anr)) (list (pth 'anl 'anr 'anl)))
				(Lsyl (cgf_statesI hG hT hK) (iand ,(pth 'anl 'anr 'anr) (iand anr ,(pth 'anl 'anl 'anr)))))))
		(theorem F cgf_ended ((P A W B E class) (e s set) (bound r set)) (str #"(e = E /\ s = mz) /\ pr B (pr E mz) e. yo_step P -> " (of-step "B"))
			`(!! xPut r ,Z (iand ,(append (step-to (sym (pth 'anl 'anl 'anl)) (sym 'anr)) (list (pth 'anl 'anr))) (Lsyl cgf_statesEnd (iand anr ,(pth 'anl 'anl 'anr))))))
		(define (goal u a b) (str "E. " u " pr " b " " u #" e. yo_step P /\ A. e A. s (pr " b " (pr e s) e. yo_step P -> " (of-step a) ")"))
		(theorem F cgf_goalI ((G wff) (P A W B C class) (bound u e s r set) (go #"G -> E. u pr B u e. yo_step P")
				(back #"G /\ pr B u e. yo_step P -> u = pr e s -> E. r (pr C (pr e r) e. yo_step P /\ cgf_states A W r s)"))
			(str "G -> " (goal "u" "C" "B"))
			`(iand go ,(all '(e s) `(exp (!! opsUse u (La1i ,(pS V V)) ,(mps 'back `(iand ,(up 2) (sylc xElL (Lsyl xEq2 ,(sym 'anr)) anlr)) 'anr))))))

		# --The forms of the body
		(define step-of #"pr (yo_state h m g k) q e. yo_step P")
		(theorem F cgf_bodies ((P class) (h m g k q set) (bound x f l i c a b r j d set))
			(str step-of #" -> E. x E. f E. l k = yb_let x f l \/ E. f E. l k = yb_do f l \/ E. c k = linux_amd64_exit c \/ E. c E. i E. l k = yb_branch c i l \/ "
				#"E. b E. a k = yb_jump b a \/ E. c E. a k = yb_jumpInd c a \/ E. r E. b E. j E. x E. c E. d k = yo_new r b j x c d")
			# the names of a form are put for those of the step
			(let* ((state (λ (d) (inj V (pS V V V) V (pS V V V) `(mEqTrd ,(sym (fst (at d 1))) ,(fst (at d 2))))))
					(rest (λ (d) (inj V V V V (snd (inj V (pS V V) V (pS V V) (snd (state d)))))))
					(form (λ (n d body p) (leaf (dis n 7 (put-names '() (map (λ (x) (list x V)) (cdr body))
						(λ (lf eq) (lf `(= k ,body) `(mEqTrd ,(snd (rest d)) ,p)))))))))
				(named (el `(!! xRelE s1 t1 ,(pS V V V V) ,V) (el-ex '(s1 t1) (el-and (el-ex '(h1 m1 g1 k1 e1 r1) (el-and (el-or
					(el-ex '(x1 f1 j1 v1 n1 i1) (el-and (el-or (form 0 4 '(yb_let x f l) (fst 'anr)) (form 1 4 '(yb_do f l) (fst 'anr)))))
					(el-ex '(c1 w1) (form 2 3 '(linux_amd64_exit c) (fst 'anr)))
					(el-and (el-or
						(el-ex '(c1 i1 j1) (form 3 4 '(yb_branch c i l) (fst 'anr)))
						(el-ex '(a1 j1) (el-and (el-or (el-ex '(b1) (form 4 5 '(yb_jump b a) (fst 'anr))) (el-ex '(c1 b1) (form 5 5 '(yb_jumpInd c a) (fst 'anr))))))
						(el-ex '(r2 b2 j2 a2 c2 d2 x2 y2 k2 l2) (form 6 4 '(yo_new r b j x c d) (pth 'anr 'anl 'anl 'anl 'anl))))))))))))))
		(theorem F cgf_noEnd ((P class) (Q wff) (a q set)) #"a = mz /\ pr a q e. yo_step P -> Q"
			(named (el `(Lsyl (!! xRelE s1 t1 ,V ,V) anr) (el-ex '(s1 t1) (el-and (el-ex '(h1 m1 g1 k1 e1 r1) (el-and
				`(La1i (sylc absurd (mpbird (noteqd (Lsyl Teqeq1 (mEqTrd ,(sym (fst (at 2 1))) ,(fst (at 2 2))))) (La1i (xPairNe ,V))) ,(fst (up 2)))))))))))

		# --The cases. The context has 1 the form of the body and 2 the step of the program, then on the way back 3 the ghost's step to u
		# and 4 that u is the pair of e and s
		(define (case-of form)
			(str #"((cgf_near A W h m g i n t /\ obl_fitsEnv t) /\ k = " form #") /\ " step-of " -> " (goal "u" "(yo_state h m g k)" "(yo_state i n t k)")))
		(define (old d . path) (apply pth (cons (up d) (cons 'anl path))))
		(define (env d) (old d 'anr 'anr 'anl))
		(define (map-of d) (old d 'anr 'anr 'anr))
		(define (own d) `(Lsyl cgf_envTurn ,(env d)))
		(define (at-k d p) `(sylc xElL (Lsyl xEq1 ,(congr 'congr_yo_state same same same (sym (at d 1)))) ,p))
		(define (go d set p) `(!! xPut u ,set (sylc xElL (Lsyl xEq2 ,(sym 'anr)) ,(at-k d p))))
		(define (ends d e-set s-set p) `(xInjD ,V ,V ,e-set ,s-set (mEqTrd ,(sym (at d 4)) ,p)))
		(define (state-set g) (pS V V g V))
		(define (did d e-set g-set t-set u-is step near)
			`(Lsyl (!! cgf_did r ,e-set ,g-set ,t-set ,V) (iand ,(ends d e-set (state-set t-set) u-is) (iand ,(at-k d step) ,near))))
		(define word (num 64))

		(theorem F cgf_exitCase ((P A W class) (h m g i n t k q c set) (bound u e s r set)) (case-of "linux_amd64_exit c")
			(let ((event (pS (num 60) V)) (step (λ (env p) `(Lsyl (obp_exit ,V ,V ,V ,V ,V) ,(mps `(cgf_envWord ,word ,V) env p)))))
				`(!! cgf_goalI u e s r
					(Lmpd ,(mps '(!! obp_exitE w) (at 2 1) (at 2 2)) ,(elim '(w) (go 4 `(xSetP ,event ,Z) (step (env 4) (fst (at 4 3))))))
					(exp (Lmpd ,(mps '(!! obp_exitE w) (at 4 1) (at 4 3)) ,(elim '(w)
						`(Lsyl (!! cgf_ended r) (iand ,(ends 5 event Z (snd 'anr)) ,(at-k 5 (step (own 5) (fst 'anr)))))))))))
		(theorem F cgf_branchCase ((P A W class) (h m g i n t k q c a b set) (bound u e s r set)) (case-of "yb_branch c a b")
			(let ((step (λ (thm bit env p) `(Lsyl (,thm ,V ,V ,V ,V ,V ,V) ,(mps `(cgf_envWord ,(num 1) ,bit) env p)))) (state (state-set V)))
				(let ((to (λ (thm bit) `(exp ,(go 4 `(xSetP ,Z ,state) (step thm bit (env 4) (fst (at 4 3)))))))
						(from (λ (thm bit) `(exp ,(did 5 Z V V (snd 'anr) (step thm bit (own 5) (fst 'anr)) (old 5))))))
					`(!! cgf_goalI u e s r
						(Lmpd ,(mps 'obp_branchE (at 2 1) (at 2 2)) (eord ,(to 'obp_branch1 (num 1)) ,(to 'obp_branch0 Z)))
						(exp (Lmpd ,(mps 'obp_branchE (at 4 1) (at 4 3)) (eord ,(from 'obp_branch1 (num 1)) ,(from 'obp_branch0 Z))))))))

		# the environments of the block entered: D facts, the 1st that the arguments are right at the depth OK
		(define (near-args d ok)
			`(iand ,(old d 'anl) (iand ,(old d 'anr 'anl) (iand (Lsyl cgf_envArgs ,(env d)) (Lsyl cgf_mapArgs (iand ,ok ,(map-of d)))))))
		(define (args-ok env p) `(mpbid (Lsyl cgf_argsOk ,env) ,p))
		(define (enters env p) `(mpbid (Lsyl cgf_entersSame (Lsyl cgf_envArgs ,env)) ,p))
		(define (jump-case inv names step)
			(let ((case (λ (d env ok-at) (step env (at d ok-at) (fst (at d (+ ok-at 1)))))))
				`(!! cgf_goalI u e s r
					(Lmpd ,(mps inv (at 2 1) (at 2 2)) ,(apart (elim names (go 5 `(xSetP ,Z ,(state-set 'abj_argsSet)) (case 5 (env 5) 3)))))
					(exp (Lmpd ,(mps inv (at 4 1) (at 4 3)) ,(apart (elim names
						(did 6 Z 'abj_argsSet 'abj_argsSet (snd 'anr) (case 6 (own 6) 5) (near-args 6 (args-ok (own 6) (at 6 5)))))))))))
		(theorem F cgf_jumpCase ((P A W class) (h m g i n t k q b a set) (bound u e s r set)) (case-of "yb_jump b a")
			(jump-case '(!! obp_jumpE j) '(j) (λ (env ok p)
				`(Lsyl (obp_jump ,V ,V ,V ,V ,V ,V abj_argsSet) (iand ,(args-ok env ok) ,(enters env p))))))
		(theorem F cgf_jumpIndCase ((P A W class) (h m g i n t k q c a set) (bound u e s r set)) (case-of "yb_jumpInd c a")
			(jump-case '(!! obp_jumpIndE b j) '(b j) (λ (env ok p)
				`(Lsyl (obp_jumpInd ,V ,V ,V ,V ,V ,V ,V abj_argsSet) (iand ,(args-ok env ok) (iand ,(mps 'cgf_codeAt env (fst p)) ,(enters env (snd p))))))))

		# with an op: 3 is that of the program and 4 one of the ghost; on the way back 5, 6, and 7 one of the program with the ghost's outcome
		(define set-set `(abp_setSet ,V ,(pS V V)))
		(define (op-case inv g-set step near)
			(let ((of (λ (names k p rest) `(Lmpd ,(mps (append (list '!! inv) names) k p) ,(elim names rest)))))
				`(!! cgf_goalI u e s r
					,(of '(v n1 i1 e1) (at 2 1) (at 2 2) `(Lmpd ,(mps '(!! cgf_opGo w j y d) (up 3) (fst 'anr)) ,(elim '(w j y d)
						(go 5 `(xSetP ,V ,(state-set g-set)) (step `(bicomd ,(fst (at 5 4))) (pth (at 5 3) 'anr 'anl) (snd (at 5 4)))))))
					(exp ,(of '(v n1 i1 e1) (at 4 1) (at 4 2) (of '(w y j d) (at 5 1) (at 5 3)
						`(Lmpd ,(mps '(!! cgf_opBack a b c) `(iand ,(up 6) ,(fst (at 6 5))) (fst 'anr)) ,(elim '(a b c)
							(did 7 V g-set g-set (pth (at 7 6) 'anr 'anr) (step `(Lsyl cgf_valNone ,(pth 'anr 'anl 'anr)) (pth (at 7 6) 'anr 'anl) (pth 'anr 'anl 'anl))
								`(iand ,(pth 'anr 'anr 'anl) (iand ,(pth 'anr 'anr 'anr) ,near)))))))))))
		# SAME is that the value made is none where the other is, which IS says of the other
		(theorem F cgf_letCase ((P A W class) (h m g i n t k q x f l set) (bound u e s r set)) (case-of "yb_let x f l")
			(op-case 'obp_letE set-set
				(λ (same is op) `(Lsyl (obp_let ,V ,V ,V ,V ,V ,V ,V ,V ,V ,V) (iand ,op (mtd ,is (bi1d ,same)))))
				`(iand (Lsyl (cgf_envSet ,V ,V) (iand ,(env 7) ,(pth 'anr 'anl 'anr))) (Lsyl cgf_mapSet ,(map-of 7)))))
		(theorem F cgf_doCase ((P A W class) (h m g i n t k q f l set) (bound u e s r set)) (case-of "yb_do f l")
			(op-case 'obp_doE V
				(λ (none is op) `(Lsyl (obp_do ,V ,V ,V ,V ,V ,V ,V ,V)
					(mpbid ,(congr 'congr_yo_op same same same same same `(mpbird ,none ,is) same same same) ,op)))
				(old 7 'anr 'anr)))

		# --The step
		(theorem F cgf_stepAt ((P A W class) (h m g i n t k q set) (bound u e s r set))
			(str #"((cgf_near A W h m g i n t /\ obl_fitsEnv t) /\ ~ cgf_makes (yo_state h m g k)) /\ " step-of " -> " (goal "u" "(yo_state h m g k)" "(yo_state i n t k)"))
			(let ((case (λ (names thm) (elim names `(Lsyl (!! ,thm u e s r) (iand (iand ,(up 3) anr) anlr))))))
				`(Lmpd (Lsyl (!! cgf_bodies x f l b1 c a b r1 j d) anr) ,(fold (λ (l r) `(eord ,l ,r)) (case '(x f l) 'cgf_letCase) (list
					(case '(f l) 'cgf_doCase) (case '(c) 'cgf_exitCase) (case '(c b1 l) 'cgf_branchCase) (case '(b a) 'cgf_jumpCase) (case '(c a) 'cgf_jumpIndCase)
					`(exp (sylc absurd ,(at 3 1) (Lsyl (!! cgf_makesI r1 b j x c d) anr))))))))
		(theorem F cgf_stepOf ((S class) (a set) (bound t q set)) #"E. t pr a t e. S -> E. q pr a q e. S"
			`(!! eex t (!! xPut q ,V (sylc xElL (Lsyl xEq2 ,(sym 'anr)) anl))))
		(theorem F cgf_statesE ((A E class) (a b set) (bound h m g k i n c set))
			#"cgf_states A E a b -> a = mz /\ b = mz \/ E. h E. m E. g E. k E. i E. n E. c (cgf_near A E h m g i n c /\ (a = yo_state h m g k /\ b = yo_state i n c k))" 'Lid)
		(theorem F pub cgf_step ((P A E class) (a b set) (bound t e s r set))
			#"(cgf_states A E a b /\ ~ cgf_makes a) /\ cgf_fits b -> E. t pr a t e. yo_step P -> E. t pr b t e. yo_step P /\ A. e A. s (pr b (pr e s) e. yo_step P -> E. r (pr a (pr e r) e. yo_step P /\ cgf_states A E r s))"
			(let* ((a-is (pth 'anr 'anr 'anl)) (b-is (pth 'anr 'anr 'anr)))
				`(syl5 (!! cgf_stepOf t q) ,(elim '(q) `(Lmpd (Lsyl (!! cgf_statesE h m g k i n c) ,(pth 'anl 'anl 'anl)) (eord
					(exp (Lsyl cgf_noEnd (iand ,(fst 'anr) anlr)))
					,(elim '(h m g k i n c) (put-names `((a . ,a-is) (b . ,b-is)) '() (λ (lf eq)
						(lf '(and (ex t (wcel (pr b t) (yo_step P))) (al e (al s (imp (wcel (pr b (pr e s)) (yo_step P)) (ex r (and (wcel (pr a (pr e r)) (yo_step P)) (cgf_states A E r s)))))))
							`(Lsyl (!! cgf_stepAt t e s r) (iand
								(iand (iand ,(fst 'anr) ,(mps '(!! cgf_fitsIs i n c k) (pth (up 2) 'anr) b-is))
									(mpbid (noteqd (Lsyl congr_cgf_makes ,a-is)) ,(pth (up 2) 'anl 'anr)))
								(sylc xElL (Lsyl xEq1 ,a-is) anlr)))))))))))))))
