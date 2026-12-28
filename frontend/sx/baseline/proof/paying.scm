# Bounds through a body, a rule per form. A rule asks nothing of a value that isn't known, and a step that gets stuck costs nothing
(define-library (frontend sx baseline proof paying)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof paid) F) frontend/sx/baseline/proof/paid:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/paying"))
		(import-unit F frontend/sx/baseline/proof/paid:F)
		(define V 'xSetS)
		(define ES '(xSetP xSetS xSetS))
		(define STATE (pS V V V V))

		# -- What a step is, for bodies of set variables

		# the names given at the end of a context for the step at STEP from the body, a set by S, to z
		(define (step-from k-set inv step end)
			`(!! opsUse k (La1i ,k-set) (!! opsUse t (La1i ,ES)
				,(end `(sylc ,inv ,(at 2 1) ,(renamed `((k . ,(at 2 1)) (t . ,(at 2 2))) (λ (lf rl eq) (rl '(wcel (pr (yo_state h m g k) t) (yo_step P)) step))))))))
		# what z is, for t = pr E X at IS in a context of depth D more, by the sets E and S
		(define (target d is e s) (snd `(xInjD ,V ,V ,e ,s (mEqTrd (opsSym ,(at (+ d 2) 2)) ,is))))
		(theorem F skcLetStep ((P class) (h m g x f j e z set) (bound k t v n i e2 set))
			#"pr (yo_state h m g (yb_let x f j)) (pr e z) e. yo_step P -> E. v E. n E. i E. e2 (yo_op P f h m g v i n e2 /\ z = yo_state i n (yb_set g x v) j)"
			(step-from (pS (num 5) V V V) '(!! obp_letE v n i e2) (up 2)
				(λ (p) (map-ex '(v n i e2) p `(iand ,(fst 'anr) ,(target 1 (snd (snd 'anr)) V (pS V V `(abp_setSet ,V ,ES) V)))))))
		(theorem F skcDoStep ((P class) (h m g f j e z set) (bound k t v n i e2 set))
			#"pr (yo_state h m g (yb_do f j)) (pr e z) e. yo_step P -> E. v E. n E. i E. e2 (yo_op P f h m g v i n e2 /\ z = yo_state i n g j)"
			(step-from (pS (num 6) V V) '(!! obp_doE v n i e2) (up 2) (λ (p) (map-ex '(v n i e2) p `(iand ,(fst 'anr) ,(target 1 (snd (snd 'anr)) V STATE))))))
		(theorem F skcBranchStep ((P class) (h m g c i j e z set) (bound k t set))
			#"pr (yo_state h m g (yb_branch c i j)) (pr e z) e. yo_step P -> yb_at g c (yb_bv u1) u1 /\ z = yo_state h m g i \/ yb_at g c (yb_bv u1) mz /\ z = yo_state h m g j"
			(let ((side `(exp (iand ,(fst 'anr) ,(target 1 (snd 'anr) (num 0) STATE)))))
				(step-from (pS (num 7) V V V) 'obp_branchE (up 2) (λ (p) `(Lmpd ,p (orimd ,side ,side))))))
		(define (types-set args) `(ax_mp ,args (!! abp_sjTypesC s)))
		# the body of the block with the types and the body at AT, by what a jump to it with the environment of the set ARGS enters
		(define (body-is s l at args enters) (snd `(Lsyl (skvTyped ,s ,l ,(types-set args) ,V) (iand ,at ,enters))))
		(theorem F skcJumpStep ((P S L class) (h m g a b e z set) (bound k t j s set) (hS #"xSet S") (hL #"xSet L"))
			#"skv_is P b (pr S L) /\ pr (yo_state h m g (yb_jump b a)) (pr e z) e. yo_step P -> z = yo_state h m (yb_args g a) L"
			(step-from (pS (num 8) V V) '(!! obp_jumpE j) (snd (up 2)) (λ (p)
				(uses '(j) (snd p)
					`(mEqTrd ,(target 1 (snd 'anr) (num 0) (pS V V 'abp_sjSetArgs V))
						(Lsyl congr_yo_state (iand (La1i mEqId) (iand (La1i mEqId) (iand (La1i mEqId) ,(body-is 'hS 'hL (fst (up 3)) 'abp_sjSetArgs (fst 'anr)))))))))))

		(define no-object `(skrNewArgsSet ,(num 0)))
		(define (inj a b e) `(xInjD ,a ,b ,a ,b ,e))
		(define rest-set (pS V V ES V V))
		(define new-set `(xSetP ,(num 12) ,rest-set))
		# the 6 parts of a ref_new by 2 forms of it
		(define (new-parts is)
			(let* ((e1 (snd (inj (num 12) rest-set is))) (e2 (snd (inj V (pS V ES V V) e1))) (e3 (snd (inj V `(xSetP ,ES ,ES) e2))) (to (fst (inj ES ES e3))) (no (snd (inj ES ES e3))))
				(list (fst (inj V (pS V ES V V) e1)) (fst (inj V `(xSetP ,ES ,ES) e2)) (fst (inj V V to)) (snd (inj V V to)) (fst (inj V V no)) (snd (inj V V no)))))
		(theorem F skcMadeAt ((H X Y M G A K class) (t set) (bound o i p q set))
			#"E. o E. i (yo_makes H X Y o i /\ t = yo_state i M (yo_newArgs G A o) K) -> E. p E. q t = yo_state q M (yo_newArgs G A p) K"
			`(!! eex o (!! eex i ,(put-as 'p V (put-as 'q V `(mEqTrd ,(snd (up 2)) (Lsyl congr_yo_state
				(iand (opsSym anr) (iand (La1i mEqId) (iand (Lsyl congr_yo_newArgs (iand (La1i mEqId) (iand (La1i mEqId) (opsSym ,(at 2 1))))) (La1i mEqId)))))))))))
		(theorem F skcNewStep ((P S L S2 L2 class) (h m g r b j a c d e z set) (bound k t u i o s r9 q9 u9 a9 f9 w9 x9 y9 k9 l9 o8 i8 p q set)
				(hS #"xSet S") (hL #"xSet L") (hS2 #"xSet S2") (hL2 #"xSet L2"))
			#"(skv_is P j (pr S L) /\ skv_is P c (pr S2 L2)) /\ pr (yo_state h m g (yo_new r b j a c d)) (pr e z) e. yo_step P -> E. i E. o z = yo_state i m (yo_newArgs g a o) L \/ z = yo_state h m (yb_args g d) L2"
			(step-from new-set '(!! obp_newE u) (snd (up 2)) (λ (p)
				(uses '(u) p (uses '(r9 q9 u9 a9 f9 w9 x9 y9 k9 l9) (snd 'anr)
					(let*
						((w 'anr) (parts (new-parts `(mEqTrd (opsSym ,(at 4 1)) ,(pth w 'anl 'anl 'anl 'anl)))) (part (λ (i) (list-ref parts i)))
							(is-u (λ (d) (snd `(xInjD ,V ,V ,(num 0) ,V (mEqTrd (opsSym ,(at (+ 4 d) 2)) ,(fst (at (+ 4 d) 3)))))))
							(entered (λ (name p) `(mpbid (Lsyl skrElL (Lsyl xEq1 (opsSym ,name))) ,p)))
							(new-body (body-is 'hS 'hL (pth (up 4) 'anl 'anl) no-object (entered (part 2) (pth w 'anl 'anl 'anr 'anr))))
							(old-body (body-is 'hS2 'hL2 (pth (up 4) 'anl 'anr) 'abp_sjSetArgs (entered (part 4) (pth w 'anl 'anr 'anr))))
							(state (λ (d store args body)
								`(mEqTrd (mEqTrd ,(is-u d) ,(if (= d 1) (snd 'anr) (at d 2))) (Lsyl congr_yo_state (iand ,store (iand (La1i mEqId) (iand ,args (Lsyl ,body ,(up d))))))))))
						`(Lmpd ,(snd w) (orimd
							(exp ,(uses '(p q) '(Lsyl (!! skcMadeAt o8 i8 p q) anr) (put-as 'i V (put-as 'o V
								(state 4 `(opsSym ,(at 4 3)) `(Lsyl congr_yo_newArgs (iand (La1i mEqId) (iand (opsSym (Lsyl ,(part 3) ,(up 4))) (opsSym anr)))) new-body)))))
							(exp ,(state 1 '(La1i mEqId) `(Lsyl congr_yb_args (iand (La1i mEqId) (opsSym (Lsyl ,(part 5) ,(up 1))))) old-body))))))))))

		# -- The octets that a step asks for

		(define ask-names '(r9 q9 u9 a9 f9 w9 x9 y9))
		(theorem F skcAskNone ((T X G W class) (bound r9 q9 u9 a9 f9 w9 x9 y9 set) (hT #"xSet T") (hX #"xSet X") (h #"~ T = Tb0 (Tb0 (Tb1 u1))"))
			#"skc_asks G (pr T X) W -> W = mz"
			(el2 'Lid (case-ex ask-names `(sylc absurd (La1i h) ,(fst `(xInjD hT hX ,(num 12) ,rest-set ,(fst 'anr))))) `(exp ,(snd 'anr))))
		(define code-type `(xSetP ,(num 0) ,(num 64)))
		(define (word-is at p) (snd `(Lsyl (skvTyped ,code-type ,V ,code-type ,V) (iand ,at ,p))))
		(theorem F skcSameNew ((r b j a c d r1 b1 j1 a1 c1 d1 set))
			#"(r1 = r /\ b1 = b) /\ ((j1 = j /\ a1 = a) /\ (c1 = c /\ d1 = d)) -> yo_new r1 b1 j1 a1 c1 d1 = yo_new r b j a c d" (proof (by congr)))
		(theorem F skcAskNew ((W class) (g r b j a c d x y set) (bound r9 q9 u9 a9 f9 w9 x9 y9 set))
			#"(skv_is g r (pr (yb_bv u40) x) /\ skv_is g b (pr (yb_bv u40) y)) /\ skc_asks g (yo_new r b j a c d) W -> W = pAdd (pMul u8 x) y"
			(el2 'anr
				(case-ex ask-names
					(let* ((parts (new-parts (fst 'anr))) (at (λ (i p) `(mpbid (Lsyl skrElL (Lsyl xEq1 (opsSym ,(list-ref parts i)))) ,p))))
						`(mEqTrd ,(snd (snd 'anr)) (sylc pAddEq (Lsyl Tmuleq2 ,(word-is (pth (up 1) 'anl 'anl) (at 0 (pth 'anr 'anr 'anl 'anl)))) ,(word-is (pth (up 1) 'anl 'anr) (at 1 (pth 'anr 'anr 'anl 'anr)))))))
				`(exp (sylc absurd ,(fst 'anr) (La1i (ax_mp tru ,(foldr (λ (n p) (put-as n V p))
					`(opsSym (Lsyl skcSameNew (iand (iand ,(at 6 1) ,(at 6 2)) (iand (iand ,(at 6 3) ,(at 6 4)) (iand ,(at 6 5) ,(at 6 6)))))) '(r9 q9 u9 a9 f9 w9))))))))

		# -- The rules

		(theorem F skcGiven ((Q A B C wff) (h #"Q /\ B -> A /\ B -> C")) #"Q -> A /\ B -> C" `(exp (Lmpd anr (Lsyl h (iand anl ,(snd 'anr))))))
		(theorem F pub skc_given ((Q wff) (P R N J W G K class) (go #"Q /\ xSet G -> skc_run P R N J W G K")) #"Q -> skc_run P R N J W G K" (named '(skcGiven go)))
		(theorem F skcAnywhere ((Q wff) (P R N J W G K class) (bound g set) (go "Q -> skc_run P R N J W g K")) #"Q /\ xSet G -> skc_run P R N J W G K"
			`(!! opsUse g anr (mpbid (Lsyl congr_skc_run (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand anr ,refl))))))) (Lsyl go ,(fst (up 1))))))
		(theorem F pub skc_anywhere ((Q wff) (P R N J W G K class) (bound g set) (go "Q -> skc_run P R N J W g K")) #"Q -> skc_run P R N J W G K"
			'(skc_given (!! skcAnywhere g go)))
		(theorem F skcNoMore ((W class)) #"pNat W -> (pNat mz /\ pNat W) /\ ~ paLT W (pAdd mz W)" (proof (by lia)))
		(define names '(h m g w e z))
		(define (no-ask tag set) `(Lsyl (!! skcAskNone ,@ask-names ,(num tag) ,set ,(ne tag 12)) anr))
		# The rule for the body BODY, a set by K-SET, of the names of SPECS. (INV STEP RL N) is what the step of it is, at depth N + 2 from
		# Q and the naturals, and (USE INV D GIVEN) goes on from there, for the depth D 1 further and the names' terms there
		(define (stepped k-set le ask specs body inv use)
			`(!! skcStep ,@names ,k-set hJ hj ,le ,ask
				,(with-sets specs (λ (n lf rl eq)
					(let ((d (+ n 3)))
						(use (inv (rl `(wcel (pr (yo_state h m g ,body) (pr e z)) (yo_step P)) (at (+ n 2) 2)) rl n) d
							(cons `(g . ,(at d 1)) (zip (λ (s i) (cons (car s) (at d i))) specs (iota 3 1 (+ 3 n))))))))))
		(define (sets . names) (map (λ (s) (list (car s) `(La1i ,(cadr s)))) names))
		(define (from-q d p) `(Lsyl ,p ,(fst (up d))))
		(define (nat-w d) (pth (up d) 'anr 'anr))
		# the bound for z, which is STATE of the names GIVEN by IS, with the store and the memory AT; the run RUN from the environment ENV leaves W
		(define (land d given state is at nat w env run)
			(renamed given (λ (lf rl eq)
				(renamed `((z . (mEqTrd ,is (opsSym ,(eq state))))) (λ (lf2 rl2 eq2)
					(rl2 `(skc_within P R z (pAdd N J) ,w) (all-of at `(Lmpd (iand (iand (iand ,(pth (up d) 'anr 'anl) (La1i hJ)) ,nat) ,env) ,run))))))))
		(define (env-set d) `(Lsyl skvOf ,(at d 1)))

		(theorem F skcLetAll ((Q wff) (P R N J I W G X F K class) (bound h m g w e z k t v i n e2 x f j r9 q9 u9 a9 f9 w9 x9 y9 set) (hX #"xSet X") (hF #"xSet F") (hK #"xSet K")
				(hJ #"pNat J") (hj #"pAdd J u1 = I") (go #"Q /\ yo_op P F h m G v i n e2 -> skc_run P R N J W (yb_set G X v) K"))
			#"Q -> skc_run P R N I W G (yb_let X F K)"
			(stepped (pS (num 5) 'hX 'hF 'hK) '(Lsyl skcNoMore anr) (no-ask 5 (pS 'hX 'hF 'hK)) (sets '(x hX) '(f hF) '(j hK)) '(yb_let x f j)
				(λ (step rl n) `(Lsyl (!! skcLetStep k t v n i e2) ,step))
				(λ (inv d given)
					(uses '(v n i e2) inv
						(land d given '(yo_state i n (yb_set g x v) j) (snd 'anr) '(i n) (nat-w d) 'W `(Lsyl skvSetSet (iand ,(env-set d) (La1i (iani hX ,V))))
							`(Lsyl go (iand ,(fst (up d)) ,(renamed given (λ (lf rl eq) (lf '(yo_op P f h m g v i n e2) (fst 'anr)))))))))))
		(theorem F pub skc_letAny ((Q wff) (P R N J I W G X F K class) (bound v set) (hX #"xSet X") (hF #"xSet F") (hK #"xSet K") (hJ #"pNat J") (hj #"pAdd J u1 = I")
				(go #"Q -> skc_run P R N J W (yb_set G X v) K"))
			#"Q -> skc_run P R N I W G (yb_let X F K)"
			(with-dummies ,(names-of 22) '(skcLetAll hX hF hK hJ hj (Lsyl go anl))))
		(theorem F skcLetOne ((Q wff) (P R N J I W G X F K C class) (bound h m v i n e2 set) (hX #"xSet X") (hF #"xSet F") (hK #"xSet K") (hJ #"pNat J") (hj #"pAdd J u1 = I")
				(op #"Q -> skv_op P F h m G C h m") (go #"Q -> skc_run P R N J W (yb_set G X C) K"))
			#"Q /\ yo_op P F h m G v i n e2 -> skc_run P R N J W (yb_set G X v) K"
			(renamed `((v . ,(fst (fst '(Lsyl skvOpOnly (iand (Lsyl op anl) anr)))))) (λ (lf rl eq) (rl '(skc_run P R N J W (yb_set G X v) K) '(Lsyl go anl)))))
		(theorem F pub skc_let ((Q wff) (P R N J I W G X F K C class) (bound h m set) (hX #"xSet X") (hF #"xSet F") (hK #"xSet K") (hJ #"pNat J") (hj #"pAdd J u1 = I")
				(op #"Q -> skv_op P F h m G C h m") (go #"Q -> skc_run P R N J W (yb_set G X C) K"))
			#"Q -> skc_run P R N I W G (yb_let X F K)"
			(with-dummies ,(names-of 21) '(skcLetAll hX hF hK hJ hj (skcLetOne hX hF hK hJ hj op go))))

		(theorem F skcDoAll ((Q wff) (P R N J I W G F K class) (bound h m g w e z k t v i n e2 f j r9 q9 u9 a9 f9 w9 x9 y9 set) (hF #"xSet F") (hK #"xSet K") (hJ #"pNat J") (hj #"pAdd J u1 = I")
				(go #"Q -> skc_run P R N J W G K"))
			#"Q -> skc_run P R N I W G (yb_do F K)"
			(stepped (pS (num 6) 'hF 'hK) '(Lsyl skcNoMore anr) (no-ask 6 (pS 'hF 'hK)) (sets '(f hF) '(j hK)) '(yb_do f j)
				(λ (step rl n) `(Lsyl (!! skcDoStep k t v n i e2) ,step))
				(λ (inv d given) (uses '(v n i e2) inv (land d given '(yo_state i n g j) (snd 'anr) '(i n) (nat-w d) 'W (env-set d) (from-q d 'go))))))
		(theorem F pub skc_do ((Q wff) (P R N J I W G F K class) (hF #"xSet F") (hK #"xSet K") (hJ #"pNat J") (hj #"pAdd J u1 = I")
				(go #"Q -> skc_run P R N J W G K"))
			#"Q -> skc_run P R N I W G (yb_do F K)" (with-dummies ,(names-of 22) '(skcDoAll hF hK hJ hj go)))

		(define (bit b) `(pr (yb_bv u1) ,b))
		(theorem F skcBranchAll ((Q wff) (P R N J I W G C K L class) (bound h m g w e z k t c i j r9 q9 u9 a9 f9 w9 x9 y9 set) (hC #"xSet C") (hK #"xSet K") (hL #"xSet L")
				(hJ #"pNat J") (hj #"pAdd J u1 = I") (yes #"Q /\ yb_at G C (yb_bv u1) u1 -> skc_run P R N J W G K") (no #"Q /\ yb_at G C (yb_bv u1) mz -> skc_run P R N J W G L"))
			#"Q -> skc_run P R N I W G (yb_branch C K L)"
			(stepped (pS (num 7) 'hC 'hK 'hL) '(Lsyl skcNoMore anr) (no-ask 7 (pS 'hC 'hK 'hL)) (sets '(c hC) '(i hK) '(j hL)) '(yb_branch c i j)
				(λ (step rl n) `(Lsyl (!! skcBranchStep k t) ,step))
				(λ (inv d given)
					(let ((side (λ (body b go)
							(land d given `(yo_state h m g ,body) (snd 'anr) '(h m) (nat-w d) 'W (env-set d)
								`(Lsyl ,go (iand ,(fst (up d)) ,(renamed given (λ (lf rl eq) (lf `(yb_at g c (yb_bv u1) ,b) (fst 'anr))))))))))
						(split inv (side 'i 'u1 'yes) (side 'j 'mz 'no))))))
		(theorem F pub skc_branch ((Q wff) (P R N J I W G C K L class) (hC #"xSet C") (hK #"xSet K") (hL #"xSet L") (hJ #"pNat J") (hj #"pAdd J u1 = I")
				(yes #"Q -> skc_run P R N J W G K") (no #"Q -> skc_run P R N J W G L"))
			#"Q -> skc_run P R N I W G (yb_branch C K L)" (with-dummies ,(names-of 19) '(skcBranchAll hC hK hL hJ hj (Lsyl yes anl) (Lsyl no anl))))
		(define bit-type `(xSetP ,(num 0) ,(num 1)))
		(define (other-bit n) `(sylc absurd (La1i ,(ne n (- 1 n))) (opsSym ,(snd `(Lsyl (skvTyped ,bit-type ,(num n) ,bit-type ,(num (- 1 n))) (iand (Lsyl at anl) anr))))))
		(theorem F pub skc_branch1 ((Q wff) (P R N J I W G C K L class) (hC #"xSet C") (hK #"xSet K") (hL #"xSet L") (hJ #"pNat J") (hj #"pAdd J u1 = I")
				(at #"Q -> skv_is G C (pr (yb_bv u1) u1)") (go #"Q -> skc_run P R N J W G K"))
			#"Q -> skc_run P R N I W G (yb_branch C K L)" (with-dummies ,(names-of 19) `(skcBranchAll hC hK hL hJ hj (Lsyl go anl) ,(other-bit 1))))
		(theorem F pub skc_branch0 ((Q wff) (P R N J I W G C K L class) (hC #"xSet C") (hK #"xSet K") (hL #"xSet L") (hJ #"pNat J") (hj #"pAdd J u1 = I")
				(at #"Q -> skv_is G C (pr (yb_bv u1) mz)") (go #"Q -> skc_run P R N J W G L"))
			#"Q -> skc_run P R N I W G (yb_branch C K L)" (with-dummies ,(names-of 19) `(skcBranchAll hC hK hL hJ hj ,(other-bit 0) (Lsyl go anl))))

		(theorem F skcArgsSetOf ((G A class) (bound g a set) (hA #"xSet A")) #"xSet G -> xSet (yb_args G A)" `(Lsyl (!! skrArgsSet g a) (iand (iand Lid (La1i hA)) ,refl)))
		(theorem F skcJumpAll ((Q wff) (P R N J I W G B A S L class) (bound h m g w e z k t j s a b g0 a0 r9 q9 u9 a9 f9 w9 x9 y9 set) (hB #"xSet B") (hA #"xSet A") (hS #"xSet S") (hL #"xSet L")
				(hJ #"pNat J") (hj #"pAdd J u1 = I") (at #"Q -> skv_is P B (pr S L)") (go #"Q -> skc_run P R N J W (yb_args G A) L"))
			#"Q -> skc_run P R N I W G (yb_jump B A)"
			(stepped (pS (num 8) 'hB 'hA) '(Lsyl skcNoMore anr) (no-ask 8 (pS 'hB 'hA)) (sets '(b hB) '(a hA)) '(yb_jump b a)
				(λ (step rl n) `(Lsyl (!! skcJumpStep k t j s hS hL) (iand ,(rl '(skv_is P b (pr S L)) (from-q (+ n 2) 'at)) ,step)))
				(λ (inv d given) (note inv (land d given '(yo_state h m (yb_args g a) L) 'anr '(h m) (nat-w d) 'W `(Lsyl (!! skcArgsSetOf g0 a0 hA) ,(env-set d)) (from-q d 'go))))))
		(theorem F pub skc_jump ((Q wff) (P R N J I W G B A S L class) (hB #"xSet B") (hA #"xSet A") (hS #"xSet S") (hL #"xSet L")
				(hJ #"pNat J") (hj #"pAdd J u1 = I") (at #"Q -> skv_is P B (pr S L)") (go #"Q -> skc_run P R N J W (yb_args G A) L"))
			#"Q -> skc_run P R N I W G (yb_jump B A)" (with-dummies ,(names-of 22) '(skcJumpAll hB hA hS hL hJ hj at go)))
		# A name of the environment of a block, whatever the other arguments are
		(theorem F skcArgsAt ((G M N X C class) (bound n w x y set)) #"skv_is M N X /\ skv_is G X C -> skv_is (yb_args G M) N C"
			`(!! skvI n w (Lsyl skv_name anl) (Lsyl skv_set anr) (bitrd (La1i (!! skvArgsAt x))
				(ibid
					,(case-ex '(x) `(Lsyl skv_only (iand ,(pth (up 2) 'anr) (mpbid (Lsyl skrElL (Lsyl xEq1 (Lsyl skv_only (iand ,(pth (up 2) 'anl) (mpbid (Lsyl skrElL (Lsyl xEq1 ,(at 2 1))) ,(fst 'anr)))))) ,(snd 'anr)))))
					(exp (!! opsUse y (Lsyl skv_name ,(pth (up 2) 'anr)) (!! xPut x ,V (iand
						(mpbird (Lsyl skrElL (Lsyl xEq1 ,(at 4 1))) (mpbird (Lsyl skrElL (Lsyl xEq2 (mEqTrd anr ,(at 4 3)))) (Lsyl skv_val ,(pth (up 4) 'anl))))
						(mpbird (Lsyl skrElL (sylc xPairEq (mEqTrd anr ,(at 4 3)) ,(at 4 2))) (Lsyl skv_val ,(pth (up 4) 'anr)))))))))))
		(theorem F pub skc_argsAt ((G M N X C class)) #"skv_is M N X /\ skv_is G X C -> skv_is (yb_args G M) N C" (named 'skcArgsAt))

		# A ref_new asks for its octets once; then the object is there, or there is no memory
		(theorem F skcNewAsk ((X Y G C D A E H1 K1 class) (g w set) (bound r b j a c d x y r9 q9 u9 a9 f9 w9 x9 y9 set)
				(hC #"xSet C") (hD #"xSet D") (hB #"xSet H1") (hA #"xSet A") (hF #"xSet K1") (hE #"xSet E") (hX #"xSet X") (hY #"xSet Y"))
			#"(g = G /\ (skv_is G C (pr (yb_bv u40) X) /\ skv_is G D (pr (yb_bv u40) Y))) /\ skc_asks g (yo_new C D H1 A K1 E) w -> w = pAdd (pMul u8 X) Y"
			(with-sets (sets '(r hC) '(b hD) '(j hB) '(a hA) '(c hF) '(d hE) '(x hX) '(y hY)) (λ (n lf rl eq)
				(lf '(= w (pAdd (pMul u8 x) y)) `(Lsyl (!! skcAskNew r9 q9 u9 a9 f9 w9 x9 y9) (iand
					,(renamed (cons `(g . ,(fst (fst (up n)))) (zip (λ (s i) (cons s (at n i))) '(r b j a c d x y) (iota 1 1 9)))
						(λ (lf rl eq) (rl '(and (skv_is g r (pr (yb_bv u40) x)) (skv_is g b (pr (yb_bv u40) y))) (snd (fst (up n))))))
					,(rl '(skc_asks g (yo_new r b j a c d) w) (snd (up n)))))))))
		(theorem F skcNewAll ((Q wff) (P R N J I W U G C D B A E M X Y S L S2 L2 class) (bound h m g w e z k t u i o s r b j a c d x y g0 a0 r9 q9 u9 a9 f9 w9 x9 y9 k9 l9 o8 i8 p q set)
				(hC #"xSet C") (hD #"xSet D") (hB #"xSet B") (hA #"xSet A") (hE #"xSet E") (hM #"xSet M") (hX #"xSet X") (hY #"xSet Y")
				(hS #"xSet S") (hL #"xSet L") (hS2 #"xSet S2") (hL2 #"xSet L2") (hJ #"pNat J") (hj #"pAdd J u1 = I")
				(le #"Q /\ pNat W -> (pNat (pAdd (pMul u8 X) Y) /\ pNat U) /\ ~ paLT W (pAdd (pAdd (pMul u8 X) Y) U)")
				(cnt #"Q -> skv_is G C (pr (yb_bv u40) X) /\ skv_is G D (pr (yb_bv u40) Y)")
				(at #"Q -> skv_is P B (pr S L) /\ skv_is P E (pr S2 L2)")
				(go #"Q -> skc_run P R N J U (yo_newArgs G A o) L") (no #"Q -> skc_run P R N J U (yb_args G M) L2"))
			#"Q -> skc_run P R N I W G (yo_new C D B A E M)"
			(let ((nat-u (λ (d) (pth `(Lsyl le (iand ,(fst (up d)) ,(nat-w d))) 'anl 'anr))))
				(stepped (pS (num 12) 'hC 'hD '(xSetP hB hA) 'hE 'hM) 'le
					`(Lsyl (!! skcNewAsk r b j a c d x y ,@ask-names hC hD hB hA hE hM hX hY) (iand (iand ,(at 2 1) (Lsyl cnt ,(fst (up 2)))) anr))
					(sets '(r hC) '(b hD) '(j hB) '(a hA) '(c hE) '(d hM)) '(yo_new r b j a c d)
					(λ (step rl n) `(Lsyl (!! skcNewStep k t u i o s r9 q9 u9 a9 f9 w9 x9 y9 k9 l9 o8 i8 p q hS hL hS2 hL2)
						(iand ,(rl '(and (skv_is P j (pr S L)) (skv_is P c (pr S2 L2))) (from-q (+ n 2) 'at)) ,step)))
					(λ (inv d given)
						(el2 inv
							(case-ex '(i o) (land d given '(yo_state i m (yo_newArgs g a o) L) 'anr '(i m) (nat-u d) 'U `(Lsyl (!! skrNewArgsC g0 a0 hA ,V) ,(env-set d)) (from-q d 'go)))
							`(exp ,(land d given '(yo_state h m (yb_args g d) L2) 'anr '(h m) (nat-u d) 'U `(Lsyl (!! skcArgsSetOf g0 a0 hM) ,(env-set d)) (from-q d 'no))))))))
		(theorem F pub skc_new ((Q wff) (P R N J I W U G C D B A E M X Y S L S2 L2 class) (bound o set)
				(hC #"xSet C") (hD #"xSet D") (hB #"xSet B") (hA #"xSet A") (hE #"xSet E") (hM #"xSet M") (hX #"xSet X") (hY #"xSet Y")
				(hS #"xSet S") (hL #"xSet L") (hS2 #"xSet S2") (hL2 #"xSet L2") (hJ #"pNat J") (hj #"pAdd J u1 = I")
				(le #"Q /\ pNat W -> (pNat (pAdd (pMul u8 X) Y) /\ pNat U) /\ ~ paLT W (pAdd (pAdd (pMul u8 X) Y) U)")
				(cnt #"Q -> skv_is G C (pr (yb_bv u40) X) /\ skv_is G D (pr (yb_bv u40) Y)")
				(at #"Q -> skv_is P B (pr S L) /\ skv_is P E (pr S2 L2)")
				(go #"Q -> skc_run P R N J U (yo_newArgs G A o) L") (no #"Q -> skc_run P R N J U (yb_args G M) L2"))
			#"Q -> skc_run P R N I W G (yo_new C D B A E M)"
			(with-dummies ,(names-of 35) '(skcNewAll hC hD hB hA hE hM hX hY hS hL hS2 hL2 hJ hj le cnt at go no)))
))
