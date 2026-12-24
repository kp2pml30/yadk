(define-library (example link rules)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(model yair link tac)
		(only (model yair link step) V vars inj iands state-eq)
		(only (model yair link rel) wait-set types-set at-set)
		(only (model yair link match) out-set)
		(prefix (only (example link run) F) example/link/run:))
	(export F reply reply-proof call-proof wait-proof exit-proof)
	(begin
		(define F (unit "example/link/rules"))
		(import-unit F example/link/run:F)
		(define Z '(xSetN pZeroNat))
		(define (str . xs) (foldr string-append "" xs))
		(define T "(yl_step P N X Q R)")
		(define O "(yl_open P N)")
		(define (mEqT a b) `(mEqTrd ,a ,b))
		(define (set-eq p) `(Lsyl (bi1i mSetEq) ,p))
		(define (until-at eq p) `(mpbird (Lsyl congr_yl_until ,(iands same same same same eq)) ,p))

		# a step of the open program where the closed one has a step
		(theorem F lkYoOnly ((P N X Q R class) (h m g k e t e0 t0 set))
			(str "pr (yo_state h m g k) (pr e0 t0) e. yo_step " O " /\\ pr (yo_state h m g k) (pr e t) e. " T " -> pr (yo_state h m g k) (pr e t) e. yo_step " O)
			(named (el '(Lsyl ylStepE anr) (el-or
				(leaf 'anr)
				(el-ex '(b c) (leaf `(Lsyl (ylNoYo ,V) (iand (orld ,(fst (fst 'anr))) ,(fst (up 1))))))
				(el-ex '(b c) (leaf `(Lsyl (ylNoYo ,(vars 2)) (iand (orrd ,(fst (fst 'anr))) ,(fst (up 1))))))))))
		(theorem F lkYoOnlyC ((P N X Q R J E0 W0 class) (h m g e t set) (hJ #"xSet J") (hE #"xSet E0") (hW #"xSet W0"))
			(str "pr (yo_state h m g J) (pr E0 W0) e. yo_step " O " /\\ pr (yo_state h m g J) (pr e t) e. " T " -> pr (yo_state h m g J) (pr e t) e. yo_step " O)
			(wits '((k hJ) (e0 hE) (t0 hW))
				(let ((j (state-eq same same same (at 3 1))))
					`(sylc xElL (Lsyl xEq1 ,j) (Lsyl lkYoOnly
							(iand (sylc xElL (opsSym ,(cong2 j (cong2 (at 3 2) 'anr))) ,(fst (up 3))) (sylc xElL (Lsyl xEq1 (opsSym ,j)) ,(snd (up 3)))))))))
		(define (at-names k) (state-eq (at 3 1) (at 3 2) (at 3 3) k))
		(theorem F lkStepO ((P N X Q R class) (h m g k e t set)) (str "ylOut N X Q h m g k e t -> pr (yo_state h m g k) (pr e t) e. " T)
			(wits `((h1 ,V) (m1 ,V) (g1 ,V))
				`(sylc xElL (Lsyl xEq1 ,(at-names same)) (Lsyl (!! ylStepO h1 m1 g1)
						(mpbird (Lsyl congr_ylOut ,(iands same same same (at 3 1) (at 3 2) (at 3 3) same same same)) ,(up 3))))))
		(theorem F lkStepA ((P N X Q R class) (h m g k e t set)) (str "ylAns " O " N R h m g k e t -> pr (yo_state h m g k) (pr e t) e. " T)
			(wits `((h1 ,V) (m1 ,V) (g1 ,V))
				`(sylc xElL (Lsyl xEq1 ,(at-names same)) (Lsyl (!! ylStepA h1 m1 g1)
						(mpbird (Lsyl congr_ylAns ,(iands same same same (at 3 1) (at 3 2) (at 3 3) same same same)) ,(up 3))))))
		(theorem F lkYoT ((P N X Q R J E W class) (h m g set) (hJ #"xSet J") (hE #"xSet E") (hW #"xSet W"))
			(str "pr (yo_state h m g J) (pr E W) e. yo_step " O " -> pr (yo_state h m g J) (pr E W) e. " T)
			(wits '((k hJ) (e hE) (t hW))
				(let ((e (cong2 (state-eq same same same (at 3 1)) (cong2 (at 3 2) 'anr))))
					`(sylc xElL ,e (Lsyl ylStepY (sylc xElL (opsSym ,e) ,(up 3)))))))
		(theorem F lkInZ ((T K Z V class) (y set)) #"y ec. Z -> yl_until T K Z V y"
			`(Lsyl (bi2i (!! ylUntilAt x1 y1 s1 l1)) @ !! iald x1 @ !! iald y1 @ exp @ exp
				(Lmpd (Lsyl (!! ylHead t1) anr) (eord
					(exp (orld (mpbird (Lsyl xClel ,(set-eq `(mEqTrd anr ,(at 3 1)))) ,(up 3))))
					,(case-ex '(t1)
						`(sylc absurd ,(snd `(Lsyl (bi1i ylOffAt) ,(fst 'anr))) (mpbird (Lsyl xClel ,(set-eq (at 3 1))) ,(up 3))))))))

		# An answer: the environment n of the types S goes to the block j, whose body is q
		(define answered "((yl_fun n /\\ yb_types n = S) /\\ (skv_is g k (pr (yb_code S) j) /\\ skv_is P j (pr S q)))")
		(theorem F lkBackE ((P S class) (g k i m n t j q set) (hS #"xSet S")) (str answered " /\\ yl_back P g k i m n t -> t = yo_state i m n q")
			(named (el '(Lsyl anr anr) (el-ex '(j1 q1) (leaf
				(let ((ty (snd (fst (fst (up 1))))))
					(note (snd `(Lsyl (skvTyped ,(pS (num 1) 'hS) ,V ,(pS (num 1) types-set) ,V)
								(iand ,(fst (snd (fst (up 1)))) ,(fst (fst 'anr)))))
						`(mEqTrd ,(snd (at 2 1)) ,(state-eq same same same
								(snd `(Lsyl (skvTyped hS ,V ,types-set ,V)
										(iand ,(snd (snd (fst (up 2)))) (sylc xElL (Lsyl xEq1 anr) ,(snd (fst (at 2 1))))))))))))))))
		(theorem F lkBackI ((P S class) (g k i m n t j q set)) (str answered " /\\ t = yo_state i m n q -> yl_back P g k i m n t")
			(named
				(let ((ty (snd (fst (fst (up 2))))))
					`(iand ,(fst (fst 'anl)) ,(put-as 'j1 V (put-as 'q1 V
								`(iand
									(iand (sylc xElL (Lsyl xEq2 ,(cong2 `(Lsyl xEq2 (opsSym ,ty)) `(opsSym ,(at 2 1)))) (Lsyl skv_val ,(fst (snd (fst (up 2))))))
										(sylc xElL ,(cong2 `(opsSym ,(at 2 1)) (cong2 `(opsSym ,ty) '(opsSym anr))) (Lsyl skv_val ,(snd (snd (fst (up 2)))))))
									(mEqTrd ,(snd (up 2)) ,(state-eq same same same '(opsSym anr))))))))))

		# The last jump of a module
		(theorem F lkOnly ((G N W X class) (hX #"xSet X")) #"skv_is G N W /\ pr N X e. G -> X = W"
			(wits '((v hX)) `(mEqTrd (opsSym anr) (Lsyl skv_only (iand ,(fst 'anl) (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(snd 'anl)))))))
		(define reply (str "((yb_argsOk g2 a /\\ yb_args g2 a = n) /\\ (skv_is g2 d w /\\ skv_is g k w))"))
		# the entry at 1 of the 2 names, by the value FROM, from that at the other, by the value TO
		(define (moved from to set p) `(sylc xElL (Lsyl xEq2 (opsSym (Lsyl (lkOnly ,set) (iand ,from ,p)))) (Lsyl skv_val ,to)))
		(define (code-of ty) `(Lsyl xEq1 (Lsyl xEq2 ,ty)))
		(define typed-set (list 'xSetP (pS (num 1) types-set) V))
		(theorem F lkReplyDo ((P class) (g k i m g2 n a d w t set) (bound r set))
			(str reply " /\\ yl_back P g k i m n t -> E. r pr (yo_state i m g2 (yb_jumpInd d a)) (pr mz r) e. yo_step P")
			(let ((args-set 'abp_sjSetArgs))
				(named (el (snd 'anr) (el-ex '(j1 q1) (leaf
					(let ((ty `(Lsyl congr_yb_types ,(snd (fst (fst (up 1)))))))
						(put-as 'r (pS V V args-set V)
							`(sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym anr)))
								(Lsyl (obp_jumpInd ,V ,V ,V ,V ,V ,V ,V ,args-set)
									(iand ,(fst (fst (fst (up 2))))
										(iand
											(sylc xElL (Lsyl xEq2 ,(code-of `(opsSym ,(list 'Lsyl ty 'anl))))
												,(moved (snd (snd (fst (up 2)))) (fst (snd (fst (up 2)))) typed-set (fst (fst (at 2 1)))))
											(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(list 'Lsyl ty 'anl)))) ,(snd (fst (at 2 1))))))))))))))))
		(theorem F lkReplyE ((P class) (g k i m g2 n a d w e t set))
			(str reply " /\\ pr (yo_state i m g2 (yb_jumpInd d a)) (pr e t) e. yo_step P -> yl_fun n -> e = mz /\\ yl_back P g k i m n t")
			(let ((args-set 'abp_sjSetArgs))
				(named `(exp ,(wits `((k1 ,(pS (num 9) V V)) (t1 ,(vars 2)))
					(uses '(j1 q1)
						`(Lsyl anr (sylc (!! obp_jumpIndE j1 q1) ,(at 2 1)
							(sylc xElL ,(cong2 (state-eq same same same `(opsSym ,(at 2 1))) '(opsSym anr)) ,(snd (fst (up 2))))))
						(let* ((ar (snd (fst (fst (up 4))))) (ty `(Lsyl congr_yb_types ,ar)) (e2 (inj V V Z (pS V V args-set V) (tr2 (at 3 2) (snd 'anr)))))
							`(iand ,(fst e2)
								(iand ,(snd (up 3)) ,(put-as 'j2 V (put-as 'q2 V
											`(iand
												(iand
													(sylc xElL (Lsyl xEq2 ,(cong2 `(Lsyl xEq2 ,(list 'Lsyl ty (up 2))) `(opsSym ,(at 2 1))))
														,(moved (fst (snd (fst (up 6)))) (snd (snd (fst (up 6)))) `(xSetP ,(pS (num 1) `(yoTypesSetC ,args-set)) ,V) (fst (fst (at 3 1)))))
													(sylc xElL ,(cong2 `(opsSym ,(at 2 1)) (cong2 (list 'Lsyl ty (up 2)) '(opsSym anr))) ,(snd (fst (at 3 1)))))
												(mEqTrd ,(list 'Lsyl (snd e2) (up 2)) ,(state-eq same same (list 'Lsyl ar (up 2)) '(opsSym anr)))))))))))))))
		(theorem F lkAnsI ((P R K C H M G U class) (y f k i n a t l set))
			#"(y = pr t l /\ pr C (pr (yl_at H M G) (pr f (pr k (yl_at i n a)))) e. R) /\ (yl_back P G k i n a t /\ pr (pr f U) l e. K) -> y ec. yl_answers P R K C H M G U"
			`(Lsyl (bi2i (!! ylAnswersAt f1 k1 i1 n1 a1 t1 l1))
				,(foldr (λ (x p) (put-as x V p))
					(let ((e (λ (i) `(opsSym ,(at 7 i)))))
						`(iand
							(iand (mEqTrd ,(fst (fst (up 7))) ,(cong2 (e 6) (e 7)))
								(sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,(cong2 (e 1) (cong2 (e 2) (cong2 (cong2 (e 3) (e 4)) (e 5)))))) ,(snd (fst (up 7)))))
							(iand (mpbird (Lsyl congr_yl_back ,(iands same same (at 7 2) (at 7 3) (at 7 4) (at 7 5) (at 7 6))) ,(fst (snd (up 7))))
								(sylc xElL ,(cong2 `(Lsyl xEq1 ,(e 1)) (e 7)) ,(snd (snd (up 7)))))))
					'(f1 k1 i1 n1 a1 t1 l1))))
		(define (reply-proof by)
			(let*
				((hyp (λ (d) (fst (fst (up d))))) (row (λ (d) (fst (snd (fst (up d)))))) (ready (λ (d) (snd (snd (fst (up d)))))) (last (λ (d) (snd (up d)))))
				(named (by (wits `((s ,(pS V V V (num 9) V V)))
					(uses '(t) `(Lmpd ,(row 1) (Lsyl (!! ylReadyE t) ,(ready 1)))
						(uses '(r1) `(Lsyl (!! lkReplyDo r1) (iand ,(hyp 2) anr))
							`(!! lk_step p e r l2
								,(put-as 'p (pS Z V) `(sylc xElL ,(cong2 `(opsSym ,(at 4 1)) '(opsSym anr)) (Lsyl (lkYoT ,(pS (num 9) V V) ,Z ,V) ,(at 4 3))))
								(iand ,(fst (fst (last 3))) (mEqTrd ,(snd (last 3)) (Lsyl xEq1 (opsSym ,(at 3 1)))))
								,(note `(Lmpd ,(fst (at 5 2))
										(Lsyl lkReplyE
											(iand ,(hyp 5)
												(Lsyl (lkYoOnlyC ,(pS (num 9) V V) ,Z ,V) (iand ,(at 5 3) (sylc xElL (Lsyl xEq1 ,(at 5 1)) ,(at 5 4)))))))
									(let ((l-is (split (at 6 5) (snd 'anr) `(sylc absurd ,(fst 'anr) ,(fst (at 2 1))))))
										(wits `((y3 ,(vars 2)))
											(until-at '(opsSym anr)
												`(Lsyl lkInZ (Lsyl lkAnsI
														(iand (iand (mEqTrd anr (Lsyl xEq2 ,(list 'Lsyl l-is 'anl))) ,(row 7))
															(iand ,(snd (at 7 6)) ,(snd (fst (last 7)))))))))))))))))))
		(theorem F pub lk_reply ((P N X Q S R K V class) (x h m g i g2 n f k a d w l y set))
			(str "(" reply " /\\ (pr x (pr (yl_at h m g) (pr f (pr k (yl_at i m n)))) e. R /\\ yl_ready " O " R x (pr h m) g)) /\\ ((pr V l e. K /\\ pr (pr f V) l e. K) /\\ y = pr (yo_state i m g2 (yb_jumpInd d a)) l) -> yl_until (yl_step P N X Q S) K (yl_answers " O " R K x h m g V) V y")
			(reply-proof (λ (p) p)))

		# A call and its answers
		(define (call-proof by)
			(let* ((of (λ (d p) (list 'Lsyl p (up d)))) (s-is (λ (d) (mEqT (at d 2) (state-eq same same same (at d 1))))))
				(named (by (wits `((k ,out-set) (s ,(vars 4)))
					`(!! lk_step p e r k2
						,(uses '(e) (of 2 'some)
							(wits `((t ,(pS V V V wait-set)))
								(put-as 'p (vars 2)
									`(sylc xElL ,(cong2 `(opsSym ,(at 5 2)) '(opsSym anr))
										(Lsyl lkStepO ,(put-as 'b1 V (put-as 'c1 V
													`(iand (iand (mEqTrd ,(at 7 1) (Lsyl xEq2 (opsSym ,(at 7 6)))) (sylc xElL ,(cong2 `(opsSym ,(at 7 6)) `(Lsyl xEq2 (opsSym ,(at 7 7)))) ,(of 7 'row)))
														(iand (sylc xElL (Lsyl xEq1 (opsSym ,(at 7 7))) ,(at 7 3))
															(orrd (iand (mpbird (noteqd (Lsyl xClel ,(set-eq (at 7 7)))) ,(of 7 'back))
																	(mEqTrd ,(at 7 4) ,(state-eq same same same `(Lsyl congr_yl_wait ,(cong2 `(opsSym ,(at 7 6)) `(opsSym ,(at 7 7)))))))))))))))))
						(iand ,(fst (of 2 'hist)) (mEqTrd ,(snd (of 2 'hist)) (Lsyl xEq1 (opsSym (mEqTrd anr ,(state-eq same same same (at 2 1)))))))
						,(el `(Lsyl ylStepOut (iand ,(at 4 1) (sylc xElL (Lsyl xEq1 ,(at 4 2)) ,(at 4 3)))) (el-ex '(b1 d) (leaf
							(let* ((c-is `(Lsyl one (iand (iand ,(up 5) (sylc xElL (Lsyl xEq1 (opsSym ,(snd (inj (num 13) V (num 13) V (tr2 (at 5 1) (fst (fst 'anr))))))) ,(snd (fst 'anr)))) ,(fst (snd 'anr)))))
									(b-is (snd (inj (num 13) V (num 13) V (tr2 (at 5 1) (fst (fst 'anr))))))
									(went `(Lsyl go (iand ,(up 5) (sylc xElL (Lsyl xEq1 ,c-is) ,(fst (snd 'anr)))))))
								(split (snd (snd 'anr))
									`(sylc absurd ,(of 6 'back) (mpbid (Lsyl xClel ,(set-eq (of 1 c-is))) ,(fst 'anr)))
									(until-at
										(cong2 (mEqT (snd 'anr) `(Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq2 ,(cong2 `(opsSym ,(of 1 b-is)) (of 1 c-is)))))))
											(split (at 6 4) `(sylc absurd ,(fst (of 2 went)) ,(fst 'anr)) (snd 'anr)))
										(snd (of 1 went))))))))))))))
		(theorem F pub lk_call ((G wff) (P N X Q R K Z V class) (h m g b c l x set) (bound e d set)
				(row #"G -> pr b (pr (yb_types g) c) e. N") (one #"(G /\ pr b (pr (yb_types g) d) e. N) /\ pr d (pr (yl_at h m g) e) e. Q -> d = c") (back #"G -> ~ c ec. X")
				(some #"G -> E. e pr c (pr (yl_at h m g) e) e. Q") (hist #"G -> pr V l e. K /\ x = pr (yo_state h m g (yl_out b)) l")
				(go #"G /\ pr c (pr (yl_at h m g) e) e. Q -> ~ e = mz /\ yl_until (yl_step P N X Q R) K Z V (pr (yo_state h m g (yl_wait (pr b c))) (pr e l))"))
			(str "G -> yl_until " T " K Z V x")
			(call-proof (λ (p) p)))
		(define (wait-proof by)
			(let* ((of (λ (d p) (list 'Lsyl p (up d)))))
				(named (by (wits `((j ,wait-set) (s ,(vars 4)))
					`(!! lk_step p e r k2
						,(uses '(e k i n a) (of 2 'some)
							(uses '(t) `(Lmpd anr (Lsyl (!! ylReadyE t) ,(of 3 'ready)))
								(put-as 'p (vars 2)
									`(sylc xElL ,(cong2 `(opsSym ,(at 5 2)) '(opsSym anr))
										(Lsyl lkStepA ,(put-as 'b1 V (put-as 'c1 V
													`(iand (iand (mEqTrd ,(at 7 1) (Lsyl xEq2 ,(cong2 `(opsSym ,(at 7 6)) `(opsSym ,(at 7 7)))))
															(sylc xElL ,(cong2 `(opsSym ,(at 7 6)) `(Lsyl xEq2 (opsSym ,(at 7 7)))) ,(of 7 'row)))
														(iand (mpbird (Lsyl congr_yl_ready ,(iands same same (at 7 7) same same)) ,(of 7 'ready))
															,(ex '(k i n a) `(iand (sylc xElL (Lsyl xEq1 (opsSym ,(at 7 7))) ,(at 7 3)) ,(at 7 4))))))))))))
						(iand ,(fst (of 2 'hist)) (mEqTrd ,(snd (of 2 'hist)) (Lsyl xEq1 (opsSym (mEqTrd anr ,(state-eq same same same (at 2 1)))))))
						,(el `(Lsyl (ylStepWait ,(vars 2)) (iand ,(at 4 1) (sylc xElL (Lsyl xEq1 ,(at 4 2)) ,(at 4 3)))) (el-ex '(b1 c1) (el-and (el-and (el-ex '(k i n a) (leaf
							(let* ((c-is (snd (inj V V V V (snd (inj (num 14) (vars 2) (num 14) (vars 2) (tr2 (at 7 1) (fst (at 7 5))))))))
									(went `(Lsyl go (iand ,(up 7) (iand (sylc xElL (Lsyl xEq1 (opsSym ,c-is)) ,(fst 'anr)) ,(snd 'anr))))))
								(until-at (cong2 same (split (at 7 4) `(sylc absurd ,(fst (of 1 went)) ,(fst 'anr)) (snd 'anr))) (snd went)))))))))))))))
		(theorem F pub lk_wait ((G wff) (P N X Q R K Z V class) (h m g b c l x set) (bound e k i n a r set)
				(row #"G -> pr b (pr (yb_types g) c) e. N") (ready #"G -> yl_ready (yl_open P N) R c (pr h m) g")
				(some #"G -> E. e E. k E. i E. n E. a pr c (pr (yl_at h m g) (pr e (pr k (yl_at i n a)))) e. R")
				(hist #"G -> pr V l e. K /\ x = pr (yo_state h m g (yl_wait (pr b c))) l")
				(go #"G /\ (pr c (pr (yl_at h m g) (pr e (pr k (yl_at i n a)))) e. R /\ yl_back (yl_open P N) g k i n a r) -> ~ e = mz /\ yl_until (yl_step P N X Q R) K Z V (pr r (pr e l))"))
			(str "G -> yl_until " T " K Z V x")
			(wait-proof (λ (p) p)))

		# The end of a run
		(theorem F lkEnd ((P N X Q R K Z V class) (l y set)) (str "pr V l e. K /\\ y = pr mz l -> yl_until " T " K Z V y")
			(named (wits `((s ,Z))
				`(Lsyl (bi2i (!! ylUntilAt x1 y1 s1 l1)) @ !! iald x1 @ !! iald y1 @ exp @ exp
					,(let ((x-is `(mEqTrd ,(at 3 2) (mEqTrd ,(snd (up 3)) (Lsyl xEq1 (opsSym ,(at 3 1)))))) (ok `(Lsyl (ax_mp skrUbNe con2) ,(at 3 1))))
						(el '(Lsyl (!! ylHead t1) anr) (el-or
							(leaf `(orrd (Lsyl (!! lkGood s1 l1) (iand (iand (mEqTrd anr ,(list 'Lsyl x-is 'anl)) ,(list 'Lsyl ok 'anl)) ,(fst (up 4))))))
							(el-ex '(t1) (leaf
								(uses '(e1 r1 k1) `(Lsyl (!! ylRunE e1 r1 k1) (iand (iand ,(list 'Lsyl ok 'anl) ,(list 'Lsyl x-is 'anl)) ,(fst `(Lsyl (bi1i ylOffAt) ,(fst 'anr)))))
									`(Lsyl (ylStepMz ,(vars 2)) (iand ,(at 5 1) ,(fst (snd 'anr))))))))))))))

		(define (exit-proof by)
			(let ((body-set (pS (num 4) (num 3) V)) (bv (pS Z (num 64))))
				(named (by (wits `((s ,(pS V V V body-set)) (k ,body-set))
					`(!! lk_step p e r l2
						,(put-as 'p (pS (list 'xSetP (num 60) V) Z)
							`(sylc xElL ,(cong2 `(opsSym ,(at 3 1)) '(opsSym anr))
								(Lsyl (lkYoT ,body-set (xSetP ,(num 60) ,V) ,Z) (Lsyl (obp_exit ,V ,V ,V ,V ,V) (Lsyl skv_val ,(fst (fst (up 3))))))))
						(iand ,(fst (snd (fst (up 2)))) (mEqTrd ,(snd (up 2)) (Lsyl xEq1 (opsSym ,(at 2 1)))))
						,(wits `((t ,(vars 2)))
							(uses '(w1)
								`(sylc (!! obp_exitE w1) ,(at 5 2)
									(sylc xElL ,(cong2 (state-eq same same same `(opsSym ,(at 5 2))) '(opsSym anr))
										(Lsyl (lkYoOnlyC ,body-set (xSetP ,(num 60) ,V) ,Z)
											(iand (Lsyl (obp_exit ,V ,V ,V ,V ,V) (Lsyl skv_val ,(fst (fst (up 5))))) (sylc xElL (Lsyl xEq1 ,(at 5 1)) ,(at 5 3))))))
								(let ((ends (inj V V (list 'xSetP (num 60) V) Z (tr2 (at 6 5) (snd 'anr)))) (w-is (snd `(Lsyl (skvTyped ,bv ,V ,bv ,V) (iand ,(fst (fst (up 6))) ,(fst 'anr))))))
									(let ((e-is `(mEqTrd ,(fst ends) (Lsyl xEq2 ,w-is))))
										(wits `((l3 ,(pS (list 'xSetP (num 60) V) V)) (y3 ,(vars 2)))
											(until-at '(opsSym anr)
												`(Lsyl lkEnd
													(iand (sylc xElL (Lsyl xEq2 (opsSym ,(at 8 7))) ,(snd (snd (fst (up 8)))))
														(mEqTrd anr ,(cong2 (list 'Lsyl (snd ends) (up 2))
																(split (at 8 4)
																	`(sylc absurd (La1i (xPairNe ,(num 60))) (mEqTrd (opsSym ,(list 'Lsyl (fst ends) (up 3))) ,(fst 'anr)))
																	`(mEqTrd ,(snd 'anr) (mEqTrd (Lsyl xEq1 ,(list 'Lsyl e-is (up 3))) (opsSym ,(at 3 1)))))))))))))))))))))
		(theorem F pub lk_exit ((P N X Q R K Z V class) (h m g c w l x set))
			(str "(skv_is g c (pr (yb_bv u40) w) /\\ (pr V l e. K /\\ pr V (pr (linux_amd64_exitEvent w) l) e. K)) /\\ x = pr (yo_state h m g (linux_amd64_exit c)) l -> yl_until " T " K Z V x")
			(exit-proof (λ (p) p)))

		# The blocks of a program with open names
		(theorem F lkIsAt ((G N V class) (bound w set)) #"skv_is G N V <-> (xSet N /\ xSet V) /\ A. w (pr N w e. G <-> w = V)" '(ibii Lid Lid))
		(theorem F lkIsI ((G wff) (M N V class) (bound w set) (hN #"xSet N") (hV #"xSet V") (h1 #"G -> pr N V e. M") (h2 #"G /\ pr N w e. M -> w = V"))
			#"G -> skv_is M N V"
			'(Lsyl (bi2i (!! lkIsAt w)) (iand (La1i (iani hN hV)) (!! iald w (ibid (exp h2) (exp (sylc xElL (Lsyl xEq2 (opsSym anr)) (Lsyl h1 anl))))))))
		(define is-set (vars 2))
		(theorem F pub lk_block ((P N class) (b s q set)) (str "skv_is P b (pr s q) /\\ ~ yl_has N b -> skv_is " O " b (pr s q)")
			(named `(!! lkIsI w1 ,V ,is-set
				(Lsyl (ylOpenL ,(pS V V V)) (Lsyl skv_val anl))
				,(el `(Lsyl (ylOpenE ,V) anr) (el-or
					(leaf `(Lsyl skv_only (iand ,(fst (up 2)) anr)))
					(el-ex '(t d) (leaf `(sylc absurd ,(snd (up 2)) (Lsyl (yoHasI ,(vars 2)) ,(snd 'anr))))))))))
		(theorem F pub lk_blockOut ((P N class) (b s c set) (bound t d set) (one #"pr b (pr t d) e. N -> t = s"))
			(str "~ yl_has P b /\\ pr b (pr s c) e. N -> skv_is " O " b (pr s (yl_out b))")
			(named `(!! lkIsI w1 ,V ,(pS V out-set)
				(Lsyl (ylOpenR ,V) anr)
				,(el `(Lsyl (ylOpenE ,V) anr) (el-or
					(leaf `(sylc absurd ,(fst (up 2)) (Lsyl (yoHasI ,V) anr)))
					(el-ex '(t d) (leaf `(mEqTrd ,(fst 'anr) (Lsyl xEq1 (Lsyl one ,(snd 'anr)))))))))))
		(theorem F pub lk_blockIn ((P1 P2 N1 N class) (b s q set)) #"yl_fits P1 P2 N1 N /\ skv_is P2 b (pr s q) -> skv_is (yl_lo P1 P2 N) b (pr s q)"
			(let ((has (λ (d) `(Lsyl (yoHasI ,is-set) (Lsyl skv_val ,(snd (up d)))))))
				(named `(Lsyl lk_block (iand
					(!! lkIsI w1 ,V ,is-set
						(Lsyl (bi2i (!! ylOrAt z x ,(pS V V V))) (orrd (Lsyl skv_val anr)))
						(Lmpd (Lsyl (bi1i (!! ylOrAt z x ,(pS V V))) anr) (eord
							(exp (Lmpd ,(has 2) (sylc ylFits12 ,(fst (up 2)) (Lsyl (yoHasI ,V) anr))))
							(exp (Lsyl skv_only (iand ,(snd (up 2)) anr))))))
					(Lsyl inot (sylc ylFits2N anl ,(has 0))))))))
))
