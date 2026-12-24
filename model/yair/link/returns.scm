(define-library (model yair link returns)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(only (model yair link rel) wait-set types-set at-set)
		(only (model yair link run) nil-set set-eq)
		(prefix (only (model yair link halts) F) model/yair/link/halts:)
		(prefix (only (model yair link under) F) model/yair/link/under:))
	(export F)
	(begin
		(define F (unit "model/yair/link/returns"))
		(import-unit F model/yair/link/halts:F)
		(import-unit F model/yair/link/under:F)
		(define (str . xs) (foldr string-append "" xs))
		(define (sym p) `(opsSym ,p))
		(define (hist x l k) (str "(" x " = mz /\\ " k " = " l " \\/ ~ " x " = mz /\\ " k " = pr " x " " l ")"))

		# How 2 histories grow together
		(def F local rbLink ((D class) (a b q l set) (dummy x w set)) wff #"E. x E. w ((x = pr a b /\ io_chain x D w) /\ w = pr q l)")
		(def F local rbFrom ((G D H class) (a b set) (dummy x w u l set)) wff #"A. x A. w A. u A. l (((x = pr a b /\ io_chain x D w) /\ w = pr u l) /\ l ec. H -> u ec. G)")
		(theorem F rbFromE ((G D H class) (a b set) (bound q l set)) #"rbFrom G D H a b /\ (rbLink D a b q l /\ l ec. H) -> q ec. G"
			(named (uses '(x1 w1) (fst (snd 'Lid)) `(Lmpd (iand anr ,(snd (snd (up 1)))) ,(all-of '(x1 w1 q l) (fst (up 1)))))))
		(theorem F rbLink0 ((D class) (a b set)) #"T. -> rbLink D a b a b"
			(named (put-as 'x1 (vars 2) (put-as 'w1 (vars 2) `(iand (iand ,(at 2 1) (Lsyl ioR0 ,(to 'anr (at 2 1)))) anr)))))
		(theorem F rbLinkS ((D class) (a b q l q2 l2 v w set)) #"rbLink D a b q l /\ (iterEdge v w D /\ (v = pr q l /\ w = pr q2 l2)) -> rbLink D a b q2 l2"
			(named (uses '(x1 v1) 'anl (ex '(x1) (put-as 'w1 V
				`(iand (iand ,(fst (fst (at 2 1))) (Lsyl ioRS (iand ,(snd (fst (at 2 1)))
						(mpbird (bitrd (Lsyl edgeL ,(set-eq (to (snd (at 2 1)) (fst (snd (snd (up 2))))))) (Lsyl edgeR ,(set-eq 'anr))) ,(fst (snd (up 2)))))))
					(mEqTrd anr ,(snd (snd (snd (up 2)))))))))))
		(theorem F rbLinkC ((D class) (a b q l q2 l2 set)) #"(q2 = q /\ l2 = l) /\ rbLink D a b q l -> rbLink D a b q2 l2"
			(named (uses '(x1 w1) 'anr (ex '(x1 w1) `(iand ,(fst 'anr) (mEqTrd ,(snd 'anr) (opsSym ,(cong2 (fst (fst (up 1))) (snd (fst (up 1)))))))))))
		# 1 step from q and l, by BODY, a proof of a case of `yl_causeEdge` for u1, l1 and e1
		(define (by-edge body)
			(named (wits `((u1 ,V) (l1 ,V) (e1 ,V) (v1 ,(vars 2)) (w1 ,(vars 2)))
				(let ((v-is `(mEqTrd ,(at 5 4) ,(sym (cong2 (at 5 1) (at 5 2))))))
					`(Lsyl rbLinkS (iand ,(fst (up 5)) (iand (Lsyl (!! ylCauseI u1 l1 e1 f1 t1) (iand ,v-is ,body)) (iand ,(at 5 4) ,(at 5 5)))))))))
		(define (as-event p) `(Lsyl congr_yl_eventOf ,(iands same same p)))
		(define eu (cong2 (at 5 3) (at 5 1)))
		(define el2 (cong2 (at 5 3) (at 5 2)))
		(theorem F rbOwn ((Q R C class) (a b q l d p set)) #"rbLink (yl_causeEdge Q R C) a b q l /\ (yl_eventOf Q R d /\ p = pr d q) -> rbLink (yl_causeEdge Q R C) a b p l"
			(by-edge `(orld (orld (iand (mpbird ,(as-event (at 5 3)) ,(fst (snd (up 5))))
				(mEqTrd ,(at 5 5) ,(cong2 `(mEqTrd ,(snd (snd (up 5))) ,(sym eu)) (sym (at 5 2)))))))))
		(theorem F rbBoth ((Q R C class) (a b q l x p k set)) #"rbLink (yl_causeEdge Q R C) a b q l /\ (~ yl_eventOf Q R x /\ (p = pr x q /\ k = pr x l)) -> rbLink (yl_causeEdge Q R C) a b p k"
			(by-edge `(orld (orrd (iand (mpbird (noteqd ,(as-event (at 5 3))) ,(fst (snd (up 5))))
				(mEqTrd ,(at 5 5) ,(cong2 `(mEqTrd ,(fst (snd (snd (up 5)))) ,(sym eu)) `(mEqTrd ,(snd (snd (snd (up 5)))) ,(sym el2)))))))))
		(theorem F rbMore ((Q R C class) (a b q l d t x k set)) #"rbLink (yl_causeEdge Q R C) a b q l /\ ((q = pr d t /\ pr d x e. C) /\ k = pr x l) -> rbLink (yl_causeEdge Q R C) a b q k"
			(by-edge `(orrd ,(put-as 'f1 V (put-as 't1 V
				`(iand
					(iand (mEqTrd ,(at 7 1) (mEqTrd ,(fst (fst (snd (up 7)))) ,(sym (cong2 (at 7 6) (at 7 7))))) (sylc xElL ,(sym (cong2 (at 7 6) (at 7 3))) ,(snd (fst (snd (up 7))))))
					(mEqTrd ,(at 7 5) ,(cong2 (sym (at 7 1)) `(mEqTrd ,(snd (snd (up 7))) ,(sym (cong2 (at 7 3) (at 7 2))))))))))))
		(define (silent p q-is l-is) `(Lsyl rbLinkC (iand (iand ,q-is ,l-is) ,p)))
		(theorem F rbBothH ((Q R C class) (a b q l x p k set)) (str "rbLink (yl_causeEdge Q R C) a b q l /\\ (~ yl_eventOf Q R x /\\ (" (hist "x" "q" "p") " /\\ " (hist "x" "l" "k") ")) -> rbLink (yl_causeEdge Q R C) a b p k")
			(let ((hp (λ (d) (fst (snd (snd (up d)))))) (hk (λ (d) (snd (snd (snd (up d)))))))
				(split (hp 0)
					(split (hk 1) (silent (fst (up 2)) (snd (at 2 1)) (snd 'anr)) `(sylc absurd ,(fst 'anr) ,(fst (at 2 1))))
					(split (hk 1) `(sylc absurd ,(fst (at 2 1)) ,(fst 'anr))
						`(Lsyl rbBoth (iand ,(fst (up 2)) (iand ,(fst (snd (up 2))) (iand ,(snd (at 2 1)) ,(snd 'anr)))))))))
		(theorem F rbMoreH ((Q R C class) (a b q l d t x k set)) (str "rbLink (yl_causeEdge Q R C) a b q l /\\ ((q = pr d t /\\ (~ x = mz -> pr d x e. C)) /\\ " (hist "x" "l" "k") ") -> rbLink (yl_causeEdge Q R C) a b q k")
			(split (snd 'anr) (silent (fst (up 1)) same (snd 'anr))
				`(Lsyl rbMore (iand ,(fst (up 1)) (iand (iand ,(fst (fst (snd (up 1)))) (Lmpd ,(fst 'anr) ,(snd (fst (snd (up 1)))))) ,(snd 'anr))))))
		(def F yl_both ((dummy x y k l e set)) class #"relationClass x y (E. k E. l E. e (x = pr k l /\ y = pr (pr e k) (pr e l)))")
		(theorem F rbBothAt ((v w set) (bound k l e set)) #"iterEdge v w yl_both <-> E. k E. l E. e (v = pr k l /\ w = pr (pr e k) (pr e l))"
			(named `(!! relationAt x1 y1 (exp (!! exeqd k (!! exeqd l (!! exeqd e (aneqd (Lsyl Teqeq1 ,(eqs 'anl)) (Lsyl Teqeq1 ,(eqs 'anr))))))))))
		(theorem F rbTwo ((a b k l x k2 l2 set)) #"rbLink yl_both a b k l /\ (k2 = pr x k /\ l2 = pr x l) -> rbLink yl_both a b k2 l2"
			(named (wits `((u1 ,V) (l1 ,V) (e1 ,V) (v1 ,(vars 2)) (w1 ,(vars 2)))
				`(Lsyl rbLinkS (iand ,(fst (up 5)) (iand (Lsyl (bi2i (!! rbBothAt u1 l1 e1)) ,(ex '(u1 l1 e1) `(iand (mEqTrd ,(at 5 4) ,(sym (cong2 (at 5 1) (at 5 2))))
						(mEqTrd ,(at 5 5) ,(cong2 `(mEqTrd ,(fst (snd (up 5))) ,(sym eu)) `(mEqTrd ,(snd (snd (up 5))) ,(sym el2)))))))
					(iand ,(at 5 4) ,(at 5 5))))))))
		(theorem F rbTwoH ((a b k l x k2 l2 set)) (str "rbLink yl_both a b k l /\\ (" (hist "x" "k" "k2") " /\\ " (hist "x" "l" "l2") ") -> rbLink yl_both a b k2 l2")
			(split (fst 'anr)
				(split (snd (snd (up 1))) (silent (fst (up 2)) (snd (at 2 1)) (snd 'anr)) `(sylc absurd ,(fst 'anr) ,(fst (at 2 1))))
				(split (snd (snd (up 1))) `(sylc absurd ,(fst (at 2 1)) ,(fst 'anr)) `(Lsyl rbTwo (iand ,(fst (up 2)) (iand ,(snd (at 2 1)) ,(snd 'anr)))))))

		# The members of the set z of a run that goes on, off Z and with the history in H
		(theorem F rbEarlyE ((H class) (x l k set)) #"(yl_early H /\ k = pr x l) /\ k ec. H -> l ec. H"
			(named (wits `((x1 ,V) (l1 ,V) (k1 ,V))
				`(mpbid (Lsyl xClel ,(set-eq (at 3 2)))
					(Lmpd (Lsyl (!! ylMemR k1) (iand (mEqTrd ,(at 3 3) (mEqTrd ,(snd (fst (up 3))) ,(sym (cong2 (at 3 1) (at 3 2))))) (mpbird (Lsyl xClel ,(set-eq (at 3 3))) ,(snd (up 3)))))
						,(all-of '(x1 l1) (snd (fst (fst (up 3))))))))))
		(def F local rbNext ((R class) (z y set) (dummy w set)) wff #"E. w (w es. z /\ iterEdge y w R)")
		(theorem F rbOnE ((R class) (z set) (bound y set)) #"run_on R z /\ y es. z -> rbNext R z y" (named `(Lmpd anr ,(all-of '(y) 'anl))))
		(theorem F rbNotAt ((R Z class) (z set) (bound y set)) #"run_on (yl_off R Z) z /\ y es. z -> ~ y ec. Z"
			(named (uses '(w) 'rbOnE `(Lsyl anr (Lsyl (bi1i ylOffAt) ,(snd 'anr))))))
		(theorem F rbHeldIn ((T H Z class) (z s l set) (bound y set) (hE #"yl_early H")) #"(run_on (yl_off (yl_held T H) Z) z /\ y es. z) /\ (~ run_ub T s /\ y = pr s l) -> l ec. H"
			(named (uses '(w) (list 'Lsyl 'rbOnE 'anl)
				(note `(Lsyl (bi1i hlHeldAt) (Lsyl anl (Lsyl (bi1i ylOffAt) ,(snd 'anr))))
					(uses '(e t k) `(Lsyl (!! ylRunE e t k) (iand ,(snd (up 2)) ,(fst 'anr)))
						(note `(Lsyl hlInE (iand ,(snd (at 3 2)) ,(fst 'anr)))
							(split (snd (snd (at 4 3))) `(mpbid (Lsyl xClel ,(set-eq (snd 'anr))) ,(at 5 4))
								`(Lsyl rbEarlyE (iand (iand (La1i hE) ,(snd 'anr)) ,(at 5 4))))))))))
		# What a step has to give for `run_endlessSim`
		(def F local rbGo ((S J class) (z v set) (dummy w t set)) wff #"E. w E. t ((t es. z /\ iterEdge v w S) /\ iterEdge w t J)")
		(theorem F rbGoI ((S J class) (z v w t set)) #"(t es. z /\ iterEdge v w S) /\ iterEdge w t J -> rbGo S J z v"
			(named (put-as 'w1 V (put-as 't1 V `(iand
				(iand (mpbird (Lsyl elemEq ,(set-eq 'anr)) ,(fst (fst (up 2)))) (mpbird (Lsyl edgeR ,(set-eq (at 2 1))) ,(snd (fst (up 2)))))
				(mpbird (bitrd (Lsyl edgeL ,(set-eq (at 2 1))) (Lsyl edgeR ,(set-eq 'anr))) ,(snd (up 2))))))))

		# The history of an answer does not matter for where it is
		(theorem F rbEvery ((A class) (hA #"xSet A")) #"T. -> A e. ylEvery" (named (wits '((z1 hA)) '(Lsyl (!! ylMemR z1) (iand anr (La1i ylEveryIn))))))
		(theorem F rbAnsAny ((P R K C H M G U class) (a y s k l set)) #"a ec. yl_answers P R K C H M G U /\ (a = pr s k /\ y = pr s l) -> y ec. yl_answers P R ylEvery C H M G mz"
			(named (el '(Lsyl (bi1i (!! ylAnswersAt f k1 i n a1 t1 l1)) anl) (el-ex '(f k1 i n a1 t1 l1) (leaf
				`(Lsyl (bi2i (!! ylAnswersAt f k1 i n a1 t1 l2)) ,(ex '(f k1 i n a1 t1) (put-as 'l2 V
					`(iand
						(iand (mEqTrd ,(snd (snd (up 2))) ,(cong2 (fst (inj V V V V (tr2 (fst (snd (up 2))) (fst (fst (at 2 1)))))) '(opsSym anr))) ,(snd (fst (at 2 1))))
						(iand ,(fst (snd (at 2 1))) (Lsyl (rbEvery ,(pS (pS V nil-set) V)) (La1i tru))))))))))))
		(theorem F rbAnsFrom ((P Q R C F U class) (c h m g y s l set) (hU #"xSet U"))
			#"y ec. yl_answers P R ylEvery c h m g mz /\ (y = pr s l /\ pr U l e. yl_free (yl_cause Q R C) F) -> y ec. yl_answers P R (yl_free (yl_cause Q R C) F) c h m g U"
			(named (el '(Lsyl (bi1i (!! ylAnswersAt f k1 i n a1 t1 l1)) anl) (el-ex '(f k1 i n a1 t1 l1) (leaf
				`(Lsyl (bi2i (!! ylAnswersAt f k1 i n a1 t1 l1)) ,(ex '(f k1 i n a1 t1 l1)
					`(iand ,(fst 'anr) (iand ,(fst (snd 'anr))
						(sylc xElL (Lsyl xEq2 ,(snd (inj V V V V (tr2 (fst (snd (up 1))) (fst (fst 'anr))))))
							(Lsyl (ylOwnsE hU) (iand (La1i (ax_mp yl_ownsCause yl_ownsFree)) (iand ,(snd (snd (up 1))) (Lsyl (ylEvR ,at-set ,(pS V at-set)) ,(snd (fst 'anr))))))))))))))))

		# Each call that B may get returns. The run of B with its own history, k, and the one with that of the linked program, l
		(theorem F rbDoes ((P T P2 N Q R K class) (bound b c h m g j e u l s set))
			#"yl_does P T P2 N Q R K /\ ((((pr b (pr (yb_types g) c) e. N /\ (yl_fun g /\ yo_enters P2 b g j)) /\ (pr c (pr (yl_at h m g) e) e. Q /\ yl_ready P R c (pr h m) g)) /\ (pr u l e. K /\ pr (pr e u) l e. K)) /\ s = yo_state h m g j) -> ylGoing T K (yl_answers P R K c h m g (pr e u)) (pr e u) s l"
			(named (let ((run (λ (d) `(Lsyl (!! ylDoesE b c h m g j e u l s x1 z1) (iand ,(fst (up d)) (iand (iand ,(fst (fst (snd (up d)))) ,(fst (snd (fst (snd (up d)))))) ,(snd (snd (up d)))))))))
				`(iand (iand ,(fst (run 0)) ,(snd (snd (fst (snd (up 0)))))) (!! iald x1 (!! iald z1 (exp (exp (Lmpd (iand ,(snd (up 1)) anr) ,(snd (run 2)))))))))))
		(define Tl "(yl_loStep A B M Y O S)")
		(define Kl "(yl_free (yl_cause Q R C) F)")
		(define ZB "(yl_answers (yl_lo A B M) R ylEvery c2 h1 m1 g1 mz)")
		(define ZL (str "(yl_answers (yl_lo A B M) R " Kl " c2 h1 m1 g1 (pr d p))"))
		(def F local rbTwin ((A B M Q R C Y O S F class) (c2 h1 m1 g1 d p a b set) (dummy v y s k l set)) class
			(str "relationClass v y (E. s E. k E. l ((v = pr s k /\\ y = pr s l) /\\ (rbLink yl_both a b k l /\\ ylGoing " Tl " " Kl " " ZL " (pr d p) s k)))"))
		(define Tw "(rbTwin A B M Q R C Y O S F c2 h1 m1 g1 d p a b)")
		(theorem F rbTwinAt ((A B M Q R C Y O S F class) (c2 h1 m1 g1 d p a b v y set) (bound s k l set))
			(str "iterEdge v y " Tw " <-> E. s E. k E. l ((v = pr s k /\\ y = pr s l) /\\ (rbLink yl_both a b k l /\\ ylGoing " Tl " " Kl " " ZL " (pr d p) s k))")
			(named `(!! relationAt x1 y1 (exp (!! exeqd s (!! exeqd k (!! exeqd l (aneq1d (aneqd (Lsyl Teqeq1 ,(eqs 'anl)) (Lsyl Teqeq1 ,(eqs 'anr)))))))))))
		(theorem F rbTwinI ((A B M Q R C Y O S F class) (c2 h1 m1 g1 d p a b v y s k l set))
			(str "(v = pr s k /\\ y = pr s l) /\\ (rbLink yl_both a b k l /\\ ylGoing " Tl " " Kl " " ZL " (pr d p) s k) -> iterEdge v y " Tw)
			(named `(Lsyl (bi2i (!! rbTwinAt s1 k1 l1)) ,(put-as 's1 V (put-as 'k1 V (put-as 'l1 V
				`(iand
					(iand (mEqTrd ,(fst (fst (up 3))) ,(sym (cong2 (at 3 1) (at 3 2)))) (mEqTrd ,(snd (fst (up 3))) ,(sym (cong2 (at 3 1) (at 3 3)))))
					(iand (Lsyl rbLinkC (iand (iand ,(at 3 2) ,(at 3 3)) ,(fst (snd (up 3)))))
						(mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,(at 3 2)))) (Lsyl ylGoingSt (iand ,(at 3 1) ,(snd (snd (up 3))))))))))))))
		(define RB (str "(yl_off (yl_off (yl_held " Tl " H) Z) " ZB ")"))
		(define SB (str "(yl_off (yl_held " Tl " G2) " ZL ")"))
		(theorem F rbTwinOf ((A B M Q R C Y O S F Z G2 H class) (c2 h1 m1 g1 d p a b z v set) (bound y set) (hE #"yl_early H"))
			(str "(rbFrom G2 yl_both H a b /\\ run_on " RB " z) /\\ (y es. z /\\ iterEdge v y " Tw ") -> rbGo " SB " " Tw " z v")
			(named (el `(Lsyl (bi1i (!! rbTwinAt s k l)) ,(snd 'anr)) (el-ex '(s k l) (leaf
				(let ((in-z (λ (d) `(iand ,(snd (fst (up d))) ,(fst (snd (up d)))))) (ends (λ (d) (fst (at d 1)))) (going (λ (d) (snd (snd (at d 1))))))
					(uses '(y2) `(Lsyl rbOnE ,(in-z 1))
						(note `(Lsyl (bi1i hlHeldAt) (Lsyl anl (Lsyl (bi1i ylOffAt) (Lsyl anl (Lsyl (bi1i ylOffAt) ,(snd 'anr))))))
							(uses '(x s2 l2) `(Lsyl (!! ylRunE x s2 l2) (iand (iand ,(fst (fst (going 3))) ,(snd (ends 3))) ,(fst 'anr)))
								(uses '(k2) '(La1i (ax_mp tru (!! ylHistE k2)))
									(wits `((v2 ,(vars 2)))
										(note `(Lsyl rbTwoH (iand ,(fst (snd (at 6 1))) (iand ,(at 6 5) ,(snd (snd (at 6 4))))))
											`(Lsyl rbGoI (iand
												(iand ,(fst (at 7 2))
													(Lsyl (bi2i ylOffAt) (iand
														(Lsyl (bi2i hlHeldAt) (iand
															(Lsyl ylRunI (iand (iand ,(fst (snd (at 7 4))) ,(at 7 5)) (iand ,(fst (ends 7)) ,(at 7 6))))
															(Lsyl hlInI (iand ,(at 7 6) (Lsyl (!! rbFromE k2 l2) (iand ,(fst (fst (up 7))) (iand anr (Lsyl hlInE (iand ,(snd (at 7 3)) ,(fst (at 7 4)))))))))))
														(inotda (sylc absurd (Lsyl rbNotAt ,(in-z 8)) (Lsyl rbAnsAny (iand anr ,(ends 8))))))))
												,(split `(Lsyl ylGoingS (iand (iand ,(going 7) ,(fst (snd (at 7 4)))) (iand ,(at 7 5) ,(at 7 6))))
													`(sylc absurd (Lsyl rbNotAt (iand ,(snd (fst (up 8))) ,(fst (at 8 2)))) (Lsyl rbAnsAny (iand anr (iand ,(at 8 6) ,(fst (at 8 4))))))
													`(Lsyl (bi2i (!! rbTwinAt s2 k2 l2)) ,(ex '(s2 k2 l2) `(iand (iand ,(at 8 6) ,(fst (at 8 4))) (iand ,(at 8 7) anr)))))))))))))))))))
		(theorem F rbTwinS ((A B M Q R C Y O S F Z G2 H class) (c2 h1 m1 g1 d p a b set) (bound z v y w t set) (hE #"yl_early H"))
			(str "(rbFrom G2 yl_both H a b /\\ run_on " RB " z) /\\ (y es. z /\\ iterEdge v y " Tw ") -> E. w E. t ((t es. z /\\ iterEdge v w " SB ") /\\ iterEdge w t " Tw ")")
			'(rbTwinOf hE))
		(def F yl_base ((K G D H class) (dummy l0 v u0 x w u l set)) wff
			#"A. l0 E. v E. u0 (pr v u0 e. K /\ A. x A. w A. u A. l (((x = pr u0 l0 /\ io_chain x D w) /\ w = pr u l) /\ l ec. H -> u ec. G))")
		(theorem F pub yl_baseAll ((K D H class) (bound l set)) #"pr mz mz e. K -> yl_base K {l | T.} D H"
			(named `(!! iald l0 ,(put-as 'v nil-set (put-as 'u0 nil-set `(iand (sylc xElL ,(sym (cong2 (at 2 1) (at 2 2))) ,(up 2))
				(!! iald x (!! iald w (!! iald u (!! iald l1 (exp (La1i (ax_mp tru (bi2i (!! mBeta l (La1i Lbiid))))))))))))))))
		(theorem F rbBaseE ((K G D H class) (bound l v u set)) #"yl_base K G D H -> E. v E. u (pr v u e. K /\ rbFrom G D H u l)" (named (all-of '(l) 'Lid)))
		(theorem F rbLowEnds ((A B M N Q R C Y O S F Z G2 H class) (bound h1 m1 g1 c2 d s l y set) (hE #"yl_early H")
				(hL #"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) B N (yl_among Q ylEvery) R (yl_free (yl_cause Q R C) F)")
				(hR #"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_free (yl_cause Q R C) F) G2") (hB #"yl_base (yl_free (yl_cause Q R C) F) G2 yl_both H"))
			(str "ylAsk A B M N Q R h1 m1 g1 c2 d s /\\ y = pr s l -> ~ run_endless " RB " y")
			(named (el 'anl (el-ex '(b j) (leaf
				(uses '(p k0) '(La1i (ax_mp hB (!! rbBaseE l p k0)))
					(wits `((v ,(vars 2)))
						(let ((row (λ (d) (snd (fst (at d 1))))) (is (λ (d) (snd (at d 1)))))
							`(inotda (sylc absurd
								(Lmpd (iand (iand ,(fst (at 4 1)) ,(fst (at 4 2))) (iand ,(is 4) ,(at 4 3))) (La1i (ax_mp hR (!! hlReturnsE b c2 h1 m1 g1 j d p k0 s v))))
								(Lsyl (!! run_endlessSim z1 v1 y1 w1 t1 (!! rbTwinS z1 v1 y1 w1 t1 hE)) (iand ,(snd (at 4 2)) (iand anr
									(Lsyl rbTwinI (iand (iand ,(at 4 3) ,(snd (up 4))) (iand (Lsyl rbLink0 (La1i tru))
										(Lsyl (!! rbDoes b c2 h1 m1 g1 j d p k0 s) (iand (La1i hL) (iand
											(iand
												(iand ,(fst (fst (at 4 1))) (iand (Lsyl (ylAmongI ,at-set) (iand ,(fst (row 4)) (La1i ylEveryIn))) ,(snd (row 4))))
												(iand ,(fst (at 4 2)) (Lsyl (ylOwnsE xSetS) (iand (La1i (ax_mp yl_ownsCause yl_ownsFree)) (iand ,(fst (at 4 2)) (Lsyl (ylEvQ ,at-set) ,(fst (row 4))))))))
											,(is 4))))))))))))))))))))

		# The run of B from the call d of N, whose history the open program has as q, up to its answer
		(define Tu "(yl_upStep A N X Q R M Y O S)")
		(define Ku "(yl_free (yl_cause Q1 R1 C1) (yl_or F E))")
		(define Kf "(yl_free (yl_cause Q1 R1 (yl_via C1 Q R C)) F)")
		(define Zu (str "(yl_answers (yl_up A N M) R1 " Ku " c h m g (pr e mz))"))
		(define Zp (str "(yl_answers (yl_up A N M) R1 " Ku " c h m g (pr e p))"))
		(define Zf (str "(yl_answers (yl_lo A B M) R1 " Kf " c h m g (pr e u))"))
		(define ANSL (str "(yl_answers (yl_lo A B M) R " Kl " c2 h1 m1 g1 (pr d mz))"))
		(define (link q l) (str "rbLink (yl_causeEdge Q R C) a b " q " " l))
		(define (BaAt s l t r) (str "(pr (pr e u) " l " e. " Kf " /\\ (yl_rel B N M " t " " s " /\\ ylGoing " Tu " " Ku " " Zu " (pr e mz) " t " " r "))"))
		(define h-names '(La1i (ax_mp hU (Lsyl anl anl))))
		(define own2 '(La1i (ax_mp hU (Lsyl anr (Lsyl anr anl)))))
		(define (not-own low) `(inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsAt f0) ,own2)) ,(list 'Lsyl low 'anl))))
		(define (not-silent event) `(Lsyl ylNotLow (Lmpd ,event (Lsyl (!! ylEventsAt f0) ,own2))))
		(theorem F rbWhy ((A B Q1 R1 N X Q R C M Y O S F E class) (d k x set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S ylEvery F E"))
			(str "(yl_eventOf Q R d /\\ pr (pr d mz) k e. " Kl ") /\\ (io_has k x /\\ yl_low O S x) -> pr d x e. C")
			(named (wits `((w1 ,(pS V nil-set)))
				(uses '(f) `(Lsyl ylWhyIn (iand
							(iand (iand (orld anr) ,(fst (fst (up 1)))) (sylc xElL (Lsyl xEq1 ,(sym 'anr)) (Lsyl (ylFreeK ,(pS V nil-set)) ,(snd (fst (up 1))))))
							(iand ,(fst (snd (up 1))) ,(not-own (snd (snd (up 1)))))))
					`(sylc xElL (Lsyl xEq1 (Lsyl ylInOne (iand ,(fst 'anr) ,(at 2 1)))) ,(snd 'anr))))))
		# with the answer f, the last event of B may come from the call or from the answer
		(theorem F rbAnswered ((A B Q1 R1 N X Q R C M Y O S F E class) (a b d f t v q p l l2 k k2 set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S ylEvery F E"))
			(str "(" (link "q" "l") " /\\ (q = pr d t /\\ p = pr f q)) /\\ (((yl_eventOf Q R d /\\ yl_eventOf Q R f) /\\ (yl_low O S v /\\ (" (hist "v" "l" "l2") " /\\ " (hist "v" "k" "k2") "))) /\\ pr (pr f (pr d mz)) k2 e. " Kl ") -> " (link "p" "l2"))
			(let ((ln (λ (d) (fst (fst (up d))))) (q-is (λ (d) (fst (snd (fst (up d)))))) (p-is (λ (d) (snd (snd (fst (up d)))))) (ev-d (λ (d) (fst (fst (fst (snd (up d)))))))
						(ev-f (λ (d) (snd (fst (fst (snd (up d))))))) (low (λ (d) (fst (snd (fst (snd (up d))))))) (hists (λ (d) (snd (snd (fst (snd (up d))))))) (why (λ (d) (snd (snd (up d))))))
				(named (split (fst (hists 0))
					(silent `(Lsyl rbOwn (iand ,(ln 1) (iand ,(ev-f 1) ,(p-is 1)))) same (snd 'anr))
					(wits `((w1 ,(pS V V nil-set)))
						(uses '(g) `(Lsyl ylWhyIn (iand
									(iand (iand (orrd ,(put-as 'f1 V `(iand (mEqTrd ,(at 3 2) (Lsyl xEq1 (opsSym anr))) (mpbird ,(as-event 'anr) ,(ev-f 3))))) ,(ev-d 2)) (sylc xElL (Lsyl xEq1 ,(sym 'anr)) (Lsyl (ylFreeK ,(pS V V nil-set)) ,(why 2))))
									(iand (Lsyl ylHistHas (iand ,(snd (hists 2)) ,(fst (at 2 1)))) ,(not-own (low 2)))))
							(split `(Lsyl ylInTwo (iand ,(fst 'anr) ,(at 3 2)))
								`(Lsyl rbMore (iand (Lsyl rbOwn (iand ,(ln 4) (iand ,(ev-f 4) ,(p-is 4)))) (iand (iand ,(p-is 4) (sylc xElL (Lsyl xEq1 anr) ,(snd (at 4 3)))) ,(snd (at 4 1)))))
								`(Lsyl rbOwn (iand (Lsyl rbMore (iand ,(ln 4) (iand (iand ,(q-is 4) (sylc xElL (Lsyl xEq1 anr) ,(snd (at 4 3)))) ,(snd (at 4 1))))) (iand ,(ev-f 4) ,(p-is 4)))))))))))
		(define BP "(A B M Q1 R1 C1 Q R C Y O S F class)")
		(def F local rbIn ((A B M Q1 R1 C1 Q R C Y O S F W class) (e u h1 m1 g1 c2 d a b q set) (dummy s l k set)) wff
			(str "E. s E. l E. k (((W = pr s l /\\ pr (pr e u) l e. " Kf ") /\\ " (link "q" "l") ") /\\ ylGoing " Tl " " Kl " " ANSL " (pr d mz) s k)"))
		(def F local rbOut ((A B M Q1 R1 C1 Q R C Y O S F W class) (e u h1 m1 g1 c2 d a b q set) (dummy l k v s2 l2 k2 z1 set)) wff
			(str "E. l E. k E. v E. s2 E. l2 E. k2 E. z1 (((W = pr s2 l2 /\\ yl_low O S v) /\\ (" (hist "v" "l" "l2") " /\\ " (hist "v" "k" "k2") ")) /\\ ((pr (pr e u) l e. " Kf " /\\ " (link "q" "l") ") /\\ (z1 = pr s2 k2 /\\ z1 ec. " ANSL ")))"))
		(define (In y) (str "rbIn A B M Q1 R1 C1 Q R C Y O S F " y " e u h1 m1 g1 c2 d a b q"))
		(define (Out y) (str "rbOut A B M Q1 R1 C1 Q R C Y O S F " y " e u h1 m1 g1 c2 d a b q"))
		(theorem F rbInC ((A B M Q1 R1 C1 Q R C Y O S F W J class) (e u h1 m1 g1 c2 d a b q set)) (str "W = J -> (" (In "W") " <-> " (In "J") ")") (proof (by congr)))
		(theorem F rbOutC ((A B M Q1 R1 C1 Q R C Y O S F W J class) (e u h1 m1 g1 c2 d a b q set)) (str "W = J -> (" (Out "W") " <-> " (Out "J") ")") (proof (by congr)))
		(define CB (str "((yl_eventOf Q1 R1 e /\\ ((io_has r d /\\ yl_eventOf Q R d) /\\ ylGoing " Tu " " Ku " " Zu " (pr e mz) w r)) /\\ q = pr d q0)"))
		(theorem F rbInS ((A B Q1 R1 C1 N X Q R C M Y O S F E class) (c h m g e u h1 m1 g1 c2 d a b q w r q0 y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S ylEvery F E"))
			(str "(" CB " /\\ " (In "y") ") /\\ iterEdge y y2 (run_step " Tl ") -> " (Out "y2") " \\/ " (In "y2"))
			(named (el (snd 'anl) (el-ex '(s l k) (leaf
				(let ((cb (λ (d) (fst (fst (up d))))) (own (λ (d) (fst (at d 1)))) (going (λ (d) (snd (at d 1)))) (new (λ (d) (fst (at d 2)))))
					(uses '(v s2 l2 k2 z1)
						`(Lsyl (ylBbSTo hU) (iand
							(iand (iand ,(fst (fst (cb 1))) ,(fst (own 1))) (iand ,(fst (snd (fst (cb 1)))) (iand ,(snd (snd (fst (cb 1)))) ,(going 1))))
							,(snd (up 1))))
						(split (snd (snd 'anr))
							`(orld ,(ex '(l k v s2 l2 k2 z1) `(iand ,(new 3) (iand (iand ,(snd (fst (own 3))) ,(snd (own 3))) (iand ,(fst (snd (at 3 2))) anr)))))
							`(orrd ,(ex '(s2 l2 k2) `(iand
								(iand (iand ,(fst (fst (new 3))) ,(fst 'anr))
									(Lsyl rbMoreH (iand ,(snd (own 3)) (iand
										(iand ,(snd (cb 3)) (exp (Lsyl (rbWhy hU) (iand
											(iand ,(snd (fst (snd (fst (cb 4))))) ,(snd (fst (snd (at 4 3)))))
											(iand (Lsyl ylHistHas (iand ,(snd (snd (new 4))) anr)) ,(snd (fst (new 4))))))))
										,(fst (snd (new 3)))))))
								,(snd 'anr))))))))))))
		(def F local rbBs ((A B M Q1 R1 C1 Q R C Y O S F class) (e u h1 m1 g1 c2 d a b q set) (dummy y set)) class (str "{y | " (Out "y") " \\/ " (In "y") "}"))
		(define Bs "(rbBs A B M Q1 R1 C1 Q R C Y O S F e u h1 m1 g1 c2 d a b q)")
		(theorem F rbBsAt ((A B M Q1 R1 C1 Q R C Y O S F class) (e u h1 m1 g1 c2 d a b q y set)) (str "y ec. " Bs " <-> " (Out "y") " \\/ " (In "y"))
			(named '(!! mBeta x1 (oreqd (Lsyl rbOutC (bi2i mSetEq)) (Lsyl rbInC (bi2i mSetEq))))))
		(theorem F rbOutZ ((A B M Q1 R1 C1 Q R C Y O S F class) (e u h1 m1 g1 c2 d a b q y set)) (str (Out "y") " -> y ec. " ZB)
			(named (el 'Lid (el-ex '(l k v s2 l2 k2 z1) (leaf `(Lsyl rbAnsAny (iand ,(snd (snd (snd 'anr))) (iand ,(fst (snd (snd 'anr))) ,(fst (fst (fst 'anr)))))))))))
		(define RT (str "(yl_off (yl_off (yl_held " Tl " H) Z) " ZB ")"))
		(theorem F rbBsS ((A B Q1 R1 C1 N X Q R C M Y O S F E Z H class) (c h m g e u h1 m1 g1 c2 d a b q w r q0 set) (bound y y2 set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S ylEvery F E"))
			(str "(" CB " /\\ y ec. " Bs ") /\\ iterEdge y y2 " RT " -> y2 ec. " Bs)
			(named (note '(Lsyl (bi1i ylOffAt) anr)
				`(Lsyl (bi2i rbBsAt) ,(split `(Lsyl (bi1i rbBsAt) ,(snd (fst (up 1))))
					`(sylc absurd ,(snd (at 2 1)) (Lsyl rbOutZ anr))
					`(Lsyl (rbInS hU) (iand (iand ,(fst (fst (up 2))) anr) ,(fst `(Lsyl (bi1i hlHeldAt) ,(fst `(Lsyl (bi1i ylOffAt) ,(fst (at 2 1)))))))))))))
		(theorem F rbInOut ((A B M Q1 R1 C1 Q R C Y O S F class) (e u h1 m1 g1 c2 d a b q y set)) (str (In "y") " /\\ y ec. " ZB " -> " (Out "y"))
			(named (el 'anl (el-ex '(s l k) (leaf
				(wits `((s2 ,V) (l2 ,V) (k2 ,V) (v ,nil-set) (z1 ,(vars 2)))
					(let ((z-is `(mEqTrd ,(at 6 6) ,(cong2 (at 6 2) (at 6 4)))))
						(ex '(l k v s2 l2 k2 z1) `(iand
							(iand (iand (mEqTrd ,(fst (fst (fst (at 6 1)))) (opsSym ,(cong2 (at 6 2) (at 6 3)))) (orld (orld ,(at 6 5))))
								(iand (orld (iand ,(at 6 5) ,(at 6 3))) (orld (iand ,(at 6 5) ,(at 6 4)))))
							(iand (iand ,(snd (fst (fst (at 6 1)))) ,(snd (fst (at 6 1))))
								(iand ,(at 6 6) (Lsyl (rbAnsFrom ,(pS V nil-set)) (iand
									(Lsyl rbAnsAny (iand ,(snd (up 6)) (iand ,(fst (fst (fst (at 6 1)))) ,z-is)))
									(iand ,z-is ,(snd (fst (snd (at 6 1))))))))))))))))))
		(theorem F rbOutAt ((A B Q1 R1 C1 N X Q R C M Y O S F E Z H class) (c h m g e u h1 m1 g1 c2 d a b q w r q0 y p set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S ylEvery F E"))
			(str "(" CB " /\\ " (In "y") ") /\\ (io_chain y " RT " p /\\ p ec. " ZB ") -> " (Out "p"))
			(named (split `(Lsyl (bi1i rbBsAt) (Lsyl (!! ioInd v1 w1 (!! rbBsS v1 w1 hU)) (iand (iand ,(fst 'anl) (Lsyl (bi2i rbBsAt) (orrd ,(snd 'anl)))) ,(fst 'anr))))
				'anr `(Lsyl rbInOut (iand anr ,(snd (snd (up 1))))))))

		# Not at an answer of the open program: the linked one would be at its own, and a call of N is none
		(theorem F rbUpNot ((A B Q1 R1 C1 N X Q R C M Y O S F E class) (c h m g e u p s l t r q v y set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S ylEvery F E"))
			(str "(" (BaAt "s" "l" "t" "r") " /\\ (y = pr s l /\\ v = pr t q)) /\\ v ec. " Zp " -> y ec. " Zf)
			(named (el '(Lsyl (bi1i (!! ylAnswersAt f k1 i n a1 t1 l1)) anr) (el-ex '(f k1 i n a1 t1 l1) (leaf
				(let ((ba (λ (d) (fst (fst (up d))))) (ends (λ (d) (snd (fst (up d))))))
					`(Lsyl (bi2i (!! ylAnswersAt f k1 i n a1 s2 l2)) ,(ex '(f k1 i n a1) (put-as 's2 V (put-as 'l2 V
						`(iand
							(iand (mEqTrd ,(fst (ends 3)) ,(sym (cong2 (at 3 2) (at 3 3)))) ,(snd (fst (at 3 1))))
							(iand
								(Lsyl ylBackDown (iand ,(fst h-names) (iand ,(fst (snd (at 3 1)))
									(mpbird (Lsyl congr_yl_rel ,(iands same same same (fst (inj V V V V (tr2 (fst (fst (at 3 1))) (snd (ends 3))))) (at 3 2))) ,(fst (snd (ba 3)))))))
								(sylc xElL (Lsyl xEq2 ,(sym (at 3 3)))
									(Lsyl (ylOwnsE ,(vars 2)) (iand (La1i (ax_mp yl_ownsCause yl_ownsFree)) (iand ,(fst (ba 3)) (Lsyl (ylEvR ,at-set ,(pS V at-set)) ,(snd (fst (at 3 1))))))))))))))))))))
		(theorem F rbCallNot ((A B Q1 R1 C1 N X Q R C M Y O S F E class) (c h m g e p h1 m1 g1 c2 w q v set) (J wff) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S ylEvery F E"))
			(str "(ylCall N X h1 m1 g1 w c2 /\\ v = pr w q) /\\ v ec. " Zp " -> J")
			(named (el '(Lsyl (bi1i (!! ylAnswersAt f k1 i n a1 t1 l1)) anr) (el-ex '(f k1 i n a1 t1 l1) (leaf
				(el (snd (fst (fst (up 1)))) (el-ex '(b) (leaf
					`(Lsyl (ylBackWait ,(vars 2)) (iand ,(snd (fst h-names)) (iand
						(mpbird (Lsyl congr_yl_back ,(iands same same same same same same (fst (inj V V V V (tr2 (snd (fst (up 2))) (fst (fst (at 2 1)))))))) ,(fst (snd (at 2 1))))
						,(snd 'anr))))))))))))

		# The 2 runs side by side: between the calls of N, and at the entry of one
		(define CLS "A B Q1 R1 C1 N X Q R C M Y O S F E")
		(define (Asked r s) (str "(ylAsk A B M N Q R h1 m1 g1 c2 d " s " /\\ ((ylCall N X h1 m1 g1 w c2 /\\ (io_has " r " d /\\ yl_eventOf Q R d)) /\\ (ylGoing " Tu " " Ku " " Zu " (pr e mz) w " r " /\\ ylGoing " Tl " " Kl " " ANSL " (pr d mz) " s " mz)))"))
		(def F local rbJa ((A B Q1 R1 C1 N X Q R C M Y O S F E V W class) (c h m g e u a b set) (dummy s l t r q set)) wff
			(str "E. s E. l E. t E. r E. q ((W = pr s l /\\ V = pr t q) /\\ (" (BaAt "s" "l" "t" "r") " /\\ " (link "q" "l") "))"))
		(def F local rbJb ((A B Q1 R1 C1 N X Q R C M Y O S F E V W class) (c h m g e u a b set) (dummy s l h1 m1 g1 c2 w d r q q0 set)) wff
			(str "E. s E. l E. h1 E. m1 E. g1 E. c2 E. w E. d E. r E. q E. q0 ((W = pr s l /\\ V = pr w q) /\\ ((pr (pr e u) l e. " Kf " /\\ (" (link "q" "l") " /\\ q = pr d q0)) /\\ " (Asked "r" "s") "))"))
		(define (Ja v y) (str "rbJa " CLS " " v " " y " c h m g e u a b"))
		(define (Jb v y) (str "rbJb " CLS " " v " " y " c h m g e u a b"))
		(theorem F rbJaC ((A B Q1 R1 C1 N X Q R C M Y O S F E V W V2 W2 class) (c h m g e u a b set)) (str "V = V2 /\\ W = W2 -> (" (Ja "V" "W") " <-> " (Ja "V2" "W2") ")") (proof (by congr)))
		(theorem F rbJbC ((A B Q1 R1 C1 N X Q R C M Y O S F E V W V2 W2 class) (c h m g e u a b set)) (str "V = V2 /\\ W = W2 -> (" (Jb "V" "W") " <-> " (Jb "V2" "W2") ")") (proof (by congr)))
		(def F local rbJ ((A B Q1 R1 C1 N X Q R C M Y O S F E class) (c h m g e u a b set) (dummy v y set)) class (str "relationClass v y (" (Ja "v" "y") " \\/ " (Jb "v" "y") ")"))
		(define J (str "(rbJ " CLS " c h m g e u a b)"))
		(theorem F rbJAt ((A B Q1 R1 C1 N X Q R C M Y O S F E class) (c h m g e u a b v y set)) (str "iterEdge v y " J " <-> " (Ja "v" "y") " \\/ " (Jb "v" "y"))
			(named (let ((both '(iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))) `(!! relationAt x1 y1 (exp (oreqd (Lsyl rbJaC ,both) (Lsyl rbJbC ,both)))))))
		(define RR (str "(yl_off (yl_held " Tl " H) " Zf ")"))
		(define S1 (str "(yl_off (yl_held " Tu " G) " Zp ")"))
		(define GIVE (str "((yl_eventOf Q1 R1 e /\\ rbFrom G (yl_causeEdge Q R C) H a b) /\\ run_on " RR " z)"))
		(define GO (str "rbGo " S1 " " J " z v"))
		(define (ev d) (fst (fst (fst (up d)))))
		(define (from d) (snd (fst (fst (up d)))))
		(define (in-z d) `(iand ,(snd (fst (up d))) ,(fst (snd (up d)))))
		(define (ends d) (fst (at d 1)))
		# 1 step of the open program: the edge, from the parts of it
		(define (up-edge l step v-is new-is linked in-h not-there)
			`(Lsyl (bi2i ylOffAt) (iand
				(Lsyl (bi2i hlHeldAt) (iand (Lsyl ylRunI (iand ,step (iand ,v-is ,new-is)))
					(Lsyl hlInI (iand ,new-is (Lsyl (!! rbFromE q2 ,l) (iand ,linked ,in-h))))))
				(inotda ,not-there))))
		(theorem F rbStepA ((A B Q1 R1 C1 N X Q R C M Y O S F E G H class) (c h m g e u a b p z v set) (bound y set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S ylEvery F E") (hE #"yl_early H"))
			(str GIVE " /\\ (y es. z /\\ " (Ja "v" "y") ") -> " GO)
			(named (el (snd (snd 'Lid)) (el-ex '(s l t r q) (leaf
				(let*
					((ba (λ (d) (fst (snd (at d 1))))) (linked (λ (d) (snd (snd (at d 1)))))
						(defined (λ (d) `(Lsyl (ylBaDef hU) (iand (iand ,(ev d) ,(ex '(s l t r) `(iand (iand ,(fst (ends d)) ,(fst (ba d))) ,(snd (ba d))))) ,(fst (ends d))))))
						(in-h (λ (d) `(Lsyl (!! rbHeldIn y hE) (iand ,(in-z d) (iand ,(defined d) ,(fst (ends d)))))))
						(not-there (λ (d) `(sylc absurd (Lsyl (!! rbNotAt y) ,(in-z d)) (Lsyl (rbUpNot hU) (iand (iand ,(ba d) ,(ends d)) anr))))))
					(uses '(y2) `(Lsyl (!! rbOnE y) ,(in-z 1))
						(note `(Lsyl (bi1i hlHeldAt) (Lsyl anl (Lsyl (bi1i ylOffAt) ,(snd 'anr))))
							(split `(Lsyl (!! ylBaSTo s l hU) (iand (iand (iand ,(ev 3) ,(ba 3)) ,(fst (ends 3))) ,(fst 'anr)))
								(el 'anr (el-ex '(h1 m1 g1 c2 w d) (leaf
									(let ((d-ev (λ (n) (snd (fst (snd (at n 5)))))))
										(wits `((r2 ,(vars 2)) (q2 ,(vars 2)) (v2 ,(vars 2)))
												(note `(Lsyl rbOwn (iand ,(linked 8) (iand ,(d-ev 8) ,(at 8 7))))
													`(Lsyl rbGoI (iand
														(iand ,(fst (snd (up 9)))
															,(up-edge 'l `(iand ,(snd (fst (at 9 5))) (orrd (iand ,(not-silent (d-ev 9)) ,(at 9 7)))) (snd (ends 9)) (at 9 8) (from 9)
																`(iand ,(at 9 9) ,(in-h 9)) (not-there 10)))
														(Lsyl (bi2i rbJAt) (orrd ,(ex '(s l h1 m1 g1 c2 w d r2 q2 q)
															`(iand
																(iand ,(fst (ends 9)) ,(at 9 8))
																(iand (iand ,(fst (ba 9)) (iand ,(at 9 9) ,(at 9 7)))
																	(iand ,(fst (fst (at 9 5)))
																		(iand (iand ,(fst (fst (snd (at 9 5)))) (iand (Lsyl ioHasHere ,(at 9 6)) ,(d-ev 9)))
																			(iand (mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,(at 9 6)))) ,(fst (snd (snd (at 9 5))))) ,(snd (snd (snd (at 9 5))))))))))))))))))))
								(el 'anr (el-ex '(x s2 l2 o r2) (leaf
									(split (snd (snd 'anr))
										`(sylc absurd (Lsyl (!! rbNotAt y2) (iand ,(snd (fst (up 6))) ,(fst (at 6 2)))) anr)
										(uses '(q2) '(La1i (ax_mp tru (!! ylHistE q2)))
											(wits `((v2 ,(vars 2)))
												(let* ((new (λ (n) (fst (at n 5)))) (hists (λ (n) (fst (snd (at n 5))))) (low (λ (n) (snd (snd (new n))))))
													(note `(Lsyl rbBothH (iand ,(linked 8) (iand ,(not-own (low 8)) (iand ,(at 8 7) ,(fst (hists 8))))))
														`(Lsyl rbGoI (iand
															(iand ,(fst (at 9 2))
																,(up-edge 'l2 `(iand ,(fst (snd (new 9))) ,(at 9 7)) (snd (ends 9)) (at 9 8) (from 9)
																	`(iand anr (Lsyl hlInE (iand ,(snd (at 9 3)) ,(fst (new 9))))) (not-there 10)))
															(Lsyl (bi2i rbJAt) (orld ,(ex '(s2 l2 o r2 q2)
																`(iand (iand ,(fst (new 9)) ,(at 9 8)) (iand ,(at 9 6) ,(at 9 9)))))))))))))))))))))))))
		(theorem F rbStepB ((A B Q1 R1 C1 N X Q R C M Y O S F E G G2 H class) (c h m g e u a b p z v set) (bound y set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S ylEvery F E") (hE #"yl_early H")
				(hR #"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_free (yl_cause Q R C) F) G2") (hB #"yl_base (yl_free (yl_cause Q R C) F) G2 yl_both H"))
			(str GIVE " /\\ (y es. z /\\ " (Jb "v" "y") ") -> " GO)
			(named (el (snd (snd 'Lid)) (el-ex '(s l h1 m1 g1 c2 w d r q q0) (leaf
				(let*
					((known (λ (d) (fst (snd (at d 1))))) (linked (λ (d) (snd (known d))))
						(call (λ (d) (fst (fst (snd (snd (snd (at d 1)))))))) (own (λ (d) (snd (fst (snd (snd (snd (at d 1)))))))) (above (λ (d) (fst (snd (snd (snd (snd (at d 1))))))))
						(below (λ (d) (snd (snd (snd (snd (snd (at d 1)))))))) (in-p (λ (d) `(iand ,(snd (fst (up d))) ,(fst (fst (at d 2)))))))
					(uses '(p1) `(Lsyl hlReach (iand ,(in-z 1) (Lsyl (!! rbLowEnds h1 m1 g1 c2 d s l y hE (ax_mp hU (Lsyl anl anr)) hR hB) (iand ,(fst (snd (snd (at 1 1)))) ,(fst (ends 1))))))
						(el `(Lsyl (rbOutAt hU) (iand
								(iand (iand (iand ,(ev 2) (iand ,(own 2) ,(above 2))) ,(snd (linked 2)))
									,(ex '(s l) (put-as 'k nil-set `(iand (iand (iand ,(fst (ends 3)) ,(fst (known 3))) ,(fst (linked 3))) (mpbird (Lsyl ylGoingC (iand ,same (iand ,same anr))) ,(below 3))))))
								(iand ,(snd (fst 'anr)) ,(snd 'anr))))
							(el-ex '(l1 k v1 s2 l2 k2 z1) (leaf
								(let ((new (λ (n) (fst (at n 3)))) (old (λ (n) (fst (snd (at n 3))))) (answer (λ (n) (snd (snd (at n 3))))))
									(uses '(f o)
										`(Lsyl (!! ylBackTo s2 l2 h1 m1 g1 c2 f o hU) (iand
											(iand
												(iand (iand ,(ev 3) ,(fst (old 3))) (iand (iand ,(call 3) ,(own 3)) ,(above 3)))
												(iand ,(snd (new 3)) ,(snd (fst (new 3)))))
											(iand ,(answer 3) ,(fst (fst (new 3))))))
										(split (snd 'anr)
											`(sylc absurd (Lsyl (!! rbNotAt p1) ,(in-p 5)) anr)
											(wits `((r2 ,(vars 2)) (q2 ,(vars 2)) (v2 ,(vars 2)))
												(let* ((step (λ (n) (fst (fst (at n 4))))) (f-ev (λ (n) (fst (snd (fst (at n 4))))))
														(BA (λ (n) `(iand ,(fst (at n 5)) (iand ,(fst (snd (at n 5))) (mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,(at n 6)))) ,(snd (snd (at n 5)))))))))
													(note `(Lsyl (rbAnswered hU) (iand
															(iand ,(snd (old 8)) (iand ,(snd (linked 8)) ,(at 8 7)))
															(iand (iand (iand ,(snd (own 8)) ,(f-ev 8)) (iand ,(snd (fst (new 8))) ,(snd (new 8)))) ,(snd (snd (fst (at 8 4)))))))
														`(Lsyl rbGoI (iand
															(iand ,(fst (fst (at 9 2)))
																,(up-edge 'l2 `(iand ,(step 9) (orrd (iand ,(not-silent (f-ev 9)) ,(at 9 7)))) (snd (ends 9)) (at 9 8) (from 9)
																	`(iand anr (Lsyl (!! rbHeldIn p1 hE) (iand ,(in-p 9) (iand
																		(Lsyl (ylBaDef hU) (iand (iand ,(ev 9) ,(ex '(s2 l2 o r2) `(iand (iand ,(fst (fst (new 9))) ,(fst (BA 9))) ,(snd (BA 9))))) ,(fst (fst (new 9)))))
																		,(fst (fst (new 9)))))))
																	`(Lsyl (rbCallNot hU) (iand (iand ,(call 10) ,(snd (ends 10))) anr))))
															(Lsyl (bi2i rbJAt) (orld ,(ex '(s2 l2 o r2 q2)
																`(iand (iand ,(fst (fst (new 9))) ,(at 9 8)) (iand ,(BA 9) ,(at 9 9))))))))))))))))))))))))
		(theorem F rbStep ((A B Q1 R1 C1 N X Q R C M Y O S F E G G2 H class) (c h m g e u a b p set) (bound z v y w t set) (hU #"ylUnder A B Q1 R1 N X Q R C M Y O S ylEvery F E") (hE #"yl_early H")
				(hR #"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_free (yl_cause Q R C) F) G2") (hB #"yl_base (yl_free (yl_cause Q R C) F) G2 yl_both H"))
			(str GIVE " /\\ (y es. z /\\ iterEdge v y " J ") -> E. w E. t ((t es. z /\\ iterEdge v w " S1 ") /\\ iterEdge w t " J ")")
			(split `(Lsyl (bi1i rbJAt) ,(snd 'anr))
				`(Lsyl (!! rbStepA y hU hE) (iand ,(fst (up 1)) (iand ,(fst (snd (up 1))) anr)))
				`(Lsyl (!! rbStepB y hU hE hR hB) (iand ,(fst (up 1)) (iand ,(fst (snd (up 1))) anr)))))
		(theorem F rbJaI ((A B Q1 R1 C1 N X Q R C M Y O S F E class) (c h m g e u a b v y s l t q set))
			(str "(y = pr s l /\\ v = pr t q) /\\ (" (BaAt "s" "l" "t" "mz") " /\\ " (link "q" "l") ") -> " (Ja "v" "y"))
			(named (put-as 's1 V (put-as 'l1 V (put-as 't1 V (put-as 'r1 nil-set (put-as 'q1 V
				(let ((ba (λ (d) (fst (snd (up d))))))
					`(iand
						(iand (mEqTrd ,(fst (fst (up 5))) ,(sym (cong2 (at 5 1) (at 5 2)))) (mEqTrd ,(snd (fst (up 5))) ,(sym (cong2 (at 5 3) (at 5 5)))))
						(iand
							(iand (sylc xElL (Lsyl xEq2 ,(sym (at 5 2))) ,(fst (ba 5)))
								(iand (mpbird (Lsyl congr_yl_rel ,(iands same same same (at 5 3) (at 5 1))) ,(fst (snd (ba 5))))
									(mpbird (Lsyl ylGoingC (iand ,same (iand ,same ,(at 5 4)))) (Lsyl ylGoingSt (iand ,(at 5 3) ,(snd (snd (ba 5))))))))
							(Lsyl rbLinkC (iand (iand ,(at 5 5) ,(at 5 2)) ,(snd (snd (up 5)))))))))))))))

		# For the pairs without an event of F, or of E above
		(theorem F rbBelow ((A B P2 N1 Q1 R1 C1 N X Q R C M Y O S F E G G2 H class) (bound b c h m g j e u l s x set)
				(names #"yl_names A B N X Q R M Y O S") (only #"ylOnly B N") (plain #"yl_plain P2")
				(hU #"ylUnder A B Q1 R1 N X Q R C M Y O S ylEvery F E")
				(upper #"yl_noTrap (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 C1) ylEvery (yl_or F E)")
				(hT #"yl_returns (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 (yl_free (yl_cause Q1 R1 C1) (yl_or F E)) G")
				(hR #"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_free (yl_cause Q R C) F) G2")
				(hG #"yl_base (yl_free (yl_cause Q1 R1 C1) (yl_or F E)) G (yl_causeEdge Q R C) H") (hB #"yl_base (yl_free (yl_cause Q R C) F) G2 yl_both H") (hE #"yl_early H"))
			(str "(((pr b (pr (yb_types g) c) e. N1 /\\ (yl_fun g /\\ yo_enters P2 b g j)) /\\ (pr c (pr (yl_at h m g) e) e. Q1 /\\ yl_ready (yl_lo A B M) R1 c (pr h m) g)) /\\ pr u l e. " Kf ") /\\ (s = yo_state h m g j /\\ x = pr s l) -> ~ run_endless " RR " x")
			(named (uses '(p a) '(La1i (ax_mp hG (!! rbBaseE l p a)))
				(wits `((v ,(vars 2)))
					(let ((call (λ (d) (fst (fst (up d))))) (is (λ (d) (fst (snd (up d))))) (x-is (λ (d) (snd (snd (up d))))))
						(note
							`(Lsyl (!! ylBaStartTo b c h m g j e s names only plain upper) (iand
								(iand (iand ,(fst (call 2)) (iand (Lsyl (ylAmongI ,at-set) (iand ,(fst (snd (call 2))) (La1i ylEveryIn))) ,(snd (snd (call 2))))) ,(snd (fst (up 2)))) ,(is 2)))
							`(inotda (sylc absurd
								(Lmpd
									(iand
										(iand (iand ,(fst (call 4)) (iand ,(fst (snd (call 4))) (Lsyl ylReadyUp (iand (La1i (iani (ax_mp names anl) only)) ,(snd (snd (call 4))))))) ,(fst (at 4 1)))
										(iand ,(is 4) ,(at 4 2)))
									(La1i (ax_mp hT (!! hlReturnsE b c h m g j e p a s v))))
								(Lsyl (!! run_endlessSim z1 v1 y1 w1 t1 (!! rbStep z1 v1 y1 w1 t1 hU hE hR hB)) (iand (iand ,(fst (at 4 3)) ,(snd (at 4 1))) (iand anr
									(Lsyl (bi2i rbJAt) (orld (Lsyl rbJaI (iand (iand ,(x-is 4) ,(at 4 2)) (iand ,(snd (at 4 3)) (Lsyl rbLink0 (La1i tru))))))))))))))))))
		(theorem F rbRetC ((P T P2 N Q R K L H class)) #"K = L -> (yl_returns P T P2 N Q R K H <-> yl_returns P T P2 N Q R L H)" (proof (by congr)))
		(theorem F rbBaseC ((K L G D H class)) #"K = L -> (yl_base K G D H <-> yl_base L G D H)" (proof (by congr)))
		(theorem F rbFreeOr ((K class)) #"yl_free K (yl_or mz mz) = K" '(ax_mp ylOrMz (Lsyl (mEqTrd Lid (La1i ylFreeMz)) ylFreeC)))
		(theorem F pub yl_returnsBelow ((A B P2 N1 Q1 R1 C1 N X Q R C M Y O S G G2 H class) (bound b s c set)
				(names #"yl_names A B N X Q R M Y O S") (only #"A. b (yl_has B b -> E. s E. c pr b (pr s c) e. N)") (plain #"yl_plain P2")
				(own1 #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)") (own2 #"yl_ownEvents Q R O S")
				(does1 #"yl_does (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 C1)")
				(does2 #"yl_does (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_cause Q R C)")
				(returns1 #"yl_returns (yl_up A N M) (yl_upStep A N X Q R M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 C1) G")
				(returns2 #"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) B N Q R (yl_cause Q R C) G2")
				(base1 #"yl_base (yl_cause Q1 R1 C1) G (yl_causeEdge Q R C) H") (base2 #"yl_base (yl_cause Q R C) G2 yl_both H") (early #"yl_early H"))
			#"yl_returns (yl_lo A B M) (yl_loStep A B M Y O S) P2 N1 Q1 R1 (yl_cause Q1 R1 (yl_via C1 Q R C)) H"
			(let
				((under '(iani (iani names (iani own1 own2)) (iani (ax_mp does2 ylFreeTo) (!! ax_gen c1 (!! ax_gen x1 (!! ax_gen e1 (La1i (ax_mp ylEveryIn orl))))))))
					(as (λ (rule eq p) `(ax_mp ,p (bi2i (ax_mp ,eq ,rule))))))
				(named `(ax_mp
					,(foldr (λ (x p) `(!! ax_gen ,x ,p))
						`(!! rbBelow b1 c1 h1 m1 g1 j1 e1 u1 l1 s1 x1 names only plain ,under (ax_mp does1 ylFreeTo2)
							,(as 'rbRetC 'rbFreeOr 'returns1) ,(as 'rbRetC 'ylFreeMz 'returns2) ,(as 'rbBaseC 'rbFreeOr 'base1) ,(as 'rbBaseC 'ylFreeMz 'base2) early)
						'(b1 c1 h1 m1 g1 j1 e1 u1 l1 s1 x1))
					(bi1i (ax_mp ylFreeMz rbRetC))))))
))
