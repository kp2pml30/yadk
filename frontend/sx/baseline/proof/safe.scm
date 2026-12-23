# Safe runs: rules for 1 step at a time, and the refinement they give. No measure is needed, a run may go on forever
(define-library (frontend sx baseline proof safe)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx source chain) F) frontend/sx/source/chain:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/safe"))
		(import-unit F frontend/sx/source/chain:F)
		(define V 'xSetS)
		(define P2 '(xSetP xSetS xSetS))
		(define (inj e) `(xInjD xSetS xSetS xSetS xSetS ,e))
		(define eq-set '(Lsyl Teqeq1 (bi2i mSetEq)))

		(def F skr_reach ((I T B H class) (dummy s x y set)) wff
			#"E. s E. x E. y ((s ec. I /\ (x = pr s mz /\ y = pr B H)) /\ io_chain x (run_step T) y)")
		(def F skr_at ((I T R class) (dummy x s h b set)) class
			#"{x | E. s E. h E. b (x = pr s h /\ (skr_reach I T b h /\ pr s b e. R))}")
		(def F skr_good ((I T S class) (dummy x s h b set)) class
			#"{x | E. s E. h E. b (x = pr s h /\ (skr_reach I T b h /\ ~ run_ub S s))}")
		(def F skr_free ((I T S R class) (dummy x y set)) class #"relationClass x y (iterEdge x y (run_step S) /\ ~ x ec. skr_at I T R)")
		(def F skr_stays ((I T S R class) (dummy x y set)) class
			#"{x | A. y (io_chain x (skr_free I T S R) y -> y ec. skr_at I T R \/ y ec. skr_good I T S)}")
		(def F skr_safe ((I T S R A B class) (dummy h x set)) wff
			#"A. h (skr_reach I T B h -> A. x (x = pr A h -> x ec. skr_stays I T S R))")
		(def F skr_next ((I T S R A B class) (dummy p e c d set)) wff
			#"E. p pr A p e. S /\ A. e A. c (pr A (pr e c) e. S -> e = mz /\ skr_safe I T S R c B \/ E. d (pr B (pr e d) e. T /\ skr_safe I T S R c d))")

		# What the classes hold
		(define (exs names p) (foldr (λ (x p) `(!! exeqd ,x ,p)) p names))
		(theorem F skrAtAt ((I T R class) (v set) (bound s h b set))
			#"v ec. skr_at I T R <-> E. s E. h E. b (v = pr s h /\ (skr_reach I T b h /\ pr s b e. R))"
			`(!! mBeta x ,(exs '(s h b) `(aneq1d ,eq-set))))
		(theorem F skrGoodAt ((I T S class) (v set) (bound s h b set))
			#"v ec. skr_good I T S <-> E. s E. h E. b (v = pr s h /\ (skr_reach I T b h /\ ~ run_ub S s))"
			`(!! mBeta x ,(exs '(s h b) `(aneq1d ,eq-set))))
		(theorem F skrFreeAt ((I T S R class) (v w set)) #"iterEdge v w (skr_free I T S R) <-> iterEdge v w (run_step S) /\ ~ v ec. skr_at I T R"
			'(!! relationAt x y @ exp @ aneqd (bitrd (Lsyl edgeL anl) (Lsyl edgeR anr)) (noteqd (Lsyl xClel anl))))
		(theorem F skrStaysAt ((I T S R class) (v set) (bound y set))
			#"v ec. skr_stays I T S R <-> A. y (io_chain v (skr_free I T S R) y -> y ec. skr_at I T R \/ y ec. skr_good I T S)"
			'(!! mBeta x @ !! aleqd y @ imeq1d @ !! exeqd n foldInit))
		(theorem F skrAtI ((I T R class) (v set) (bound s h b set)) #"v = pr s h /\ (skr_reach I T b h /\ pr s b e. R) -> v ec. skr_at I T R"
			`(Lsyl (bi2i (!! skrAtAt s h b)) ,(ex '(s h b) 'Lid)))
		(theorem F skrGoodI ((I T S class) (v set) (bound s h b set)) #"v = pr s h /\ (skr_reach I T b h /\ ~ run_ub S s) -> v ec. skr_good I T S"
			`(Lsyl (bi2i (!! skrGoodAt s h b)) ,(ex '(s h b) 'Lid)))

		# `T` at its start, and 1 step on
		(theorem F skrReach0 ((I T class) (a set)) #"a ec. I -> skr_reach I T a mz"
			(wits `((s ,V) (x (xSetP ,V ,(num 0))) (y (xSetP ,V ,(num 0))))
				(ex '(s x y)
					`(iand (iand (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) ,(at 3 1))) ,(up 3)) (iand ,(to (at 3 2) `(Lsyl xEq1 ,(at 3 1))) ,(at 3 3)))
						(Lsyl ioR0 ,(to (at 3 3) (at 3 2)))))))
		(theorem F skrReachS ((I T class) (b h d k set)) #"skr_reach I T b h /\ pr (pr b h) (pr d k) e. run_step T -> skr_reach I T d k"
			(uses '(s x y) 'anl
				(wits `((z ,P2))
					(ex '(s x z)
						`(iand (iand ,(pth '(Lsyl anr anl) 'anl 'anl) (iand ,(pth '(Lsyl anr anl) 'anl 'anr 'anl) anr))
							(Lsyl ioRS (iand ,(pth '(Lsyl anr anl) 'anr)
									(Lsyl (bi2i xEdge) (sylc xElL (opsSym ,(cong2 (pth '(Lsyl anr anl) 'anl 'anr 'anr) 'anr)) ,(pth 'anl 'anl 'anr))))))))))
		(theorem F skrReachDo ((G wff) (I T class) (b h e d k set) (r #"G -> skr_reach I T b h") (s #"G -> pr b (pr e d) e. T")
				(q #"G -> e = mz /\ k = h \/ ~ e = mz /\ k = pr e h"))
			#"G -> skr_reach I T d k"
			`(Lsyl skrReachS (iand r (Lsyl (xRunI ,V ,V ,V ,V ,V) (iand s q)))))

		(theorem F skrReachEq ((I T B D H class)) #"B = D -> (skr_reach I T B H <-> skr_reach I T D H)"
			(exs '(s x y) '(aneq1d (aneq2d (aneq2d (Lsyl Teqeq2 xEq1))))))
		(theorem F pub skr_safeEq ((I T S R A B C D class)) #"A = C /\ B = D -> skr_safe I T S R A B -> skr_safe I T S R C D"
			`(bi1d (!! aleqd h (imeqd (Lsyl skrReachEq anr)
				(!! aleqd x (imeq1d (Lsyl Teqeq2 (Lsyl xEq1 anl))))))))
		(theorem F skrUse ((I T S R A B class) (h v set)) #"(skr_safe I T S R A B /\ skr_reach I T B h) /\ v = pr A h -> v ec. skr_stays I T S R"
			`(imp (Lsyl (!! get x (bi1d (imeqd (Lsyl Teqeq1 (bi2i mSetEq)) xClel)))
				(imp (!! get g (bi1d (imeqd
					,(exs '(s x y) '(aneq1d (aneq2d (aneq2d (Lsyl Teqeq2 (Lsyl xEq2 (bi2i mSetEq)))))))
					(!! aleqd x (imeq1d (Lsyl Teqeq2 (Lsyl xEq2 (bi2i mSetEq))))))))))))

		# A run stays good if it does so after its 1st step
		(theorem F skrStays1 ((G wff) (I T S R class) (v set) (bound w set)
				(h #"G /\ iterEdge v w (skr_free I T S R) -> w ec. skr_stays I T S R") (g #"G -> v ec. skr_at I T R \/ v ec. skr_good I T S"))
			#"G -> v ec. skr_stays I T S R"
			`(Lsyl (bi2i (!! skrStaysAt y)) @ !! iald y @ exp
				,(let ((as-v '(Lsyl xClel (Lsyl (bi1i mSetEq) anr))))
					(el2 '(Lsyl (!! io_chainHead w) anr)
						`(exp (mpbird (oreqd ,as-v ,as-v) (Lsyl g ,(up 2))))
						(case-ex '(w) `(Lmpd ,(snd 'anr) (Lsyl (!! eal y) (Lsyl (bi1i (!! skrStaysAt y)) (Lsyl h (iand ,(up 2) ,(fst 'anr)))))))))))
		(theorem F skrInC ((A B C D R class)) #"A = C /\ B = D -> pr A B e. R -> pr C D e. R"
			`(Lsyl xElL ,(cong2 'anl 'anr)))
		(theorem F skrAtNow ((I T R A B class) (v set) (bound s h b set) (hA #"xSet A") (hB #"xSet B"))
			#"(pr A B e. R /\ skr_reach I T B h) /\ v = pr A h -> v ec. skr_at I T R"
			(wits '((s hA) (b hB))
				`(Lsyl (!! skrAtI s h b)
					(iand (mEqTrd ,(snd (up 2)) (Lsyl xEq1 (opsSym ,(at 2 1))))
						(iand (mpbird (Lsyl skrReachEq anr) ,(snd (fst (up 2))))
							(Lmpd ,(fst (fst (up 2))) (Lsyl skrInC (iand (opsSym ,(at 2 1)) (opsSym anr)))))))))
		(theorem F pub skr_in ((I T S R A B class) (hA #"xSet A") (hB #"xSet B")) #"pr A B e. R -> skr_safe I T S R A B"
			`(!! iald h @ exp @ !! iald x @ exp
				(!! skrStays1 w
					(sylc absurd ,(snd '(Lsyl (bi1i skrFreeAt) anr)) (Lsyl (!! skrAtNow s h b hA hB) anl))
					(orld (!! skrAtNow s h b hA hB)))))

		(theorem F skrElL ((A B C class)) #"A = B -> (A e. C <-> B e. C)" '(ibid xElL (Lsyl xElL (opsSym Lid))))
		(theorem F skrNextAt ((I T S R A B class) (bound p e c d set))
			#"skr_next I T S R A B <-> E. p pr A p e. S /\ A. e A. c (pr A (pr e c) e. S -> e = mz /\ skr_safe I T S R c B \/ E. d (pr B (pr e d) e. T /\ skr_safe I T S R c d))"
			'(ibii Lid Lid))
		(theorem F skrNextEq ((I T S R A B C D class)) #"A = C /\ B = D -> skr_next I T S R A B -> skr_next I T S R C D"
			`(bi1d (aneqd (!! exeqd p (Lsyl skrElL (Lsyl xEq1 anl)))
				(!! aleqd e @ !! aleqd c @ imeqd (Lsyl skrElL (Lsyl xEq1 anl))
					(oreqd (aneq2d (ibid (Lsyl skr_safeEq (iand (La1i mEqId) anr)) (Lsyl skr_safeEq (iand (La1i mEqId) (opsSym anr)))))
						(!! exeqd d (aneq1d (Lsyl skrElL (Lsyl xEq1 anr)))))))))

		# What a step of `S` leaves
		(theorem F skrStep1 ((I T S R class) (bound a b h e c k w d set))
			#"((skr_next I T S R a b /\ skr_reach I T b h) /\ w = pr c k) /\ (pr a (pr e c) e. S /\ (e = mz /\ k = h \/ ~ e = mz /\ k = pr e h)) -> w ec. skr_stays I T S R"
			(el2 `(Lmpd ,(fst 'anr) ,(all-of '(e c) (snd `(Lsyl (bi1i (!! skrNextAt p e c d)) ,(fst (fst 'anl))))))
				`(exp (Lsyl skrUse
					(iand (iand ,(snd 'anr) ,(snd (fst (fst (up 1)))))
						(mEqTrd ,(snd (fst (up 1)))
							(Lsyl xEq2 ,(split (snd (snd (up 1))) (snd 'anr) `(sylc absurd ,(fst 'anr) ,(fst (at 2 1)))))))))
				(case-ex '(d)
					`(Lsyl skrUse
						(iand (iand ,(snd 'anr) (skrReachDo ,(snd (fst (fst (up 1)))) ,(fst 'anr) ,(snd (snd (up 1))))) ,(snd (fst (up 1))))))))
		(theorem F skrCanStep ((S class) (a set) (bound p set)) #"E. p pr a p e. S -> ~ run_ub S a"
			'(Lsyl (ax_mp anr con3) notnot1))
		(theorem F skrUbEq ((S class) (a b set)) #"a = b -> run_ub S a -> run_ub S b"
			'(bi1d (aneqd (noteqd Teqeq1) (noteqd (!! exeqd p (Lsyl skrElL xEq1))))))
		(theorem F skrStep ((I T S R class) (bound a b h v w set))
			#"(skr_next I T S R a b /\ skr_reach I T b h) /\ (v = pr a h /\ iterEdge v w (run_step S)) -> w ec. skr_stays I T S R"
			(uses2 '(x y) `(Lsyl (!! xRelE x y ,V ,V) (Lsyl (bi1i xEdge) ,(snd 'anr))) '(s g e c k)
				(note (inj (tr2 (fst (fst 'anr)) `(mEqTrd ,(fst (at 2 1)) ,(fst (snd (up 2))))))
					(split (snd (at 2 1))
						`(Lsyl (!! skrStep1 a b h e c k w d)
							(iand (iand ,(fst (up 4)) ,(tr2 (snd (at 4 1)) (snd (fst (at 4 2)))))
								(iand (Lmpd ,(fst 'anr) (Lsyl skrInC (iand ,(fst (at 2 1)) (La1i mEqId))))
									(mpbid (oreqd (aneq2d (Lsyl Teqeq2 ,(snd (at 2 1)))) (aneq2d (Lsyl Teqeq2 (Lsyl xEq2 ,(snd (at 2 1))))))
										,(snd 'anr)))))
						`(sylc absurd (Lsyl (!! skrCanStep p) ,(fst `(Lsyl (bi1i (!! skrNextAt p e1 c1 d)) ,(fst (fst (up 4))))))
							(Lmpd ,(fst 'anr) (Lsyl skrUbEq ,(fst (at 2 1)))))))))

		(theorem F skrGoodNow ((I T S class) (bound a b h s g d set) (v set)) #"(skr_reach I T b h /\ ~ run_ub S a) /\ v = pr a h -> v ec. skr_good I T S"
			'(Lsyl (!! skrGoodI a h b) (iand anr anl)))
		(theorem F skrStepS ((I T S R class) (bound a b h w p e c d set))
			#"skr_next I T S R a b -> skr_safe I T S R a b"
			`(!! iald h @ exp @ !! iald x @ exp @ !! skrStays1 w
				(Lsyl (!! skrStep a b h x w) (iand ,(fst (up 1)) (iand ,(snd (up 1)) ,(fst '(Lsyl (bi1i skrFreeAt) anr)))))
				(orrd (Lsyl (!! skrGoodNow a b h s g d)
					(iand (iand anlr (Lsyl (!! skrCanStep p) ,(fst `(Lsyl (bi1i (!! skrNextAt p e c d)) ,(up 2))))) anr)))))
		(theorem F pub skr_step ((I T S R A B class) (hA #"xSet A") (hB #"xSet B")) #"skr_next I T S R A B -> skr_safe I T S R A B"
			(wits '((a hA) (b hB))
				`(Lmpd (Lsyl (!! skrStepS a b h w p e c d) (Lmpd ,(up 2) (Lsyl skrNextEq (iand (opsSym ,(at 2 1)) (opsSym anr)))))
					(Lsyl skr_safeEq (iand ,(at 2 1) anr)))))

		# The end of a run, and the refinement
		(theorem F skrUbNe ((S class) (a set)) #"run_ub S a -> ~ a = mz" (with-dummies (p) 'anl))
		(theorem F skrStuck ((I T S R class) (h v w set) (bound p set) (k #"~ E. p pr mz p e. S")) #"v = pr mz h /\ iterEdge v w (skr_free I T S R) -> w ec. skr_stays I T S R"
			(uses2 '(x y) `(Lsyl (!! xRelE x y ,V ,V) (Lsyl (bi1i xEdge) ,(fst '(Lsyl (bi1i skrFreeAt) anr)))) '(s g e c j)
				(note `(xInjD ,V ,V ,(num 0) ,V ,(tr2 (fst (fst 'anr)) `(mEqTrd ,(fst (at 2 1)) ,(fst (up 2)))))
					(split (snd (at 2 1))
						`(sylc absurd (La1i k)
							,(put-as 'p P2 `(sylc xElL ,(cong2 (fst (at 3 1)) '(opsSym anr)) ,(fst (at 2 1)))))
						`(sylc absurd (Lsyl skrUbNe ,(fst 'anr)) ,(fst (at 2 1)))))))
		(theorem F skrEnded ((I T S R class) (bound a b h w p g d set) (k #"~ E. p pr mz p e. S")) #"a = mz -> skr_safe I T S R a b"
			(let ((v-is `(mEqTrd anr (Lsyl xEq1 ,(fst 'anl)))))
				`(!! iald h @ exp @ !! iald x @ exp @ !! skrStays1 w
					(Lsyl (!! skrStuck p k) (iand (Lsyl ,v-is anl) anr))
					(orrd (Lsyl (!! skrGoodNow a b h s g d)
						(iand (iand anlr (Lsyl (Lsyl (ax_mp skrUbNe con3) notnot1) ,(fst 'anl))) anr))))))
		(theorem F pub skr_end ((I T S R B class) (bound p set) (hB #"xSet B") (k #"~ E. p pr mz p e. S")) #"skr_safe I T S R mz B"
			`(ax_mp tru ,(wits `((a ,(num 0)) (b hB))
				`(Lmpd (Lsyl (!! skrEnded a b h w p g d k) ,(at 2 1)) (Lsyl skr_safeEq (iand ,(at 2 1) anr))))))

		(theorem F skrStaysS ((G wff) (I T S R class) (bound a b h v w y set) (hs #"G -> pr a b e. R -> skr_next I T S R a b"))
			#"(G /\ v ec. skr_stays I T S R) /\ iterEdge v w (run_step S) -> w ec. skr_stays I T S R"
			(split '(La1i em)
				(uses '(a h b) '(Lsyl (bi1i (!! skrAtAt a h b)) anr)
					`(Lsyl (!! skrStep a b h v w)
						(iand (iand (sylc hs ,(fst (up 3)) ,(snd (snd 'anr))) ,(fst (snd 'anr))) (iand ,(fst 'anr) ,(at 3 1)))))
				`(Lsyl (bi2i (!! skrStaysAt y)) @ !! iald y @ exp @
					Lmpd (Lsyl io_chainCons (iand (Lsyl (bi2i skrFreeAt) (iand ,(at 3 1) ,(at 3 2))) anr))
						(Lsyl (!! eal y) (Lsyl (bi1i (!! skrStaysAt y)) ,(snd (up 3)))))))
		(theorem F skrStaysNow ((I T S R class) (v set)) #"v ec. skr_stays I T S R -> v ec. skr_at I T R \/ v ec. skr_good I T S"
			'(Lmpd (Lsyl ioR0 (La1i mEqId)) (Lsyl (!! get y (bi1d (imeqd ioRC (oreqd xClel xClel)))) (bi1i (!! skrStaysAt y)))))
		(theorem F skrReachEqH ((I T B H K class)) #"H = K -> (skr_reach I T B H <-> skr_reach I T B K)"
			(exs '(s x y) '(aneq1d (aneq2d (aneq2d (Lsyl Teqeq2 xEq2))))))
		(theorem F skrStart ((I T S R A class) (b v set)) #"(skr_safe I T S R A b /\ b ec. I) /\ v = pr A mz -> v ec. skr_stays I T S R"
			(wits `((h ,(num 0)))
				`(Lsyl skrUse
					(iand (iand ,(fst (fst 'anl)) (mpbird (Lsyl skrReachEqH anr) (Lsyl skrReach0 ,(snd (fst 'anl))))) (mEqTrd ,(snd 'anl) (Lsyl xEq2 (opsSym anr)))))))
		(theorem F skrOut1 ((I T class) (bound b set) (h g set)) #"skr_reach I T b g /\ g = h -> h ec. traces I T"
			(uses '(s x y) 'anl
				(uses '(n) (snd 'anr)
					`(Lsyl (bi2i xTracesAt)
						,(ex '(s b x y n)
							`(iand (iand ,(fst (fst (at 2 1))) (iand ,(fst (snd (fst (at 2 1)))) (mEqTrd ,(snd (snd (fst (at 2 1)))) (Lsyl xEq2 ,(snd (up 2)))))) anr))))))
		(theorem F skrOut ((I T S R class) (t h v set) (bound s g b set)) #"v = pr t h /\ (v ec. skr_at I T R \/ v ec. skr_good I T S) -> h ec. traces I T"
			(let ((same-h (snd (inj (tr2 (fst 'anr) (fst (up 2))))))
					(out (λ (e) `(Lsyl (!! skrOut1 b) (iand ,(fst (snd 'anr)) ,e)))))
				(split 'anr
					(uses '(s g b) '(Lsyl (bi1i (!! skrAtAt s g b)) anr) (out same-h))
					(uses '(s g b) '(Lsyl (bi1i (!! skrGoodAt s g b)) anr) (out same-h)))))
		(theorem F pub skr_refines ((G wff) (I1 S I T R class) (bound a b set)
				(st #"G -> E. b b ec. I -> E. a a ec. I1") (hi #"G -> a ec. I1 -> E. b (b ec. I /\ skr_safe I T S R a b)")
				(hs #"G -> pr a b e. R -> skr_next I T S R a b"))
			#"G -> refines (traces I1 S) (traces I T)"
			`(iand
				(exp
					,(uses '(x) '(Lsyl (bi1i (!! df_clel x)) anr)
						(uses '(b t x1 y n) '(Lsyl (bi1i xTracesAt) (Lsyl anr anr))
							(uses '(a) `(sylc st ,(fst (up 2)) (Lsyl (!! iex b) ,(fst (fst 'anr))))
								`(Lsyl (bi2i (!! df_clel x))
									(Lsyl (!! iex x) (iand ,(fst (at 3 1)) (Lsyl xTrace0 (iand anr ,(fst (at 3 1)))))))))))
				(!! iald h @ exp
					,(uses '(a t x y n) '(Lsyl (bi1i xTracesAt) anr)
						(uses '(b) `(sylc hi ,(fst (up 1)) ,(fst (fst 'anr)))
							(note
								`(Lsyl (!! xReach v w (!! skrStaysS a b g v w u hs))
									(iand (iand ,(fst (up 2)) (Lsyl skrStart (iand (iand ,(snd 'anr) ,(fst 'anr)) ,(fst (snd (fst (at 2 1))))))) ,(snd (at 2 1))))
								`(Lsyl (!! skrOut s g b)
									(iand ,(snd (snd (fst (at 3 1))))
										(Lsyl skrStaysNow anr)))))))))))