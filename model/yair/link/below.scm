(define-library (model yair link below)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj)
		(only (model yair link rel) types-set or-in or-cases map-ex)
		(only (model yair link run) nil-set)
		(prefix (only (model yair link under) F) model/yair/link/under:))
	(export F part gens link-over)
	(begin
		(define F (unit "model/yair/link/below"))
		(import-unit F model/yair/link/under:F)
		(def F yl_private ((P N class) (dummy x b k s c set)) class #"{x | x ec. P /\ ~ E. b E. k E. s E. c (x = pr b k /\ pr b (pr s c) e. N)}")
		# the others
		(def F local ylShown ((P N class) (dummy x b k s c set)) class #"{x | x ec. P /\ E. b E. k E. s E. c (x = pr b k /\ pr b (pr s c) e. N)}")
		(def F local ylNamed ((N class) (b set) (dummy s c set)) wff #"E. s E. c pr b (pr s c) e. N")

		# Sets of rows
		(theorem F ylSetsEq ((A B class) (bound x set)) #"A. x (x ec. A <-> x ec. B) -> A = B" '(bi2i (!! df_cleq x)))
		(theorem F pub yl_orAssoc ((P1 P2 P3 class)) #"yl_or (yl_or P1 P2) P3 = yl_or P1 (yl_or P2 P3)"
			(named '(ax_mp (!! ax_gen x (ibii
					(Lsyl (bi2i ylOrC) (Lsyl (eori (Lsyl (eori orl (Lsyl orr (Lsyl (bi2i ylOrC) orl))) (bi1i ylOrC)) (Lsyl orr (Lsyl (bi2i ylOrC) orr))) (bi1i ylOrC)))
					(Lsyl (bi2i ylOrC) (Lsyl (eori (Lsyl orl (Lsyl (bi2i ylOrC) orl)) (Lsyl (eori (Lsyl orl (Lsyl (bi2i ylOrC) orr)) orr) (bi1i ylOrC))) (bi1i ylOrC)))))
				(!! ylSetsEq x))))
		(define (sym p) `(opsSym ,p))
		(define row-eq '(Lsyl Teqeq1 (bi2i mSetEq)))
		(def F local ylRowOf ((N class) (x set) (dummy b k s c set)) wff #"E. b E. k E. s E. c (x = pr b k /\ pr b (pr s c) e. N)")
		(define names-row `(!! exeqd b (!! exeqd k (!! exeqd s (!! exeqd c (aneq1d ,row-eq))))))
		(theorem F ylShownAt ((P N class) (x set)) #"x ec. ylShown P N <-> x ec. P /\ ylRowOf N x"
			(named `(!! mBeta y (aneqd xClel ,names-row))))
		(theorem F ylPrivateAt ((P N class) (x set)) #"x ec. yl_private P N <-> x ec. P /\ ~ ylRowOf N x"
			(named `(!! mBeta y (aneqd xClel (noteqd ,names-row)))))
		# P is what N names with the rest
		(theorem F ylPartIn ((P N class) (x set)) #"x ec. P -> x ec. yl_private P N \/ x ec. ylShown P N"
			(named `(Lmpd (La1i em) (eord (exp (orrd (Lsyl (bi2i ylShownAt) Lid))) (exp (orld (Lsyl (bi2i ylPrivateAt) Lid)))))))
		(theorem F ylPrivateP ((P N class) (x set)) #"x ec. yl_private P N -> x ec. P" (named `(Lsyl anl (bi1i ylPrivateAt))))
		(theorem F ylShownP ((P N class) (x set)) #"x ec. ylShown P N -> x ec. P" (named `(Lsyl anl (bi1i ylShownAt))))
		(define (into a) (if (null? a) 'Lid `(Lsyl (bi2i ylOrC) ,(if (eq? (car a) 'l) `(Lsyl orl ,(into (cdr a))) `(Lsyl orr ,(into (cdr a)))))))
		(define (out-of . cases) (list 'Lsyl (cons 'eori cases) '(bi1i ylOrC)))
		(theorem F ylSplit ((P1 P2 P3 N class)) #"yl_or (yl_or P1 P2) P3 = yl_or (yl_or (yl_or P1 (yl_private P3 N)) P2) (ylShown P3 N)"
			(named `(ax_mp (!! ax_gen x (ibii
					,(out-of (out-of (into '(l l l)) (into '(l r))) `(Lsyl (eori ,(into '(l l r)) ,(into '(r))) ylPartIn))
					,(out-of (out-of (out-of (into '(l l)) (list 'Lsyl (into '(r)) 'ylPrivateP)) (into '(l r))) (list 'Lsyl (into '(r)) 'ylShownP))))
				(!! ylSetsEq x))))

		# Names
		(theorem F ylSubE ((A B K class) (bound x set) (sub #"A. x (x ec. A -> x ec. B)") (hk #"xSet K")) #"K e. A -> K e. B"
			(named (wits '((x hk)) `(Lsyl (!! ylMemR x) (iand ,(at 1 1) (Lsyl (ax_mp sub (!! eal x)) (Lsyl ylMem (iand anr anl))))))))
		(theorem F ylHasOr ((X Y class) (b set)) #"yl_has (yl_or X Y) b -> yl_has X b \/ yl_has Y b"
			(named (el-ex '(x1) (list 'Lsyl `(eori (Lsyl orl (yoHasI ,V)) (Lsyl orr (yoHasI ,V))) (or-cases (vars 2) 'Lid)))))
		(theorem F ylHasMono ((A B class) (b set) (bound x set) (sub #"A. x (x ec. A -> x ec. B)")) #"yl_has A b -> yl_has B b"
			(named (el-ex '(x1) `(Lsyl (yoHasI ,V) (!! ylSubE x sub ,(vars 2))))))
		(define (sub p) `(!! ax_gen x ,p))
		(define has-private (list '!! 'ylHasMono 'x (sub 'ylPrivateP)))
		(define has-shown (list '!! 'ylHasMono 'x (sub 'ylShownP)))
		(define (has-in path) (list '!! 'ylHasMono 'x (sub (into path))))
		(theorem F ylShownN ((P N class) (b set)) #"yl_has (ylShown P N) b -> ylNamed N b"
			(named (el-ex '(x1) (wits `((w ,(vars 2)))
				(el `(Lsyl (bi1i ylShownAt) (Lsyl ylMem (iand anr anl))) (el-and (el-ex '(b1 k1 s1 c1) (leaf
					(ex '(s1 c1) `(sylc xElL (Lsyl xEq1 ,(fst (inj V V V V (tr2 (fst 'anr) (at 3 1))))) ,(snd 'anr)))))))))))
		(theorem F ylPrivateN ((P N class) (b set)) #"yl_has (yl_private P N) b -> ~ ylNamed N b"
			(named (el-ex '(x1) (wits `((w ,(vars 2)))
				`(inotda (sylc absurd ,(snd `(Lsyl (bi1i ylPrivateAt) (Lsyl ylMem (iand ,(at 2 1) ,(fst 'anl)))))
					,(el 'anr (el-ex '(s1 c1) (leaf (put-as 'b1 V (put-as 'k1 V (ex '(s1 c1)
						`(iand (mEqTrd ,(at 5 1) ,(sym (cong2 (at 5 4) (at 5 5)))) (sylc xElL (Lsyl xEq1 ,(sym (at 5 4))) ,(at 5 3)))))))))))))))
		(theorem F ylShownI ((P N S K class) (b c set) (hs #"xSet S") (hk #"xSet K")) #"pr b (pr S c) e. N /\ pr b K e. P -> pr b K e. ylShown P N"
			(named (wits `((w ,(pS V 'hk)))
				`(Lsyl (!! ylMemR w) (iand anr (Lsyl (bi2i ylShownAt) (iand (Lsyl ylMem (iand anr ,(snd 'anl)))
					,(put-as 'b1 V (put-as 'k1 'hk (put-as 's1 'hs (put-as 'c1 V
						`(iand (mEqTrd ,(at 5 1) ,(sym (cong2 (at 5 2) (at 5 3)))) (sylc xElL ,(sym (cong2 (at 5 2) (cong2 (at 5 4) (at 5 5)))) ,(fst (up 5)))))))))))))))

		(theorem F ylFunMono ((A B class) (bound x set) (sub #"A. x (x ec. A -> x ec. B)")) #"yl_fun B -> yl_fun A"
			(named `(Lsyl (bi2i (!! ylFunAt i1 x1 y1)) @ !! iald i1 @ !! iald x1 @ !! iald y1 @ exp @ exp @ Lsyl (ylFunE ,V ,V ,V)
				(iand anll (iand (Lsyl (!! ylSubE x sub ,(vars 2)) ,(at 2 1)) (Lsyl (!! ylSubE x sub ,(vars 2)) anr))))))
		(theorem F ylFunOr ((X Y class) (bound i set) (no #"A. i ~ (yl_has X i /\ yl_has Y i)")) #"yl_fun X /\ yl_fun Y -> yl_fun (yl_or X Y)"
			(named (let*
				((cross (λ (x y) `(sylc absurd (La1i (ax_mp no (!! eal i))) (iand (Lsyl (yoHasI ,V) ,x) (Lsyl (yoHasI ,V) ,y))))))
				`(Lsyl (bi2i (!! ylFunAt i x1 y1)) @ !! iald i @ !! iald x1 @ !! iald y1 @ exp @ exp
					,(split (or-cases (vars 2) (at 2 1))
						(split (or-cases (vars 2) (at 3 2)) `(Lsyl (ylFunE ,V ,V ,V) (iand ,(fst (up 4)) (iand ,(at 4 3) anr))) (cross (at 4 3) 'anr))
						(split (or-cases (vars 2) (at 3 2)) (cross 'anr (at 4 3)) `(Lsyl (ylFunE ,V ,V ,V) (iand ,(snd (up 4)) (iand ,(at 4 3) anr)))))))))
		(theorem F ylPlainMono ((A B class) (bound x set) (sub #"A. x (x ec. A -> x ec. B)")) #"yl_plain B -> yl_plain A"
			(named `(!! iald b1 @ !! iald s1 @ !! iald k1 @ exp @ sylc (!! ylPlainE b0 s0 k0 j c) anl (Lsyl (!! ylSubE x sub ,(vars 3)) anr))))
		(theorem F ylPlainOr ((X Y class)) #"yl_plain X /\ yl_plain Y -> yl_plain (yl_or X Y)"
			(named `(!! iald b1 @ !! iald s1 @ !! iald k1 @ exp ,(split (or-cases (vars 3) 'anr)
				`(sylc (!! ylPlainE b0 s0 k0 j c) ,(fst (up 2)) anr) `(sylc (!! ylPlainE b0 s0 k0 j c) ,(snd (up 2)) anr)))))
		(theorem F ylApartMono ((N1 A B class) (bound x set) (sub #"A. x (x ec. A -> x ec. B)")) #"yl_apart N1 B -> yl_apart N1 A"
			(named `(con3 (!! eximi b1 @ !! eximi d1 @ !! eximi s1 @ !! eximi r1 @ !! eximi c1 @ iand anl (Lsyl (!! ylSubE x sub ,(vars 3)) anr)))))
		(theorem F ylFits0 ((P1 P2 N1 N class) (bound k set)) #"yl_fits P1 P2 N1 N -> E. k pr mz (pr mz k) e. P1" (named (snd (snd '(bi1i (!! ylFitsAt b0 s0 c0 k))))))
		(define (or-has p l r) (split `(Lsyl ylHasOr ,p) l r))
		(define (clash-of rule fits a b) `(Lmpd ,b (sylc ,rule (La1i ,fits) ,a)))
		(define (fits-by nots fun rows zero)
			(named `(ax_mp tru (Lsyl (bi2i (!! ylFitsAt b1 s1 c1 k1)) (iand (iand (!! iald b1 (iand (inotda ,(car nots)) (inotda ,(cadr nots)))) ,fun)
				(iand (!! iald b1 @ !! iald s1 @ !! iald c1 @ exp ,rows) ,zero))))))
		(theorem F ylUpFits ((P1 P2 P3 N M class) (l #"yl_fits (yl_or P1 P2) P3 N M"))
			#"yl_fits (yl_or (yl_or P1 (yl_private P3 N)) P2) (ylShown P3 N) N M"
			(let*
				((a (λ (d) (fst (at d 1)))) (l1 (λ (p) `(Lsyl ,(has-in '(l)) ,p))) (l2 (λ (p) `(Lsyl ,(has-in '(r)) ,p))) (pr3 (λ (p) `(Lsyl ,has-private ,p))) (sh3 (λ (p) `(Lsyl ,has-shown ,p))))
				(fits-by
					(list
						(split (snd 'anr)
							(or-has (a 2)
								(or-has 'anr (clash-of 'ylFits12 'l (l1 'anr) (sh3 (at 4 2))) `(sylc absurd (Lsyl ylPrivateN anr) (Lsyl ylShownN ,(at 4 2))))
								(clash-of 'ylFits12 'l (l2 'anr) (sh3 (at 3 2))))
							(or-has (a 2)
								(or-has 'anr (clash-of 'ylFits1N 'l (l1 'anr) (at 4 2)) (clash-of 'ylFits2N 'l (pr3 'anr) (at 4 2)))
								(clash-of 'ylFits1N 'l (l2 'anr) (at 3 2))))
						(clash-of 'ylFits2N 'l (sh3 (fst 'anr)) (snd 'anr)))
					`(La1i (ax_mp (ax_mp l ylFits2) (!! ylFunMono x ,(sub 'ylShownP))))
					(map-ex 'k1 '(sylc (!! ylFitsT k1) (La1i l) anr) `(Lsyl (ylShownI ,V ,(vars 2)) (iand ,(at 2 1) anr)))
					`(La1i (ax_mp (ax_mp l (!! ylFits0 k1)) (!! eximi k1 (!! ylSubE x ,(sub (out-of (into '(l l)) (into '(r)))) ,(pS nil-set nil-set V))))))))
		(theorem F ylBothFits ((P1 P2 P3 N1 N M class) (u #"yl_fits (yl_or P1 (yl_private P3 N)) P2 N1 (yl_or N M)") (l #"yl_fits (yl_or P1 P2) P3 N M"))
			#"yl_fits P1 (yl_or P2 P3) N1 M"
			(let*
				((l1 (λ (p) `(Lsyl ,(has-in '(l)) ,p))) (l2 (λ (p) `(Lsyl ,(has-in '(r)) ,p))))
				(fits-by
					(list
						(split (snd 'anr)
							(or-has 'anr (clash-of 'ylFits12 'u (l1 (fst (at 3 1))) 'anr) (clash-of 'ylFits12 'l (l1 (fst (at 3 1))) 'anr))
							(clash-of 'ylFits1N 'l (l1 (fst (at 2 1))) 'anr))
						(or-has (fst 'anr) (clash-of 'ylFits1N 'l (l2 'anr) (snd (at 2 1))) (clash-of 'ylFits2N 'l 'anr (snd (at 2 1)))))
					`(La1i (ax_mp (iani (ax_mp u ylFits2) (ax_mp l ylFits2)) (!! ylFunOr i1 (!! ax_gen i1 (ax_mp ,(clash-of 'ylFits12 'l (l2 'anl) 'anr) inot)))))
					(map-ex 'k1 '(sylc (!! ylFitsT k1) (La1i u) anr) (or-in 'orld (vars 3) 'anr))
					`(La1i (ax_mp (ax_mp u (!! ylFits0 k1)) (!! eximi k1 ,(split (or-cases (pS nil-set nil-set V) 'Lid) 'anr
						(wits `((z1 ,nil-set))
							(let ((at-z (λ (p) `(Lmpd ,p (Lsyl yoHasC (opsSym anr))))))
								(clash-of 'ylFits12 'l
									(at-z `(La1i (ax_mp (ax_mp l (!! ylFits0 k2)) (!! eex k2 (yoHasI ,(pS nil-set V)))))) 
									(at-z `(Lsyl (yoHasI ,(pS nil-set V)) (Lsyl (!! ylSubE x ,(sub 'ylPrivateP) ,(pS nil-set nil-set V)) ,(at 2 1))))))))))))))

		# What is linked
		(theorem F ylOpenOn ((A B N class)) #"A = B -> yl_open A N = yl_open B N" (proof (by congr)))
		(theorem F ylStepOn ((A B N X Q R class)) #"A = B -> yl_step A N X Q R = yl_step B N X Q R" (proof (by congr)))
		(theorem F ylDoesPT ((P J T U P2 N1 Q1 R1 K class)) #"P = J /\ T = U -> (yl_does P T P2 N1 Q1 R1 K <-> yl_does J U P2 N1 Q1 R1 K)" (proof (by congr)))
		(theorem F ylDoesOn ((A B P N X Q R N1 Q1 R1 K class)) #"A = B -> (yl_does (yl_open A N) (yl_step A N X Q R) P N1 Q1 R1 K <-> yl_does (yl_open B N) (yl_step B N X Q R) P N1 Q1 R1 K)"
			'(Lsyl ylDoesPT (iand ylOpenOn ylStepOn)))
		(def F local ylCalled ((N W P2 class) (dummy b s c k set)) wff #"A. b A. s A. c A. k (pr b (pr s c) e. N /\ pr b (pr s k) e. W -> pr b (pr s k) e. P2)")
		(theorem F ylDoesFor ((P T P2 W N Q R K class) (to #"ylCalled N W P2") (does #"yl_does P T P2 N Q R K"))
			#"yl_does P T W N Q R K"
			(named (foldr (λ (x p) `(!! ax_gen ,x ,p))
				(let ((call '(Lsyl anl (Lsyl anl anl))))
					`(Lsyl (ax_mp does ,(all-of '(b1 c1 h1 m1 g1 j1 e1 u1 l1 s1) 'Lid))
						(iand (iand (iand (iand ,(fst call) (iand ,(fst (snd call))
									,(wits `((t1 ,types-set))
										(let ((to-t (λ (p) `(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) ,(list 'Lsyl p 'anl)))))
											`(sylc xElL (Lsyl xEq2 (Lsyl xEq1 anr)) (Lsyl (ax_mp to ,(all-of '(b1 t1 c1 j1) 'Lid)) (iand ,(to-t (fst call)) ,(to-t (snd (snd call))))))))))
									,(snd (up 2))) ,(snd 'anl)) anr)))
				'(b1 c1 h1 m1 g1 j1 e1 u1 l1 s1))))
		(theorem F ylOwnLow ((Q1 R1 Q R O S class)) #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S) -> yl_ownEvents Q1 R1 O S"
			(named `(!! iald e1 @ exp @ inotda (sylc absurd (Lmpd ,(at 2 1) (Lsyl (!! ylEventsAt f0) ,(up 2))) (Lsyl ylLowR anr)))))
		# the part of the proof H of a conjunction at a path
		(define (part h . steps) `(ax_mp ,h ,(foldr (λ (st p) (if p (list 'Lsyl p st) st)) #f steps)))
		(define (gens names p) (foldr (λ (x p) `(!! ax_gen ,x ,p)) p names))
		# P3 linked below P2, from the 2 links: K gets the premises of `layer` for the blocks of P3 that N names (names, only, plain, own), LOW,
		# which makes a proof about P3 one about these blocks, and WHOLE, which makes one about P2 the one about both. FOR and ON are the
		# rules like `ylDoesFor` and `ylDoesOn`
		(define (link-over upper lower k)
			(let*
				((u-fits (part upper 'anl 'anl 'anl)) (l-fits (part lower 'anl 'anl 'anl)) (u-plain (part upper 'anl 'anl 'anr))
					(plain2 `(ax_mp ,(part lower 'anl 'anl 'anr) (!! ylPlainMono x ,(sub (into '(r)))))))
				(k
					(list
						`(iani (iani (ylUpFits ,l-fits) (ax_mp (iani ,u-plain ,plain2) ylPlainOr)) ,(part lower 'anl 'anr))
						'(!! ax_gen b1 ylShownN) plain2 (part lower 'anr 'anl))
					(λ (for on p) `(,for ,(gens '(b1 s1 c1 k1) `(Lsyl (!! ylSubE x ,(sub 'ylShownP) ,(vars 3)) anr)) (ax_mp ,p (bi1i (ax_mp ylSplit ,on)))))
					(λ (for on p)
						`(ax_mp
							(,for ,(gens '(b1 s1 c1 k1) (split (or-cases (vars 3) 'anr) 'anr
									(clash-of 'ylFits12 l-fits `(Lsyl ,(has-in '(r)) (sylc ylFitsH (La1i ,u-fits) ,(fst 'anl))) `(Lsyl (yoHasI ,(vars 2)) anr))))
								,p)
							(bi1i (ax_mp (ax_mp yl_orAssoc (ax_mp ylSplit Teqtr3)) ,on)))))))
		# for any relations that `layer` accepts
		(theorem F ylLinksOver ((P1 P2 P3 N1 X1 Q1 R1 N X Q R M Y O S K1 K2 K3 J L class)
				(upper #"yl_names (yl_or P1 (yl_private P3 N)) P2 N1 X1 Q1 R1 (yl_or N M) (yl_or X Y) (yl_or Q O) (yl_or R S) /\ (yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S) /\ yl_does (yl_lo (yl_or P1 (yl_private P3 N)) P2 (yl_or N M)) (yl_loStep (yl_or P1 (yl_private P3 N)) P2 (yl_or N M) (yl_or X Y) (yl_or Q O) (yl_or R S)) P2 N1 Q1 R1 K1)")
				(lower #"yl_names (yl_or P1 P2) P3 N X Q R M Y O S /\ (yl_ownEvents Q R O S /\ yl_does (yl_lo (yl_or P1 P2) P3 M) (yl_loStep (yl_or P1 P2) P3 M Y O S) P3 N Q R K2)")
				(tells #"ylTells Q1 R1 Q R O S ylEvery K1 K2 K3 J L"))
			#"yl_names P1 (yl_or P2 P3) N1 X1 Q1 R1 M Y O S /\ (yl_ownEvents Q1 R1 O S /\ yl_does (yl_lo P1 (yl_or P2 P3) M) (yl_loStep P1 (yl_or P2 P3) M Y O S) (yl_or P2 P3) N1 Q1 R1 K3)"
			(let ((u-fits (part 'upper 'anl 'anl 'anl)) (l-fits (part 'lower 'anl 'anl 'anl)))
				(named `(iani
					(iani (iani (ylBothFits ,u-fits ,l-fits) (ax_mp ,(part 'upper 'anl 'anl 'anr) (!! ylPlainMono x ,(sub (into '(l))))))
						(iani (ax_mp ,(part 'upper 'anl 'anr 'anl) (!! ylApartMono x ,(sub (into '(r)))))
							(iani ,(part 'upper 'anl 'anr 'anr 'anl) ,(part 'lower 'anl 'anr 'anr 'anr))))
					(iani (ax_mp ,(part 'upper 'anr 'anl) ylOwnLow)
						,(link-over 'upper 'lower (λ (given low whole)
							(whole 'ylDoesFor 'ylDoesOn `(ylDoesAll ,@given ,(part 'upper 'anr 'anr) ,(low 'ylDoesFor 'ylDoesOn (part 'lower 'anr 'anr)) tells)))))))))
		(theorem F pub yl_linksBelow ((P1 P2 P3 N1 X1 Q1 R1 C1 N X Q R C M Y O S class)
				(upper #"yl_links (yl_or P1 (yl_private P3 N)) P2 N1 X1 Q1 R1 C1 (yl_or N M) (yl_or X Y) (yl_or Q O) (yl_or R S)")
				(lower #"yl_links (yl_or P1 P2) P3 N X Q R C M Y O S"))
			#"yl_links P1 (yl_or P2 P3) N1 X1 Q1 R1 (yl_via C1 Q R C) M Y O S"
			`(ylLinksOver upper lower (ylTellsCause ,(part 'upper 'anr 'anl) ,(part 'lower 'anr 'anl))))

		# For a library with any client
		(theorem F ylNamedAt ((A N class) (j set)) #"ylOnly A N -> yl_has A j -> ylNamed N j"
			(named `(Lsyl (!! get b1 (bi1d (imeqd (Lsyl congr_yl_has (iand ,same (bi2i mSetEq))) (!! exeqd s1 (!! exeqd c1 (Lsyl ylElL (Lsyl xEq1 (bi2i mSetEq)))))))) Lid)))
		(theorem F pub yl_belowFits ((P1 P2 P3 N1 N M class) (bound b s c set) (rows #"A. b (yl_has N b -> E. s E. c pr b (pr s c) e. N)")
				(fits #"yl_fits P1 P2 N1 (yl_or N M)") (lower #"yl_fits (yl_or P1 P2) P3 N M"))
			#"yl_fits (yl_or P1 (yl_private P3 N)) P2 N1 (yl_or N M)"
			(let ((pr3 (λ (p) `(Lsyl ,has-private ,p))))
				(fits-by
					(list
						(or-has (fst 'anr)
							`(sylc absurd (La1i ,(list 'ax_mp 'fits (fst '(!! ylFitsB b0 s0 c0 k0)))) (iand anr ,(snd (at 2 1))))
							(split (snd (at 2 1))
								(clash-of 'ylFits12 'lower `(Lsyl ,(has-in '(r)) anr) (pr3 (at 3 2)))
								(or-has 'anr `(sylc absurd (Lsyl ylPrivateN ,(at 4 2)) (Lsyl (ax_mp rows ylNamedAt) anr)) (clash-of 'ylFits2N 'lower (pr3 (at 4 2)) 'anr))))
						(clash-of 'ylFits2N 'fits (fst 'anr) (snd 'anr)))
					'(La1i (ax_mp fits ylFits2))
					'(sylc (!! ylFitsT k1) (La1i fits) anr)
					`(La1i (ax_mp (ax_mp fits (!! ylFits0 k1)) (!! eximi k1 (!! ylSubE x ,(sub (into '(l))) ,(pS nil-set nil-set V))))))))
		(theorem F pub yl_linksBelowOf ((P1 P2 P3 N1 X1 Q1 R1 C1 N X Q R C M Y O S class) (bound b s c set)
				(names #"yl_names P1 P2 N1 X1 Q1 R1 (yl_or N M) (yl_or X Y) (yl_or Q O) (yl_or R S)") (own #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)")
				(rows #"A. b (yl_has N b -> E. s E. c pr b (pr s c) e. N)") (plain #"yl_plain P3")
				(does #"yl_does (yl_lo (yl_or P1 (yl_private P3 N)) P2 (yl_or N M)) (yl_loStep (yl_or P1 (yl_private P3 N)) P2 (yl_or N M) (yl_or X Y) (yl_or Q O) (yl_or R S)) P2 N1 Q1 R1 (yl_cause Q1 R1 C1)")
				(lower #"yl_links (yl_or P1 P2) P3 N X Q R C M Y O S"))
			#"yl_links P1 (yl_or P2 P3) N1 X1 Q1 R1 (yl_via C1 Q R C) M Y O S"
			`(yl_linksBelow
				(iani
					(iani (iani (!! yl_belowFits b s c rows ,(part 'names 'anl 'anl) ,(part 'lower 'anl 'anl 'anl))
							(ax_mp (iani ,(part 'names 'anl 'anr) (ax_mp plain (!! ylPlainMono x ,(sub 'ylPrivateP)))) ylPlainOr))
						,(part 'names 'anr))
					(iani own does))
				lower))
		(theorem F ylMemC ((C class) (t set)) #"t ec. C -> t e. C"
			(named (wits `((z1 ,V)) `(Lsyl (!! ylMemR z1) (iand anr (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) anl))))))
		(theorem F ylClientSet ((P1 P3 N class) (set1 #"xSet P1") (set3 #"xSet P3")) #"xSet (yl_or P1 (yl_private P3 N))"
			(let ((in (λ (side eq p) `(Lmpd (Lsyl ,side ,(at 6 3)) (Lmpd (Lsyl (bi1i mMember) (Lsyl ylMem (iand (La1i mEqId) (sylc xElR ,(sym (at 6 eq)) (Lsyl ylMemC ,p))))) (Lsyl (!! ylvUnAt y z) ,(at 6 4)))))))
				(named `(ax_mp tru @ !! opsUse a1 (La1i set1) @ !! opsUse a3 (La1i set3) @ !! opsUse q1 (La1i (! pairExists a1 a3 q1)) @
					!! opsUse u1 (La1i (! ax_un u1 y z q1)) @ Lsyl (!! bsSep s1 t1) @ !! iald t1 @ exp
						,(split '(Lsyl (bi1i ylOrC) anr) (in 'upLeft 1 'anr) (in 'upRight 2 '(Lsyl ylPrivateP anr)))))))
		(theorem F ylFitsOn ((A B P2 N1 N class)) #"A = B -> (yl_fits A P2 N1 N <-> yl_fits B P2 N1 N)" (proof (by congr)))
		(theorem F ylOrOn ((A B P class)) #"A = B -> yl_or A P = yl_or B P" (proof (by congr)))
		(theorem F pub yl_linksBelowAny ((P1 P2 P3 N1 X1 Q1 R1 C1 N X Q R C M Y O S class) (bound b s c p set)
				(names #"yl_names P1 P2 N1 X1 Q1 R1 (yl_or N M) (yl_or X Y) (yl_or Q O) (yl_or R S)") (own #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)")
				(rows #"A. b (yl_has N b -> E. s E. c pr b (pr s c) e. N)") (plain #"yl_plain P3") (set1 #"xSet P1") (set3 #"xSet P3")
				(does #"A. p (yl_fits p P2 N1 (yl_or N M) -> yl_does (yl_lo p P2 (yl_or N M)) (yl_loStep p P2 (yl_or N M) (yl_or X Y) (yl_or Q O) (yl_or R S)) P2 N1 Q1 R1 (yl_cause Q1 R1 C1))")
				(lower #"yl_links (yl_or P1 P2) P3 N X Q R C M Y O S"))
			#"yl_links P1 (yl_or P2 P3) N1 X1 Q1 R1 (yl_via C1 Q R C) M Y O S"
			`(!! yl_linksBelowOf b s c names own rows plain
				(ax_mp tru ,(wits '((p (ylClientSet set1 set3)))
					`(mpbid (Lsyl ylDoesOn (Lsyl ylOrOn anr))
						(Lmpd (mpbird (Lsyl ylFitsOn anr) (La1i (!! yl_belowFits b s c rows ,(part 'names 'anl 'anl) ,(part 'lower 'anl 'anl 'anl)))) (La1i (ax_mp does (!! eal p)))))))
				lower))
))
