(define-library (model yair link ends-below)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(only (model yair link rel) types-set or-cases)
		(only (model yair link run) nil-set)
		(only (model yair link below) into sub part gens clash-of)
		(prefix (only (model yair link returns) F) model/yair/link/returns:)
		(prefix (only (model yair link over) F) model/yair/link/over:))
	(export F)
	(begin
		(define F (unit "model/yair/link/ends-below"))
		(import-unit F model/yair/link/returns:F)
		(import-unit F model/yair/link/over:F)
		(define (str . xs) (foldr string-append "" xs))
		(define (sym p) `(opsSym ,p))
		(define S2 (vars 2))
		(define V1 (pS V nil-set))
		(define (mEq3 a b c) `(mEqTrd ,a (mEqTrd ,b ,c)))
		(define (event p) `(Lsyl congr_yl_eventOf ,(iands same same p)))
		(def F yl_baseBoth ((K G H class) (dummy l0 a x w u l set)) wff
			#"A. l0 E. a (pr a a e. K /\ A. x A. w A. u A. l (((x = pr a l0 /\ io_chain x yl_both w) /\ w = pr u l) /\ l ec. H -> u ec. G))")
		(def F yl_baseRows ((K G Q R C B H class) (dummy l0 a x w u l d set)) wff
			#"A. l0 E. a (pr a a e. K /\ A. x A. w A. u A. l A. d (((x = pr (pr a l0) mz /\ io_chain x (yl_rowsEdge Q R C B) w) /\ w = pr (pr u l) d) /\ l ec. H -> u ec. G))")
		(define base-all
			(λ (names)
				`(!! iald l0 ,(put-as (quote a) nil-set `(iand (sylc xElL ,(sym (cong2 (at 1 1) (at 1 1))) (La1i yl_rowsNil2))
					,(foldr (λ (x p) `(!! iald ,x ,p)) '(exp (La1i (ax_mp tru (bi2i (!! mBeta l (La1i Lbiid)))))) names))))))
		(theorem F pub yl_baseBothAll ((Q R C B H class) (bound l set)) #"yl_baseBoth (yl_rows Q R C B) {l | T.} H"
			(named `(ax_mp tru ,(base-all '(x w u l1)))))
		(theorem F pub yl_baseRowsAll ((Q1 R1 C1 B1 Q R C B H class) (bound l set)) #"yl_baseRows (yl_rows Q1 R1 C1 B1) {l | T.} Q R C B H"
			(named `(ax_mp tru ,(base-all '(x w u l1 d)))))

		# A history with no event of the interface
		(def F local ebClean ((Q R class) (u set) (dummy x set)) wff #"A. x (io_has u x -> ~ yl_eventOf Q R x)")
		(theorem F ebCleanC ((Q R class) (a b set)) #"a = b -> (ebClean Q R a <-> ebClean Q R b)" (named '(!! aleqd x (imeq1d ioHasH))))
		(theorem F ebClean0 ((Q R class) (a set)) #"a = mz -> ebClean Q R a" (named '(!! iald x1 (exp ioHasNil))))
		(theorem F ebCleanTail ((Q R class) (u g i set)) #"ebClean Q R i /\ i = pr g u -> ebClean Q R u"
			(named `(!! iald x1 (exp (Lmpd (Lsyl ioHasMore (iand anr ,(snd 'anl))) (Lsyl (!! eal x1) ,(fst 'anl)))))))
		(theorem F ebCleanNot ((Q R class) (u g i set) (J wff)) #"(ebClean Q R i /\ i = pr g u) /\ yl_eventOf Q R g -> J"
			(named (wits `((x1 ,V)) `(sylc absurd (Lmpd (mpbird (Lsyl ioHasC anr) (Lsyl ioHasHere ,(snd (fst 'anl)))) (Lsyl (!! eal x1) ,(fst (fst 'anl)))) (mpbird ,(event 'anr) ,(snd 'anl))))))
		(theorem F ebCleanMore ((Q R class) (u g i set)) #"(ebClean Q R u /\ ~ yl_eventOf Q R g) /\ i = pr g u -> ebClean Q R i"
			(named `(!! iald x1 (exp ,(split `(Lsyl ioHasCons (iand anr ,(snd 'anl)))
				`(mpbird (noteqd ,(event 'anr)) ,(snd (fst (fst 'anl)))) `(Lmpd anr (Lsyl (!! eal x1) ,(fst (fst (fst 'anl))))))))))

		# What rows reach from a history p without the interface: before the call e both are the same, and after it the one below is p with a path
		# of e. An answer has a row for that path
		(define G "(((yl_eventOf Q mz e /\\ yl_split Q R) /\\ yl_rowsFor Q R C B) /\\ ebClean Q R p)")
		(define (g-call p) (fst (fst (fst p))))
		(define (g-split p) (snd (fst (fst p))))
		(define (g-rows p) (snd (fst p)))
		(define (since k l) (str "(rbLink yl_both mz p " k " " l " /\\ yl_path C e " k ")"))
		(def F local ebAns ((R C B U L class) (e p set) (dummy f n set)) wff
			(str "A. f (U = pr f (pr e p) /\\ yl_eventOf mz R f -> E. n (" (since "n" "L") " /\\ pr e (pr n f) e. B))"))
		(def F local ebSt ((Q R C B class) (e p u l d set)) wff
			(str "((ebClean Q R l /\\ (ebClean Q R u -> l = u)) /\\ (u = pr e p -> " (since "d" "l") ")) /\\ ebAns R C B u l e p"))
		(define (not-mz p) `(sylc absurd (La1i (xPairNe ,V)) ,p))
		(define (no-both p both) `(sylc absurd (Lsyl (!! tuSplitE e9) ,(g-split p)) ,both))
		(define given '(Lsyl anl anl))
		(define state '(Lsyl anr anl))
		(define new '(Lsyl anl anr))
		(define why '(Lsyl anr anr))
		(define (later p k) (list 'Lsyl p (up k)))
		(define (st-low p) (fst (fst (fst p))))
		(define (st-same p) (snd (fst (fst p))))
		(define (st-call p) (snd (fst p)))
		(define i-is (λ (n) (later (fst new) n)))
		(define k-is (λ (n) (later (fst (snd new)) n)))
		(define m-is (λ (n) (later (snd (snd new)) n)))
		(define link-as (λ (eq p) `(mpbird (Lsyl rbLinkQ ,eq) ,p)))
		(theorem F ebCallS ((Q R C B class) (e p u l d g i k m set)) (str "(" G " /\\ ebSt Q R C B e p u l d) /\\ ((i = pr g u /\\ (k = l /\\ m = mz)) /\\ rxAsk Q R B u d g) -> ebSt Q R C B e p i k m")
			(named `(iand (iand (iand
						(mpbird (Lsyl ebCleanC ,(k-is 0)) ,(st-low state))
						(exp (Lsyl ebCleanNot (iand (iand anr ,(i-is 1)) (Lsyl rxAskEv ,(later why 1))))))
					(exp ,(let ((e (inj V V V V (tr2 (i-is 1) 'anr))))
						(note `(mpbird (Lsyl ebCleanC ,(snd e)) ,(snd (later given 1)))
							`(iand (mpbird (Lsyl rbLinkAll (iand (iand ,same ,same) (iand ,(m-is 2) (mEqTrd ,(k-is 2) (mEqTrd (Lmpd anr ,(st-same (later state 2))) ,(later (snd e) 1))))))
										(Lsyl rbLink0Z (La1i tru)))
								(Lsyl ovPathNil ,(m-is 2)))))))
				(!! iald f1 (exp ,(let ((e (inj V V V S2 (tr2 (i-is 1) (fst 'anr)))))
					(note `(Lmpd ,(snd e) ,(st-call (later state 1)))
						(note `(mpbird ,(event (later (fst e) 1)) ,(snd (at 2 1)))
							(put-as 'n1 V `(iand
								(iand ,(link-as `(iand anr ,(k-is 4)) (fst (at 3 1))) (mpbird (Lsyl ovPathC anr) ,(snd (at 3 1))))
								,(wits `((f2 ,V) (t2 ,V))
									(split `(Lsyl (!! rxAskE f2 t2) ,(later why 6))
										(no-both (later given 7) `(iand anr ,(at 7 3)))
										`(sylc xElL ,(cong2 (at 7 5) (cong2 (sym (at 7 4)) (later (fst e) 6)))
											(Lmpd (mEqTrd ,(later (snd e) 6) ,(sym (cong2 (at 7 5) (at 7 6)))) anr))))))))))))))
		(theorem F ebBothS ((Q R C B class) (e p u l d g i k m set)) (str "(" G " /\\ ebSt Q R C B e p u l d) /\\ ((i = pr g u /\\ (k = pr g l /\\ m = mz)) /\\ ~ yl_eventOf Q R g) -> ebSt Q R C B e p i k m")
			(named (let ((own (λ (n p) `(sylc absurd ,(later why n) ,p))))
				`(iand (iand (iand
							(Lsyl ebCleanMore (iand (iand ,(st-low state) ,why) ,(k-is 0)))
							(exp (mEqTrd ,(k-is 1) (mEqTrd (Lsyl xEq2 (Lmpd (Lsyl ebCleanTail (iand anr ,(i-is 1))) ,(st-same (later state 1)))) ,(sym (i-is 1))))))
						(exp ,(own 1 `(mpbird ,(event (fst (inj V V V V (tr2 (i-is 1) 'anr)))) (Lsyl ylEvCall ,(g-call (later given 1)))))))
					(!! iald f1 (exp ,(own 1 `(mpbird ,(event (fst (inj V V V S2 (tr2 (i-is 1) (fst 'anr))))) (Lsyl ylEvAns ,(snd 'anr))))))))))
		(theorem F ebTwo ((p k l x k2 l2 set)) #"rbLink yl_both mz p k l /\ (k2 = pr x k /\ l2 = pr x l) -> rbLink yl_both mz p k2 l2"
			(named (wits `((o ,nil-set)) `(mpbid (Lsyl rbLinkD anr) (Lsyl rbTwo (iand (mpbird (Lsyl rbLinkD anr) ,(fst 'anl)) ,(snd 'anl)))))))
		(theorem F ebRowS ((Q R C B class) (e p u l d g i k m set)) (str "(" G " /\\ ebSt Q R C B e p u l d) /\\ ((i = u /\\ (k = pr g l /\\ m = pr g d)) /\\ rxRow C u d g) -> ebSt Q R C B e p i k m")
			(named (uses '(f1 t1) why (wits `((d1 ,V) (x1 ,V))
				(note `(Lmpd (sylc xElL ,(sym (cong2 same (cong2 (at 3 2) (at 3 3)))) ,(snd (at 3 1))) (Lsyl (!! rxRowC f1 d1 x1) ,(g-rows (later given 3))))
					(let ((u-is (λ (n) (fst (at (+ n 4) 1)))) (row (λ (n) (snd (at (+ n 4) 1)))) (f-ev (λ (n) (fst (at (+ n 4) 4)))) (as-u (λ (n p) `(mEqTrd ,(sym (i-is (+ n 4))) ,p))))
						`(iand (iand (iand
									(Lsyl ebCleanMore (iand (iand ,(st-low (later state 4)) (mpbid (noteqd ,(event (at 4 3))) ,(snd 'anr))) ,(k-is 4)))
									(exp (Lsyl ebCleanNot (iand (iand anr (mEqTrd ,(i-is 5) ,(u-is 1))) (Lsyl ylEvCall ,(f-ev 1))))))
								(exp ,(let ((e (inj V V V V (tr2 (u-is 1) (as-u 1 'anr)))))
									(note `(Lmpd ,(as-u 1 'anr) ,(st-call (later state 5)))
										`(iand (Lsyl ebTwo (iand ,(fst 'anr) (iand ,(m-is 6) ,(k-is 6))))
											(Lsyl ovPathOn (iand (iand ,(snd 'anr) (sylc xElL (Lsyl xEq1 ,(later (fst e) 1)) ,(row 2))) ,(m-is 6))))))))
							(!! iald f2 (exp ,(let ((e (inj V V V S2 (tr2 (u-is 1) (as-u 1 '(Lsyl anl anr))))))
								(no-both (later given 5) `(iand (mpbird ,(event (sym (fst e))) ,(f-ev 1)) ,(snd 'anr)))))))))))))
		(def F local ebAll ((Q R C B class) (e p set) (dummy y u l d set)) class #"{y | E. u E. l E. d (y = pr (pr u l) d /\ ebSt Q R C B e p u l d)}")
		(theorem F ebAllAt ((Q R C B class) (e p y set) (bound u l d set)) #"y ec. ebAll Q R C B e p <-> E. u E. l E. d (y = pr (pr u l) d /\ ebSt Q R C B e p u l d)"
			(named '(!! mBeta x (!! exeqd u (!! exeqd l (!! exeqd d (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))))
		(theorem F ebAllS ((Q R C B class) (e p set) (bound v w set)) (str "(" G " /\\ v ec. ebAll Q R C B e p) /\\ iterEdge v w (yl_rowsEdge Q R C B) -> w ec. ebAll Q R C B e p")
			(named (uses '(u l d) '(Lsyl (bi1i (!! ebAllAt u l d)) (Lsyl anr anl))
				# RULE for the new state, whose parts are SETS; W-IS and REASON are the parts of the edge
				(let ((go (λ (rule sets w-is reason)
						`(Lsyl (bi2i (!! ebAllAt u2 l2 d2)) ,(put-as 'u2 (car sets) (put-as 'l2 (cadr sets) (put-as 'd2 (caddr sets)
							`(iand (mEqTrd ,(later w-is 3) ,(sym (cong2 (cong2 (at 6 4) (at 6 5)) 'anr)))
								(Lsyl ,rule (iand (iand ,(fst (fst (up 6))) ,(snd (at 6 1))) (iand (iand ,(at 6 4) (iand ,(at 6 5) anr)) ,(later reason 3)))))))))))) 
					(el `(Lsyl (!! rxEdge g x1) ,(snd (up 1))) (el-or
						(el-ex '(g) (leaf (note `(Lsyl rxAE (iand anr ,(fst (at 2 1)))) (go 'ebCallS (list S2 V nil-set) (fst 'anr) (snd 'anr)))))
						(el-ex '(x1) (leaf (split `(Lsyl rxBE (iand anr ,(fst (at 2 1))))
							(go 'ebBothS (list S2 S2 nil-set) (snd 'anr) (fst 'anr))
							(go 'ebRowS (list V S2 S2) (snd 'anr) (fst 'anr)))))))))))
		(theorem F ebReach ((Q R C B class) (e p y set) (bound u l d set)) (str G " /\\ y ec. yl_rowsAt Q R C B -> E. u E. l E. d (y = pr (pr u l) d /\\ ebSt Q R C B e p u l d)")
			(named (uses '(s) '(Lsyl (!! rxFrom s) anr)
				`(Lsyl (bi1i (!! ebAllAt u l d)) (Lsyl (!! ioInd v w ebAllS) (iand
					(iand ,(fst (up 1)) (Lsyl (bi2i (!! ebAllAt u2 l2 d2)) ,(put-as 'u2 nil-set (put-as 'l2 nil-set (put-as 'd2 nil-set
						`(iand (mEqTrd ,(fst (fst (at 4 1))) ,(sym (cong2 (cong2 (at 4 2) (at 4 3)) (at 4 4))))
							(iand (iand (iand (Lsyl ebClean0 ,(at 4 3)) (exp ,(to (at 5 3) (at 5 2)))) (exp ,(not-mz `(mEqTrd ,(sym 'anr) ,(at 5 2)))))
								(!! iald f1 (exp ,(not-mz `(mEqTrd ,(sym (fst 'anr)) ,(at 5 2))))))))))))
					,(snd 'anr)))))))
		# the state at a pair, with the part since the last event
		(theorem F ebStC ((Q R C B class) (e p u l d i k m set)) #"(u = i /\ l = k) /\ d = m -> (ebSt Q R C B e p u l d <-> ebSt Q R C B e p i k m)"
			(named `(aneqd (aneqd (aneqd (Lsyl ebCleanC ,(snd 'anl)) (imeqd (Lsyl ebCleanC ,(fst 'anl)) (Teqeqd ,(snd 'anl) ,(fst 'anl))))
				(imeqd (Lsyl Teqeq1 ,(fst 'anl)) (aneqd (Lsyl rbLinkQ (iand anr ,(snd 'anl))) (Lsyl ovPathC anr))))
				(!! aleqd f (imeqd (aneq1d (Lsyl Teqeq1 ,(fst 'anl))) (!! exeqd n (aneq1d (aneq1d (Lsyl rbLinkQ (iand ,same ,(snd 'anl)))))))))))
		(theorem F ebAtPair ((Q R C B class) (e p u l set) (bound d set)) (str G " /\\ pr u l e. yl_rows Q R C B -> E. d ebSt Q R C B e p u l d")
			(named (wits `((w1 ,S2)) (uses '(d1 y) `(Lsyl (bi1i (!! rwPairAt d1 y)) (Lsyl ylMem (iand anr ,(snd 'anl))))
				(uses '(u1 l1 d2) `(Lsyl (!! ebReach u1 l1 d2) (iand ,(fst (up 2)) ,(snd 'anr)))
					(put-as 'd V
						(let* ((e (inj V V S2 V (tr2 (fst (at 3 1)) (fst (at 3 2))))) (ul (inj V V V V `(mEqTrd ,(sym (at 4 1)) ,(fst e)))))
							`(mpbird (Lsyl ebStC (iand (iand ,(fst ul) ,(snd ul)) anr)) ,(snd (at 3 2))))))))))
		(theorem F ebAnswered ((Q R C B class) (e p l f set) (bound n set)) (str G " /\\ (yl_eventOf mz R f /\\ pr (pr f (pr e p)) l e. yl_rows Q R C B) -> E. n (" (since "n" "l") " /\\ pr e (pr n f) e. B)")
			(named (wits `((u1 ,(vars 3)) (f1 ,V)) (uses '(d) `(Lsyl (!! ebAtPair d) (iand ,(fst (up 2)) (sylc xElL (Lsyl xEq1 ,(sym (at 2 1))) ,(snd (snd (up 2))))))
				(uses '(n1) `(Lmpd (iand (mEqTrd ,(at 3 1) (Lsyl xEq1 ,(sym (at 3 2)))) (mpbird ,(event (at 3 2)) ,(fst (snd (up 3))))) ,(all-of '(f1) (snd 'anr)))
					(put-as 'n V `(iand (iand ,(link-as `(iand anr ,same) (fst (fst (at 2 1)))) (mpbird (Lsyl ovPathC anr) ,(snd (fst (at 2 1)))))
						(sylc xElL ,(cong2 same (cong2 (sym 'anr) (at 5 2))) ,(snd (at 2 1))))))))))
		# <a, a> only for such a history
		(theorem F ebStart ((Q R C B class) (e a set)) #"((yl_eventOf Q mz e /\ yl_split Q R) /\ yl_rowsFor Q R C B) /\ pr a a e. yl_rows Q R C B -> ebClean Q R a"
			(named (wits `((p1 ,nil-set)) (uses '(d) `(Lsyl (!! ebAtPair d) (iand (iand ,(fst (up 1)) (Lsyl ebClean0 anr)) ,(snd (up 1))))
				(st-low 'anr)))))
		(theorem F ebFin ((Q R C B class) (u l set)) #"pr u l e. yl_rows Q R C B -> rbFin l" '(Lsyl rbFinCause yl_rowsFlat))
		# right after the call e, the 3rd part is the history below
		(theorem F ebCalledAt ((Q R C B class) (e k set)) #"((yl_eventOf Q mz e /\ yl_split Q R) /\ yl_rowsFor Q R C B) /\ pr (pr e mz) k e. yl_rows Q R C B -> pr (pr (pr e mz) k) k e. yl_rowsAt Q R C B"
			(named (wits `((u1 ,V1)) (uses '(d1) `(Lsyl (!! ovOpen d1) (sylc xElL (Lsyl xEq1 ,(sym 'anr)) ,(snd (up 1))))
				(wits `((y1 ,(pS S2 V))) (uses '(u l d) `(Lsyl (!! ovReach u l d) (iand ,(fst (up 3)) (Lsyl ylMem (iand anr ,(at 2 1)))))
					(let* ((e (inj S2 V S2 V (tr2 (at 2 1) (fst 'anr)))) (ul (inj V V V V (fst e))))
						(note `(Lmpd (mEqTrd ,(sym (fst ul)) ,(at 4 1)) ,(snd (fst (snd 'anr))))
							`(sylc xElL ,(cong2 (cong2 (at 5 1) same) (sym (mEq3 (later (snd ul) 1) (fst 'anr) (sym (later (snd e) 1))))) ,(at 5 2))))))))))
		(theorem F ebRestart ((Q R C B class) (a set) (s #"yl_split Q R") (r #"yl_rowsFor Q R C B")) #"pr a a e. yl_rows Q R C B -> rbRestart Q R (yl_rows Q R C B) a a"
			(named `(!! iald d1 (!! iald k1 (!! iald n1 (!! iald f1 (exp
				,(let* ((g (λ (n) `(iand (iand ,(fst (fst (fst (snd (up n))))) (La1i s)) (La1i r)))))
					(uses '(k2) `(Lsyl (!! ebAnswered k2) (iand (iand ,(g 0) (Lsyl ebStart (iand ,(g 0) anl))) ,(snd 'anr)))
						(note `(Lsyl rbSameZ (iand (Lsyl ebFin ,(fst (up 1))) (iand ,(fst (fst 'anr)) ,(snd (fst (snd (up 1)))))))
							(wits `((o ,nil-set))
								`(sylc xElL (Lsyl xEq1 (Lsyl xEq2 (Lsyl xEq2 anr))) (Lsyl (ovInC ,(vars 3) ,nil-set) (Lsyl (yl_rowsAnswer ,V) (iand
									(sylc xElL (Lsyl xEq1 (Lsyl xEq1 (Lsyl xEq2 ,(sym 'anr)))) (Lsyl ebCalledAt (iand ,(g 3) ,(snd (fst (fst (snd (up 3))))))))
									(iand ,(fst (snd (snd (up 3)))) (sylc xElL ,(cong2 same `(Lsyl xEq1 ,(sym (at 2 1)))) ,(snd (at 3 1)))))))))))))))))))

		# How the rows of the library below grow the 2 histories: a chain of triples from <<a, b>, mz>
		(define (grown q l k) (str "rbLink (yl_rowsEdge Q R C B) (pr a b) mz (pr " q " " l ") " k))
		(define (row q l k) (str "pr (pr a b) (pr (pr " q " " l ") " k ")"))
		(define S3 (pS S2 V))
		(define (hist x l k) (str "(" x " = mz /\\ " k " = " l " \\/ ~ " x " = mz /\\ " k " = pr " x " " l ")"))
		(theorem F ebGrowS ((D class) (a b q l k q2 l2 v w set) (K class) (hK #"xSet K"))
			#"rbLink D (pr a b) mz (pr q l) k /\ (iterEdge v w D /\ (v = pr (pr q l) k /\ w = pr (pr q2 l2) K)) -> rbLink D (pr a b) mz (pr q2 l2) K"
			(named (wits `((x1 ,S2) (o ,nil-set) (y1 ,S2) (y2 ,S2) (k2 hK))
				(let ((as (λ (y z) `(Lsyl rbLinkAll (iand (iand ,(at 5 1) ,(at 5 2)) (iand ,y ,z))))))
					`(mpbid ,(as (at 5 4) (at 5 5)) (Lsyl rbLinkS (iand (mpbird ,(as (at 5 3) same) ,(fst (up 5)))
						(iand ,(fst (snd (up 5))) (iand (mEqTrd ,(fst (snd (snd (up 5)))) (Lsyl xEq1 ,(sym (at 5 3)))) (mEqTrd ,(snd (snd (snd (up 5)))) ,(sym (cong2 (at 5 4) (at 5 5)))))))))))))
		# 1 step by the event E, to the 3rd part of SET; BODY proves a case of `yl_rowsEdge` for u1, l1, d1 and e1
		(define (by-row set body)
			(named (wits `((u1 ,V) (l1 ,V) (d1 ,V) (e1 ,V) (v1 ,S3) (w1 ,(pS S2 set)))
				`(Lsyl (ebGrowS ,set) (iand ,(fst (up 6)) (iand
					(Lsyl (!! rwEdgeI u1 l1 d1 e1 f1 t1) (iand (mEqTrd ,(at 6 5) ,(sym (cong2 (cong2 (at 6 1) (at 6 2)) (at 6 3)))) ,body))
					(iand ,(at 6 5) ,(at 6 6))))))))
		(define eu (cong2 (at 6 4) (at 6 1)))
		(define el2 (cong2 (at 6 4) (at 6 2)))
		(define ed (cong2 (at 6 4) (at 6 3)))
		(define (to-new u l d) `(mEqTrd ,(at 6 6) ,(cong2 (cong2 u l) d)))
		(define more (snd (up 6)))
		(theorem F ebGrowCall ((Q R C B class) (a b q l k e p set)) (str (grown "q" "l" "k") " /\\ (yl_eventOf Q mz e /\\ p = pr e q) -> " (grown "p" "l" "mz"))
			(by-row nil-set `(orld (orld (iand (orld (mpbird ,(event (at 6 4)) ,(fst more))) ,(to-new `(mEqTrd ,(snd more) ,(sym eu)) (sym (at 6 2)) same))))))
		(theorem F ebGrowBoth ((Q R C B class) (a b q l k x p m set)) (str (grown "q" "l" "k") " /\\ (~ yl_eventOf Q R x /\\ (p = pr x q /\\ m = pr x l)) -> " (grown "p" "m" "mz"))
			(by-row nil-set `(orld (orrd (iand (mpbird (noteqd ,(event (at 6 4))) ,(fst more)) ,(to-new `(mEqTrd ,(fst (snd more)) ,(sym eu)) `(mEqTrd ,(snd (snd more)) ,(sym el2)) same))))))
		(theorem F ebGrowRow ((Q R C B class) (a b q l k c t x m n set)) (str (grown "q" "l" "k") " /\\ ((q = pr c t /\\ pr c (pr k x) e. C) /\\ (m = pr x l /\\ n = pr x k)) -> " (grown "q" "m" "n"))
			(by-row V `(orrd ,(put-as 'f1 V (put-as 't1 V
				(let* ((n (λ (i) (at 8 i))) (more (snd (up 8))))
					`(iand
						(iand (mEqTrd ,(n 1) (mEqTrd ,(fst (fst more)) ,(sym (cong2 (n 7) (n 8))))) (sylc xElL ,(sym (cong2 (n 7) (cong2 (n 3) (n 4)))) ,(snd (fst more))))
						(mEqTrd ,(n 6) ,(cong2 (cong2 (sym (n 1)) `(mEqTrd ,(fst (snd more)) ,(sym (cong2 (n 4) (n 2))))) `(mEqTrd ,(snd (snd more)) ,(sym (cong2 (n 4) (n 3))))))))))))) 
		(theorem F ebGrowAns ((Q R C B class) (a b q l k c t e p set)) (str (grown "q" "l" "k") " /\\ ((q = pr c t /\\ pr c (pr k e) e. B) /\\ (yl_eventOf mz R e /\\ p = pr e q)) -> " (grown "p" "l" "mz"))
			(by-row nil-set `(orld (orld (iand
				(orrd (iand (mpbird ,(event (at 6 4)) ,(fst (snd more)))
					(!! iald f1 (!! iald t1 (exp ,(let ((e (inj V V V V (tr2 `(mEqTrd ,(sym (at 7 1)) anr) (fst (fst (snd (up 7))))))))
						`(sylc xElL ,(cong2 (sym (fst e)) (sym (cong2 (at 7 3) (at 7 4)))) ,(snd (fst (snd (up 7)))))))))))
				,(to-new `(mEqTrd ,(snd (snd more)) ,(sym eu)) (sym (at 6 2)) same))))))
		(def F local ebOf ((E class) (dummy w a b q l k set)) class (str "{w | E. a E. b E. q E. l E. k (w = " (row "q" "l" "k") " /\\ rbLink E (pr a b) mz (pr q l) k)}"))
		(theorem F ebOfAt ((E class) (w set) (bound a b q l k set)) (str "w ec. ebOf E <-> E. a E. b E. q E. l E. k (w = " (row "q" "l" "k") " /\\ rbLink E (pr a b) mz (pr q l) k)")
			(named '(!! mBeta x1 (!! exeqd a (!! exeqd b (!! exeqd q (!! exeqd l (!! exeqd k (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))))))
		(define (linked-as ab ql k) `(Lsyl rbLinkAll (iand (iand ,ab ,same) (iand ,ql ,k))))
		(theorem F ebOfI ((E K class) (a b q l set) (hK #"xSet K")) (str "rbLink E (pr a b) mz (pr q l) K -> " (row "q" "l" "K") " e. ebOf E")
			(named (wits `((w ,(pS S2 S2 'hK))) `(Lsyl (!! ylMemR w) (iand anr (Lsyl (bi2i (!! ebOfAt a1 b1 q9 l1 k1))
				,(put-as 'a1 V (put-as 'b1 V (put-as 'q9 V (put-as 'l1 V (put-as 'k1 'hK
					(let ((ab (cong2 (at 5 1) (at 5 2))) (ql (cong2 (at 5 3) (at 5 4))))
						`(iand (mEqTrd ,(snd (up 5)) ,(sym (cong2 ab (cong2 ql (at 5 5))))) (mpbird ,(linked-as ab ql (at 5 5)) ,(fst (up 5))))))))))))))))
		(theorem F ebOfE ((E class) (a b q l k set)) (str (row "q" "l" "k") " e. ebOf E -> rbLink E (pr a b) mz (pr q l) k")
			(named (wits `((w ,(pS S2 S2 V))) (el `(Lsyl (bi1i (!! ebOfAt a1 b1 q9 l1 k1)) (Lsyl ylMem (iand anr anl))) (el-ex '(a1 b1 q9 l1 k1) (leaf
				(let* ((e (inj S2 S3 S2 S3 (tr2 (snd (up 1)) (fst 'anr)))) (qlk (inj S2 V S2 V (snd e)))) `(mpbird ,(linked-as (fst e) (fst qlk) (snd qlk)) ,(snd 'anr)))))))))
		(define E "(yl_rowsEdge Q R C B)")
		(theorem F ebHasI ((E K class) (a b q l set) (hK #"xSet K")) #"rbLink E (pr a b) mz (pr q l) K -> rbHas (ebOf E) a b q l"
			(named (put-as 'k1 'hK `(sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,(sym 'anr))) (Lsyl (ebOfI hK) ,(up 1))))))
		(theorem F ebStart0 ((D class) (a b set)) #"T. -> rbLink D (pr a b) mz (pr a b) mz"
			(named (wits `((x1 ,S2) (o ,nil-set)) `(mpbid (Lsyl rbLinkAll ,(let ((both `(iand ,(at 2 1) ,(at 2 2)))) `(iand ,both ,both))) (Lsyl rbLink0 (La1i tru))))))
		# after its call c, the library did x if a path of c says so
		(theorem F ebGoes ((Q R C B class) (a b q l k c t x m n set))
			(str "(" (grown "q" "l" "k") " /\\ q = pr c t) /\\ ((" (hist "x" "l" "m") " /\\ " (hist "x" "k" "n") ") /\\ yl_path C c n) -> " (row "q" "m" "n") " e. ebOf " E)
			(named (split `(Lsyl ovHist ,(fst (snd 'Lid)))
				`(Lsyl (ebOfI ,V) (mpbird ,(linked-as same (cong2 same (fst 'anr)) (snd 'anr)) ,(fst (fst (up 1)))))
				(note `(Lsyl ovPathIn (iand ,(snd (snd (up 1))) ,(snd 'anr)))
					`(Lsyl (ebOfI ,V) (Lsyl ebGrowRow (iand ,(fst (fst (up 2))) (iand (iand ,(snd (fst (up 2))) ,(snd 'anr)) ,(at 2 1)))))))))
		(theorem F ebGrows ((Q R C B O S class) (own #"yl_ownEvents Q R O S") (s #"yl_split Q R") (r #"yl_rowsFor Q R C B"))
			(str "rbGrows Q R O S (yl_rows Q R C B) (ebOf " E ")")
			(named (let*
					((none (λ (low) `(inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsAt f0) (La1i own))) ,(list 'Lsyl low 'anl)))))
						(grow (λ (n) (fst (fst (up n))))) (was (λ (n) `(Lsyl ebOfE ,(fst (grow n))))) (q-is (λ (n) (fst (snd (grow n))))) (c-ev (λ (n) (snd (snd (grow n)))))
						(hists (λ (n) (snd (snd (fst (up n)))))) (g (λ (n) `(iand (iand ,(c-ev n) (La1i s)) (La1i r)))))
					`(iani ,(gens '(a1 b1 z1) `(sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,(sym 'Lid))) (La1i (ax_mp tru (Lsyl (ebOfI ,nil-set) ebStart0)))))
						(iani ,(gens '(a1 b1 q9 l1 x1 p1 m1) (uses '(k1) 'anl
								(split `(Lsyl ovHist ,(snd (snd (up 1))))
									`(mpbird (Lsyl rbHasC anr) ,(fst (up 2)))
									`(Lsyl (ebHasI ,nil-set) (Lsyl ebGrowBoth (iand (Lsyl ebOfE ,(at 2 1)) (iand ,(none (fst (snd (up 2)))) anr)))))))
							(iani ,(gens '(a1 b1 q9 l1 c1 p1 z1) (uses '(k1) 'anl
									`(sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,(sym (snd (snd (up 1)))))) (Lsyl (ebOfI ,nil-set) (Lsyl ebGrowCall (iand (Lsyl ebOfE anr) ,(fst (snd (up 1)))))))))
								(iani ,(gens '(a1 b1 q9 l1 k1 x1 m1 n1 c1 t1)
										`(Lsyl ebGoes (iand (iand ,(was 0) ,(q-is 0)) (iand ,(hists 0) (Lsyl ovCalled (iand ,(g 0) ,(snd 'Lid)))))))
									,(gens '(a1 b1 q9 l1 k1 x1 m1 n1 c1 t1 e1 p1)
										(note `(Lsyl ovAnswered (iand ,(g 0) (iand ,(fst (fst (snd 'Lid))) ,(snd (snd 'Lid)))))
											`(Lsyl (ebHasI ,nil-set) (Lsyl ebGrowAns (iand
												(Lsyl ebOfE (Lsyl ebGoes (iand (iand ,(was 1) ,(q-is 1)) (iand ,(hists 1) ,(fst 'anr)))))
												(iand (iand ,(q-is 1) ,(snd 'anr)) ,(fst (snd (up 1))))))))))))))))

		# What a base gives: a start that a library with rows tells its answers from
		(def F local ebFrom ((G E H A B class) (dummy x w u l d set)) wff
			#"A. x A. w A. u A. l A. d (((x = pr (pr A B) mz /\ io_chain x E w) /\ w = pr (pr u l) d) /\ l ec. H -> u ec. G)")
		(theorem F ebUpto ((G E H class) (a b set)) #"ebFrom G E H a b -> rbUpto G (ebOf E) H a b"
			(named `(!! iald q1 (!! iald l1 (exp ,(uses '(k1) (fst 'anr)
				(let ((link (λ (n) `(Lsyl ebOfE ,(at n 1)))))
					(uses '(x1 w1) (link 1) `(Lmpd (iand (iand ,(fst 'anr) ,(snd 'anr)) ,(snd (snd (up 2)))) ,(all-of '(x1 w1 q1 l1 k1) (fst (up 2))))))))))))
		(define (rebase cong as)
			(named `(!! iald l0 ,(uses '(a1) (all-of '(l0) 'Lid) (put-as 'p0 V (put-as 'a0 V
				(let ((row `(sylc xElL ,(sym (cong2 (at 2 1) (at 2 2))) ,(fst (at 3 1)))))
					`(iand (iand ,row (mpbird (Lsyl rbRestartC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (ebRestart s r) ,(fst (at 3 1)))))
						(mpbird (Lsyl ,cong (iand ,(at 2 2) ,same)) ,(as (snd (at 3 1))))))))))))
		(define BASE (λ (b) (str b " -> A. l0 E. p0 E. a0 ((pr p0 a0 e. yl_rows Q R C B /\\ rbRestart Q R (yl_rows Q R C B) p0 a0) /\\ ")))
		(theorem F ebBase1 ((Q R C B G Q1 R1 C1 B1 H class) (bound l0 p0 a0 set) (s #"yl_split Q R") (r #"yl_rowsFor Q R C B"))
			(str (BASE "yl_baseRows (yl_rows Q R C B) G Q1 R1 C1 B1 H") "rbUpto G (ebOf (yl_rowsEdge Q1 R1 C1 B1)) H a0 l0)")
			(rebase 'rbUptoC (λ (p) `(Lsyl ebUpto ,p))))
		(theorem F ebBase2 ((Q R C B G H class) (bound l0 p0 a0 set) (s #"yl_split Q R") (r #"yl_rowsFor Q R C B"))
			(str (BASE "yl_baseBoth (yl_rows Q R C B) G H") "rbFrom G yl_both H a0 l0)")
			(rebase 'rbFromC (λ (p) p)))
		(theorem F ebOwns ((Q R C B class)) #"yl_owns (yl_rows Q R C B) Q mz"
			(named `(ax_mp tru (!! iald u1 (!! iald l1 (!! iald e1 (exp (Lsyl yl_rowsCall2 anr))))))))

		# What is linked, as in `below`
		(theorem F ebReturnsFor ((P T P2 W N Q R K H class) (to #"ylCalled N W P2") (returns #"yl_returns P T P2 N Q R K H")) #"yl_returns P T W N Q R K H"
			(named (foldr (λ (x p) `(!! ax_gen ,x ,p))
				(let ((call '(Lsyl anl (Lsyl anl anl))))
					`(Lsyl (ax_mp returns ,(all-of '(b1 c1 h1 m1 g1 j1 e1 u1 l1 s1 x1) 'Lid))
						(iand (iand (iand (iand ,(fst call) (iand ,(fst (snd call))
									,(wits `((t1 ,types-set))
										(let ((to-t (λ (p) `(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) ,(list 'Lsyl p 'anl)))))
											`(sylc xElL (Lsyl xEq2 (Lsyl xEq1 anr)) (Lsyl (ax_mp to ,(all-of '(b1 t1 c1 j1) 'Lid)) (iand ,(to-t (fst call)) ,(to-t (snd (snd call))))))))))
									,(snd (fst 'anl))) ,(snd 'anl)) anr)))
				'(b1 c1 h1 m1 g1 j1 e1 u1 l1 s1 x1))))
		(theorem F ebReturnsPT ((P J T U P2 N1 Q1 R1 K H class)) #"P = J /\ T = U -> (yl_returns P T P2 N1 Q1 R1 K H <-> yl_returns J U P2 N1 Q1 R1 K H)" (proof (by congr)))
		(theorem F ebReturnsOn ((A B P N X Q R N1 Q1 R1 K H class))
			#"A = B -> (yl_returns (yl_open A N) (yl_step A N X Q R) P N1 Q1 R1 K H <-> yl_returns (yl_open B N) (yl_step B N X Q R) P N1 Q1 R1 K H)"
			'(Lsyl ebReturnsPT (iand ylOpenOn ylStepOn)))
		(theorem F pub yl_returnsRowsBelow ((P1 P2 P3 N1 X1 Q1 R1 C1 B1 N X Q R C B M Y O S G G2 H class)
				(upper #"yl_linksRows (yl_or P1 (yl_private P3 N)) P2 N1 X1 Q1 R1 C1 B1 (yl_or N M) (yl_or X Y) (yl_or Q O) (yl_or R S)")
				(lower #"yl_linksRows (yl_or P1 P2) P3 N X Q R C B M Y O S")
				(split1 #"yl_split Q1 R1") (rows1 #"yl_rowsFor Q1 R1 C1 B1") (split2 #"yl_split Q R") (rows2 #"yl_rowsFor Q R C B")
				(returns1 #"yl_returns (yl_lo (yl_or P1 (yl_private P3 N)) P2 (yl_or N M)) (yl_loStep (yl_or P1 (yl_private P3 N)) P2 (yl_or N M) (yl_or X Y) (yl_or Q O) (yl_or R S)) P2 N1 Q1 R1 (yl_rows Q1 R1 C1 B1) G")
				(returns2 #"yl_returns (yl_lo (yl_or P1 P2) P3 M) (yl_loStep (yl_or P1 P2) P3 M Y O S) P3 N Q R (yl_rows Q R C B) G2")
				(base1 #"yl_baseRows (yl_rows Q1 R1 C1 B1) G Q R C B H") (base2 #"yl_baseBoth (yl_rows Q R C B) G2 H") (early #"yl_early H"))
			#"yl_returns (yl_lo P1 (yl_or P2 P3) M) (yl_loStep P1 (yl_or P2 P3) M Y O S) (yl_or P2 P3) N1 Q1 R1 (yl_rows Q1 R1 (yl_overRows C1 Q R C B) (yl_viaRows B1 C1 Q R C B)) H"
			(let*
				((u-fits (part 'upper 'anl 'anl 'anl)) (l-fits (part 'lower 'anl 'anl 'anl)) (u-plain (part 'upper 'anl 'anl 'anr))
					(plain2 `(ax_mp ,(part 'lower 'anl 'anl 'anr) (!! ylPlainMono x ,(sub (into '(r))))))
					(shown (gens '(b1 s1 c1 k1) `(Lsyl (!! ylSubE x ,(sub 'ylShownP) ,(vars 3)) anr)))
					(own2 (part 'lower 'anr 'anl)))
				(named `(ax_mp
					(ebReturnsFor
						,(gens '(b1 s1 c1 k1) (split (or-cases (vars 3) 'anr) 'anr
							(clash-of 'ylFits12 l-fits `(Lsyl (!! ylHasMono x ,(sub (into '(r)))) (sylc ylFitsH (La1i ,u-fits) ,(fst 'anl))) `(Lsyl (yoHasI ,(vars 2)) anr))))
						(!! rbReturns l0 p0 a0 u0 v0
							(iani (iani (ylUpFits ,l-fits) (ax_mp (iani ,u-plain ,plain2) ylPlainOr)) ,(part 'lower 'anl 'anr))
							(!! ax_gen b1 ylShownN)
							,plain2 ,own2 ,(part 'upper 'anr 'anr)
							(ylDoesFor ,shown (ax_mp ,(part 'lower 'anr 'anr) (bi1i (ax_mp ylSplit ylDoesOn))))
							(ovTells ,(part 'upper 'anr 'anl) ,own2 split1 rows1 split2 rows2)
							returns1
							(ebReturnsFor ,shown (ax_mp returns2 (bi1i (ax_mp ylSplit ebReturnsOn))))
							(ax_mp base1 (!! ebBase1 l0 p0 a0 split1 rows1)) (ax_mp base2 (!! ebBase2 l0 p0 a0 split2 rows2))
							(ebGrows ,own2 split2 rows2) ebOwns (!! ax_gen u0 (!! ax_gen v0 ebFin)) early))
					(bi1i (ax_mp (ax_mp yl_orAssoc (ax_mp ylSplit Teqtr3)) ebReturnsOn))))))
))
