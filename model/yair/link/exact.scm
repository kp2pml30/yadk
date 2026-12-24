(define-library (model yair link exact)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(prefix (only (model yair link once) F) model/yair/link/once:)
		(prefix (only (model yair link turns) F) model/yair/link/turns:))
	(export F)
	(begin
		(define F (unit "model/yair/link/exact"))
		(import-unit F model/yair/link/once:F)
		(import-unit F model/yair/link/turns:F)
		(define (str . xs) (foldr string-append "" xs))
		(define Z '(xSetN pZeroNat))
		(define eq '(bi2i mSetEq))
		(define (sym p) `(opsSym ,p))
		(define S2 (vars 2))
		(def F yl_fixed ((C A R class) (dummy f d e g set)) wff
			#"A. f A. d A. e A. g (pr f (pr d e) e. C /\ pr f (pr d g) e. C -> pr e g e. A \/ (yl_eventOf mz R e /\ yl_eventOf mz R g))")
		(def F yl_rowsFor ((Q R C B class) (dummy f d e set)) wff
			#"A. f A. d A. e ( (pr f (pr d e) e. C -> yl_eventOf Q mz f /\ ~ yl_eventOf Q R e) /\ (pr f (pr d e) e. B -> yl_eventOf Q mz f /\ yl_eventOf mz R e))")
		(def F yl_onceBut ((T A R class) (dummy h e f set)) wff
			#"A. h A. e A. f (pr e h e. T /\ pr f h e. T -> pr e f e. A \/ (yl_eventOf mz R e /\ yl_eventOf mz R f))")
		# the premises, at set variables
		(define (event p) `(Lsyl congr_yl_eventOf ,(iands same same p)))
		(theorem F rxNone ((e set) (Q wff)) #"yl_eventOf mz mz e -> Q"
			(named (el 'Lid (el-ex '(c x) (el-or (leaf '(Lsyl rwNone anr)) (el-ex '(v) (leaf '(Lsyl rwNone anr))))))))
		(theorem F rxFix ((C A class) (bound f d e g set)) #"yl_fixed C A mz -> pr f (pr d e) e. C /\ pr f (pr d g) e. C -> pr e g e. A"
			(named `(exp (Lmpd (Lmpd anr (Lsyl ,(all-of '(f d e g) 'Lid) anl)) (eord (La1i Lid) (La1i (Lsyl rxNone anl)))))))
		(theorem F rxRowC ((Q R C B class) (bound f d e set)) #"yl_rowsFor Q R C B -> pr f (pr d e) e. C -> yl_eventOf Q mz f /\ ~ yl_eventOf Q R e" (named (fst (all-of '(f d e) 'Lid))))
		(theorem F rxBut ((T A R class) (bound h e f set)) #"yl_onceBut T A R -> pr e h e. T /\ pr f h e. T -> pr e f e. A \/ (yl_eventOf mz R e /\ yl_eventOf mz R f)" (named (all-of '(h e f) 'Lid)))
		(theorem F rxTurn ((T Q R class) (bound g u set)) #"yl_turns T Q R -> pr g u e. T -> (yl_eventOf mz R g <-> tuPend Q u)" (named (all-of '(g u) 'Lid)))

		# T has the earlier part of each of its histories
		(def F local rxTail ((T class) (dummy e h set)) wff #"A. e A. h (pr e h e. T -> h ec. T)")
		(theorem F rxTl ((T class) (e h set)) #"rxTail T /\ pr e h e. T -> h ec. T"
			(named (wits `((e1 ,V) (h1 ,V)) `(mpbid (Lsyl xClel (Lsyl (bi1i mSetEq) ,(at 2 2)))
				(Lmpd (sylc xElL ,(sym (cong2 (at 2 1) (at 2 2))) ,(snd (up 2))) ,(all-of '(e1 h1) (fst (up 2))))))))
		(theorem F rxTraces ((I S class)) #"rxTail (traces I S)" (named '(!! ax_gen e1 (!! ax_gen h1 traces_tail))))
		# G has the premises for the histories T of the client
		(def F local rxGiven ((T Q R C B A class)) wff
			#"(((yl_onceBut T A R /\ yl_turns T Q R) /\ (yl_split Q R /\ yl_exact Q R A)) /\ (yl_rowsFor Q R C B /\ yl_fixed (yl_or C B) A mz)) /\ rxTail T")
		(define G "rxGiven T Q R C B A")
		(define (g-once p) (fst (fst (fst (fst p)))))
		(define (g-turns p) (snd (fst (fst (fst p)))))
		(define (g-split p) (fst (snd (fst (fst p)))))
		(define (g-exact p) (snd (snd (fst (fst p)))))
		(define (g-rows p) (fst (snd (fst p))))
		(define (g-fixed p) (snd (snd (fst p))))
		(define g-tail snd)
		# after the history u, and d below since then: the interface may do g, or a row has x
		(def F local rxAsk ((Q R B U D E class) (dummy f t set)) wff #"yl_eventOf Q mz E \/ yl_eventOf mz R E /\ A. f A. t (U = pr f t -> pr f (pr D E) e. B)")
		(def F local rxRow ((C U D E class) (dummy f t set)) wff #"E. f E. t (U = pr f t /\ pr f (pr D E) e. C)")
		(theorem F rxAskC ((Q R B U D E V W X class)) #"U = V /\ (D = W /\ E = X) -> (rxAsk Q R B U D E <-> rxAsk Q R B V W X)" (proof (by congr)))
		(theorem F rxRowEq ((C U D E V W X class)) #"U = V /\ (D = W /\ E = X) -> (rxRow C U D E <-> rxRow C V W X)" (proof (by congr)))
		(theorem F rxBEv ((Q R class) (e set)) #"yl_eventOf mz R e -> yl_eventOf Q R e" '(Lsyl rwJoin orr))
		(theorem F rxAskEv ((Q R B class) (u d g set)) #"rxAsk Q R B u d g -> yl_eventOf Q R g" (named '(eori (Lsyl rwJoin orl) (Lsyl rxBEv anl))))
		(theorem F rxPend ((T Q R C B A class) (u d x set)) (str G " /\\ rxRow C u d x -> tuPend Q u /\\ ~ yl_eventOf Q R x")
			(named (wits `((d1 ,V) (x1 ,V)) (uses '(f1 t1) (snd (up 2))
				(note `(Lmpd (sylc xElL (Lsyl xEq2 ,(sym (cong2 (at 3 1) (at 3 2)))) ,(snd 'anr)) (Lsyl (!! rxRowC f1 d1 x1) ,(g-rows (fst (up 3)))))
					`(iand ,(ex '(f1 t1) `(iand ,(fst (at 4 3)) ,(fst 'anr))) (mpbid (noteqd ,(event (at 4 2))) ,(snd 'anr))))))))
		(theorem F rxAnswer ((T Q R C B A class) (u g set)) (str G " /\\ (tuPend Q u /\\ pr g u e. T) -> yl_eventOf mz R g")
			(named (wits `((g1 ,V) (u1 ,V))
				`(mpbid ,(event (at 2 1)) (mpbird (Lmpd (sylc xElL ,(sym (cong2 (at 2 1) (at 2 2))) ,(snd (snd (up 2)))) (Lsyl (!! rxTurn g1 u1) ,(g-turns (fst (up 2)))))
					(mpbird (Lsyl tuPendC ,(at 2 2)) ,(fst (snd (up 2)))))))))
		(theorem F rxAskE ((Q R B class) (u d g set) (bound f t set)) #"rxAsk Q R B u d g -> yl_eventOf Q mz g \/ (u = pr f t -> pr f (pr d g) e. B)"
			(named `(eori orl (Lsyl orr ,(all-of '(f t) 'anr)))))
		(theorem F rxAsked ((T Q R C B A class) (u d g set)) (str G " /\\ ((tuPend Q u /\\ yl_eventOf mz R g) /\\ rxAsk Q R B u d g) -> rxRow B u d g")
			(named (uses '(f1 t1) (fst (fst (snd 'Lid)))
				(split `(Lsyl (!! rxAskE f1 t1) ,(snd (snd (up 1))))
					`(sylc absurd (Lsyl (!! tuSplitE e1) ,(g-split (fst (up 2)))) (iand anr ,(snd (fst (snd (up 2))))))
					(ex '(f1 t1) `(iand ,(fst (at 2 1)) (Lmpd ,(fst (at 2 1)) anr)))))))
		(theorem F rxTwo ((T Q R C B A class) (u d x g set)) (str G " /\\ (rxRow (yl_or C B) u d x /\\ rxRow (yl_or C B) u d g) -> pr x g e. A")
			(named (uses '(f1 t1) (fst (snd 'Lid)) (uses '(f2 t2) (snd (snd (up 1))) (wits `((d1 ,V) (x1 ,V) (g1 ,V))
				`(sylc xElL ,(cong2 (at 5 4) (at 5 5)) (Lmpd
					(iand (sylc xElL (Lsyl xEq2 ,(sym (cong2 (at 5 3) (at 5 4)))) ,(snd (at 5 1)))
						(sylc xElL ,(sym (cong2 (fst (inj V V V V (tr2 (fst (at 5 1)) (fst (at 5 2))))) (cong2 (at 5 3) (at 5 5)))) ,(snd (at 5 2))))
					(Lsyl (!! rxFix f1 d1 x1 g1) ,(g-fixed (fst (up 5)))))))))))
		(theorem F rxRowL ((C B class) (u d x set)) #"rxRow C u d x -> rxRow (yl_or C B) u d x" (named (uses '(f1 t1) 'Lid (ex '(f1 t1) `(iand ,(fst 'anr) (Lsyl (bi2i (!! ylOrAt z x1 ,(vars 3))) (orld ,(snd 'anr))))))))
		(theorem F rxRowR ((C B class) (u d x set)) #"rxRow B u d x -> rxRow (yl_or C B) u d x" (named (uses '(f1 t1) 'Lid (ex '(f1 t1) `(iand ,(fst 'anr) (Lsyl (bi2i (!! ylOrAt z x1 ,(vars 3))) (orrd ,(snd 'anr))))))))
		(theorem F rxOnce ((T Q R C B A class) (u e f set)) (str G " /\\ (pr e u e. T /\\ pr f u e. T) -> pr e f e. A \\/ (yl_eventOf mz R e /\\ yl_eventOf mz R f)")
			(named (wits `((h1 ,V) (e1 ,V) (f1 ,V))
				`(mpbid (oreqd (Lsyl ylElL ,(cong2 (at 3 2) (at 3 3))) (aneqd ,(event (at 3 2)) ,(event (at 3 3)))) (Lmpd
					(iand (sylc xElL ,(sym (cong2 (at 3 2) (at 3 1))) ,(fst (snd (up 3)))) (sylc xElL ,(sym (cong2 (at 3 3) (at 3 1))) ,(snd (snd (up 3)))))
					(Lsyl (!! rxBut h1 e1 f1) ,(g-once (fst (up 3)))))))))
		# the same event, if one of 2 is of the interface; an event outside is none of the interface
		(theorem F rxSame ((T Q R C B A class) (e f set)) (str G " /\\ (pr e f e. A /\\ yl_eventOf Q R f) -> e = f") `(Lsyl onExact (iand ,(g-exact 'anl) anr)))
		(define (clash-by same-ev ev no) `(sylc absurd ,no (mpbird ,(event same-ev) ,ev)))

		# 2 events after 1 history: what can't be, and what is equal
		(theorem F rxAskBoth ((T Q R C B A class) (u d g x set) (W wff)) (str G " /\\ ((pr g u e. T /\\ rxAsk Q R B u d g) /\\ (pr x u e. T /\\ ~ yl_eventOf Q R x)) -> W")
			(let ((ev (λ (n) `(Lsyl rxAskEv ,(snd (fst (snd (up n))))))) (no (λ (n) (snd (snd (snd (up n)))))))
				(split `(Lsyl rxOnce (iand anl (iand ,(fst (snd 'anr)) ,(fst (fst 'anr)))))
					(clash-by `(Lsyl rxSame (iand ,(fst (up 1)) (iand anr ,(ev 1)))) (ev 1) (no 1))
					`(sylc absurd ,(no 1) (Lsyl rxBEv ,(fst 'anr))))))
		(theorem F rxAskRow ((T Q R C B A class) (u d g x set) (W wff)) (str G " /\\ ((pr g u e. T /\\ rxAsk Q R B u d g) /\\ rxRow C u d x) -> W")
			(note `(Lsyl rxPend (iand anl ,(snd 'anr)))
				(note `(Lsyl rxAnswer (iand ,(fst (up 1)) (iand ,(fst 'anr) ,(fst (fst (snd (up 1)))))))
					(note `(Lsyl rxAsked (iand ,(fst (up 2)) (iand (iand ,(fst (at 2 1)) anr) ,(snd (fst (snd (up 2)))))))
						(clash-by `(Lsyl rxSame (iand ,(fst (up 3)) (iand (Lsyl rxTwo (iand ,(fst (up 3)) (iand (Lsyl rxRowL ,(snd (snd (up 3)))) (Lsyl rxRowR anr)))) (Lsyl rxBEv ,(at 3 2)))))
							`(Lsyl rxBEv ,(at 3 2)) (snd (at 3 1)))))))
		(theorem F rxBothRow ((T Q R C B A class) (u d x z set) (W wff)) (str G " /\\ ((pr x u e. T /\\ ~ yl_eventOf Q R x) /\\ rxRow C u d z) -> W")
			`(sylc absurd ,(snd (fst 'anr)) (Lsyl rxBEv (Lsyl rxAnswer (iand anl (iand ,(fst `(Lsyl rxPend (iand anl ,(snd 'anr)))) ,(fst (fst 'anr))))))))
		(theorem F rxAskSame ((T Q R C B A class) (u d g h set))
			(str G " /\\ ((pr g u e. T /\\ rxAsk Q R B u d g) /\\ (pr h u e. T /\\ rxAsk Q R B u d h)) -> g = h")
			(named (split `(Lsyl rxOnce (iand anl (iand ,(fst (fst 'anr)) ,(fst (snd 'anr)))))
				`(Lsyl rxSame (iand ,(fst (up 1)) (iand anr (Lsyl rxAskEv ,(snd (snd (snd (up 1))))))))
				(wits `((g1 ,V) (u1 ,V))
					(let ((given (fst (up 3))))
						(note `(mpbid (Lsyl tuPendC ,(at 3 3)) (mpbid (Lmpd (sylc xElL ,(sym (cong2 (at 3 2) (at 3 3))) ,(fst (fst (snd (up 3))))) (Lsyl (!! rxTurn g1 u1) ,(g-turns given))) (mpbird ,(event (at 3 2)) ,(fst (at 3 1)))))
							(let ((row (λ (side ans) `(Lsyl rxRowR (Lsyl rxAsked (iand ,(fst (up 4)) (iand (iand anr ,(ans (at 4 1))) ,(snd (side (snd (up 4)))))))))))
								`(Lsyl rxSame (iand ,(fst (up 4)) (iand (Lsyl rxTwo (iand ,(fst (up 4)) (iand ,(row fst fst) ,(row snd snd)))) (Lsyl rxBEv ,(snd (at 4 1)))))))))))))

		# Edges between <<u, l>, d>: the interface does g, or x happens below. The history above is one of T; the history below is L
		(def F local rxA ((Q R B class) (g set) (y w class) (dummy u l d set)) wff
			#"E. u E. l E. d ((y = pr (pr u l) d /\ w = pr (pr (pr g u) l) mz) /\ rxAsk Q R B u d g)")
		(def F local rxB ((Q R C class) (x set) (y w class) (dummy u l d set)) wff
			#"E. u E. l E. d (y = pr (pr u l) d /\ (~ yl_eventOf Q R x /\ w = pr (pr (pr x u) (pr x l)) mz \/ rxRow C u d x /\ w = pr (pr u (pr x l)) (pr x d)))")
		(def F local rxIn ((T y class) (dummy u l d set)) wff #"E. u E. l E. d (y = pr (pr u l) d /\ u ec. T)")
		(def F local rxL ((y L class) (dummy u d set)) wff #"E. u E. d y = pr (pr u L) d")
		(define (three a b) (let* ((e (inj S2 V S2 V (tr2 a b))) (f (inj V V V V (fst e)))) (list (fst f) (snd f) (snd e))))
		(define third caddr)
		(define (tri u l d) (cong2 (cong2 u l) d))
		(theorem F rxAE ((Q R B class) (g y w u l d set)) #"rxA Q R B g y w /\ y = pr (pr u l) d -> w = pr (pr (pr g u) l) mz /\ rxAsk Q R B u d g"
			(named (uses '(u1 l1 d1) 'anl (let ((e (three (fst (fst 'anr)) (snd 'anl))))
				`(iand (mEqTrd ,(snd (fst 'anr)) ,(tri (cong2 same (car e)) (cadr e) same)) (mpbid (Lsyl rxAskC ,(iands (car e) (third e) same)) ,(snd 'anr)))))))
		(theorem F rxBE ((Q R C class) (x y w u l d set))
			#"rxB Q R C x y w /\ y = pr (pr u l) d -> ~ yl_eventOf Q R x /\ w = pr (pr (pr x u) (pr x l)) mz \/ rxRow C u d x /\ w = pr (pr u (pr x l)) (pr x d)"
			(named (uses '(u1 l1 d1) 'anl (let ((e (three (fst 'anr) (snd 'anl))))
				`(mpbid (oreqd (aneqd (La1i Lbiid) (Lsyl Teqeq2 ,(tri (cong2 same (car e)) (cong2 same (cadr e)) same)))
						(aneqd (Lsyl rxRowEq ,(iands (car e) (third e) same)) (Lsyl Teqeq2 ,(tri (car e) (cong2 same (cadr e)) (cong2 same (third e)))))) ,(snd 'anr))))))
		(theorem F rxInE ((T U L D class) (y set) (hU #"xSet U") (hL #"xSet L") (hD #"xSet D")) #"rxIn T y /\ y = pr (pr U L) D -> U e. T"
			(named (uses '(u1 l1 d1) 'anl
				`(Lsyl (!! ylMemR u1) (iand ,(fst (inj V V 'hU 'hL (fst (inj S2 V '(xSetP hU hL) 'hD (tr2 (fst 'anr) (snd 'anl)))))) ,(snd 'anr))))))
		(define in-a `(rxInE ,S2 ,V ,Z))
		(define in-both `(rxInE ,S2 ,S2 ,Z))
		(define in-row `(rxInE ,V ,S2 ,S2))
		# the 2 edges from y with their ends in T, at y = <<u, l>, d>
		(theorem F rxClash ((T Q R C B A class) (g x y w v set) (W wff)) (str G " /\\ ((rxA Q R B g y w /\\ rxIn T w) /\\ (rxB Q R C x y v /\\ rxIn T v)) -> W")
			(named (uses '(u l d) (fst (fst (snd 'Lid)))
				(let ((ga (λ (n) `(iand (Lsyl ,in-a (iand ,(snd (fst (snd (up n)))) ,(snd (fst (at n 1))))) ,(snd (at n 1))))))
					(split `(Lsyl rxBE (iand ,(fst (snd (snd (up 1)))) ,(fst (fst 'anr))))
						`(Lsyl rxAskBoth (iand ,(fst (up 2)) (iand ,(ga 2) (iand (Lsyl ,in-both (iand ,(snd (snd (snd (up 2)))) ,(snd 'anr))) ,(fst 'anr)))))
						`(Lsyl rxAskRow (iand ,(fst (up 2)) (iand ,(ga 2) ,(fst 'anr)))))))))
		(theorem F rxSameA ((T Q R C B A class) (g h y w v set)) (str G " /\\ ((rxA Q R B g y w /\\ rxIn T w) /\\ (rxA Q R B h y v /\\ rxIn T v)) -> w = v")
			(named (uses '(u l d) (fst (fst (snd 'Lid)))
				(note `(Lsyl rxAE (iand ,(fst (snd (snd (up 1)))) ,(fst (fst 'anr))))
					`(mEqTrd ,(snd (fst (at 2 1))) (mEqTrd ,(tri (cong2 `(Lsyl rxAskSame (iand ,(fst (up 2)) (iand
							(iand (Lsyl ,in-a (iand ,(snd (fst (snd (up 2)))) ,(snd (fst (at 2 1))))) ,(snd (at 2 1)))
							(iand (Lsyl ,in-a (iand ,(snd (snd (snd (up 2)))) ,(fst 'anr))) ,(snd 'anr))))) same) same same) ,(sym (fst 'anr))))))))
		# the 4 cases of 2 edges below; END gets the proofs of 2 of a kind
		(define (cases both rows)
			(named (uses '(u l d) (fst (fst (snd 'Lid)))
				(note `(Lsyl rxBE (iand ,(fst (snd (snd (up 1)))) ,(fst 'anr)))
					(let* ((in1 (λ (rule e) `(Lsyl ,rule (iand ,(snd (fst (snd (up 4)))) ,(snd e))))) (in2 (λ (rule e) `(Lsyl ,rule (iand ,(snd (snd (snd (up 4)))) ,(snd e))))))
						(split (snd (at 2 1))
							(split (at 3 2) (both (at 4 3) 'anr in1 in2)
								`(Lsyl rxBothRow (iand ,(fst (up 4)) (iand (iand ,(in1 in-both (at 4 3)) ,(fst (at 4 3))) ,(fst 'anr)))))
							(split (at 3 2)
								`(Lsyl rxBothRow (iand ,(fst (up 4)) (iand (iand ,(in2 in-both 'anr) ,(fst 'anr)) ,(fst (at 4 3)))))
								(rows (at 4 3) 'anr))))))))
		(define BB " /\\ ((rxB Q R C x y w /\\ rxIn T w) /\\ (rxB Q R C ")
		(theorem F rxFree ((T Q R C B A class) (x z y w v set)) (str G BB "z y v /\\ rxIn T v)) -> pr x z e. A")
			(cases
				(λ (e f in1 in2) (split `(Lsyl rxOnce (iand ,(fst (up 4)) (iand ,(in1 in-both e) ,(in2 in-both f)))) 'anr `(sylc absurd ,(list 'Lsyl (fst e) 'anl) (Lsyl rxBEv ,(fst 'anr)))))
				(λ (e f) `(Lsyl rxTwo (iand ,(fst (up 4)) (iand (Lsyl rxRowL ,(fst e)) (Lsyl rxRowL ,(fst f))))))))
		(theorem F rxSameB ((T Q R C B A class) (x y w v set)) (str G BB "x y v /\\ rxIn T v)) -> w = v")
			(cases (λ (e f in1 in2) (to (snd e) (snd f))) (λ (e f) (to (snd e) (snd f)))))
		# the parts of an earlier state
		(theorem F rxTailA ((T Q R B class) (g y w set)) #"rxTail T /\ (rxA Q R B g y w /\ rxIn T w) -> rxIn T y"
			(named (uses '(u l d) (fst 'anr) (ex '(u l d) `(iand ,(fst (fst 'anr)) (Lsyl rxTl (iand ,(fst 'anl) (Lsyl ,in-a (iand ,(snd (snd 'anl)) ,(snd (fst 'anr))))))))))) 
		(theorem F rxTailB ((T Q R C class) (x y w set)) #"rxTail T /\ (rxB Q R C x y w /\ rxIn T w) -> rxIn T y"
			(named (uses '(u l d) (fst 'anr) (ex '(u l d) `(iand ,(fst 'anr) ,(split (snd 'anr)
				`(Lsyl rxTl (iand ,(fst (up 2)) (Lsyl ,in-both (iand ,(snd (snd (up 2))) ,(snd 'anr))))) `(Lsyl ylMem (iand ,same (Lsyl ,in-row (iand ,(snd (snd (up 2))) ,(snd 'anr)))))))))))
		(theorem F rxLA ((Q R B L class) (g y w set) (hL #"xSet L")) #"rxA Q R B g y w -> (rxL y L <-> rxL w L)"
			(named (uses '(u l d) 'Lid
				# l = L, from an equation of either end at depth 5
				(let ((l-of (λ (is u-set d-set) (snd (inj u-set V V 'hL (fst (inj (pS u-set V) d-set (pS V 'hL) V (tr2 is (at 5 3)))))))))
					`(ibid
						(exp ,(uses '(u1 d1) 'anr (put-as 'u2 S2 (put-as 'd2 Z
							`(mEqTrd ,(snd (fst (at 5 1))) ,(tri (sym (at 5 4)) (l-of (fst (fst (at 5 1))) V V) (sym 'anr)))))))
						(exp ,(uses '(u1 d1) 'anr (put-as 'u2 V (put-as 'd2 V
							`(mEqTrd ,(fst (fst (at 5 1))) ,(tri (sym (at 5 4)) (l-of (snd (fst (at 5 1))) S2 Z) (sym 'anr))))))))))))
		(theorem F rxLB ((Q R C L class) (x y w set) (bound k set) (hL #"xSet L")) #"rxB Q R C x y w /\ rxL w L -> E. k (L = pr x k /\ rxL y k)"
			(named (uses '(u l d) 'anl (uses '(u1 d1) (snd (up 1))
				(put-as 'k V
					`(iand ,(split (snd (at 3 1))
							(let ((l (λ (u-set d-set) (sym (snd (inj u-set S2 V 'hL (fst (inj (pS u-set S2) d-set (pS V 'hL) V (tr2 (snd 'anr) (at 4 2))))))))))
								`(mEqTrd ,(l S2 Z) ,(cong2 same (sym (at 4 3)))))
							(let ((l (λ (u-set d-set) (sym (snd (inj u-set S2 V 'hL (fst (inj (pS u-set S2) d-set (pS V 'hL) V (tr2 (snd 'anr) (at 4 2))))))))))
								`(mEqTrd ,(l V S2) ,(cong2 same (sym (at 4 3))))))
						,(ex '(u d) `(mEqTrd ,(fst (at 3 1)) ,(tri same (sym 'anr) same)))))))))
		(theorem F rxBC ((Q R C Y W V X class) (x set)) #"Y = V /\ W = X -> (rxB Q R C x Y W <-> rxB Q R C x V X)" (proof (by congr)))
		(theorem F rxLC ((Y L M class)) #"L = M -> (rxL Y L <-> rxL Y M)" (proof (by congr)))

		(theorem F rxRowX ((C U D E X class)) #"E = X -> (rxRow C U D E <-> rxRow C U D X)" (proof (by congr)))
		(theorem F rxBX ((Q R C class) (x z y w set)) #"x = z -> rxB Q R C x y w -> rxB Q R C z y w"
			(named `(exp ,(uses '(u l d) 'anr (ex '(u l d) `(iand ,(fst 'anr) (mpbid
				(oreqd (aneqd (noteqd ,(event (fst (up 1)))) (Lsyl Teqeq2 ,(tri (cong2 (fst (up 1)) same) (cong2 (fst (up 1)) same) same)))
					(aneqd (Lsyl rxRowX ,(fst (up 1))) (Lsyl Teqeq2 ,(tri same (cong2 (fst (up 1)) same) (cong2 (fst (up 1)) same))))) ,(snd 'anr))))))))
		# Runs of the interface between 2 states
		(def F local rxAdds ((Q R B class) (dummy a b g set)) class #"relationClass a b (E. g rxA Q R B g a b)")
		(theorem F rxAddsC ((Q R B Y W V X class) (g set)) #"Y = V /\ W = X -> (rxA Q R B g Y W <-> rxA Q R B g V X)" (proof (by congr)))
		(theorem F rxAddsAt ((Q R B class) (y w set) (bound g set)) #"iterEdge y w (rxAdds Q R B) <-> E. g rxA Q R B g y w"
			`(!! relationAt a b (exp (!! exeqd g (Lsyl rxAddsC (iand (Lsyl ,eq anl) (Lsyl ,eq anr)))))))
		(theorem F rxAddsI ((Q R B class) (g y w set)) #"rxA Q R B g y w -> iterEdge y w (rxAdds Q R B)"
			(named (uses '(u l d) 'Lid `(Lsyl (bi2i (!! rxAddsAt g1)) ,(put-as 'g1 V (ex '(u l d)
				`(iand (iand ,(fst (fst (at 2 1))) (mEqTrd ,(snd (fst (at 2 1))) ,(tri (cong2 (sym 'anr) same) same same)))
					(mpbird (Lsyl rxAskC ,(iands same same 'anr)) ,(snd (at 2 1))))))))))
		(theorem F rxInC ((T Y Z class)) #"Y = Z -> (rxIn T Y <-> rxIn T Z)" (proof (by congr)))
		(def F local rxHad ((T class) (a set) (dummy y set)) class #"{y | rxIn T y -> rxIn T a}")
		(theorem F rxDownAt ((T class) (a y set)) #"y ec. rxHad T a <-> (rxIn T y -> rxIn T a)" `(!! mBeta x (imeq1d (Lsyl rxInC ,eq))))
		(theorem F rxDownS ((T Q R B class) (a set) (bound v w set))
			#"(rxTail T /\ v ec. rxHad T a) /\ iterEdge v w (rxAdds Q R B) -> w ec. rxHad T a"
			(named `(Lsyl (bi2i rxDownAt) (exp ,(uses '(g) `(Lsyl (bi1i (!! rxAddsAt g)) ,(snd 'anl))
				`(Lmpd (Lsyl rxTailA (iand ,(fst (fst (fst (up 1)))) (iand anr ,(snd (up 1))))) (Lsyl (bi1i rxDownAt) ,(snd (fst (fst (up 1)))))))))))
		(theorem F rxDown ((T Q R B class) (a y set)) #"rxTail T /\ (io_chain a (rxAdds Q R B) y /\ rxIn T y) -> rxIn T a"
			(named `(Lmpd ,(snd 'anr) (Lsyl (bi1i rxDownAt) (Lsyl (!! ioInd v w rxDownS) (iand (iand anl (Lsyl (bi2i rxDownAt) (La1i Lid))) ,(fst 'anr)))))))
		(define GT "rxGiven T Q R C B A")
		# from y, where the interface may do g, or x may happen below
		(theorem F rxGrow ((T Q R C B A class) (g y w z set))
			(str GT " /\\ ((io_chain y (rxAdds Q R B) z /\\ rxIn T z) /\\ (rxA Q R B g y w /\\ rxIn T w)) -> z = y \\/ io_chain w (rxAdds Q R B) z")
			(named (split-ex `(Lsyl (!! ylHead t) ,(fst (fst (snd 'Lid)))) '(orld anr) '(t)
				(uses '(h) `(Lsyl (bi1i (!! rxAddsAt h)) ,(fst 'anr))
					`(orrd (mpbid (Lsyl ylChainL (Lsyl (bi1i mSetEq) (Lsyl rxSameA (iand ,(fst (up 2)) (iand
						(iand anr (Lsyl rxDown (iand ,(g-tail (fst (up 2))) (iand ,(snd (at 2 1)) ,(snd (fst (snd (up 2)))))))) ,(snd (snd (up 2)))))))) ,(snd (at 2 1))))))))
		(theorem F rxStay ((T Q R C B A class) (x y v z set))
			(str GT " /\\ ((io_chain y (rxAdds Q R B) z /\\ rxIn T z) /\\ (rxB Q R C x y v /\\ rxIn T v)) -> z = y")
			(named (split-ex `(Lsyl (!! ylHead t) ,(fst (fst (snd 'Lid)))) 'anr '(t)
				(uses '(h) `(Lsyl (bi1i (!! rxAddsAt h)) ,(fst 'anr))
					`(Lsyl rxClash (iand ,(fst (up 2)) (iand
						(iand anr (Lsyl rxDown (iand ,(g-tail (fst (up 2))) (iand ,(snd (at 2 1)) ,(snd (fst (snd (up 2)))))))) ,(snd (snd (up 2))))))))))

		# The states W that rows reach
		(define W "yl_rowsAt Q R C B")
		(theorem F rxEdge ((Q R C B class) (v w set) (bound g x set)) #"iterEdge v w (yl_rowsEdge Q R C B) -> E. g rxA Q R B g v w \/ E. x rxB Q R C x v w"
			(named (el '(Lsyl (bi1i (!! rwEdgeAt u l d e f t)) Lid) (el-ex '(u l d e) (el-and (el-or
				(el-or
					(leaf `(orld ,(put-as 'g V (ex '(u l d) `(iand (iand ,(at 3 1) (mEqTrd ,(snd (at 3 2)) ,(tri (cong2 (sym 'anr) same) same same)))
						(mpbird (Lsyl rxAskC ,(iands same same 'anr)) ,(fst (at 3 2))))))))
					(leaf `(orrd ,(put-as 'x V (ex '(u l d) `(iand ,(at 3 1) (orld (iand (mpbird (noteqd ,(event 'anr)) ,(fst (at 3 2)))
						(mEqTrd ,(snd (at 3 2)) ,(tri (cong2 (sym 'anr) same) (cong2 (sym 'anr) same) same))))))))))
				(el-ex '(f t) (leaf `(orrd ,(put-as 'x V (ex '(u l d) `(iand ,(at 3 1) (orrd (iand
					,(ex '(f t) `(iand ,(fst (fst (at 3 2))) (sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,(sym 'anr))) ,(snd (fst (at 3 2))))))
					(mEqTrd ,(snd (at 3 2)) ,(tri same (cong2 (sym 'anr) same) (cong2 (sym 'anr) same)))))))))))))))))
		# A state whose history below is empty comes from the start by the interface alone, and one whose last event below is x from an
		# edge with x
		(def F local rxEnd ((Q R C B class) (x k y set) (dummy a b set)) wff
			#"E. a E. b ((a ec. yl_rowsAt Q R C B /\ rxL a k) /\ (rxB Q R C x a b /\ io_chain b (rxAdds Q R B) y))")
		(def F local rxNil ((Q R C B class) (s set) (dummy y set)) class #"{y | y ec. yl_rowsAt Q R C B /\ (rxL y mz -> io_chain s (rxAdds Q R B) y)}")
		(def F local rxLast ((Q R C B class) (x k set) (dummy y set)) class #"{y | y ec. yl_rowsAt Q R C B /\ (rxL y (pr x k) -> rxEnd Q R C B x k y)}")
		(def F local rxLine ((T Q R C B class) (dummy y l z set)) class
			#"{y | y ec. yl_rowsAt Q R C B /\ A. l A. z ((rxL y l /\ rxIn T y) /\ (z ec. yl_rowsAt Q R C B /\ (rxL z l /\ rxIn T z)) -> io_chain y (rxAdds Q R B) z \/ io_chain z (rxAdds Q R B) y)}")
		(theorem F rxLD ((Y Z L class)) #"Y = Z -> (rxL Y L <-> rxL Z L)" (proof (by congr)))
		(theorem F rxNilAt ((Q R C B class) (s w set)) #"w ec. rxNil Q R C B s <-> w ec. yl_rowsAt Q R C B /\ (rxL w mz -> io_chain s (rxAdds Q R B) w)"
			(named `(!! mBeta y (aneqd xClel (imeqd (Lsyl rxLD ,eq) ioRC)))))
		(theorem F rxLastAt ((Q R C B class) (x k w set)) #"w ec. rxLast Q R C B x k <-> w ec. yl_rowsAt Q R C B /\ (rxL w (pr x k) -> rxEnd Q R C B x k w)"
			(named `(!! mBeta y (aneqd xClel (imeqd (Lsyl rxLD ,eq) (!! exeqd a (!! exeqd b (aneq2d (aneq2d ioRC)))))))))
		(theorem F rxLineAt ((T Q R C B class) (w set) (bound l z set))
			#"w ec. rxLine T Q R C B <-> w ec. yl_rowsAt Q R C B /\ A. l A. z ((rxL w l /\ rxIn T w) /\ (z ec. yl_rowsAt Q R C B /\ (rxL z l /\ rxIn T z)) -> io_chain w (rxAdds Q R B) z \/ io_chain z (rxAdds Q R B) w)"
			(named `(!! mBeta y (aneqd xClel (!! aleqd l (!! aleqd z (imeqd (aneq1d (aneqd (Lsyl rxLD ,eq) (Lsyl rxInC ,eq))) (oreqd ylChainL ioRC))))))))
		# the edge by which w comes from v, and what v has
		(define (in-w at v) `(Lsyl anl (Lsyl (bi1i ,at) ,v)))
		(define (step at a b)
			(named `(Lsyl (bi2i ,at) (iand (Lsyl rwS (iand ,(in-w at (snd 'anl)) anr))
				,(el `(Lsyl (!! rxEdge g x1) anr) (el-or (el-ex '(g) (leaf a)) (el-ex '(x1) (leaf b))))))))
		(define (old at d) `(Lsyl anr (Lsyl (bi1i ,at) ,(snd (fst (up d))))))
		(theorem F rxNilS ((Q R C B class) (s set) (bound v w set)) #"(T. /\ v ec. rxNil Q R C B s) /\ iterEdge v w (yl_rowsEdge Q R C B) -> w ec. rxNil Q R C B s"
			(step 'rxNilAt
				`(exp (Lsyl ioRS (iand (Lmpd (mpbird (Lsyl (rxLA ,Z) ,(at 2 1)) anr) ,(old 'rxNilAt 2)) (Lsyl rxAddsI ,(at 2 1)))))
				`(exp ,(uses '(k) `(Lsyl (!! rxLB k ,Z) (iand ,(at 2 1) anr)) `(sylc absurd (La1i (xPairNe ,V)) ,(sym (fst 'anr)))))))
		(theorem F rxEndS ((Q R C B class) (x k y w set)) #"rxEnd Q R C B x k y /\ iterEdge y w (rxAdds Q R B) -> rxEnd Q R C B x k w"
			(named (uses '(a b) 'anl (ex '(a b) `(iand ,(fst 'anr) (iand ,(fst (snd 'anr)) (Lsyl ioRS (iand ,(snd (snd 'anr)) ,(snd (up 1))))))))))
		(theorem F rxLastS ((Q R C B class) (x k set) (bound v w set)) #"(T. /\ v ec. rxLast Q R C B x k) /\ iterEdge v w (yl_rowsEdge Q R C B) -> w ec. rxLast Q R C B x k"
			(step 'rxLastAt
				`(exp (Lsyl rxEndS (iand (Lmpd (mpbird (Lsyl (rxLA ,S2) ,(at 2 1)) anr) ,(old 'rxLastAt 2)) (Lsyl rxAddsI ,(at 2 1)))))
				`(exp ,(uses '(k1) `(Lsyl (!! rxLB k1 ,S2) (iand ,(at 2 1) anr))
					(let ((e (inj V V V V (fst 'anr))))
						(put-as 'a V (put-as 'b V `(iand
							(iand (mpbird (Lsyl xClel ,(list 'Lsyl '(bi1i mSetEq) (at 5 4))) ,(in-w 'rxLastAt (snd (fst (up 5))))) (mpbid (Lsyl rxLD ,(sym (at 5 4))) (mpbird (Lsyl rxLC ,(list 'Lsyl (snd e) (up 2))) ,(snd (at 5 3)))))
							(iand (mpbid (Lsyl rxBC ,(list 'iand (sym (at 5 4)) (sym (at 5 5)))) (sylc rxBX ,(sym (list 'Lsyl (fst e) (up 2))) ,(at 5 1))) (Lsyl ioR0 ,(sym (at 5 5))))))))))))
		(theorem F rxFrom ((Q R C B class) (y set) (bound s set))
			#"y ec. yl_rowsAt Q R C B -> E. s ((s = pr (pr mz mz) mz /\ s ec. yl_rowsAt Q R C B) /\ io_chain s (yl_rowsEdge Q R C B) y)"
			(named '(Lsyl (!! eximi s (iand (iand anl (Lsyl rwZero anl)) anr)) (bi1i (!! rwAt s)))))
		(theorem F rxNilOf ((Q R C B class) (s y set)) #"(s = pr (pr mz mz) mz /\ y ec. yl_rowsAt Q R C B) /\ rxL y mz -> io_chain s (rxAdds Q R B) y"
			(named (uses '(s1) `(Lsyl (!! rxFrom s1) ,(snd 'anl))
				(note (to (fst (fst 'anr)) (fst (fst 'anl)))
					`(mpbid (Lsyl ylChainL (Lsyl (bi1i mSetEq) anr)) (Lmpd ,(snd (up 2))
						(Lsyl anr (Lsyl (bi1i rxNilAt) (Lsyl (!! ioInd v w rxNilS) (iand (iand (La1i tru)
							(Lsyl (bi2i rxNilAt) (iand ,(snd (fst (at 2 1))) (exp (Lsyl ioR0 ,same))))) ,(snd (at 2 1))))))))))))
		(theorem F rxZeroL ((s L class) (hL #"xSet L")) #"s = pr (pr mz mz) mz /\ rxL s L -> L = mz"
			(named (uses '(u1 d1) 'anr
				(sym (snd (inj Z Z V 'hL (fst (inj '(xSetP (xSetN pZeroNat) (xSetN pZeroNat)) Z '(xSetP xSetS hL) V (tr2 (fst 'anl) 'anr)))))))))
		(theorem F rxLastOf ((Q R C B class) (x k y set)) #"y ec. yl_rowsAt Q R C B /\ rxL y (pr x k) -> rxEnd Q R C B x k y"
			(named (uses '(s1) `(Lsyl (!! rxFrom s1) anl)
				`(Lmpd ,(snd (up 1))
					(Lsyl anr (Lsyl (bi1i rxLastAt) (Lsyl (!! ioInd v w rxLastS) (iand (iand (La1i tru)
						(Lsyl (bi2i rxLastAt) (iand ,(snd (fst 'anr)) (exp (sylc absurd (La1i (xPairNe ,V)) (Lsyl (rxZeroL ,S2) (iand ,(fst (fst (at 2 1))) anr))))))) ,(snd 'anr)))))))))

		# 2 states with 1 history below are on 1 run of the interface
		(define GI (str "(" GT " /\\ v ec. rxLine T Q R C B)"))
		(define (ih d l z v-l v-in z-w z-l z-in)
			`(Lmpd (iand (iand ,v-l ,v-in) (iand ,z-w (iand ,z-l ,z-in))) ,(all-of (list l z) `(Lsyl anr (Lsyl (bi1i (!! rxLineAt ,l ,z)) ,(snd (fst (up d))))))))
		(define (gt d) (fst (fst (up d))))
		(theorem F rxLineS ((T Q R C B A class) (bound v w set))
			(str GI " /\\ iterEdge v w (yl_rowsEdge Q R C B) -> w ec. rxLine T Q R C B")
			(let ((w-l (λ (d) (fst (fst (at d 3))))) (w-in (λ (d) (snd (fst (at d 3))))) (z-w (λ (d) (fst (snd (at d 3))))) (z-l (λ (d) (fst (snd (snd (at d 3)))))) (z-in (λ (d) (snd (snd (snd (at d 3))))))
					(row (λ (d) (at d 2))))
				# depth 1 is the edge of the relation, 2 the row, 3 what is given for w and z1
				(named `(Lsyl (bi2i (!! rxLineAt l1 z1)) (iand (Lsyl rwS (iand (Lsyl anl (Lsyl (bi1i (!! rxLineAt l1 z1)) ,(snd 'anl))) anr))
					(!! iald l1 (!! iald z1 ,(el `(Lsyl (!! rxEdge g x1) anr) (el-or
						(el-ex '(g) (leaf (note 'Lid `(exp
							,(split (ih 3 'l1 'z1 `(mpbird (Lsyl (rxLA ,V) ,(snd (row 3))) ,(w-l 3)) `(Lsyl rxTailA (iand ,(g-tail (gt 3)) (iand ,(snd (row 3)) ,(w-in 3)))) (z-w 3) (z-l 3) (z-in 3))
								(split `(Lsyl rxGrow (iand ,(gt 4) (iand (iand anr ,(z-in 4)) (iand ,(snd (row 4)) ,(w-in 4)))))
									`(orrd (Lsyl ioRS (iand (Lsyl ioR0 ,(sym 'anr)) (Lsyl rxAddsI ,(snd (row 5))))))
									'(orld anr))
								`(orrd (Lsyl ioRS (iand anr (Lsyl rxAddsI ,(snd (row 4)))))))))))
						(el-ex '(x1) (leaf (note 'Lid `(exp
							,(uses '(k1) `(Lsyl (!! rxLB k1 ,V) (iand ,(snd (row 3)) ,(w-l 3)))
								(uses '(a b) `(Lsyl rxLastOf (iand ,(z-w 4) (mpbid (Lsyl rxLC ,(fst (at 4 4))) ,(z-l 4))))
									(note `(Lsyl rxDown (iand ,(g-tail (gt 5)) (iand ,(snd (snd (at 5 5))) ,(z-in 5))))
										(note `(Lsyl rxTailB (iand ,(g-tail (gt 6)) (iand ,(fst (snd (at 6 5))) anr)))
											(note `(Lsyl rxTailB (iand ,(g-tail (gt 7)) (iand ,(snd (row 7)) ,(w-in 7))))
												(note (split (ih 8 'k1 'a (snd (at 8 4)) 'anr (fst (fst (at 8 5))) (snd (fst (at 8 5))) (at 8 7))
														`(Lsyl rxStay (iand ,(gt 9) (iand (iand anr ,(at 9 7)) (iand ,(snd (row 9)) ,(w-in 9)))))
														(sym `(Lsyl rxStay (iand ,(gt 9) (iand (iand anr ,(at 9 8)) (iand ,(fst (snd (at 9 5))) ,(at 9 6)))))))
													`(orld (mpbid (Lsyl ylChainL (Lsyl (bi1i mSetEq) (Lsyl rxSameB (iand ,(gt 9) (iand
														(iand (mpbid (Lsyl rxBC (iand anr ,same)) ,(fst (snd (at 9 5)))) ,(at 9 6))
														(iand ,(snd (row 9)) ,(w-in 9))))))) ,(snd (snd (at 9 5)))))))))))))))))))))))) 
		(theorem F rxLineOf ((T Q R C B A class) (y z set) (bound l set))
			(str GT " /\\ ((y ec. yl_rowsAt Q R C B /\\ (rxL y l /\\ rxIn T y)) /\\ (z ec. yl_rowsAt Q R C B /\\ (rxL z l /\\ rxIn T z))) -> io_chain y (rxAdds Q R B) z \\/ io_chain z (rxAdds Q R B) y")
			(named (wits `((z1 ,V)) (uses '(s1) `(Lsyl (!! rxFrom s1) ,(fst (fst (snd 'anl))))
				(note `(Lsyl (!! ioInd v w rxLineS) (iand (iand ,(fst (fst (up 1))) (Lsyl (bi2i (!! rxLineAt l1 z2)) (iand ,(snd (fst 'anr))
						(!! iald l1 (!! iald z2 (exp (orld (Lsyl rxNilOf (iand (iand ,(fst (fst (at 2 1))) ,(fst (snd 'anr)))
							(mpbid (Lsyl rxLC (Lsyl (rxZeroL ,V) (iand ,(fst (fst (at 2 1))) ,(fst (fst 'anr))))) ,(fst (snd (snd 'anr))))))))))))) ,(snd 'anr)))
					(let ((given (snd (fst (up 2)))) (is (at 3 1)))
						`(mpbid (oreqd (Lsyl ioRC (Lsyl (bi1i mSetEq) ,is)) (Lsyl ylChainL (Lsyl (bi1i mSetEq) ,is))) (Lmpd
							(iand (iand ,(fst (snd (fst given))) ,(snd (snd (fst given)))) (iand (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) ,is)) ,(fst (snd given)))
								(iand (mpbird (Lsyl rxLD ,is) ,(fst (snd (snd given)))) (mpbird (Lsyl rxInC ,is) ,(snd (snd (snd given)))))))
							,(all-of '(l z1) `(Lsyl anr (Lsyl (bi1i (!! rxLineAt l z1)) anr)))))))))))

		(theorem F rxTop ((T Q R C B H class) (bound y set) (hH #"xSet H")) #"H e. yl_img (yl_rows Q R C B) T -> E. y (y ec. yl_rowsAt Q R C B /\ (rxL y H /\ rxIn T y))"
			(named (wits `((h1 hH)) (uses '(u1) `(Lsyl (bi1i (!! ylImgAt u1)) (Lsyl ylMem (iand anr anl)))
				(wits `((w1 ,S2)) (uses '(d1 y1) `(Lsyl (bi1i (!! rwPairAt d1 y1)) (Lsyl ylMem (iand anr ,(snd (at 3 2)))))
					(put-as 'y V
						(let ((is `(mEqTrd anr (mEqTrd ,(fst (at 5 4)) (Lsyl xEq1 ,(at 5 3))))))
							`(iand (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) ,(snd (at 5 4))) (iand
								,(ex '(u1 d1) `(mEqTrd ,is (Lsyl xEq1 (Lsyl xEq2 ,(at 5 1)))))
								,(ex '(u1 h1 d1) `(iand ,is ,(fst (at 5 2))))))))))))))
		(theorem F rxImg ((T Q R C B A class)) (str GT " -> yl_once (yl_img (yl_rows Q R C B) T) A")
			(named `(!! iald h1 (!! iald e1 (!! iald f1 (exp
				,(uses '(y) `(Lsyl (!! rxTop y ,S2) ,(fst 'anr)) (uses '(z) `(Lsyl (!! rxTop z ,S2) ,(snd (at 2 1)))
					(uses '(a b) `(Lsyl rxLastOf (iand ,(fst (at 3 2)) ,(fst (snd (at 3 2))))) (uses '(c d) `(Lsyl rxLastOf (iand ,(fst (at 4 3)) ,(fst (snd (at 4 3)))))
						(note `(iand (iand ,(fst (snd (at 5 4))) (Lsyl rxDown (iand ,(g-tail (up 5)) (iand ,(snd (snd (at 5 4))) ,(snd (snd (at 5 2)))))))
								(iand ,(fst (snd (at 5 5))) (Lsyl rxDown (iand ,(g-tail (up 5)) (iand ,(snd (snd (at 5 5))) ,(snd (snd (at 5 3))))))))
							(let* ((in1 (λ (d) `(Lsyl rxTailB (iand ,(g-tail (up d)) ,(fst (at d 6)))))) (in2 (λ (d) `(Lsyl rxTailB (iand ,(g-tail (up d)) ,(snd (at d 6))))))
									(state (λ (i in) `(iand ,(fst (fst (at 6 i))) (iand ,(snd (fst (at 6 i))) ,in)))))
								(note (split `(Lsyl rxLineOf (iand ,(up 6) (iand ,(state 4 (in1 6)) ,(state 5 (in2 6)))))
										(sym `(Lsyl rxStay (iand ,(up 7) (iand (iand anr ,(in2 7)) ,(fst (at 7 6))))))
										`(Lsyl rxStay (iand ,(up 7) (iand (iand anr ,(in1 7)) ,(snd (at 7 6))))))
									`(Lsyl rxFree (iand ,(up 7) (iand ,(fst (at 7 6)) (iand (mpbird (Lsyl rxBC (iand anr ,same)) ,(fst (snd (at 7 6)))) ,(snd (snd (at 7 6)))))))))))))))))))) 
		(theorem F rxButSub ((T V A R class)) #"refines T V /\ yl_onceBut V A R -> yl_onceBut T A R"
			(named `(!! iald h1 (!! iald e1 (!! iald f1 (exp (Lmpd (iand (Lsyl onSub (iand ,(fst (up 1)) ,(fst 'anr))) (Lsyl onSub (iand ,(fst (up 1)) ,(snd 'anr)))) (Lsyl (!! rxBut h1 e1 f1) ,(snd (up 1))))))))))
		(define fits '(ax_mp links (Lsyl anl (Lsyl anl anl))))
		(define names `(!! ax_gen b (!! ax_gen s (!! ax_gen c (ax_mp ,fits ylNamesOf)))))
		(define start `(ax_mp ,fits ,(snd (snd '(bi1i (!! ylFitsAt b s c k))))))
		(define wide `(!! yl_widenSafe b s c k part ,names ,start safe))
		(theorem F pub yl_onceRows ((P1 P2 N1 X1 Q1 R1 C1 B1 N X Q R M Y O S A class) (links #"yl_linksRows P1 P2 N1 X1 Q1 R1 C1 B1 N X Q R")
				(part #"yl_part M Y O S (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)") (safe #"yl_safe (yl_start P1 M) (yl_step P1 M Y O S)")
				(split #"yl_split Q1 R1") (rows #"yl_rowsFor Q1 R1 C1 B1") (fixed #"yl_fixed (yl_or C1 B1) A mz")
				(exact #"yl_exact Q1 R1 A") (once #"yl_onceBut (yl_traces P1 M Y O S) A R1"))
			#"yl_once (yl_traces (yl_or P1 P2) N X Q R) A"
			(named `(ax_mp (ax_mp (iani (iani (iani (iani (ax_mp (iani (!! yl_widen b s c k part ,names ,start safe) once) rxButSub)
						(ax_mp ,wide (ax_mp (iani (iani (ax_mp links anl) (ax_mp links (Lsyl anl anr))) split) yl_clientTurns))) (iani split exact)) (iani rows fixed)) rxTraces) rxImg)
				(ax_mp (ylLinkK (ylLinksOf links) ,wide) yl_onceRefines))))
))
