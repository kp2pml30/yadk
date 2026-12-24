(define-library (model yair link over)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(only (model yair link run) nil-set set-eq)
		(only (model yair link below) part link-over)
		(prefix (only (model yair link exact) F) model/yair/link/exact:)
		(prefix (only (model yair link below) F) model/yair/link/below:))
	(export F)
	(begin
		(define F (unit "model/yair/link/over"))
		(import-unit F model/yair/link/exact:F)
		(import-unit F model/yair/link/below:F)
		(define (str . xs) (foldr string-append "" xs))
		(define (sym p) `(opsSym ,p))
		(define (event p) `(Lsyl congr_yl_eventOf ,(iands same same p)))
		(define V1 (pS V nil-set))
		(define V2 (pS V V nil-set))
		(def F yl_path ((C class) (f d set) (dummy x r z set)) wff #"A. x A. r A. z (z = pr x r /\ io_chain z io_adds d -> pr f (pr r x) e. C)")
		(def F yl_viaRows ((D C1 Q R C B class) (dummy w f d l e set)) class
			#"{w | E. f E. d E. l E. e (w = pr f (pr l e) /\ ((yl_path C1 f d /\ pr d l e. yl_rows Q R C B) /\ (~ yl_eventOf Q R e /\ pr f (pr d e) e. D)))}")
		(def F yl_belowRows ((C1 Q R C B class) (dummy w f d l e g t k set)) class
			#"{w | E. f E. d E. l E. e (w = pr f (pr l e) /\ E. g E. t E. k ((yl_path C1 f d /\ d = pr g t) /\ (pr (pr d l) k e. yl_rowsAt Q R C B /\ pr g (pr k e) e. C)))}")
		(def F yl_overRows ((C1 Q R C B class)) class #"yl_or (yl_viaRows C1 C1 Q R C B) (yl_belowRows C1 Q R C B)")

		(def F yl_rowsTurns ((C Q R class) (dummy f d e n t set)) wff
			#"A. f A. d A. e (pr f (pr d e) e. C -> (yl_eventOf mz R e <-> E. n E. t (d = pr n t /\ yl_eventOf Q mz n)))")
		# The last event of a history
		(theorem F ovAddE ((y w set) (bound e set)) #"iterEdge y w io_adds -> E. e w = pr e y" '(bi1i (!! ioAddAt e)))
		(theorem F ovAddI ((y w e set)) #"w = pr e y -> iterEdge y w io_adds" (named `(Lsyl (bi2i (!! ioAddAt e1)) ,(put-as 'e1 V `(mEqTrd anl (Lsyl xEq1 ,(sym 'anr)))))))
		(theorem F ovLast ((z y set) (bound w e set)) #"io_chain z io_adds y -> y = z \/ E. w E. e (y = pr e w /\ io_chain z io_adds w)"
			(named (split-ex '(!! ioInv v1) '(orld anr) '(v1) (uses '(e2) `(Lsyl (!! ovAddE e2) ,(snd 'anr))
				`(orrd ,(put-as 'w V (put-as 'e V `(iand (mEqTrd ,(at 4 2) ,(sym (cong2 (at 4 4) (at 4 3)))) (mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(at 4 3))) ,(fst (at 4 1)))))))))))

		# Paths
		(define (row f r x) `(sylc xElL ,(cong2 f (cong2 r x))))
		(theorem F ovPathE ((C class) (f d set) (bound x r z set)) #"yl_path C f d -> z = pr x r /\ io_chain z io_adds d -> pr f (pr r x) e. C" (named (all-of '(x r z) 'Lid)))
		(theorem F ovPathNil ((C class) (f d set)) #"d = mz -> yl_path C f d"
			(named `(!! iald x1 (!! iald r1 (!! iald z1 (exp (sylc absurd (La1i (xPairNe ,V))
				,(split-ex `(Lsyl (!! ovLast w1 e1) ,(snd 'anr)) `(mEqTrd ,(sym (fst (at 2 1))) (mEqTrd ,(sym 'anr) ,(up 2)))
					'(w1 e1) `(sylc absurd (La1i (xPairNe ,V)) (mEqTrd ,(sym (fst 'anr)) ,(up 2)))))))))))
		(theorem F ovPathOn ((C class) (f d v k set)) #"(yl_path C f d /\ pr f (pr d v) e. C) /\ k = pr v d -> yl_path C f k"
			(named `(!! iald x1 (!! iald r1 (!! iald z1 (exp ,(split-ex `(Lsyl (!! ovLast w1 e1) ,(snd 'anr))
				(let ((e (inj V V V V (tr2 (snd (up 2)) `(mEqTrd anr ,(fst (at 2 1)))))))
					`(sylc xElL ,(cong2 same (cong2 (snd e) (fst e))) ,(snd (fst (up 2)))))
				'(w1 e1)
				(let ((e (inj V V V V (tr2 (snd (up 2)) (fst 'anr)))))
					`(Lmpd (iand ,(fst (at 2 1)) (mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) ,(snd e))) ,(snd 'anr))) (Lsyl (!! ovPathE x1 r1 z1) ,(fst (fst (up 2)))))))))))))
		(theorem F ovPathIn ((C class) (f d v k set)) #"yl_path C f k /\ k = pr v d -> yl_path C f d /\ pr f (pr d v) e. C"
			(named `(iand
				(!! iald x1 (!! iald r1 (!! iald z1 (exp (Lmpd (iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) (Lsyl ovAddI ,(snd 'anl))))) (Lsyl (!! ovPathE x1 r1 z1) ,(fst 'anl)))))))
				,(wits `((x1 ,V) (r1 ,V) (z1 ,V)) `(sylc xElL ,(cong2 same (cong2 (at 3 2) (at 3 1)))
					(Lmpd (iand (mEqTrd anr (mEqTrd ,(snd (up 3)) ,(sym (cong2 (at 3 1) (at 3 2))))) (Lsyl ioR0 ,(sym 'anr))) (Lsyl (!! ovPathE x1 r1 z1) ,(fst (up 3)))))))))
		(theorem F ovPathC ((C class) (f d k set)) #"d = k -> (yl_path C f d <-> yl_path C f k)" (named '(!! aleqd x (!! aleqd r (!! aleqd z (imeq1d (aneq2d (Lsyl ioRC (bi1i mSetEq)))))))))
		(define (path-as eq p) `(mpbid (Lsyl ovPathC ,eq) ,p))

		# What rows reach right after the call e: the history below is a path of e, and has all since that call. An answer has a row for it
		(define G "((yl_eventOf Q mz e /\\ yl_split Q R) /\\ yl_rowsFor Q R C B)")
		(define (is-call p) (fst (fst p)))
		(define (no-both p both) `(sylc absurd (Lsyl (!! tuSplitE e9) ,(snd (fst p))) ,both))
		(def F local ovSt ((R C B class) (e u l d set) (dummy f set)) wff
			#"((u = mz -> l = mz /\ d = mz) /\ (u = pr e mz -> l = d /\ yl_path C e l)) /\ A. f (u = pr f (pr e mz) /\ yl_eventOf mz R f -> yl_path C e l /\ pr e (pr l f) e. B)")
		(define (not-mz p) `(sylc absurd (La1i (xPairNe ,V)) ,p))
		(define given '(Lsyl anl anl))
		(define state '(Lsyl anr anl))
		(define new '(Lsyl anl anr))
		(define (later p k) (list 'Lsyl p (up k)))
		(define (st-1 p) (fst (fst p)))
		(define (st-2 p) (snd (fst p)))
		(theorem F ovCallS ((Q R C B class) (e u l d g i k m set)) (str "(" G " /\\ ovSt R C B e u l d) /\\ ((i = pr g u /\\ (k = l /\\ m = mz)) /\\ rxAsk Q R B u d g) -> ovSt R C B e i k m")
			(named (let ((i-is (λ (n) (later (fst new) n))) (k-is (λ (n) (later (fst (snd new)) n))) (m-is (λ (n) (later (snd (snd new)) n))))
				`(iand (iand
						(exp ,(not-mz `(mEqTrd ,(sym (i-is 1)) anr)))
						(exp ,(note `(Lmpd ,(snd (inj V V V nil-set (tr2 (i-is 1) 'anr))) ,(st-1 (later state 1)))
							(let ((k-mz `(mEqTrd ,(k-is 2) ,(fst 'anr)))) `(iand (mEqTrd ,k-mz ,(sym (m-is 2))) (Lsyl ovPathNil ,k-mz))))))
					(!! iald f1 (exp ,(let ((e (inj V V V (pS V nil-set) (tr2 (i-is 1) (fst 'anr)))))
						(note `(Lmpd ,(snd e) ,(st-2 (later state 1)))
							(note `(mpbird ,(event (later (fst e) 1)) ,(snd (at 2 1)))
								`(iand ,(path-as (sym (k-is 3)) (snd (at 3 2)))
									,(wits `((f2 ,V) (t2 ,nil-set))
										(split `(Lsyl (!! rxAskE f2 t2) ,(later '(Lsyl anr anr) 5))
											(no-both (later given 6) `(iand anr ,(at 6 3)))
											`(sylc xElL ,(cong2 (at 6 4) (cong2 `(mEqTrd ,(sym (fst (at 6 2))) ,(sym (k-is 6))) (later (fst e) 5)))
												(Lmpd (mEqTrd ,(later (snd e) 5) ,(sym (cong2 (at 6 4) (at 6 5)))) anr))))))))))))))
		(theorem F ovBothS ((Q R C B class) (e u l d g i k m set)) (str "(" G " /\\ ovSt R C B e u l d) /\\ ((i = pr g u /\\ (k = pr g l /\\ m = mz)) /\\ ~ yl_eventOf Q R g) -> ovSt R C B e i k m")
			(named (let ((i-is (λ (n) (later (fst new) n))) (own (λ (n p) `(sylc absurd ,(later '(Lsyl anr anr) n) ,p))))
				`(iand (iand
						(exp ,(not-mz `(mEqTrd ,(sym (i-is 1)) anr)))
						(exp ,(own 1 `(mpbird ,(event (fst (inj V V V nil-set (tr2 (i-is 1) 'anr)))) (Lsyl ylEvCall ,(is-call (later given 1)))))))
					(!! iald f1 (exp ,(own 1 `(mpbird ,(event (fst (inj V V V (pS V nil-set) (tr2 (i-is 1) (fst 'anr))))) (Lsyl ylEvAns ,(snd 'anr))))))))))
		(theorem F ovRowS ((Q R C B class) (e u l d g i k m set)) (str "(" G " /\\ ovSt R C B e u l d) /\\ ((i = u /\\ (k = pr g l /\\ m = pr g d)) /\\ rxRow C u d g) -> ovSt R C B e i k m")
			(named (let ((i-is (λ (n) (later (fst new) n))) (k-is (λ (n) (later (fst (snd new)) n))) (m-is (λ (n) (later (snd (snd new)) n))))
				(uses '(f1 t1) '(Lsyl anr anr)
					`(iand (iand
							(exp ,(not-mz `(mEqTrd ,(sym (fst (at 2 1))) (mEqTrd ,(sym (i-is 2)) anr))))
							(exp ,(let ((e (inj V V V nil-set (tr2 (fst (at 2 1)) `(mEqTrd ,(sym (i-is 2)) anr)))))
								(note `(Lmpd (mEqTrd ,(sym (i-is 2)) anr) ,(st-2 (later state 2)))
									`(iand (mEqTrd ,(k-is 3) (mEqTrd ,(cong2 same (fst 'anr)) ,(sym (m-is 3))))
										(Lsyl ovPathOn (iand (iand ,(snd 'anr) (sylc xElL ,(cong2 (later (fst e) 1) (cong2 (sym (fst 'anr)) same)) ,(snd (at 3 1)))) ,(k-is 3))))))))
						(!! iald f2 (exp ,(wits `((d1 ,V) (x1 ,V))
							(let ((e (inj V V V (pS V nil-set) (tr2 (fst (at 4 1)) `(mEqTrd ,(sym (i-is 4)) ,(fst (at 4 2)))))))
								(no-both (later given 4) `(iand
									(mpbird ,(event (sym (fst e))) ,(fst `(Lmpd (sylc xElL ,(sym (cong2 same (cong2 (at 4 3) (at 4 4)))) ,(snd (at 4 1))) (Lsyl (!! rxRowC f1 d1 x1) ,(snd (later given 4))))))
									,(snd (at 4 2)))))))))))))
		(def F local ovAll ((Q R C B class) (e set) (dummy y u l d set)) class #"{y | E. u E. l E. d (y = pr (pr u l) d /\ ovSt R C B e u l d)}")
		(theorem F ovAllAt ((Q R C B class) (e y set) (bound u l d set)) #"y ec. ovAll Q R C B e <-> E. u E. l E. d (y = pr (pr u l) d /\ ovSt R C B e u l d)"
			(named '(!! mBeta x (!! exeqd u (!! exeqd l (!! exeqd d (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))))
		(theorem F ovAllS ((Q R C B class) (e set) (bound v w set)) (str "(" G " /\\ v ec. ovAll Q R C B e) /\\ iterEdge v w (yl_rowsEdge Q R C B) -> w ec. ovAll Q R C B e")
			(named (uses '(u l d) '(Lsyl (bi1i (!! ovAllAt u l d)) (Lsyl anr anl))
				# RULE for the new state, whose parts are SETS, D deep; W-IS and WHY are the parts of the edge
				(let ((go (λ (d rule sets w-is why)
						(let ((n (+ d 3)))
							`(Lsyl (bi2i (!! ovAllAt u2 l2 d2)) ,(put-as 'u2 (car sets) (put-as 'l2 (cadr sets) (put-as 'd2 (caddr sets)
								`(iand (mEqTrd ,(later w-is 3) ,(sym (cong2 (cong2 (at n (- n 2)) (at n (- n 1))) 'anr)))
									(Lsyl ,rule (iand (iand ,(fst (fst (up n))) ,(snd (at n 1))) (iand (iand ,(at n (- n 2)) (iand ,(at n (- n 1)) anr)) ,(later why 3)))))))))))))
					(el `(Lsyl (!! rxEdge g x1) ,(snd (up 1))) (el-or
						(el-ex '(g) (leaf (note `(Lsyl rxAE (iand anr ,(fst (at 2 1)))) (go 3 'ovCallS (list (vars 2) V nil-set) (fst 'anr) (snd 'anr)))))
						(el-ex '(x1) (leaf (split `(Lsyl rxBE (iand anr ,(fst (at 2 1))))
							(go 3 'ovBothS (list (vars 2) (vars 2) nil-set) (snd 'anr) (fst 'anr))
							(go 3 'ovRowS (list V (vars 2) (vars 2)) (snd 'anr) (fst 'anr)))))))))))
		(theorem F ovReach ((Q R C B class) (e y set) (bound u l d set)) (str G " /\\ y ec. yl_rowsAt Q R C B -> E. u E. l E. d (y = pr (pr u l) d /\\ ovSt R C B e u l d)")
			(named (uses '(s) '(Lsyl (!! rxFrom s) anr)
				`(Lsyl (bi1i (!! ovAllAt u l d)) (Lsyl (!! ioInd v w ovAllS) (iand
					(iand ,(fst (up 1)) (Lsyl (bi2i (!! ovAllAt u2 l2 d2)) ,(put-as 'u2 nil-set (put-as 'l2 nil-set (put-as 'd2 nil-set
						`(iand (mEqTrd ,(fst (fst (at 4 1))) ,(sym (cong2 (cong2 (at 4 2) (at 4 3)) (at 4 4))))
							(iand (iand (exp (iand ,(at 5 3) ,(at 5 4))) (exp ,(not-mz `(mEqTrd ,(sym 'anr) ,(at 5 2)))))
								(!! iald f1 (exp ,(not-mz `(mEqTrd ,(sym (fst 'anr)) ,(at 5 2))))))))))))
					,(snd 'anr)))))))
		(theorem F ovCalled ((Q R C B class) (e r set)) (str G " /\\ pr (pr e mz) r e. yl_rows Q R C B -> yl_path C e r")
			(named (wits `((w1 ,(pS V1 V))) (uses '(d y) '(Lsyl (bi1i (!! rwPairAt d y)) (Lsyl ylMem (iand anr (Lsyl anr anl))))
				(uses '(u l k) `(Lsyl (!! ovReach u l k) (iand ,(fst (up 2)) ,(snd 'anr)))
					(let ((e (inj V V V1 V (fst (inj (vars 2) V (pS V1 V) V (tr2 (fst 'anr) `(mEqTrd ,(fst (at 3 2)) (Lsyl xEq1 ,(at 3 1)))))))))
						(path-as (snd e) (snd `(Lmpd ,(fst e) ,(st-2 '(Lsyl anr anr)))))))))))
		(theorem F ovAnswered ((Q R C B class) (e r f set)) (str G " /\\ (yl_eventOf mz R f /\\ pr (pr f (pr e mz)) r e. yl_rows Q R C B) -> yl_path C e r /\\ pr e (pr r f) e. B")
			(named (wits `((w1 ,(pS V2 V)) (g1 ,V)) (uses '(d y) `(Lsyl (bi1i (!! rwPairAt d y)) (Lsyl ylMem (iand ,(at 2 1) ,(snd (snd (up 2))))))
				(uses '(u l k) `(Lsyl (!! ovReach u l k) (iand ,(fst (up 3)) ,(snd 'anr)))
					(let ((e (inj V V V2 V (fst (inj (vars 2) V (pS V2 V) V (tr2 (fst 'anr) `(mEqTrd ,(fst (at 4 3)) (Lsyl xEq1 ,(at 4 1)))))))))
						(note `(Lmpd (iand (mEqTrd ,(fst e) (Lsyl xEq1 ,(sym (at 4 2)))) (mpbird ,(event (at 4 2)) ,(fst (snd (up 4))))) (Lsyl (!! eal g1) ,(snd '(Lsyl anr anr))))
							`(iand ,(path-as (later (snd e) 1) (fst 'anr)) (sylc xElL ,(cong2 same (cong2 (later (snd e) 1) (at 5 2))) ,(snd 'anr))))))))))

		# The composed rows
		(define CO "(yl_overRows C1 Q R C B)")
		(define BO "(yl_viaRows B1 C1 Q R C B)")
		(define A3 (str "(yl_rowsAt Q1 R1 " CO " " BO ")"))
		(define K3 (str "(yl_rows Q1 R1 " CO " " BO ")"))
		(define VIA "((yl_path C1 f d /\\ pr d l e. yl_rows Q R C B) /\\ (~ yl_eventOf Q R e /\\ pr f (pr d e) e. D))")
		(define BELOW "((yl_path C1 f d /\\ d = pr g t) /\\ (pr (pr d l) k e. yl_rowsAt Q R C B /\\ pr g (pr k e) e. C))")
		(theorem F ovViaAt ((D C1 Q R C B class) (w set) (bound f d l e set)) (str "w ec. yl_viaRows D C1 Q R C B <-> E. f E. d E. l E. e (w = pr f (pr l e) /\\ " VIA ")")
			(named '(!! mBeta x (!! exeqd f (!! exeqd d (!! exeqd l (!! exeqd e (aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))))))))
		(theorem F ovBelowAt ((C1 Q R C B class) (w set) (bound f d l e g t k set)) (str "w ec. yl_belowRows C1 Q R C B <-> E. f E. d E. l E. e (w = pr f (pr l e) /\\ E. g E. t E. k " BELOW ")")
			(named '(!! mBeta x (!! exeqd f (!! exeqd d (!! exeqd l (!! exeqd e (aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))))))))
		(theorem F ovPathCF ((C class) (f g d k set)) #"f = g /\ d = k -> (yl_path C f d <-> yl_path C g k)"
			(named '(!! aleqd x (!! aleqd r (!! aleqd z (imeqd (aneq2d (Lsyl ioRC (Lsyl (bi1i mSetEq) anr))) (Lsyl ylElL (Lsyl xEq1 anl))))))))
		(define (is-in p eq) `(sylc xElL ,eq ,p))
		(theorem F ovViaI ((D C1 Q R C B class) (f d l e set)) (str VIA " -> pr f (pr l e) e. yl_viaRows D C1 Q R C B")
			(named (wits `((w1 ,(vars 3))) `(Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! ovViaAt f1 d1 l1 e1))
				,(put-as 'f1 V (put-as 'd1 V (put-as 'l1 V (put-as 'e1 V
					`(iand (mEqTrd ,(at 5 1) ,(sym (cong2 (at 5 2) (cong2 (at 5 4) (at 5 5)))))
						(iand (iand (mpbird (Lsyl ovPathCF (iand ,(at 5 2) ,(at 5 3))) ,(fst (fst (up 5)))) ,(is-in (snd (fst (up 5))) (sym (cong2 (at 5 3) (at 5 4)))))
							(iand (mpbird (noteqd ,(event (at 5 5))) ,(fst (snd (up 5)))) ,(is-in (snd (snd (up 5))) (sym (cong2 (at 5 2) (cong2 (at 5 3) (at 5 5)))))))))))))))))) 
		(theorem F ovBelowI ((C1 Q R C B class) (f d l e g t k set)) (str BELOW " -> pr f (pr l e) e. yl_belowRows C1 Q R C B")
			(named (wits `((w1 ,(vars 3))) `(Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! ovBelowAt f1 d1 l1 e1 g1 t1 k1))
				,(put-as 'f1 V (put-as 'd1 V (put-as 'l1 V (put-as 'e1 V `(iand (mEqTrd ,(at 5 1) ,(sym (cong2 (at 5 2) (cong2 (at 5 4) (at 5 5)))))
					,(put-as 'g1 V (put-as 't1 V (put-as 'k1 V
						`(iand (iand (mpbird (Lsyl ovPathCF (iand ,(at 8 2) ,(at 8 3))) ,(fst (fst (up 8)))) (mEqTrd ,(at 8 3) (mEqTrd ,(snd (fst (up 8))) ,(sym (cong2 (at 8 6) (at 8 7))))))
							(iand ,(is-in (fst (snd (up 8))) (sym (cong2 (cong2 (at 8 3) (at 8 4)) (at 8 8)))) ,(is-in (snd (snd (up 8))) (sym (cong2 (at 8 6) (cong2 (at 8 8) (at 8 5)))))))))))))))))))))
		(define (in-or side p) `(Lsyl (bi2i (!! ylOrAt z9 x9 ,(vars 3))) (,side ,p)))

		# J and L of `layer`: the open program's history since the call e is a path of it, and x is what of it is seen below, on top of l
		(def F local ovSinceJ ((A D E U M P class) (dummy x set)) wff #"E. x (pr (pr (pr E U) M) x e. A /\ pr P x e. D)")
		(def F local ovSinceL ((A D E U M P K class) (dummy x set)) wff #"E. x (pr (pr (pr E U) M) x e. A /\ pr (pr P x) K e. D)")
		(define F (own-congr F '((ovSinceJ 6 #t) (ovSinceL 7 #t))))
		(def F local ovJ ((Q1 C1 A D class) (dummy w e u r l set)) class
			#"{w | E. e E. u E. r E. l (w = pr (pr e u) (pr r l) /\ ((yl_eventOf Q1 mz e /\ yl_path C1 e r) /\ ovSinceJ A D e u l r))}")
		(def F local ovL ((Q1 C1 A D class) (dummy w e u p l k set)) class
			#"{w | E. e E. u E. p E. l E. k (w = pr (pr e u) (pr (pr p l) k) /\ ((yl_eventOf Q1 mz e /\ yl_path C1 e p) /\ ovSinceL A D e u l p k))}")
		(theorem F ovJAt ((Q1 C1 A D class) (w set) (bound e u r l set))
			#"w ec. ovJ Q1 C1 A D <-> E. e E. u E. r E. l (w = pr (pr e u) (pr r l) /\ ((yl_eventOf Q1 mz e /\ yl_path C1 e r) /\ ovSinceJ A D e u l r))"
			(named '(!! mBeta y (!! exeqd e (!! exeqd u (!! exeqd r (!! exeqd l (aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))))))))
		(theorem F ovLAt ((Q1 C1 A D class) (w set) (bound e u p l k set))
			#"w ec. ovL Q1 C1 A D <-> E. e E. u E. p E. l E. k (w = pr (pr e u) (pr (pr p l) k) /\ ((yl_eventOf Q1 mz e /\ yl_path C1 e p) /\ ovSinceL A D e u l p k))"
			(named '(!! mBeta y (!! exeqd e (!! exeqd u (!! exeqd p (!! exeqd l (!! exeqd k (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))))))
		# the 2 parts for other names, whose equations are E, U, L, P and K
		(define (known-as e p) `(mpbird (aneqd ,(event e) (Lsyl ovPathCF (iand ,e ,p)))))
		(define (since-j e u l p) `(Lsyl ylc_ovSinceJ ,(iands same same e u l p)))
		(define (since-l e u l p k) `(Lsyl ylc_ovSinceL ,(iands same same e u l p k)))
		(theorem F ovJI ((Q1 C1 A D class) (e u r l set)) #"(yl_eventOf Q1 mz e /\ yl_path C1 e r) /\ ovSinceJ A D e u l r -> pr (pr e u) (pr r l) e. ovJ Q1 C1 A D"
			(named (wits `((w1 ,(pS (vars 2) (vars 2)))) `(Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! ovJAt e1 u1 r1 l1))
				,(put-as 'e1 V (put-as 'u1 V (put-as 'r1 V (put-as 'l1 V
					`(iand (mEqTrd ,(at 5 1) ,(sym (cong2 (cong2 (at 5 2) (at 5 3)) (cong2 (at 5 4) (at 5 5)))))
						(iand ,(append (known-as (at 5 2) (at 5 4)) (list (fst (up 5)))) (mpbird ,(since-j (at 5 2) (at 5 3) (at 5 5) (at 5 4)) ,(snd (up 5))))))))))))))) 
		(theorem F ovJE ((Q1 C1 A D class) (e u r l set)) #"pr (pr e u) (pr r l) e. ovJ Q1 C1 A D -> (yl_eventOf Q1 mz e /\ yl_path C1 e r) /\ ovSinceJ A D e u l r"
			(named (wits `((w1 ,(pS (vars 2) (vars 2)))) (uses '(e1 u1 r1 l1) '(Lsyl (bi1i (!! ovJAt e1 u1 r1 l1)) (Lsyl ylMem (iand anr anl)))
				(let* ((p (inj (vars 2) (vars 2) (vars 2) (vars 2) (tr2 (at 2 1) (fst 'anr)))) (eu (inj V V V V (fst p))) (rl (inj V V V V (snd p))))
					`(iand ,(append (known-as (fst eu) (fst rl)) (list (fst (snd 'anr)))) (mpbird ,(since-j (fst eu) (snd eu) (snd rl) (fst rl)) ,(snd (snd 'anr)))))))))
		(theorem F ovLI ((Q1 C1 A D class) (e u p l k set)) #"(yl_eventOf Q1 mz e /\ yl_path C1 e p) /\ ovSinceL A D e u l p k -> pr (pr e u) (pr (pr p l) k) e. ovL Q1 C1 A D"
			(named (wits `((w1 ,(pS (vars 2) (vars 2) V))) `(Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! ovLAt e1 u1 p1 l1 k1))
				,(put-as 'e1 V (put-as 'u1 V (put-as 'p1 V (put-as 'l1 V (put-as 'k1 V
					`(iand (mEqTrd ,(at 6 1) ,(sym (cong2 (cong2 (at 6 2) (at 6 3)) (cong2 (cong2 (at 6 4) (at 6 5)) (at 6 6)))))
						(iand ,(append (known-as (at 6 2) (at 6 4)) (list (fst (up 6)))) (mpbird ,(since-l (at 6 2) (at 6 3) (at 6 5) (at 6 4) (at 6 6)) ,(snd (up 6))))))))))))))))
		(theorem F ovLE ((Q1 C1 A D class) (e u p l k set)) #"pr (pr e u) (pr (pr p l) k) e. ovL Q1 C1 A D -> (yl_eventOf Q1 mz e /\ yl_path C1 e p) /\ ovSinceL A D e u l p k"
			(named (wits `((w1 ,(pS (vars 2) (vars 2) V))) (uses '(e1 u1 p1 l1 k1) '(Lsyl (bi1i (!! ovLAt e1 u1 p1 l1 k1)) (Lsyl ylMem (iand anr anl)))
				(let* ((p (inj (vars 2) (pS (vars 2) V) (vars 2) (pS (vars 2) V) (tr2 (at 2 1) (fst 'anr)))) (eu (inj V V V V (fst p))) (q (inj (vars 2) V (vars 2) V (snd p))) (pl (inj V V V V (fst q))))
					`(iand ,(append (known-as (fst eu) (fst pl)) (list (fst (snd 'anr)))) (mpbird ,(since-l (fst eu) (snd eu) (snd pl) (fst pl) (snd q)) ,(snd (snd 'anr)))))))))

		# What the open program or B does next has a row
		(define GU "((yl_split Q1 R1 /\\ yl_rowsFor Q1 R1 C1 B1) /\\ (yl_split Q R /\\ yl_rowsFor Q R C B))")
		(define D2 "(yl_rows Q R C B)")
		(define D3 "(yl_rowsAt Q R C B)")
		(define hyps '(h1 h2))
		(define own1 '(La1i h1))
		(define own2 '(La1i h2))
		(define (none-of own low) `(inotda (sylc absurd (Lmpd anr (Lsyl (!! ylEventsAt f0) ,own)) ,(list 'Lsyl low 'anl))))
		(define K1 "(yl_rows Q1 R1 C1 B1)")
		(define Jr (str "(ovJ Q1 C1 " A3 " " D2 ")"))
		(define Lr (str "(ovL Q1 C1 " A3 " " D3 ")"))
		(define (hist x l k) (str "(" x " = mz /\\ " k " = " l " \\/ ~ " x " = mz /\\ " k " = pr " x " " l ")"))
		(theorem F ovInC ((Q R C B X Y class) (l set) (hX #"xSet X") (hY #"xSet Y")) #"pr (pr X l) Y e. yl_rowsAt Q R C B -> pr X l e. yl_rows Q R C B"
			(named (wits '((w1 hX) (w2 hY)) `(sylc xElL (Lsyl xEq1 ,(at 2 1)) (Lsyl yl_rowsIn ,(is-in (up 2) (cong2 `(Lsyl xEq1 ,(sym (at 2 1))) (sym (at 2 2)))))))))
		(theorem F ovOpen ((Q R C B class) (u l set) (bound d set)) #"pr u l e. yl_rows Q R C B -> E. d pr (pr u l) d e. yl_rowsAt Q R C B"
			(named (wits `((w1 ,(vars 2))) (uses '(d1 y) '(Lsyl (bi1i (!! rwPairAt d1 y)) (Lsyl ylMem (iand anr anl)))
				(put-as 'd V `(Lsyl (!! ylMemR y) (iand (mEqTrd ,(fst (at 3 2)) ,(cong2 (at 3 1) (sym 'anr))) ,(snd (at 3 2)))))))))
		(theorem F ovOne ((Q R C B class) (e set)) #"yl_eventOf Q mz e -> pr (pr e mz) mz e. yl_rows Q R C B"
			(named (wits `((w1 ,nil-set)) (is-in `(Lsyl yl_rowsCall2 (iand ,(is-in '(La1i yl_rowsNil2) (cong2 (sym 'anr) (sym 'anr))) anl)) (cong2 '(Lsyl xEq2 anr) 'anr)))))
		(theorem F ovHist ((v r s l m set)) (str (hist "v" "r" "s") " /\\ " (hist "v" "l" "m") " -> (s = r /\\ m = l) \\/ (s = pr v r /\\ m = pr v l)")
			(named (split 'anl
				(split (snd (up 1)) `(orld (iand ,(snd (at 2 1)) ,(snd 'anr))) `(sylc absurd ,(fst 'anr) ,(fst (at 2 1))))
				(split (snd (up 1)) `(sylc absurd ,(fst (at 2 1)) ,(fst 'anr)) `(orrd (iand ,(snd (at 2 1)) ,(snd 'anr)))))))
		(theorem F ovMore ((Q1 R1 C1 B1 Q R C B class) (e u l x v m y set))
			(str "(pr (pr (pr e u) l) x e. " A3 " /\\ pr e (pr x v) e. " CO ") /\\ (m = pr v l /\\ y = pr v x) -> pr (pr (pr e u) m) y e. " A3)
			`(sylc xElL ,(cong2 (cong2 same (sym (fst 'anr))) (sym (snd 'anr))) (Lsyl (yl_rowsMore ,V) anl)))

		# An event outside that both have
		(theorem F ovAboveJ ((Q1 R1 C1 B1 Q R C B O S class) (e u r l v s m set) (h2 #"yl_ownEvents Q R O S"))
			(str "(yl_path C1 e s /\\ ovSinceJ " A3 " " D2 " e u l r) /\\ (yl_low O S v /\\ (" (hist "v" "r" "s") " /\\ " (hist "v" "l" "m") ")) -> ovSinceJ " A3 " " D2 " e u m s")
			(named (split `(Lsyl ovHist ,(snd (snd 'Lid)))
				`(mpbird ,(since-j same same (snd 'anr) (fst 'anr)) ,(snd (fst (up 1))))
				(note `(Lsyl ovPathIn (iand ,(fst (fst (up 1))) ,(fst 'anr)))
					(note (none-of own2 (fst (snd (up 2))))
						(uses '(x) (snd (fst (up 3))) (put-as 'x1 (vars 2)
							`(iand
								(Lsyl ovMore (iand (iand ,(fst (at 5 4)) ,(in-or 'orld `(Lsyl ovViaI (iand (iand ,(fst (at 5 2)) ,(snd (at 5 4))) (iand ,(at 5 3) ,(snd (at 5 2)))))))
									(iand ,(snd (at 5 1)) anr)))
								,(is-in `(Lsyl yl_rowsKeeps2 (iand ,(snd (at 5 4)) ,(at 5 3))) (cong2 (sym (fst (at 5 1))) (sym 'anr)))))))))))
		# An event of the library below, after the call d
		(theorem F ovRunsL ((Q1 R1 C1 B1 Q R C B class) (e u p l k v m n d set))
			(str "((yl_path C1 e p /\\ ylTop p d) /\\ yl_path C d n) /\\ (ovSinceL " A3 " " D3 " e u l p k /\\ (" (hist "v" "l" "m") " /\\ " (hist "v" "k" "n") ")) -> ovSinceL " A3 " " D3 " e u m p n")
			(named (split `(Lsyl ovHist ,(snd (snd 'Lid)))
				`(mpbird ,(since-l same same (fst 'anr) same (snd 'anr)) ,(fst (snd (up 1))))
				(note `(Lsyl ovPathIn (iand ,(snd (fst (up 1))) ,(snd 'anr)))
					(uses '(t) (snd (fst (fst (up 2)))) (uses '(x) (fst (snd (up 3))) (put-as 'x1 (vars 2)
						`(iand
							(Lsyl ovMore (iand (iand ,(fst (at 5 4)) ,(in-or 'orrd `(Lsyl ovBelowI (iand (iand ,(fst (fst (fst (up 5)))) ,(at 5 3)) (iand ,(snd (at 5 4)) ,(snd (at 5 2)))))))
								(iand ,(fst (at 5 1)) anr)))
							,(is-in `(Lsyl (yl_rowsMore ,V) (iand ,(is-in (snd (at 5 4)) `(Lsyl xEq1 (Lsyl xEq1 ,(at 5 3)))) ,(snd (at 5 2))))
								(cong2 (cong2 (sym (at 5 3)) (sym 'anr)) (sym (snd (at 5 1)))))))))))))
		# and its answer f
		(theorem F ovGivesJ ((Q1 R1 C1 B1 Q R C B class) (e u p m n d f q set))
			(str "((yl_eventOf mz R f /\\ pr d (pr n f) e. B) /\\ (ylTop p d /\\ q = pr f p)) /\\ ovSinceL " A3 " " D3 " e u m p n -> ovSinceJ " A3 " " D2 " e u m q")
			(named (uses '(t) (fst (snd 'anl)) (uses '(x) (snd (up 1)) (ex '(x)
				`(iand ,(fst 'anr) ,(is-in `(Lsyl (ovInC ,(vars 3) ,nil-set) (Lsyl (yl_rowsAnswer ,V) (iand ,(is-in (snd 'anr) `(Lsyl xEq1 (Lsyl xEq1 ,(at 2 1)))) ,(fst (fst (up 2))))))
					`(Lsyl xEq1 (mEqTrd (Lsyl xEq2 ,(sym (at 2 1))) ,(sym (snd (snd (fst (up 2))))))))))))))

		(theorem F ovAnswer ((Q1 R1 C1 B1 Q R C B O S class) (e u m s g set) (h1 #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)"))
			(str "((yl_path C1 e s /\\ pr e (pr s g) e. B1) /\\ yl_eventOf mz R1 g) /\\ ovSinceJ " A3 " " D2 " e u m s -> pr (pr g (pr e u)) m e. " K3)
			(named (uses '(x) 'anr `(Lsyl (ovInC ,(vars 3) ,nil-set) (Lsyl (yl_rowsAnswer ,V) (iand ,(fst 'anr) (iand ,(snd (fst (up 1)))
				(Lsyl ovViaI (iand (iand ,(fst (fst (fst (up 1)))) ,(snd 'anr))
					(iand ,`(inotda (sylc absurd (Lmpd (Lsyl ylEvAns ,(snd (fst (up 2)))) (Lsyl (!! ylEventsAt f0) ,own1)) (Lsyl ylLowL anr))) ,(snd (fst (fst (up 1))))))))))))))
		(theorem F ovNextI ((Q1 R1 C1 B1 Q R C B O S class) (e u s m set) (h1 #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)"))
			(str "((yl_eventOf Q1 mz e /\\ yl_split Q1 R1) /\\ yl_rowsFor Q1 R1 C1 B1) /\\ (yl_path C1 e s -> ovSinceJ " A3 " " D2 " e u m s) -> ylNext R1 " K1 " " K3 " " Jr " e u s m")
			(named `(iand
				(exp ,(note `(Lsyl ovCalled (iand ,(fst 'anl) anr))
					`(Lsyl ovJI (iand (iand ,(fst (fst (fst (up 2)))) anr) (Lmpd anr ,(snd (up 2)))))))
				(!! iald g1 (exp ,(note `(Lsyl ovAnswered (iand ,(fst 'anl) anr))
					`(Lsyl (ovAnswer h1) (iand (iand anr ,(fst (at 2 1))) (Lmpd ,(fst 'anr) ,(snd (up 2)))))))))))

		# What `layer` asks for
		(define one-more (str "(pr (pr e u) (pr (pr p l) k) e. " Lr " /\\ (yl_low O S v /\\ (" (hist "v" "l" "m") " /\\ " (hist "v" "k" "n") ")))"))
		(theorem F ovStartJ ((Q1 R1 C1 B1 Q R C B class) (e u l set)) (str "pr u l e. " K3 " /\\ yl_eventOf Q1 mz e -> pr (pr e u) (pr mz l) e. " Jr)
			(named (wits `((w1 ,nil-set)) (is-in
				`(Lsyl ovJI (iand (iand ,(snd 'anl) (Lsyl ovPathNil anr))
					,(uses '(d) `(Lsyl (!! ovOpen d) ,(fst 'anl)) (put-as 'x nil-set
						`(iand ,(is-in `(Lsyl (yl_rowsCall ,V) (iand ,(at 3 2) ,(snd (up 3)))) (cong2 same (sym 'anr))) ,(is-in '(La1i yl_rowsNil2) (cong2 (sym (at 3 1)) (sym 'anr))))))))
				(cong2 same '(Lsyl xEq1 anr))))))
		(theorem F ovAskL ((Q1 R1 C1 B1 Q R C B class) (e u r l d p set))
			(str "((pr (pr e u) (pr r l) e. " Jr " /\\ yl_eventOf Q mz d) /\\ p = pr d r) /\\ yl_path C1 e p -> pr (pr e u) (pr (pr p l) mz) e. " Lr)
			(named (wits `((w1 ,nil-set)) (note `(Lsyl ovJE ,(fst (fst (fst (up 1))))) (is-in
				`(Lsyl ovLI (iand (iand ,(fst (fst 'anr)) ,(snd (up 2)))
					,(uses '(x) (snd 'anr) (uses '(d1) `(Lsyl (!! ovOpen d1) ,(snd 'anr)) (ex '(x)
						`(iand ,(fst (at 4 3)) ,(is-in `(Lsyl (yl_rowsCall ,V) (iand anr ,(snd (fst (fst (up 4)))))) (cong2 `(Lsyl xEq1 ,(sym (snd (fst (up 4))))) (sym (at 4 1))))))))))
				(cong2 same `(Lsyl xEq2 ,(at 2 1))))))))
		(theorem F ovRunL ((Q1 R1 C1 B1 Q R C B O S class) (e u l k v m n p d set))
			(str one-more " /\\ (ylTop p d /\\ yl_path C d n) -> pr (pr e u) (pr (pr p m) n) e. " Lr)
			(named (note `(Lsyl ovLE ,(fst 'anl)) `(Lsyl ovLI (iand ,(fst 'anr) (Lsyl ovRunsL (iand
				(iand (iand ,(snd (fst 'anr)) ,(fst (snd (up 1)))) ,(snd (snd (up 1)))) (iand ,(snd 'anr) ,(snd (snd (fst (up 1))))))))))))
		(theorem F ovTells ((Q1 R1 C1 B1 Q R C B O S class) (h1 #"yl_ownEvents Q1 R1 (yl_or Q O) (yl_or R S)") (h2 #"yl_ownEvents Q R O S")
				(s1 #"yl_split Q1 R1") (r1 #"yl_rowsFor Q1 R1 C1 B1") (s2 #"yl_split Q R") (r2 #"yl_rowsFor Q R C B"))
			(str "ylTells Q1 R1 Q R O S ylEvery " K1 " " D2 " " K3 " " Jr " " Lr)
			(named (let
				((all (λ (names p) (foldr (λ (x p) `(!! ax_gen ,x ,p)) p names)))
					(g1 (λ (ev) `(iand (iand ,ev (La1i s1)) (La1i r1)))) (g2 (λ (ev) `(iand (iand ,ev (La1i s2)) (La1i r2))))
					(ev-j (fst (fst `(Lsyl ovJE ,(fst 'anl))))) (ev-l (fst (fst `(Lsyl ovLE ,(fst 'anl))))))
				`(iani ,(all '(e u l) '(iand (iand (La1i yl_rowsNil2) (Lsyl ovOne anr)) ovStartJ))
					(iani ,(all '(d) '(iand (La1i yl_rowsNil2) ovOne))
					(iani ,(all '(e u r l v s m) `(Lsyl (ovNextI h1) (iand ,(g1 ev-j)
						(exp (Lsyl (ovAboveJ h2) (iand (iand anr ,(snd `(Lsyl ovJE ,(fst (fst 'anl))))) (iand ,(snd (fst 'anl)) ,(snd 'anl))))))))
					(iani ,(all '(e u r l d p) `(Lsyl ovAskL (iand (iand anl ,(fst 'anr)) (Lsyl ovCalled (iand ,(g1 ev-j) ,(snd 'anr))))))
					(iani ,(all '(e u l k v m n p d) `(Lsyl ovRunL (iand anl (iand ,(fst (fst 'anr)) (Lsyl ovCalled (iand ,(g2 (snd (fst 'anr))) ,(snd 'anr)))))))
					(iani ,(all '(e u l k v m n p d x q) (note `(Lsyl ovAnswered (iand ,(g2 (snd (fst (fst 'anr)))) ,(snd 'anr)))
						`(Lsyl (ovNextI h1) (iand ,(g1 `(Lsyl ,ev-l anl)) ,(list 'exp (list 'Lsyl `(Lsyl ovGivesJ (iand
							(iand (iand ,(fst (snd (snd 'anl))) ,(snd 'anr)) (iand ,(fst (fst (fst (snd 'anl)))) ,(snd (fst (snd 'anl)))))
							,(snd `(Lsyl ovLE (Lsyl ovRunL (iand ,(fst 'anl) (iand ,(fst (fst (fst (snd 'anl)))) ,(fst 'anr)))))))) 'anl))))))
					(iani ,(all '(e u r l k) `(iani
							,(uses '(x) (snd 'ovJE) `(Lsyl (ovInC ,(vars 2) ,V) ,(fst 'anr)))
							,(uses '(x) (snd 'ovLE) `(Lsyl (ovInC ,(vars 2) ,V) ,(fst 'anr)))))
						,(all '(e r d c x p) '(La1i (ylEveryHas xSetS)))))))))))))
		(theorem F pub yl_linksRowsBelow ((P1 P2 P3 N1 X1 Q1 R1 C1 B1 N X Q R C B M Y O S class)
				(upper #"yl_linksRows (yl_or P1 (yl_private P3 N)) P2 N1 X1 Q1 R1 C1 B1 (yl_or N M) (yl_or X Y) (yl_or Q O) (yl_or R S)")
				(lower #"yl_linksRows (yl_or P1 P2) P3 N X Q R C B M Y O S")
				(split1 #"yl_split Q1 R1") (rows1 #"yl_rowsFor Q1 R1 C1 B1") (split2 #"yl_split Q R") (rows2 #"yl_rowsFor Q R C B"))
			#"yl_linksRows P1 (yl_or P2 P3) N1 X1 Q1 R1 (yl_overRows C1 Q R C B) (yl_viaRows B1 C1 Q R C B) M Y O S"
			`(ylLinksOver upper lower (ovTells ,(part 'upper 'anr 'anl) ,(part 'lower 'anr 'anl) split1 rows1 split2 rows2)))

		(theorem F pub yl_noTrapRowsBelow ((P1 P2 P3 N1 X1 Q1 R1 C1 B1 N X Q R C B M Y O S V W F E class) (bound c x e set)
				(upper #"yl_linksRows (yl_or P1 (yl_private P3 N)) P2 N1 X1 Q1 R1 C1 B1 (yl_or N M) (yl_or X Y) (yl_or Q O) (yl_or R S)")
				(lower #"yl_linksRows (yl_or P1 P2) P3 N X Q R C B M Y O S")
				(split1 #"yl_split Q1 R1") (rows1 #"yl_rowsFor Q1 R1 C1 B1") (split2 #"yl_split Q R") (rows2 #"yl_rowsFor Q R C B")
				(calls #"A. c A. x A. e (pr c (pr x e) e. Q -> e ec. W \/ e ec. E)")
				(noTrap1 #"yl_noTrap (yl_lo (yl_or P1 (yl_private P3 N)) P2 (yl_or N M)) (yl_loStep (yl_or P1 (yl_private P3 N)) P2 (yl_or N M) (yl_or X Y) (yl_or Q O) (yl_or R S)) P2 N1 Q1 R1 (yl_rows Q1 R1 C1 B1) V (yl_or F E)")
				(noTrap2 #"yl_noTrap (yl_lo (yl_or P1 P2) P3 M) (yl_loStep (yl_or P1 P2) P3 M Y O S) P3 N Q R (yl_rows Q R C B) W F"))
			#"yl_noTrap (yl_lo P1 (yl_or P2 P3) M) (yl_loStep P1 (yl_or P2 P3) M Y O S) (yl_or P2 P3) N1 Q1 R1 (yl_rows Q1 R1 (yl_overRows C1 Q R C B) (yl_viaRows B1 C1 Q R C B)) V F"
			(named (link-over 'upper 'lower (λ (given low whole)
				(whole 'ylDoesFor 'ylDoesOn `(ylNoTrapBy ,@given calls noTrap1 ,(low 'ylDoesFor 'ylDoesOn 'noTrap2)
					(ovTells ,(part 'upper 'anr 'anl) ,(part 'lower 'anr 'anl) split1 rows1 split2 rows2)))))))

		# Their premises. A row of the 2 libraries comes from a path d of the upper one
		(theorem F ovViaE ((D C1 Q R C B class) (f l e set) (bound d set)) (str "pr f (pr l e) e. yl_viaRows D C1 Q R C B -> E. d " VIA)
			(named (wits `((w1 ,(vars 3))) (uses '(f1 d1 l1 e1) '(Lsyl (bi1i (!! ovViaAt f1 d1 l1 e1)) (Lsyl ylMem (iand anr anl)))
				(let* ((p (λ (n) (inj V (vars 2) V (vars 2) (tr2 (at n 1) (fst (at n 2)))))) (q (λ (n) (inj V V V V (snd (p n))))) (in (λ (n) (snd (at n 2)))))
					(put-as 'd V `(iand (iand (mpbird (Lsyl ovPathCF (iand ,(fst (p 3)) anr)) ,(fst (fst (in 3)))) ,(is-in (snd (fst (in 3))) (sym (cong2 'anr (fst (q 3))))))
						(iand (mpbird (noteqd ,(event (snd (q 3)))) ,(fst (snd (in 3)))) ,(is-in (snd (snd (in 3))) (sym (cong2 (fst (p 3)) (cong2 'anr (snd (q 3)))))))))))))) 
		(theorem F ovBelowE ((C1 Q R C B class) (f l e set) (bound d g t k set)) (str "pr f (pr l e) e. yl_belowRows C1 Q R C B -> E. d E. g E. t E. k " BELOW)
			(named (wits `((w1 ,(vars 3))) (el '(Lsyl (bi1i (!! ovBelowAt f1 d1 l1 e1 g1 t1 k1)) (Lsyl ylMem (iand anr anl))) (el-ex '(f1 d1 l1 e1) (el-and (el-ex '(g1 t1 k1) (leaf
				(let* ((n 7) (p (inj V (vars 2) V (vars 2) (tr2 (at n 1) (at n 2)))) (q (inj V V V V (snd p))) (in (at n 3)))
						(put-as 'd V (put-as 'g V (put-as 't V (put-as 'k V
							`(iand (iand (mpbird (Lsyl ovPathCF (iand ,(fst p) ,(at n 4))) ,(fst (fst in))) (mEqTrd ,(at n 4) (mEqTrd ,(snd (fst in)) ,(sym (cong2 (at n 5) (at n 6))))))
								(iand ,(is-in (fst (snd in)) (sym (cong2 (cong2 (at n 4) (fst q)) (at n 7)))) ,(is-in (snd (snd in)) (sym (cong2 (at n 5) (cong2 (at n 7) (snd q))))))))))))))))))))

		(theorem F ovApartE ((C Q1 R1 class) (bound f d e set) (a b c set) (apart #"A. f A. d A. e (pr f (pr d e) e. C -> ~ yl_eventOf Q1 R1 e)")) #"pr a (pr b c) e. C -> ~ yl_eventOf Q1 R1 c"
			(named (wits `((f ,V) (d ,V) (e ,V)) `(mpbid (noteqd ,(event 'anr)) (Lmpd ,(is-in (up 3) (sym (cong2 (at 3 1) (cong2 (at 3 2) 'anr)))) (La1i (ax_mp apart ,(all-of '(f d e) 'Lid))))))))
		(theorem F ovRowB ((Q R C B class) (bound f d e set)) #"yl_rowsFor Q R C B -> pr f (pr d e) e. B -> yl_eventOf Q mz f /\ yl_eventOf mz R e" (named (snd (all-of '(f d e) 'Lid))))
		(define in-over `(Lsyl (bi1i (!! ylOrAt z9 x9 ,(vars 3))) Lid))
		(theorem F pub yl_rowsForBelow ((Q1 R1 C1 B1 Q R C B class) (bound f d e set) (rows1 #"yl_rowsFor Q1 R1 C1 B1") (apart #"A. f A. d A. e (pr f (pr d e) e. C -> ~ yl_eventOf Q1 R1 e)"))
			#"yl_rowsFor Q1 R1 (yl_overRows C1 Q R C B) (yl_viaRows B1 C1 Q R C B)"
			(named `(!! ax_gen f1 (!! ax_gen d1 (!! ax_gen e1 (iani
				,(el in-over (el-or
					(leaf (uses '(d2) '(Lsyl (!! ovViaE d2) anr) `(Lmpd ,(snd (snd 'anr)) (La1i (ax_mp rows1 (!! rxRowC f1 d2 e1))))))
					(leaf (uses '(d2 g2 t2 k2) '(Lsyl (!! ovBelowE d2 g2 t2 k2) anr) `(iand
						,(fst `(Lmpd ,(snd `(Lsyl ovPathIn ,(fst 'anr))) (La1i (ax_mp rows1 (!! rxRowC f1 t2 g2)))))
						(Lsyl (!! ovApartE f d e apart) ,(snd (snd 'anr))))))))
				,(uses '(d2) '(!! ovViaE d2) `(Lmpd ,(snd (snd 'anr)) (La1i (ax_mp rows1 (!! ovRowB f1 d2 e1)))))))))))

		# After the call f, D1 being the rows of the upper library, those of both leave open what the lower one does for a client whose
		# histories are the paths of f
		(def F local ovPaths ((C class) (f set) (dummy d set)) class #"{d | yl_path C f d}")
		(define DD "(yl_or C1 B1)")
		(define (img f) (str "(yl_img " D2 " (ovPaths " DD " " f "))"))
		(theorem F ovPathsAt ((C class) (f d set)) #"d ec. ovPaths C f <-> yl_path C f d" (named '(!! mBeta x (Lsyl ovPathC (bi2i mSetEq)))))
		(theorem F ovPathsE ((C class) (f e h set)) #"pr e h e. ovPaths C f -> yl_path C f h /\ pr f (pr h e) e. C"
			(named (wits `((w1 ,(vars 2))) '(Lsyl ovPathIn (iand (Lsyl (bi1i ovPathsAt) (Lsyl ylMem (iand anr anl))) anr)))))
		(theorem F ovPathMono ((A B class) (f d set)) #"yl_path A f d -> yl_path (yl_or A B) f d"
			(named `(!! iald x1 (!! iald r1 (!! iald z1 (exp ,(in-or 'orld '(Lmpd anr (Lsyl (!! ovPathE x1 r1 z1) anl)))))))))
		(theorem F ovImgI ((D K X class) (f u set) (hX #"xSet X")) #"yl_path D f u /\ pr u X e. K -> X e. yl_img K (ovPaths D f)"
			(named (wits '((z1 hX)) `(Lsyl (!! ylMemR z1) (iand anr (Lsyl (bi2i (!! ylImgAt u1)) ,(put-as 'u1 V
				`(iand (Lsyl (bi2i ovPathsAt) ,(path-as (sym 'anr) (fst (up 2)))) ,(is-in (snd (up 2)) (cong2 (sym 'anr) (sym (at 2 1)))))))))))) 
		(theorem F ovViaImg ((C1 B1 Q R C B class) (f d l e set)) (str "((yl_path C1 f d /\\ pr d l e. " D2 ") /\\ ~ yl_eventOf Q R e) /\\ pr f (pr d e) e. " DD " -> pr e l e. " (img "f"))
			(named (wits `((u1 ,(vars 2))) `(Lsyl (ovImgI ,(vars 2)) (iand
				(Lsyl ovPathOn (iand (iand (Lsyl ovPathMono ,(fst (fst (fst (up 1))))) ,(snd (up 1))) anr))
				,(is-in `(Lsyl yl_rowsKeeps2 (iand ,(snd (fst (fst (up 1)))) ,(snd (fst (up 1))))) `(Lsyl xEq1 ,(sym 'anr))))))))
		(theorem F ovBelowImg ((C1 B1 Q R C B class) (f d l e g t k set)) (str BELOW " -> pr e l e. " (img "f"))
			(named (wits `((l1 ,(vars 2))) `(sylc xElL anr (Lsyl (ovImgI ,V) (iand (Lsyl ovPathMono ,(fst (fst (up 1))))
				,(is-in `(Lsyl (ovInC ,(vars 2) ,(vars 2)) ,(is-in `(Lsyl (yl_rowsMore ,V) (iand ,(is-in (fst (snd (up 1))) `(Lsyl xEq1 (Lsyl xEq1 ,(snd (fst (up 1)))))) ,(snd (snd (up 1))))) `(Lsyl xEq1 (Lsyl xEq2 ,(sym 'anr)))))
					`(Lsyl xEq1 ,(sym (snd (fst (up 1))))))))))))
		(theorem F ovRowImg ((C1 B1 Q R C B class) (f l e set)) (str "pr f (pr l e) e. yl_or " CO " " BO " -> pr e l e. " (img "f"))
			(named (let ((via (λ (side) (uses '(d2) '(Lsyl (!! ovViaE d2) anr) `(Lsyl ovViaImg (iand (iand ,(fst 'anr) ,(fst (snd 'anr))) ,(in-or side (snd (snd 'anr)))))))))
				(split in-over
					(split `(Lsyl (bi1i (!! ylOrAt z9 x9 ,(vars 3))) anr) (via 'orld) (uses '(d2 g2 t2 k2) '(Lsyl (!! ovBelowE d2 g2 t2 k2) anr) '(Lsyl ovBelowImg anr)))
					(via 'orrd)))))
		(theorem F ovFixE ((C A R class) (bound f d e g set)) #"yl_fixed C A R -> pr f (pr d e) e. C /\ pr f (pr d g) e. C -> pr e g e. A \/ (yl_eventOf mz R e /\ yl_eventOf mz R g)" (named (all-of '(f d e g) 'Lid)))
		(theorem F ovTurnE ((C Q R class) (bound f d e n t set)) #"yl_rowsTurns C Q R -> pr f (pr d e) e. C -> (yl_eventOf mz R e <-> E. n E. t (d = pr n t /\ yl_eventOf Q mz n))" (named (all-of '(f d e) 'Lid)))
		(theorem F ovOnceE ((T A class) (bound h e f set)) #"yl_once T A -> pr e h e. T /\ pr f h e. T -> pr e f e. A" (named (all-of '(h e f) 'Lid)))
		(theorem F ovGiven ((D Q R C B A class) (bound f set))
			#"((yl_fixed D A R /\ yl_rowsTurns D Q R) /\ (yl_split Q R /\ yl_exact Q R A)) /\ (yl_rowsFor Q R C B /\ yl_fixed (yl_or C B) A mz) -> rxGiven (ovPaths D f) Q R C B A"
			(named `(iand (iand (iand (iand
					(!! iald h1 (!! iald e1 (!! iald g1 (exp (Lmpd (iand ,(snd `(Lsyl ovPathsE ,(fst 'anr))) ,(snd `(Lsyl ovPathsE ,(snd 'anr)))) (Lsyl (!! ovFixE f h1 e1 g1) ,(fst (fst (fst (up 1))))))))))
					(!! iald g1 (!! iald u1 (exp (Lmpd ,(snd '(Lsyl ovPathsE anr)) (Lsyl (!! ovTurnE f u1 g1 n1 t1) ,(snd (fst (fst (up 1))))))))))
				,(snd 'anl)) anr) (La1i (!! ax_gen e1 (!! ax_gen h1 (Lsyl (bi2i ovPathsAt) (Lsyl anl ovPathsE))))))))
		(theorem F pub yl_fixedBelow ((C1 B1 Q R C B A class) (fixed1 #"yl_fixed (yl_or C1 B1) A R") (turns #"yl_rowsTurns (yl_or C1 B1) Q R")
				(split #"yl_split Q R") (exact #"yl_exact Q R A") (rows #"yl_rowsFor Q R C B") (fixed #"yl_fixed (yl_or C B) A mz"))
			#"yl_fixed (yl_or (yl_overRows C1 Q R C B) (yl_viaRows B1 C1 Q R C B)) A mz"
			(named `(!! ax_gen f1 (!! ax_gen d1 (!! ax_gen e1 (!! ax_gen g1 (Lsyl orl (Lsyl
				(ax_mp (ax_mp (ax_mp (iani (iani (iani fixed1 turns) (iani split exact)) (iani rows fixed)) (!! ovGiven f1)) rxImg) (!! ovOnceE d1 e1 g1))
				(iand (Lsyl ovRowImg anl) (Lsyl ovRowImg anr))))))))))
))
