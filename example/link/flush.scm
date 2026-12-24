(define-library (example link flush)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands clash)
		(prefix (only (model yair link exact) F) model/yair/link/exact:)
		(prefix (only (logic seq core) F) logic/seq/core:))
	(export F)
	(begin
		(define F (unit "example/link/flush"))
		(import-unit F model/yair/link/exact:F)
		(import-unit F logic/seq/core:F)
		(define (str . xs) (foldr string-append "" xs))
		(define Z '(xSetN pZeroNat))
		(define eq '(bi2i mSetEq))
		(define (sym p) `(opsSym ,p))
		(define TAG (num 18))
		(define WRITE (pS (num 1) V V V))
		(define CALL (pS TAG Z V))
		(define (done b) (pS TAG (num 1) (num b) V))
		(define (w-eq l r) (cong2 same (cong2 same (cong2 l r))))
		(def F fl_call ((S class)) class #"pr (Tb0 (Tb1 u4)) (pr mz S)")
		(def F fl_done ((B S class)) class #"pr (Tb0 (Tb1 u4)) (pr u1 (pr B S))")
		(def F fl_octets ((S class) (dummy n set)) wff #"E. n (bytes_seq S n /\ paLT n u8000000000000000)")
		(def F fl_stuck ((R class)) wff #"R = mz \/ linux_amd64_error R")
		(def F fl_step ((F class) (dummy v w d l r o set)) class
			#"relationClass v w (E. d E. l E. r E. o (v = pr d l /\ ((~ l = mz /\ ~ fl_stuck r) /\ (o = seq_drop l r /\ w = pr (pr (linux_amd64_writeEvent F l r) d) o))))")
		(def F fl_left ((F S D L class) (dummy z y set)) wff #"E. z E. y ((z = pr mz S /\ y = pr D L) /\ io_chain z (fl_step F) y)")
		(def F fl_C ((F class) (dummy w s d l r set)) class
			#"{w | E. s E. d E. l E. r ( w = pr (fl_call s) (pr d (linux_amd64_writeEvent F l r)) /\ (fl_octets s /\ (fl_left F s d l /\ ~ l = mz)))}")
		(def F fl_B ((F class) (dummy w s d l r q set)) class
			#"{w | E. s E. d ( w = pr (fl_call s) (pr d (fl_done u1 mz)) /\ (fl_octets s /\ fl_left F s d mz) \/ E. q E. l E. r (w = pr (fl_call s) (pr d (fl_done mz l)) /\ ((fl_octets s /\ fl_octets l) /\ (d = pr (linux_amd64_writeEvent F l r) q /\ (fl_left F s q l /\ (~ l = mz /\ fl_stuck r))))))}")
		(def F fl_events ((Q R class) (dummy e s l set)) wff
			#"A. e (yl_eventOf Q mz e <-> E. s (fl_octets s /\ e = fl_call s)) /\ A. e (yl_eventOf mz R e <-> e = fl_done u1 mz \/ E. l (fl_octets l /\ e = fl_done mz l))")
		(theorem F flOctC ((A B class)) #"A = B -> (fl_octets A <-> fl_octets B)" (proof (by congr)))
		(theorem F flLeftC ((D L V W class) (f s set)) #"D = V /\ L = W -> (fl_left f s D L <-> fl_left f s V W)" (proof (by congr)))
		(theorem F flStuckC ((R V class)) #"R = V -> (fl_stuck R <-> fl_stuck V)" (proof (by congr)))
		(theorem F flDropC ((L R V W class)) #"L = V /\ R = W -> seq_drop L R = seq_drop V W" (proof (by congr)))
		(define (zero p) `(noteqd (Lsyl Teqeq1 ,p)))

		(theorem F flStepAt ((f v w set) (bound d l r o set))
			#"iterEdge v w (fl_step f) <-> E. d E. l E. r E. o (v = pr d l /\ ((~ l = mz /\ ~ fl_stuck r) /\ (o = seq_drop l r /\ w = pr (pr (linux_amd64_writeEvent f l r) d) o)))"
			`(!! relationAt a b (exp (!! exeqd d (!! exeqd l (!! exeqd r (!! exeqd o (aneqd (Lsyl Teqeq1 (Lsyl ,eq anl)) (aneq2d (aneq2d (Lsyl Teqeq1 (Lsyl ,eq anr))))))))))))
		(theorem F flMore ((f s q m r d o set))
			#"(fl_left f s q m /\ (~ m = mz /\ ~ fl_stuck r)) /\ (d = pr (linux_amd64_writeEvent f m r) q /\ o = seq_drop m r) -> fl_left f s d o"
			(named (uses '(z1 y1) (fst 'anl) (put-as 'z V (put-as 'y (vars 2)
				`(iand (iand (mEqTrd ,(at 3 2) ,(fst (fst (at 3 1)))) anr)
					(Lsyl ioRS (iand (mpbird (Lsyl ylChainL (Lsyl (bi1i mSetEq) ,(at 3 2))) ,(snd (at 3 1)))
						(Lsyl (bi2i (!! flStepAt d1 l1 r1 o1)) ,(put-as 'd1 V (put-as 'l1 V (put-as 'r1 V (put-as 'o1 V
							`(iand (mEqTrd ,(snd (fst (at 7 1))) ,(sym (cong2 (at 7 4) (at 7 5)))) (iand
								(iand (mpbird ,(zero (at 7 5)) ,(fst (snd (fst (up 7))))) (mpbird (noteqd (Lsyl flStuckC ,(at 7 6))) ,(snd (snd (fst (up 7))))))
								(iand (mEqTrd ,(at 7 7) (mEqTrd ,(snd (snd (up 7))) ,(sym `(Lsyl flDropC (iand ,(at 7 5) ,(at 7 6))))))
									(mEqTrd ,(at 7 3) ,(cong2 `(mEqTrd ,(fst (snd (up 7))) ,(sym (cong2 (w-eq (at 7 5) (at 7 6)) (at 7 4)))) (sym (at 7 7))))))))))))))))))))
		(theorem F pub fl_start ((f s set)) #"fl_left f s mz s"
			(named `(ax_mp tru ,(put-as 'z (pS Z V) (put-as 'y (pS Z V) `(iand (iand ,(at 2 1) anr) (Lsyl ioR0 ,(to 'anr (at 2 1)))))))))
		# How D and L came about: the last write has what was left before it, and the count
		(theorem F flLast ((f s d l set) (bound q m r set))
			#"fl_left f s d l -> d = mz /\ l = s \/ E. q E. m E. r ((d = pr (linux_amd64_writeEvent f m r) q /\ l = seq_drop m r) /\ (fl_left f s q m /\ (~ m = mz /\ ~ fl_stuck r)))"
			(named (uses '(z1 y1) 'Lid (split-ex `(Lsyl (!! ioInv v1) ,(snd 'anr))
				(let ((e (inj V V Z V (tr2 (snd (fst (at 2 1))) `(mEqTrd anr ,(fst (fst (at 2 1)))))))) `(orld (iand ,(fst e) ,(snd e))))
				'(v1)
				(uses '(d1 l1 r1 o1) `(Lsyl (bi1i (!! flStepAt d1 l1 r1 o1)) ,(snd 'anr))
					`(orrd ,(put-as 'q V (put-as 'm V (put-as 'r V
						(let ((e (inj V V (list 'xSetP WRITE V) V (tr2 (snd (fst (at 6 1))) (snd (snd (snd (at 6 3))))))))
							`(iand (iand (mEqTrd ,(fst e) ,(sym (cong2 (w-eq (at 6 5) (at 6 6)) (at 6 4))))
									(mEqTrd ,(snd e) (mEqTrd ,(fst (snd (snd (at 6 3)))) ,(sym `(Lsyl flDropC (iand ,(at 6 5) ,(at 6 6)))))))
								(iand
									,(put-as 'z V (put-as 'y V `(iand (iand (mEqTrd ,(at 8 7) ,(fst (fst (at 8 1)))) (mEqTrd anr (mEqTrd ,(fst (at 8 3)) ,(sym (cong2 (at 8 4) (at 8 5))))))
										(mpbird (Lsyl ylChainL (Lsyl (bi1i mSetEq) ,(at 8 7))) (mpbird (Lsyl ioRC (Lsyl (bi1i mSetEq) anr)) ,(fst (at 8 2)))))))
									(iand (mpbird ,(zero (at 6 5)) ,(fst (fst (snd (at 6 3))))) (mpbird (noteqd (Lsyl flStuckC ,(at 6 6))) ,(snd (fst (snd (at 6 3))))))))))))))))))
		(define (w-inj p) (let ((e (inj (num 1) (vars 3) (num 1) (vars 3) (fst (inj WRITE V WRITE V p))))) (snd (inj V (vars 2) V (vars 2) (snd e)))))
		(define w-left (λ (p) (fst (inj V V V V (w-inj p)))))
		(define w-right (λ (p) (snd (inj V V V V (w-inj p)))))
		(theorem F flSame ((f s d l k set)) #"fl_left f s d l /\ fl_left f s d k -> l = k"
			(named (el '(Lsyl (!! flLast p1 m1 r1) anl) (el-or
				(leaf (split-ex `(Lsyl (!! flLast p2 m2 r2) ,(snd (up 1))) (to (snd (at 2 1)) (snd 'anr))
					'(p2 m2 r2) `(sylc absurd (La1i (xPairNe ,WRITE)) ,(tr2 (fst (fst 'anr)) (fst (at 2 1))))))
				(el-ex '(p1 m1 r1) (leaf (split-ex `(Lsyl (!! flLast p2 m2 r2) ,(snd (up 1)))
					`(sylc absurd (La1i (xPairNe ,WRITE)) ,(tr2 (fst (fst (at 2 1))) (fst 'anr)))
					'(p2 m2 r2) (let ((e (tr2 (fst (fst (at 2 1))) (fst (fst 'anr)))))
						`(mEqTrd ,(snd (fst (at 2 1))) (mEqTrd (Lsyl flDropC (iand ,(w-left e) ,(w-right e))) ,(sym (snd (fst 'anr)))))))))))))
		# the same where nothing is left
		(theorem F flLeftNil ((f s d l set)) #"fl_left f s d l /\ fl_left f s d mz -> l = mz"
			(named (wits `((k1 ,Z)) `(mEqTrd (Lsyl flSame (iand ,(fst (up 1)) (mpbird (Lsyl flLeftC (iand ,same anr)) ,(snd (up 1))))) anr))))
		(theorem F flEnd ((f s d l q m r set) (Q wff)) #"(fl_left f s d l /\ d = pr (linux_amd64_writeEvent f m r) q) /\ fl_stuck r -> Q"
			(named (split-ex `(Lsyl (!! flLast p1 m1 r1) ,(fst 'anl))
				`(sylc absurd (La1i (xPairNe ,WRITE)) ,(tr2 (snd (fst (up 1))) (fst 'anr)))
				'(p1 m1 r1) `(sylc absurd ,(snd (snd (snd 'anr))) (mpbird (Lsyl flStuckC ,(w-right (tr2 (fst (fst 'anr)) (snd (fst (up 1)))))) ,(snd (up 1)))))))

		(theorem F flEndNil ((f s d q m r set) (Q wff)) #"(fl_left f s d mz /\ d = pr (linux_amd64_writeEvent f m r) q) /\ fl_stuck r -> Q"
			(named (wits `((k1 ,Z)) `(Lsyl flEnd (iand (iand (mpbird (Lsyl flLeftC (iand ,same anr)) ,(fst (fst (up 1)))) ,(snd (fst (up 1)))) ,(snd (up 1)))))))
		# What is next after the call G and the events D since then
		(define NC "E. l E. r (e = linux_amd64_writeEvent f l r /\\ (fl_left f s d l /\\ ~ l = mz))")
		(define N1 "(e = fl_done u1 mz /\\ fl_left f s d mz)")
		(define N0 "E. q E. l E. r (e = fl_done mz l /\\ (d = pr (linux_amd64_writeEvent f l r) q /\\ (fl_left f s q l /\\ (~ l = mz /\\ fl_stuck r))))")
		(theorem F flCAt ((f w set) (bound s d l r set)) #"w ec. fl_C f <-> E. s E. d E. l E. r ( w = pr (fl_call s) (pr d (linux_amd64_writeEvent f l r)) /\ (fl_octets s /\ (fl_left f s d l /\ ~ l = mz)))"
			`(!! mBeta x (!! exeqd s (!! exeqd d (!! exeqd l (!! exeqd r (aneq1d (Lsyl Teqeq1 ,eq))))))))
		(theorem F flBAt ((f w set) (bound s d q l r set)) #"w ec. fl_B f <-> E. s E. d ( w = pr (fl_call s) (pr d (fl_done u1 mz)) /\ (fl_octets s /\ fl_left f s d mz) \/ E. q E. l E. r (w = pr (fl_call s) (pr d (fl_done mz l)) /\ ((fl_octets s /\ fl_octets l) /\ (d = pr (linux_amd64_writeEvent f l r) q /\ (fl_left f s q l /\ (~ l = mz /\ fl_stuck r))))))"
			`(!! mBeta x (!! exeqd s (!! exeqd d (oreqd (aneq1d (Lsyl Teqeq1 ,eq)) (!! exeqd q (!! exeqd l (!! exeqd r (aneq1d (Lsyl Teqeq1 ,eq))))))))))
		(theorem F flLeft3 ((S D L T U W class) (f set)) #"S = T /\ (D = U /\ L = W) -> (fl_left f S D L <-> fl_left f T U W)" (proof (by congr)))
		# G is the call for s, and what E is then
		(def F local flNx ((f s d e set) (dummy l r q set)) wff (str NC " \\/ (" N1 " \\/ " N0 ")"))
		# after N hypotheses: the parts of the row HYP, whose event has the set A
		(define (row n hyp a) (let ((e (inj V (vars 2) CALL (pS V a) (tr2 (at n 1) (fst hyp))))) (cons (fst e) (inj V V V a (snd e)))))
		(define (is-call n g) `(mEqTrd ,g ,(sym (cong2 same (cong2 same (at n n))))))
		(theorem F flNext ((f g d e set) (bound s set)) #"pr g (pr d e) e. yl_or (fl_C f) (fl_B f) -> E. s (g = fl_call s /\ flNx f s d e)"
			(named (wits `((w1 ,(vars 3)))
				(split `(Lsyl (bi1i (!! ylOrAt z x ,(vars 3))) anl)
					(uses '(s1 d1 l1 r1) `(Lsyl (bi1i (!! flCAt s1 d1 l1 r1)) (Lsyl ylMem (iand ,(at 2 1) anr)))
						(put-as 's V (let ((r4 (row 4 (at 4 3) WRITE))) `(iand ,(is-call 4 (car r4)) (orld ,(put-as 'l V (put-as 'r V
							(let ((r6 (row 6 (at 6 3) WRITE)))
								`(iand (mEqTrd ,(snd (cdr r6)) ,(sym (w-eq (at 6 5) (at 6 6)))) (iand
									(mpbird (Lsyl flLeft3 ,(iands (at 6 4) (fst (cdr r6)) (at 6 5))) ,(fst (snd (snd (at 6 3)))))
									(mpbird ,(zero (at 6 5)) ,(snd (snd (snd (at 6 3)))))))))))))))
					(el `(Lsyl (bi1i (!! flBAt s1 d1 p1 l1 r1)) (Lsyl ylMem (iand ,(at 2 1) anr))) (el-ex '(s1 d1) (el-or
						(leaf (put-as 's V (let ((r4 (row 4 (at 4 3) (pS TAG (num 1) (num 1) Z)))) `(iand ,(is-call 4 (car r4)) (orrd (orld (iand ,(snd (cdr r4))
							(mpbird (Lsyl flLeft3 ,(iands (at 4 4) (fst (cdr r4)) same)) ,(snd (snd (at 4 3)))))))))))
						(el-ex '(p1 l1 r1) (leaf
							(put-as 's V (let ((r4 (row 4 (at 4 3) (done 0)))) `(iand ,(is-call 4 (car r4)) (orrd (orrd ,(put-as 'q V (put-as 'l V (put-as 'r V
								(let ((r7 (row 7 (at 7 3) (done 0))) (more (snd (snd (at 7 3)))))
									`(iand (mEqTrd ,(snd (cdr r7)) ,(sym (cong2 same (cong2 same (cong2 same (at 7 6)))))) (iand
										(mEqTrd ,(fst (cdr r7)) (mEqTrd ,(fst more) ,(sym (cong2 (w-eq (at 7 6) (at 7 7)) (at 7 5))))) (iand
										(mpbird (Lsyl flLeft3 ,(iands (at 7 4) (at 7 5) (at 7 6))) ,(fst (snd more)))
										(iand (mpbird ,(zero (at 7 6)) ,(fst (snd (snd more)))) (mpbird (Lsyl flStuckC ,(at 7 7)) ,(snd (snd (snd more))))))))))))))))))))))))))

		(theorem F flAlikeSame ((e g set)) #"e = g -> pr e g e. yl_alike"
			(named `(Lsyl (!! xRelI a b ,V ,V) ,(put-as 'a V (put-as 'b V `(iand (iand ,(at 2 1) ,(at 2 2)) (orld (mEqTrd ,(at 2 1) (mEqTrd ,(up 2) ,(sym (at 2 2)))))))))))
		(theorem F flAlikeWrite ((e g f l r k t set)) #"(e = linux_amd64_writeEvent f l r /\ g = linux_amd64_writeEvent f k t) /\ l = k -> pr e g e. yl_alike"
			(named `(Lsyl (!! xRelI a b ,V ,V) ,(put-as 'a V (put-as 'b V `(iand (iand ,(at 2 1) ,(at 2 2)) (orrd (orrd
				,(put-as 'f1 V (put-as 'd1 V (put-as 'r1 V (put-as 's1 V (let ((ev (λ (b r) (cong2 same (cong2 (at 6 3) (cong2 b r))))))
					`(iand (mEqTrd ,(at 6 1) (mEqTrd ,(fst (fst (up 6))) ,(sym (ev (at 6 4) (at 6 5)))))
						(mEqTrd ,(at 6 2) (mEqTrd ,(snd (fst (up 6))) ,(sym (ev `(mEqTrd ,(at 6 4) ,(snd (up 6))) (at 6 6)))))))))))))))))))
		# 2 next events of 1 call after the same writes
		(theorem F flTwo ((f s d e g set)) #"flNx f s d e /\ flNx f s d g -> pr e g e. yl_alike"
			(let*
				((none (λ (nz lz) `(sylc absurd ,nz ,(sym lz)))) (at0 (at 2 1))
					(stuck (λ (left more) `(Lsyl flEnd (iand (iand ,left ,(fst more)) ,(snd (snd (snd more)))))))
					(second (λ (c b1 b0) (leaf (el (snd (up 1)) (el-or (el-ex '(l2 r2) (leaf c)) (el-or (leaf b1) (el-ex '(p2 l2 r2) (leaf b0)))))))))
				(named (el 'anl (el-or
					(el-ex '(l1 r1) (second
						`(Lsyl flAlikeWrite (iand (iand ,(fst at0) ,(fst 'anr)) (Lsyl flSame (iand ,(fst (snd at0)) ,(fst (snd 'anr))))))
						`(sylc absurd ,(snd (snd at0)) (Lsyl flLeftNil (iand ,(fst (snd at0)) ,(snd 'anr))))
						(stuck (fst (snd at0)) (snd 'anr))))
					(el-or
						(second
							`(sylc absurd ,(snd (snd 'anr)) (Lsyl flLeftNil (iand ,(fst (snd 'anr)) ,(snd at0))))
							`(Lsyl flAlikeSame ,(to (fst at0) (fst 'anr)))
							`(Lsyl flEndNil (iand (iand ,(snd at0) ,(fst (snd 'anr))) ,(snd (snd (snd (snd 'anr)))))))
						(el-ex '(p1 l1 r1) (second
							(stuck (fst (snd 'anr)) (snd at0))
							`(Lsyl flEndNil (iand (iand ,(snd 'anr) ,(fst (snd at0))) ,(snd (snd (snd (snd at0))))))
							`(Lsyl flAlikeSame (mEqTrd ,(fst at0) (mEqTrd ,(cong2 same (cong2 same (cong2 same (w-left (tr2 (fst (snd at0)) (fst (snd 'anr))))))) ,(sym (fst 'anr)))))))))))))
		(theorem F flNxC ((f s d e t set)) #"s = t -> (flNx f s d e <-> flNx f t d e)" (proof (by congr)))
		(theorem F pub fl_told ((f s d l set)) #"pr (fl_call s) (pr d (fl_done u1 l)) e. fl_B f -> l = mz /\ fl_left f s d mz"
			(named (wits `((g1 ,CALL) (e1 ,(done 1)))
				(uses '(t) `(Lsyl (!! flNext t) (Lsyl (bi2i (!! ylOrAt z x ,(vars 3))) (orrd (sylc xElL ,(sym (cong2 (at 2 1) (cong2 same (at 2 2)))) ,(up 2)))))
					(let ((d1 (λ (b l p) (inj (num 1) (pS (num 1) V) (num 1) (pS (num b) l) (snd (inj TAG (pS (num 1) (num 1) V) TAG (pS (num 1) (num b) l) (tr2 (at 4 2) p)))))))
						(el (snd 'anr) (el-or
							(el-ex '(l2 r2) (leaf (clash 1 18 (fst 'anr) (at 4 2))))
							(el-or
								(leaf `(iand ,(snd (inj (num 1) V (num 1) Z (snd (d1 1 Z (fst 'anr)))))
									(mpbird (Lsyl flLeft3 ,(iands (snd (inj Z V Z V (snd (inj TAG (pS Z V) TAG (pS Z V) (tr2 (at 4 1) (fst (at 4 3))))))) same same)) ,(snd 'anr))))
								(el-ex '(p2 l2 r2) (leaf `(sylc absurd (La1i ,(ne 1 0)) ,(fst (inj (num 1) V (num 0) V (snd (d1 0 V (fst 'anr)))))))))))))))
			)
		(define (mem rule set body) (wits `((w1 ,set)) `(Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i ,rule) ,body)))))
		(theorem F flCI ((f s d l r set)) #"fl_octets s /\ (fl_left f s d l /\ ~ l = mz) -> pr (fl_call s) (pr d (linux_amd64_writeEvent f l r)) e. fl_C f"
			(named (mem '(!! flCAt s1 d1 l1 r1) (list 'xSetP CALL (list 'xSetP V WRITE)) (put-as 's1 V (put-as 'd1 V (put-as 'l1 V (put-as 'r1 V
				`(iand (mEqTrd ,(at 5 1) ,(sym (cong2 (cong2 same (cong2 same (at 5 2))) (cong2 (at 5 3) (w-eq (at 5 4) (at 5 5))))))
					(iand (mpbird (Lsyl flOctC ,(at 5 2)) ,(fst (up 5))) (iand (mpbird (Lsyl flLeft3 ,(iands (at 5 2) (at 5 3) (at 5 4))) ,(fst (snd (up 5)))) (mpbird ,(zero (at 5 4)) ,(snd (snd (up 5))))))))))))))
		(theorem F flDoneI ((f s d set)) #"fl_octets s /\ fl_left f s d mz -> pr (fl_call s) (pr d (fl_done u1 mz)) e. fl_B f"
			(named (mem '(!! flBAt s1 d1 p1 l1 r1) (list 'xSetP CALL (list 'xSetP V (pS TAG (num 1) (num 1) Z))) (put-as 's1 V (put-as 'd1 V
				`(orld (iand (mEqTrd ,(at 3 1) ,(sym (cong2 (cong2 same (cong2 same (at 3 2))) (cong2 (at 3 3) same)))) (iand (mpbird (Lsyl flOctC ,(at 3 2)) ,(fst (up 3))) (mpbird (Lsyl flLeft3 ,(iands (at 3 2) (at 3 3) same)) ,(snd (up 3)))))))))))
		(theorem F flStopI ((f s d l r set)) #"(fl_octets s /\ fl_octets l) /\ (fl_left f s d l /\ (~ l = mz /\ fl_stuck r)) -> pr (fl_call s) (pr (pr (linux_amd64_writeEvent f l r) d) (fl_done mz l)) e. fl_B f"
			(named (mem '(!! flBAt s1 d1 p1 l1 r1) (list 'xSetP CALL (list 'xSetP (list 'xSetP WRITE V) (done 0))) (put-as 's1 V (put-as 'd1 (list 'xSetP WRITE V)
				`(orrd ,(put-as 'p1 V (put-as 'l1 V (put-as 'r1 V
					`(iand (mEqTrd ,(at 6 1) ,(sym (cong2 (cong2 same (cong2 same (at 6 2))) (cong2 (at 6 3) (cong2 same (cong2 same (cong2 same (at 6 5))))))))
						(iand (iand (mpbird (Lsyl flOctC ,(at 6 2)) ,(fst (fst (up 6)))) (mpbird (Lsyl flOctC ,(at 6 5)) ,(snd (fst (up 6)))))
							(iand (mEqTrd ,(at 6 3) ,(sym (cong2 (w-eq (at 6 5) (at 6 6)) (at 6 4)))) (iand (mpbird (Lsyl flLeft3 ,(iands (at 6 2) (at 6 4) (at 6 5))) ,(fst (snd (up 6))))
								(iand (mpbird ,(zero (at 6 5)) ,(fst (snd (snd (up 6))))) (mpbird (Lsyl flStuckC ,(at 6 6)) ,(snd (snd (snd (up 6)))))))))))))))))))
		(theorem F flMore2 ((f s d l r o set)) #"(fl_left f s d l /\ (~ l = mz /\ ~ fl_stuck r)) /\ o = seq_drop l r -> fl_left f s (pr (linux_amd64_writeEvent f l r) d) o"
			(named (wits `((d1 ,(list 'xSetP WRITE V))) `(mpbid (Lsyl flLeft3 ,(iands same 'anr same)) (Lsyl flMore (iand ,(fst (up 1)) (iand anr ,(snd (up 1)))))))))
		(theorem F pub fl_goes ((f s d l r o set))
			#"fl_left f s d l /\ (fl_octets s /\ fl_octets l) -> l = mz /\ pr (fl_call s) (pr d (fl_done u1 mz)) e. fl_B f \/ pr (fl_call s) (pr d (linux_amd64_writeEvent f l r)) e. fl_C f /\ (pr (fl_call s) (pr (pr (linux_amd64_writeEvent f l r) d) (fl_done mz l)) e. fl_B f \/ (o = seq_drop l r -> fl_left f s (pr (linux_amd64_writeEvent f l r) d) o))"
			(let ((left (λ (p) (list 'Lsyl 'anl p))) (s-ok (λ (p) (pth p 'anr 'anl))))
				(split '(La1i em) `(orld (iand anr (Lsyl flDoneI (iand ,(s-ok 'anl) (mpbid (Lsyl flLeft3 ,(iands same same 'anr)) ,(left 'anl))))))
					`(orrd (iand (Lsyl flCI (iand ,(s-ok 'anl) (iand ,(left 'anl) anr))) ,(split '(La1i em)
						`(orld (Lsyl flStopI (iand ,(snd (up 2)) (iand ,(left (up 2)) (iand ,(at 2 1) anr)))))
						`(orrd (exp (Lsyl flMore2 (iand (iand ,(left (up 3)) (iand ,(at 3 1) ,(at 3 2))) anr))))))))))
		(theorem F flFixed ((f set)) #"yl_fixed (yl_or (fl_C f) (fl_B f)) yl_alike mz"
			(named `(!! ax_gen f1 (!! ax_gen d1 (!! ax_gen e1 (!! ax_gen g1
				,(uses '(s) `(Lsyl (!! flNext s) anl) (uses '(t) `(Lsyl (!! flNext t) ,(snd (up 1)))
					`(orld (Lsyl flTwo (iand ,(snd (at 2 1)) (mpbird (Lsyl flNxC ,(snd (inj Z V Z V (snd (inj TAG (pS Z V) TAG (pS Z V) (tr2 (fst (at 2 1)) (fst 'anr))))))) ,(snd 'anr)))))))))))))

		# The events of the interface
		(theorem F flCallI ((Q R class) (bound e set) (s set)) #"fl_events Q R /\ (fl_octets s /\ e = fl_call s) -> yl_eventOf Q mz e"
			(named `(mpbird (Lsyl ,(all-of '(e) 'anl) anl) ,(put-as 's1 V `(iand (mpbird (Lsyl flOctC anr) ,(fst (snd (up 1)))) (mEqTrd ,(snd (snd (up 1))) (sylc xPairEq ,same ,(cong2 same (sym 'anr)))))))))
		(theorem F flAns1 ((Q R class) (bound e set)) #"fl_events Q R /\ e = fl_done u1 mz -> yl_eventOf mz R e"
			(named `(mpbird (Lsyl ,(all-of '(e) 'anr) anl) (orld anr))))
		(theorem F flAns0 ((Q R class) (bound e set) (l set)) #"fl_events Q R /\ (fl_octets l /\ e = fl_done mz l) -> yl_eventOf mz R e"
			(named `(mpbird (Lsyl ,(all-of '(e) 'anr) anl)
				(orrd ,(put-as 'l1 V `(iand (mpbird (Lsyl flOctC anr) ,(fst (snd (up 1)))) (mEqTrd ,(snd (snd (up 1))) ,(cong2 same (cong2 same (cong2 same (sym 'anr)))))))))))
		(theorem F flCallE ((Q R class) (bound e s set)) #"fl_events Q R /\ yl_eventOf Q mz e -> E. s e = fl_call s"
			(named `(Lmpd (mpbid (Lsyl ,(all-of '(e) 'anl) anl) anr) (La1i (!! eximi s anr)))))
		(theorem F flAnsE ((Q R class) (bound e b l set)) #"fl_events Q R /\ yl_eventOf mz R e -> E. b E. l e = fl_done b l"
			(let ((is (λ (p) `(mEqTrd ,p ,(cong2 same (cong2 same (sym (cong2 (at 3 2) 'anr))))))))
				(named (el `(mpbid (Lsyl ,(all-of '(e) 'anr) anl) anr) (el-or
					(leaf (put-as 'b (num 1) (put-as 'l Z (is (at 3 1)))))
					(el-ex '(l1) (leaf (put-as 'b Z (put-as 'l V (is (snd (at 3 1))))))))))))
		(theorem F flTag ((Q R class) (bound e x set)) #"fl_events Q R /\ yl_eventOf Q R e -> E. x e = pr (Tb0 (Tb1 u4)) x"
			(named (split '(Lsyl rwSplit anr)
				(uses '(s1) `(Lsyl (!! flCallE e s1) (iand ,(fst 'anl) anr)) (put-as 'x (pS Z V) `(mEqTrd ,(at 2 1) ,(cong2 same (sym 'anr)))))
				(uses '(b1 l1) `(Lsyl (!! flAnsE e b1 l1) (iand ,(fst 'anl) anr)) (put-as 'x (pS (num 1) V V) `(mEqTrd ,(at 2 1) ,(cong2 same (sym 'anr))))))))
		(theorem F flSplit ((Q R class)) #"fl_events Q R -> yl_split Q R"
			(named `(!! iald e1 (inotda ,(uses '(s1) `(Lsyl (!! flCallE e1 s1) (iand anl ,(fst 'anr))) (uses '(b1 l1) `(Lsyl (!! flAnsE e1 b1 l1) (iand ,(fst (up 1)) ,(snd (snd (up 1)))))
				`(sylc absurd (La1i ,(ne 1 0)) ,(fst (inj (num 1) (vars 2) Z V (snd (inj TAG (pS (num 1) V V) TAG (pS Z V) (tr2 'anr (at 2 1)))))))))))))
		(theorem F flRows ((Q R class) (f set)) #"fl_events Q R -> yl_rowsFor Q R (fl_C f) (fl_B f)"
			(named `(!! iald f1 (!! iald d1 (!! iald e1 (iand
				(exp ,(wits `((w1 ,(vars 3))) (uses '(s2 d2 l2 r2) `(Lsyl (bi1i (!! flCAt s2 d2 l2 r2)) (Lsyl ylMem (iand anr ,(snd (up 1)))))
					(let ((e (λ (n) (let ((r (inj V (vars 2) CALL (pS V WRITE) (tr2 (at n 2) (fst (at n 3)))))) (list (fst r) (snd (inj V V V WRITE (snd r))))))))
						`(iand (Lsyl flCallI (iand ,(fst (up 2)) (iand ,(fst (snd (at 3 3))) ,(car (e 3))))) (inotda ,(uses '(x1) `(Lsyl (!! flTag e1 x1) (iand ,(fst (up 3)) anr)) (clash 1 18 (cadr (e 5)) 'anr))))))))
				(exp ,(wits `((w1 ,(vars 3)))
					(let* ((e (λ (a) (let ((r (inj V (vars 2) CALL (pS V a) (tr2 (at 3 2) (fst (at 3 3)))))) (list (fst r) (snd (inj V V V a (snd r)))))))
							(both (λ (r s-ok p) `(iand (Lsyl flCallI (iand ,(fst (up 2)) (iand ,s-ok ,(car r)))) ,(p `,(fst (up 2)) (cadr r))))))
						(el `(Lsyl (bi1i (!! flBAt s2 d2 p2 l2 r2)) (Lsyl ylMem (iand anr ,(snd (up 1))))) (el-ex '(s2 d2) (el-or
							(leaf (both (e (pS TAG (num 1) (num 1) Z)) (fst (snd (at 3 3))) (λ (ev is) `(Lsyl flAns1 (iand ,ev ,is)))))
							(el-ex '(p2 l2 r2) (leaf (both (e (done 0)) (fst (fst (snd (at 3 3)))) (λ (ev is) `(Lsyl flAns0 (iand ,ev (iand ,(snd (fst (snd (at 3 3)))) ,is)))))))))))))))))))
		(theorem F flExact ((Q R class)) #"fl_events Q R -> yl_exact Q R yl_alike"
			(let ((bad (λ (k) (leaf (split (snd (snd (up 2)))
					(uses '(x1) `(Lsyl (!! flTag e1 x1) (iand ,(fst (up 3)) anr)) (clash 18 k `(mEqTrd ,(fst (at 4 1)) anr) (fst (at 4 2))))
					(uses '(x1) `(Lsyl (!! flTag f1 x1) (iand ,(fst (up 3)) anr)) (clash 18 k `(mEqTrd ,(snd (at 4 1)) anr) (snd (at 4 2)))))))))
				(named `(!! iald e1 (!! iald f1 (exp ,(el `(Lsyl (!! xRelE a1 b1 ,V ,V) ,(fst 'anr)) (el-ex '(a1 b1) (el-and (el-or
					(leaf `(mEqTrd (opsSym ,(fst (at 2 1))) (mEqTrd anr ,(snd (at 2 1)))))
					(el-or (el-ex '(f n r s d o) (bad 0)) (el-ex '(f d r s) (bad 1)))))))))))))
		# for the number of a file, a class that is a set
		(theorem F flFixC ((F E class)) #"F = E -> (yl_fixed (yl_or (fl_C F) (fl_B F)) yl_alike mz <-> yl_fixed (yl_or (fl_C E) (fl_B E)) yl_alike mz)" (proof (by congr)))
		(theorem F flRowC ((Q R F E class)) #"F = E -> (yl_rowsFor Q R (fl_C F) (fl_B F) <-> yl_rowsFor Q R (fl_C E) (fl_B E))" (proof (by congr)))
		(theorem F pub fl_fixed ((F class) (set #"xSet F")) #"yl_fixed (yl_or (fl_C F) (fl_B F)) yl_alike mz"
			(named '(ax_mp tru (!! opsUse f1 (La1i set) (mpbid (Lsyl flFixC anr) (La1i flFixed))))))
		(theorem F flRowsOf ((Q R F class) (set #"xSet F")) #"fl_events Q R -> yl_rowsFor Q R (fl_C F) (fl_B F)"
			(named '(!! opsUse f1 (La1i set) (mpbid (Lsyl flRowC anr) (Lsyl flRows anl)))))
		(theorem F pub fl_once ((P1 P2 N1 X1 Q1 R1 N X Q R M Y O S F class) (set #"xSet F") (links #"yl_linksRows P1 P2 N1 X1 Q1 R1 (fl_C F) (fl_B F) N X Q R")
				(part #"yl_part M Y O S (yl_or N1 N) (yl_or X1 X) (yl_or Q1 Q) (yl_or R1 R)") (safe #"yl_safe (yl_start P1 M) (yl_step P1 M Y O S)")
				(events #"fl_events Q1 R1") (once #"yl_onceBut (yl_traces P1 M Y O S) yl_alike R1"))
			#"yl_once (yl_traces (yl_or P1 P2) N X Q R) yl_alike"
			'(yl_onceRows links part safe (ax_mp events flSplit) (ax_mp events (flRowsOf set)) (fl_fixed set) (ax_mp events flExact) once))
))
