(define-library (model yair link rows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(only (model yair link run) set-eq)
		(prefix (only (model yair link cause) F) model/yair/link/cause:))
	(export F)
	(begin
		(define F (unit "model/yair/link/rows"))
		(import-unit F model/yair/link/cause:F)
		(define (str . xs) (foldr string-append "" xs))
		(define Z '(xSetN pZeroNat))
		(define (sym p) `(opsSym ,p))
		(define eq '(bi2i mSetEq))
		(define S2 (vars 2))
		(def F yl_rowsEdge ((Q R C B class) (dummy v w u l d e f t set)) class
			#"relationClass v w (E. u E. l E. d E. e (v = pr (pr u l) d /\ ( ((yl_eventOf Q mz e \/ yl_eventOf mz R e /\ A. f A. t (u = pr f t -> pr f (pr d e) e. B)) /\ w = pr (pr (pr e u) l) mz \/ ~ yl_eventOf Q R e /\ w = pr (pr (pr e u) (pr e l)) mz) \/ E. f E. t ((u = pr f t /\ pr f (pr d e) e. C) /\ w = pr (pr u (pr e l)) (pr e d)))))")
		(def F yl_rowsAt ((Q R C B class) (dummy y z set)) class #"{y | E. z (z = pr (pr mz mz) mz /\ io_chain z (yl_rowsEdge Q R C B) y)}")
		(def F yl_rows ((Q R C B class) (dummy w d y set)) class #"{w | E. d E. y (y = pr w d /\ y ec. yl_rowsAt Q R C B)}")
		(def F yl_any ((C class) (dummy w f d e set)) class #"{w | E. f E. d E. e (w = pr f (pr d e) /\ pr f e e. C)}")
		(def F yl_flat ((C class) (dummy w f d e set)) class #"{w | E. f E. d E. e (w = pr f e /\ pr f (pr d e) e. C)}")

		(define CASES "(v = pr (pr u l) d /\\ (((yl_eventOf Q mz e \\/ yl_eventOf mz R e /\\ A. f A. t (u = pr f t -> pr f (pr d e) e. B)) /\\ w = pr (pr (pr e u) l) mz \\/ ~ yl_eventOf Q R e /\\ w = pr (pr (pr e u) (pr e l)) mz) \\/ E. f E. t ((u = pr f t /\\ pr f (pr d e) e. C) /\\ w = pr (pr u (pr e l)) (pr e d))))")
		(theorem F rwEdgeAt ((Q R C B class) (v w set) (bound u l d e f t set)) (str "iterEdge v w (yl_rowsEdge Q R C B) <-> E. u E. l E. d E. e " CASES)
			(let ((w-is `(Lsyl Teqeq1 (Lsyl ,eq anr))))
				(named `(!! relationAt a b (exp (!! exeqd u (!! exeqd l (!! exeqd d (!! exeqd e (aneqd (Lsyl Teqeq1 (Lsyl ,eq anl))
					(oreqd (oreqd (aneq2d ,w-is) (aneq2d ,w-is)) (!! exeqd f (!! exeqd t (aneq2d ,w-is))))))))))))))
		(theorem F rwEdgeI ((Q R C B class) (v w set) (bound u l d e f t set)) (str CASES " -> iterEdge v w (yl_rowsEdge Q R C B)")
			`(Lsyl (bi2i (!! rwEdgeAt u l d e f t)) ,(ex '(u l d e) 'Lid)))
		(theorem F rwAt ((Q R C B class) (y set) (bound z set)) #"y ec. yl_rowsAt Q R C B <-> E. z (z = pr (pr mz mz) mz /\ io_chain z (yl_rowsEdge Q R C B) y)"
			'(!! mBeta x (!! exeqd z (aneq2d ioRC))))
		(theorem F rwPairAt ((Q R C B class) (w set) (bound d y set)) #"w ec. yl_rows Q R C B <-> E. d E. y (y = pr w d /\ y ec. yl_rowsAt Q R C B)"
			(named `(!! mBeta x (!! exeqd d (!! exeqd y (aneq1d (Lsyl Teqeq2 (Lsyl xEq1 ,eq))))))))
		(theorem F rwPairI ((Q R C B class) (w set) (bound d y set)) #"y = pr w d /\ y ec. yl_rowsAt Q R C B -> w ec. yl_rows Q R C B"
			`(Lsyl (bi2i (!! rwPairAt d y)) ,(ex '(d y) 'Lid)))
		(theorem F rwS ((Q R C B class) (v w set)) #"v ec. yl_rowsAt Q R C B /\ iterEdge v w (yl_rowsEdge Q R C B) -> w ec. yl_rowsAt Q R C B"
			(named (uses '(z1) '(Lsyl (bi1i (!! rwAt z1)) anl)
				`(Lsyl (bi2i (!! rwAt z1)) ,(ex '(z1) `(iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) ,(snd (up 1))))))))))
		(theorem F rwZero ((Q R C B class) (z set)) #"z = pr (pr mz mz) mz -> z ec. yl_rowsAt Q R C B"
			(named `(Lsyl (bi2i (!! rwAt z1)) ,(put-as 'z1 (pS (pS Z Z) Z) `(iand anr (Lsyl ioR0 (mEqTrd ,(up 1) ,(sym 'anr))))))))

		(theorem F rwNone ((A class) (Q wff)) #"A e. mz -> Q" '(Lsyl xNone (iand (La1i mEqId) Lid)))
		(theorem F rwSplit ((Q R class) (e set)) #"yl_eventOf Q R e -> yl_eventOf Q mz e \/ yl_eventOf mz R e"
			(named (el 'Lid (el-ex '(c x) (el-or (leaf `(orld ,(ex '(c x) '(orld anr)))) (el-ex '(v) (leaf `(orrd ,(ex '(c x) `(orrd ,(ex '(v) 'anr)))))))))))
		(theorem F rwJoin ((Q R class) (e set)) #"yl_eventOf Q mz e \/ yl_eventOf mz R e -> yl_eventOf Q R e"
			(named (el 'Lid (el-or
				(el-ex '(c x) (el-or (leaf (ex '(c x) '(orld anr))) (el-ex '(v) (leaf '(Lsyl rwNone anr)))))
				(el-ex '(c x) (el-or (leaf '(Lsyl rwNone anr)) (el-ex '(v) (leaf (ex '(c x) `(orrd ,(ex '(v) 'anr)))))))))))
		(theorem F rwAnyAt ((C class) (w set) (bound f d e set)) #"w ec. yl_any C <-> E. f E. d E. e (w = pr f (pr d e) /\ pr f e e. C)"
			(named `(!! mBeta x (!! exeqd f (!! exeqd d (!! exeqd e (aneq1d (Lsyl Teqeq1 ,eq))))))))
		(theorem F rwAnyI ((C class) (f d e set)) #"pr f e e. C -> pr f (pr d e) e. yl_any C"
			(named (wits `((w ,(vars 3))) `(Lsyl (!! ylMemR w) (iand anr (Lsyl (bi2i (!! rwAnyAt f1 d1 e1)) ,(put-as 'f1 V (put-as 'd1 V (put-as 'e1 V
				`(iand (mEqTrd ,(at 4 1) ,(sym (cong2 (at 4 2) (cong2 (at 4 3) (at 4 4))))) (sylc xElL ,(sym (cong2 (at 4 2) (at 4 4))) ,(up 4))))))))))))
		(theorem F rwAnyE ((C class) (f d e set)) #"pr f (pr d e) e. yl_any C -> pr f e e. C"
			(named (wits `((w ,(vars 3))) (uses '(f1 d1 e1) '(Lsyl (bi1i (!! rwAnyAt f1 d1 e1)) (Lsyl ylMem (iand anr anl)))
				(let ((p (inj V S2 V S2 (tr2 (fst 'anr) (at 2 1))))) `(sylc xElL ,(cong2 (fst p) (snd (inj V V V V (snd p)))) ,(snd 'anr)))))))
		(theorem F rwFlatAt ((C class) (w set) (bound f d e set)) #"w ec. yl_flat C <-> E. f E. d E. e (w = pr f e /\ pr f (pr d e) e. C)"
			(named `(!! mBeta x (!! exeqd f (!! exeqd d (!! exeqd e (aneq1d (Lsyl Teqeq1 ,eq))))))))
		(theorem F rwFlatI ((C class) (f d e set)) #"pr f (pr d e) e. C -> pr f e e. yl_flat C"
			(named (wits `((w ,S2)) `(Lsyl (!! ylMemR w) (iand anr (Lsyl (bi2i (!! rwFlatAt f1 d1 e1)) ,(put-as 'f1 V (put-as 'd1 V (put-as 'e1 V
				`(iand (mEqTrd ,(at 4 1) ,(sym (cong2 (at 4 2) (at 4 4)))) (sylc xElL ,(sym (cong2 (at 4 2) (cong2 (at 4 3) (at 4 4)))) ,(up 4))))))))))))
		(theorem F rwEvery ((A class) (bound k set) (hA #"xSet A")) #"A e. {k | T.}"
			(named `(ax_mp tru ,(wits `((w hA)) `(Lsyl (!! ylMemR w) (iand anr (La1i (ax_mp tru (bi2i (!! mBeta k (La1i Lbiid)))))))))))

		# An edge of `yl_cause` is one here, with rows for each cause and each answer
		(theorem F rwToS ((Q R C class) (v w set) (bound k set))
			#"v ec. yl_rows Q R (yl_any C) {k | T.} /\ iterEdge v w (yl_causeEdge Q R C) -> w ec. yl_rows Q R (yl_any C) {k | T.}"
			(let*
				((go (λ (d2 d2-set case)
							(leaf (wits `((d2 ,d2-set) (y2 ,S2))
								`(Lsyl (!! rwPairI d2 y2) (iand anr (Lsyl rwS (iand ,(snd (at 6 2)) (Lsyl (!! rwEdgeI u l d e f t)
									(iand (mEqTrd ,(fst (at 6 2)) (Lsyl xEq1 ,(at 6 3))) ,case))))))))))
						(is (λ (d2) `(mEqTrd anr ,(cong2 (snd (at 6 4)) d2)))))
				(named (uses '(d y) '(Lsyl (bi1i (!! rwPairAt d y)) anl)
					(el `(Lsyl (bi1i (!! ylCauseEdgeAt u l e f t)) ,(snd (up 1))) (el-ex '(u l e) (el-and (el-or
						(el-or
							(go 'mz Z `(orld (orld (iand ,(split `(Lsyl rwSplit ,(fst (at 6 4))) '(orld anr)
								`(orrd (iand anr (!! iald f (!! iald t (La1i (La1i (rwEvery ,(vars 3))))))))) ,(is (at 6 5))))))
							(go 'mz Z `(orld (orrd (iand ,(fst (at 6 4)) ,(is (at 6 5)))))))
						(el-ex '(f t) (go 'pr S2 `(orrd ,(ex '(f t) `(iand (iand ,(fst (fst (at 6 4))) (Lsyl rwAnyI ,(snd (fst (at 6 4))))) ,(is (at 6 5)))))))))))))))
		# and an edge here is one of `yl_cause`, if D has the causes of the rows
		(def F local rwLoose ((C D class) (dummy f d e set)) wff #"A. f A. d A. e (pr f (pr d e) e. C -> pr f e e. D)")
		(theorem F rwLooseE ((C D class) (bound f d e set)) #"rwLoose C D -> pr f (pr d e) e. C -> pr f e e. D" (named (all-of '(f d e) 'Lid)))
		(def F local rwOver ((Q R D class) (dummy y w d set)) class #"{y | E. w E. d (y = pr w d /\ w ec. yl_cause Q R D)}")
		(theorem F rwOverAt ((Q R D class) (y set) (bound w d set)) #"y ec. rwOver Q R D <-> E. w E. d (y = pr w d /\ w ec. yl_cause Q R D)"
			(named `(!! mBeta x (!! exeqd w (!! exeqd d (aneq1d (Lsyl Teqeq1 ,eq)))))))
		(theorem F rwOverI ((Q R D class) (v y set) (bound w d set)) #"(v ec. yl_cause Q R D /\ iterEdge v w (yl_causeEdge Q R D)) /\ y = pr w d -> y ec. rwOver Q R D"
			(named `(Lsyl (bi2i (!! rwOverAt w d)) ,(ex '(w d) '(iand anr (Lsyl ylCauseS anl))))))
		(theorem F rwOverS ((Q R C B D class) (bound v w set)) #"(rwLoose C D /\ v ec. rwOver Q R D) /\ iterEdge v w (yl_rowsEdge Q R C B) -> w ec. rwOver Q R D"
			(let*
				((v-is (fst (inj V V S2 V (tr2 (fst (at 4 2)) (at 4 3)))))
					(go (λ (w-set d-set case)
							(leaf (wits `((w2 ,w-set) (d2 ,d-set))
								`(Lsyl (!! rwOverI w2 d2) (iand (iand ,(snd (at 6 2)) (Lsyl (!! ylCauseI u l e f t) (iand ,(list 'Lsyl v-is (up 2)) ,case)))
										(mEqTrd ,(snd (at 6 4)) ,(sym (cong2 (at 6 5) (at 6 6)))))))))))
				(named (uses '(v1 d1) `(Lsyl (bi1i (!! rwOverAt v1 d1)) ,(snd 'anl))
					(el `(Lsyl (bi1i (!! rwEdgeAt u l d e f t)) ,(snd (up 1))) (el-ex '(u l d e) (el-and (el-or
						(el-or
							(go (pS S2 V) Z `(orld (orld (iand (Lsyl rwJoin ,(split (fst (at 6 4)) '(orld anr) `(orrd ,(fst 'anr)))) ,(at 6 5)))))
							(go (pS S2 V V) Z `(orld (orrd (iand ,(fst (at 6 4)) ,(at 6 5))))))
						(el-ex '(f t) (go (pS V V V) S2 `(orrd ,(ex '(f t)
							`(iand (iand ,(fst (fst (at 6 4))) (Lmpd ,(snd (fst (at 6 4))) (Lsyl (!! rwLooseE f d e) ,(fst (up 6))))) ,(at 6 5))))))))))))))
		(theorem F rwOverZero ((Q R D class) (z set)) #"z = pr (pr mz mz) mz -> z ec. rwOver Q R D"
			(named `(Lsyl (bi2i (!! rwOverAt w1 d1)) ,(put-as 'w1 (pS Z Z) (put-as 'd1 Z
				`(iand (mEqTrd ,(up 2) ,(sym (cong2 (at 2 1) (at 2 2)))) (Lsyl ylMem (iand ,(at 2 1) (La1i ylCauseNil)))))))))
		(theorem F rwSub ((Q R C B D class) (w set)) #"rwLoose C D /\ w ec. yl_rows Q R C B -> w ec. yl_cause Q R D"
			(named (uses '(d y) '(Lsyl (bi1i (!! rwPairAt d y)) anr) (uses '(z) '(Lsyl (bi1i (!! rwAt z)) (Lsyl anr anr))
				(uses '(w1 d1) `(Lsyl (bi1i (!! rwOverAt w1 d1)) (Lsyl (!! ioInd v2 w2 rwOverS) (iand (iand ,(fst (up 2)) (Lsyl rwOverZero ,(fst 'anr))) ,(snd 'anr))))
					`(mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) ,(fst (inj V V V V (tr2 (fst (at 3 1)) (fst 'anr)))))) ,(snd 'anr)))))))
		(theorem F pub yl_causeIs ((Q R C class) (bound k set)) #"yl_cause Q R C = yl_rows Q R (yl_any C) {k | T.}"
			(named `(ax_mp tru (Lsyl (bi2i (!! df_cleq w)) (!! iald w (La1i (ibii
				,(uses '(z) '(Lsyl (bi1i (!! ylCauseAt z)) Lid)
					`(Lsyl (!! ioInd v1 w1 (Lsyl rwToS (iand (Lsyl anr anl) anr))) (iand
						(iand (La1i tru) (Lsyl (bi2i (!! rwPairAt d1 y1)) ,(put-as 'd1 Z (put-as 'y1 (pS V Z) `(iand (mEqTrd anr (Lsyl xEq2 ,(sym (at 2 1))))
							(Lsyl rwZero (mEqTrd anr (Lsyl xEq1 ,(fst (at 2 0)))))))))) ,(snd 'anr))))
				(Lsyl rwSub (iand (La1i (!! ax_gen f (!! ax_gen d (!! ax_gen e rwAnyE)))) Lid)))))))))
		(theorem F pub yl_rowsFlat ((Q R C B class) (u l set)) #"pr u l e. yl_rows Q R C B -> pr u l e. yl_cause Q R (yl_flat C)"
			(named (wits `((w1 ,S2)) '(Lsyl (!! ylMemR w1) (iand anr (Lsyl rwSub (iand (La1i (!! ax_gen f (!! ax_gen d (!! ax_gen e rwFlatI)))) (Lsyl ylMem (iand anr anl)))))))))

		(theorem F pub yl_flatAny ((C class) (f e set)) #"pr f e e. yl_flat (yl_any C) -> pr f e e. C"
			(named (wits `((w ,S2)) (uses '(f1 d1 e1) '(Lsyl (bi1i (!! rwFlatAt f1 d1 e1)) (Lsyl ylMem (iand anr anl)))
				(let ((p (inj V V V V (tr2 (fst 'anr) (at 2 1))))) `(sylc xElL ,(cong2 (fst p) (snd p)) (Lsyl rwAnyE ,(snd 'anr))))))))

		# 1 step from <<u, l>, d> by the event of HE to the W-SET; BODY proves its case, 6 deep: u, l, d, e, the old and the new
		(define (go he u-set w-set body)
			(named (wits `((u1 ,u-set) (l1 ,V) (d1 ,V) (e1 ,he) (v1 (xSetP (xSetP ,u-set ,V) ,V)) (w1 ,w-set))
				`(Lsyl (!! ylMemR w1) (iand anr (Lsyl rwS (iand (Lsyl ylMem (iand ,(at 6 5) ,(fst (up 6))))
					(Lsyl (!! rwEdgeI u1 l1 d1 e1 f1 t1) (iand (mEqTrd ,(at 6 5) ,(sym (cong2 (cong2 (at 6 1) (at 6 2)) (at 6 3)))) ,body)))))))))
		(define (new n u l d) `(mEqTrd ,(at n 6) ,(sym (cong2 (cong2 u l) d))))
		(define eu (cong2 (at 6 4) (at 6 1)))
		(define (event n) `(Lsyl congr_yl_eventOf ,(iands same same (at n 4))))
		(theorem F pub yl_rowsIn ((Q R C B class) (u l d set)) #"pr (pr u l) d e. yl_rowsAt Q R C B -> pr u l e. yl_rows Q R C B"
			(named (wits `((w1 ,S2) (d1 ,V) (y1 (xSetP ,S2 ,V))) `(Lsyl (!! ylMemR w1) (iand ,(at 3 1)
				(Lsyl (!! rwPairI d1 y1) (iand (mEqTrd anr ,(sym (cong2 (at 3 1) (at 3 2)))) (Lsyl ylMem (iand anr ,(up 3))))))))))
		(theorem F pub yl_rowsNil ((Q R C B class)) #"pr (pr mz mz) mz e. yl_rowsAt Q R C B"
			(named `(ax_mp tru ,(wits `((w1 ,(pS (pS Z Z) Z))) '(Lsyl (!! ylMemR w1) (iand anr (Lsyl rwZero anr)))))))
		(theorem F pub yl_rowsCall ((Q R C B E class) (u l d set) (hE #"xSet E"))
			#"pr (pr u l) d e. yl_rowsAt Q R C B /\ yl_eventOf Q mz E -> pr (pr (pr E u) l) mz e. yl_rowsAt Q R C B"
			(go 'hE V (pS (pS (pS 'hE V) V) Z) `(orld (orld (iand (orld (mpbird ,(event 6) ,(snd (up 6)))) ,(new 6 eu (at 6 2) same))))))
		(theorem F pub yl_rowsKeeps ((Q R C B class) (u l d e set))
			#"pr (pr u l) d e. yl_rowsAt Q R C B /\ ~ yl_eventOf Q R e -> pr (pr (pr e u) (pr e l)) mz e. yl_rowsAt Q R C B"
			(go V V (pS (pS S2 S2) Z) `(orld (orrd (iand (mpbird (noteqd ,(event 6)) ,(snd (up 6))) ,(new 6 eu (cong2 (at 6 4) (at 6 2)) same))))))
		(theorem F pub yl_rowsMore ((Q R C B E class) (f t l d set) (hE #"xSet E"))
			#"pr (pr (pr f t) l) d e. yl_rowsAt Q R C B /\ pr f (pr d E) e. C -> pr (pr (pr f t) (pr E l)) (pr E d) e. yl_rowsAt Q R C B"
			(go 'hE S2 (pS (pS S2 (pS 'hE V)) (pS 'hE V))
				`(orrd ,(put-as 'f1 V (put-as 't1 V
					`(iand (iand (mEqTrd ,(at 8 1) ,(sym (cong2 (at 8 7) (at 8 8)))) (sylc xElL ,(sym (cong2 (at 8 7) (cong2 (at 8 3) (at 8 4)))) ,(snd (up 8))))
						,(new 8 (at 8 1) (cong2 (at 8 4) (at 8 2)) (cong2 (at 8 4) (at 8 3)))))))))
		(theorem F pub yl_rowsAnswer ((Q R C B E class) (f t l d set) (hE #"xSet E"))
			#"pr (pr (pr f t) l) d e. yl_rowsAt Q R C B /\ (yl_eventOf mz R E /\ pr f (pr d E) e. B) -> pr (pr (pr E (pr f t)) l) mz e. yl_rowsAt Q R C B"
			(go 'hE S2 (pS (pS (pS 'hE S2) V) Z)
				`(orld (orld (iand (orrd (iand (mpbird ,(event 6) ,(fst (snd (up 6))))
							(!! iald f1 (!! iald t1 (exp (sylc xElL ,(cong2 (fst (inj V V V V (tr2 (at 7 1) 'anr))) (sym (cong2 (at 7 3) (at 7 4)))) ,(snd (snd (up 7)))))))))
						,(new 6 eu (at 6 2) same))))))
		(theorem F pub yl_rowsNil2 ((Q R C B class)) #"pr mz mz e. yl_rows Q R C B"
			(named `(ax_mp tru ,(wits `((u1 ,Z) (l1 ,Z) (d1 ,Z)) `(sylc xElL ,(cong2 (at 3 1) (at 3 2))
				(Lsyl yl_rowsIn (sylc xElL ,(sym (cong2 (cong2 (at 3 1) (at 3 2)) (at 3 3))) (La1i yl_rowsNil))))))))
		# a rule of the triples for the pair <u, l>
		(define (pairs u-set l-set rule)
			(named (wits `((w1 ,S2)) (uses '(d1 y1) '(Lsyl (bi1i (!! rwPairAt d1 y1)) (Lsyl ylMem (iand anr (Lsyl anl anl))))
				(wits `((u2 ,u-set) (l2 ,l-set) (d2 ,Z)) `(sylc xElL ,(cong2 (at 5 3) (at 5 4)) (Lsyl yl_rowsIn (sylc xElL ,(sym (cong2 (cong2 (at 5 3) (at 5 4)) (at 5 5)))
					(Lsyl ,rule (iand (Lsyl (!! ylMemR y1) (iand (mEqTrd ,(fst (at 5 2)) (Lsyl xEq1 ,(at 5 1))) ,(snd (at 5 2)))) ,(snd (up 5))))))))))))
		(theorem F pub yl_rowsCall2 ((Q R C B class) (u l e set)) #"pr u l e. yl_rows Q R C B /\ yl_eventOf Q mz e -> pr (pr e u) l e. yl_rows Q R C B"
			(pairs S2 V `(yl_rowsCall ,V)))
		(theorem F pub yl_rowsKeeps2 ((Q R C B class) (u l e set)) #"pr u l e. yl_rows Q R C B /\ ~ yl_eventOf Q R e -> pr (pr e u) (pr e l) e. yl_rows Q R C B"
			(pairs S2 S2 'yl_rowsKeeps))
))
