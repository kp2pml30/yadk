(define-library (example link ask)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx baseline proof tac) uses im-ex map-ex renamed with-sets up at fst snd pth ex same pS num ne named note split wits put-as cong2 to tr2 all-of)
		(only (model yair link tac) el el-ex el-and el-or leaf)
		(only (model yair link rel) wait-set)
		(only (model yair link step) V vars inj iands state-eq)
		(prefix (only (example link ends) F) example/link/ends:))
	(export F ask-proof)
	(begin
		(define F (unit "example/link/ask"))
		(import-unit F example/link/ends:F)
		(define Z '(xSetN pZeroNat))
		(define (str . xs) (foldr string-append "" xs))
		(define (set-eq p) `(Lsyl (bi1i mSetEq) ,p))
		(define (until-at eq p) `(mpbird (Lsyl congr_yl_until ,(iands same same same same eq)) ,p))
		(theorem F lkReadyAt ((P R C W G class) (bound f k i n a t set))
			#"yl_ready P R C W G <-> A. f A. k A. i A. n A. a (pr C (pr (pr W G) (pr f (pr k (yl_at i n a)))) e. R -> E. t yl_back P G k i n a t)" '(ibii Lid Lid))
		(theorem F lkBackS ((P class) (g k i m n t j q set))
			#"(yl_fun n /\ (skv_is g k (pr (yb_code (yb_types n)) j) /\ skv_is P j (pr (yb_types n) q))) /\ yl_back P g k i m n t -> t = yo_state i m n q"
			`(Lsyl (lkBackE (yoTypesSetC ,V)) (iand (iand (iand ,(fst 'anl) ,same) ,(snd 'anl)) anr)))
		(define (ask-proof by)
			(named (by `(!! lk_call e d row one back some hist (iand ,(fst 'open)
						,(wits `((l2 ,(vars 2)) (x2 ,(pS (pS V V V wait-set) V V)))
							(until-at '(opsSym anr)
								`(!! lk_wait f k i n a r (Lsyl row ,(up 3))
									(Lsyl (bi2i (!! lkReadyAt f k i n a t)) ,(foldr (λ (x p) `(!! iald ,x ,p))
										`(exp ,(uses '(j q) (snd `(Lsyl go (iand ,(up 3) anr)))
											(put-as 't (vars 4) `(Lsyl lkBackI (iand (iand (iand ,(fst (fst (at 2 1))) ,same) ,(snd (fst (at 2 1)))) anr)))))
										'(f k i n a)))
									(Lsyl has ,(up 3))
									(iand (sylc xElL (Lsyl xEq2 (opsSym ,(at 2 1))) (Lsyl ,(snd 'open) ,(up 2))) (mEqTrd anr (Lsyl xEq2 (opsSym ,(at 2 1)))))
									(iand (Lsyl ,(fst 'go) (iand ,(up 3) ,(fst 'anr)))
										,(uses '(j q) (snd `(Lsyl go (iand ,(up 3) ,(fst 'anr))))
											(until-at (cong2 `(Lsyl lkBackS (iand ,(fst 'anr) ,(snd (at 2 1)))) `(Lsyl xEq2 ,(at 4 1))) (snd 'anr))))))))))))
		(theorem F pub lk_ask ((G wff) (P N X Q R K Z V class) (h m g b c l x set) (bound e d f k i n a j q set)
				(row #"G -> pr b (pr (yb_types g) c) e. N") (one #"(G /\ pr b (pr (yb_types g) d) e. N) /\ pr d (pr (yl_at h m g) e) e. Q -> d = c") (back #"G -> ~ c ec. X")
				(some #"G -> E. e pr c (pr (yl_at h m g) e) e. Q") (hist #"G -> pr V l e. K /\ x = pr (yo_state h m g (yl_out b)) l")
				(open #"G /\ pr c (pr (yl_at h m g) e) e. Q -> ~ e = mz /\ pr V (pr e l) e. K")
				(has #"G -> E. f E. k E. i E. n E. a pr c (pr (yl_at h m g) (pr f (pr k (yl_at i n a)))) e. R")
				(go #"(G /\ pr c (pr (yl_at h m g) e) e. Q) /\ pr c (pr (yl_at h m g) (pr f (pr k (yl_at i n a)))) e. R -> ~ f = mz /\ E. j E. q ((yl_fun a /\ (skv_is g k (pr (yb_code (yb_types a)) j) /\ skv_is (yl_open P N) j (pr (yb_types a) q))) /\ yl_until (yl_step P N X Q R) K Z V (pr (yo_state i n a q) (pr f (pr e l))))"))
			#"G -> yl_until (yl_step P N X Q R) K Z V x"
			(ask-proof (λ (p) p)))

		(theorem F lkNoneS ((y set) (Q wff)) #"y ec. mz -> Q"
			(named (wits `((w1 ,V)) `(Lsyl ylInNone (Lsyl (!! ylMemR w1) (iand anr (mpbird (Lsyl xClel ,(set-eq 'anr)) anl)))))))
		(def F local lkU ((T K V class) (dummy y set)) class #"{y | yl_until T K mz V y}")
		(theorem F lkUAt ((T K V class) (y set)) #"y ec. lkU T K V <-> yl_until T K mz V y"
			`(!! mBeta z (Lsyl congr_yl_until ,(iands same same same same '(bi2i mSetEq)))))
		(theorem F lkUS ((T K V class) (bound y z set)) #"(T. /\ y ec. lkU T K V) /\ iterEdge y z (run_step T) -> z ec. lkU T K V"
			'(Lsyl (bi2i lkUAt) (Lsyl ylUntilS (iand (iand (Lsyl (bi1i lkUAt) (Lsyl anr anl)) (La1i (ax_mp lkNoneS inot))) anr))))
		(theorem F lkNow1 ((T K V class) (s l set)) #"yl_until T K mz V (pr s l) -> ~ run_ub T s /\ pr V l e. K"
			(named (wits `((y1 ,(vars 2)))
				(el `(Lsyl (!! ylUntil0 s1 l1) ,(until-at 'anr 'anl)) (el-or (leaf '(Lsyl lkNoneS anr))
					(el-ex '(s1 l1) (leaf
						(let ((e (inj V V V V (tr2 (at 2 1) (fst (fst 'anr))))))
							`(iand (mpbird (noteqd (Lsyl ylUbC ,(fst e))) ,(snd (fst 'anr))) (sylc xElL (Lsyl xEq2 (opsSym ,(snd e))) ,(snd 'anr))))))))))) 
		(theorem F lkStart ((I T K V class) (a set) (bound s set) (st #"s ec. I -> yl_until T K mz V (pr s mz)")) #"a ec. I -> yl_until T K mz V (pr a mz)"
			(named `(!! opsUse s (La1i ,V) ,(until-at '(Lsyl xEq1 (opsSym anr)) `(Lsyl st (mpbird (Lsyl xClel ,(set-eq 'anr)) anl))))))
		(def F local lkS ((T K V class) (dummy s u set)) class #"{s | E. u yl_until T K mz V (pr s u)}")
		(theorem F lkSAt ((T K V class) (s set) (bound u set)) #"s ec. lkS T K V <-> E. u yl_until T K mz V (pr s u)"
			`(!! mBeta z (!! exeqd u (Lsyl congr_yl_until ,(iands same same same same '(Lsyl xEq1 (bi2i mSetEq)))))))
		(theorem F lkStepU ((T K V class) (y z e u k set))
			#"(yl_until T K mz V (pr y u) /\ pr y (pr e z) e. T) /\ (e = mz /\ k = u \/ ~ e = mz /\ k = pr e u) -> yl_until T K mz V (pr z k)"
			(named (wits `((p ,(vars 2)) (q ,(vars 2)))
				(until-at '(opsSym anr)
					`(Lsyl ylUntilS (iand (iand ,(until-at (at 2 1) (fst (fst (up 2)))) (La1i (ax_mp lkNoneS inot)))
							(Lsyl ylRunI (iand (iand ,(snd (fst (up 2))) ,(snd (up 2))) (iand ,(at 2 1) anr)))))))))
		(theorem F lkSS ((T K V class) (bound y z set)) #"(T. /\ y ec. lkS T K V) /\ iterEdge y z (yl_next T) -> z ec. lkS T K V"
			(named (uses '(u) '(Lsyl (bi1i (!! lkSAt u)) (Lsyl anr anl))
				(uses '(e) `(Lsyl (bi1i (!! ylNextAt e)) ,(snd (up 1)))
					`(Lsyl (bi2i (!! lkSAt w1)) ,(split '(La1i em)
							(put-as 'w1 V `(Lsyl lkStepU (iand (iand ,(at 4 1) ,(at 4 2)) (orld (iand ,(at 4 3) anr)))))
							(put-as 'w1 (vars 2) `(Lsyl lkStepU (iand (iand ,(at 4 1) ,(at 4 2)) (orrd (iand ,(at 4 3) anr)))))))))))
		(theorem F pub lk_safe ((I T K V class) (bound s set) (st #"s ec. I -> yl_until T K mz V (pr s mz)")) #"yl_safe I T"
			(named `(ax_mp tru (Lsyl (bi2i (!! ylSafeAt a s2)) (!! iald a (!! iald s2 (exp (exp
				,(uses '(u) `(Lsyl (bi1i (!! lkSAt u)) (Lsyl (!! ioInd v w lkSS) (iand (iand (La1i tru)
								(Lsyl (bi2i (!! lkSAt u)) ,(put-as 'u Z (until-at '(Lsyl xEq2 anr) `(Lsyl (!! lkStart s st) ,(snd (fst (up 1)))))))) anr)))
					(fst '(Lsyl lkNow1 anr)))))))))))
		(theorem F pub lk_traces ((I T K V class) (h set) (bound s set) (st #"s ec. I -> yl_until T K mz V (pr s mz)")) #"h ec. traces I T -> pr V h e. K"
			(named (el '(Lsyl (bi1i (!! xTracesAt s1 t1 x1 y1 n1)) Lid) (el-ex '(s1 t1 x1 y1 n1) (leaf
				(let ((eqs (snd (fst 'anr))))
					(snd `(Lsyl lkNow1 ,(until-at `(opsSym ,(snd eqs))
						`(Lsyl (bi1i lkUAt) (Lsyl (!! ioInd v w lkUS) (iand
							(iand (La1i tru) (Lsyl (bi2i lkUAt) ,(until-at (fst eqs) `(Lsyl (!! lkStart s st) ,(fst (fst 'anr))))))
							,(ex '(n1) (snd 'anr))))))))))))))
))
