# The states from which every history keeps a claim, step by step
(define-library (frontend lisp compiler top well)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (backend object proof simtac) V)
		(prefix (only (frontend sx source chain) F) frontend/sx/source/chain:)
		(prefix (only (backend baseline proof counted) F) backend/baseline/proof/counted:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/top/well"))
		(import-unit F frontend/sx/source/chain:F)
		(import-unit F backend/baseline/proof/counted:F)
		(define P2 (pS V V))
		(define (inj e) `(xInjD ,V ,V ,V ,V ,e))
		(define (raw p) `(Lsyl (bi1i mSetEq) ,p))

		(def F lct_on ((S K class) (dummy s b x y t h set)) class
			#"relationClass s b (A. x A. y A. t A. h ((x = pr s b /\ y = pr t h) /\ io_chain x (run_step S) y -> h ec. K))")
		(theorem F lct_onAt ((S K class) (a b set) (bound x y t h set))
			#"pr a b e. lct_on S K <-> A. x A. y A. t A. h ((x = pr a b /\ y = pr t h) /\ io_chain x (run_step S) y -> h ec. K)"
			`(bitr (bicom xEdge) (!! relationAt s1 b1 @ exp @ !! aleqd x @ !! aleqd y @ !! aleqd t @ !! aleqd h @ imeq1d @ aneq1d @ aneq1d @
				Lsyl Teqeq2 ,(cong2 '(Lsyl (bi2i mSetEq) anl) '(Lsyl (bi2i mSetEq) anr)))))
		(theorem F pub lct_onUse ((S K class) (a b set) (bound x y t h set))
			#"pr a b e. lct_on S K -> (x = pr a b /\ y = pr t h) /\ io_chain x (run_step S) y -> h ec. K"
			(all-of '(x y t h) '(bi1i (!! lct_onAt x y t h))))
		(theorem F pub lct_onHere ((S K class) (a b set)) #"pr a b e. lct_on S K -> b ec. K"
			(wits `((x ,P2) (y ,P2) (t ,V) (h ,V))
				`(mpbid (Lsyl xClel ,(raw (at 4 4)))
					(Lmpd (iand (iand ,(at 4 1) ,(to (at 4 2) (cong2 (at 4 3) (at 4 4)))) (Lsyl ioR0 ,(to (at 4 2) (at 4 1))))
						(Lsyl (!! lct_onUse x y t h) ,(up 4))))))

		# The same of a state and its history as 1 set
		(def F local lct_ahead ((S K class) (dummy v y t h set)) class #"{v | A. y A. t A. h (y = pr t h /\ io_chain v (run_step S) y -> h ec. K)}")
		(theorem F lct_aheadAt ((S K class) (v set) (bound y t h set))
			#"v ec. lct_ahead S K <-> A. y A. t A. h (y = pr t h /\ io_chain v (run_step S) y -> h ec. K)"
			'(!! mBeta x @ !! aleqd y @ !! aleqd t @ !! aleqd h @ imeq1d @ aneq2d @ !! exeqd n foldInit))
		(theorem F lct_aheadUse ((S K class) (v set) (bound y t h set)) #"v ec. lct_ahead S K -> y = pr t h /\ io_chain v (run_step S) y -> h ec. K"
			(all-of '(y t h) '(bi1i (!! lct_aheadAt y t h))))
		(theorem F lct_onAhead ((S K class) (a b v set)) #"pr a b e. lct_on S K /\ v = pr a b -> v ec. lct_ahead S K"
			`(Lsyl (bi2i (!! lct_aheadAt y t h)) @ !! iald y @ !! iald t @ !! iald h @ exp
				,(wits `((x ,V))
					`(Lmpd (iand (iand (mEqTrd anr ,(snd (up 2))) ,(fst (at 2 1))) (mpbird (Lsyl (!! exeqd n foldInit) ,(raw 'anr)) ,(snd (at 2 1))))
						(Lsyl (!! lct_onUse x y t h) ,(fst (up 2)))))))
		(theorem F lct_onFrom ((G wff) (S K class) (a b set) (bound x v set) (hk #"G -> b ec. K")
				(hs #"(G /\ x = pr a b) /\ iterEdge x v (run_step S) -> v ec. lct_ahead S K"))
			#"G -> pr a b e. lct_on S K"
			`(Lsyl (bi2i (!! lct_onAt x y t h)) @ !! iald x @ !! iald y @ !! iald t @ !! iald h @ exp
				,(split-ex '(Lsyl (!! io_chainHead v) (Lsyl anr anr))
					`(mpbird (Lsyl xClel ,(raw (snd (inj (tr2 (snd (fst (at 2 1))) `(mEqTrd anr ,(fst (fst (at 2 1))))))))) (Lsyl hk ,(up 2)))
					'(v)
					`(Lmpd (iand ,(snd (fst (at 2 1))) ,(snd 'anr))
						(Lsyl (!! lct_aheadUse y t h) (Lsyl hs (iand (iand ,(up 2) ,(fst (fst (at 2 1)))) ,(fst 'anr))))))))
		(theorem F pub lct_onStep ((G wff) (S K class) (a b set) (bound e u d set) (hk #"G -> b ec. K") (hn #"G -> ~ run_ub S a")
				(hs #"(G /\ pr a (pr e u) e. S) /\ (e = mz /\ d = b \/ ~ e = mz /\ d = pr e b) -> pr u d e. lct_on S K"))
			#"G -> pr a b e. lct_on S K"
			`(!! lct_onFrom x v hk
				,(uses2 '(x1 y1) `(Lsyl (!! xRelE x1 y1 ,V ,V) (Lsyl (bi1i xEdge) anr)) '(s1 g e u d)
					(note (inj (tr2 (fst (fst 'anr)) `(mEqTrd ,(fst (at 2 1)) ,(snd (fst (up 2))))))
						(split (snd (at 3 2))
							`(Lsyl lct_onAhead (iand
								(Lsyl hs (iand (iand ,(fst (fst (up 4))) (sylc xElL (Lsyl xEq1 ,(fst (at 4 3))) ,(fst 'anr)))
									(mpbid (oreqd (aneq2d (Lsyl Teqeq2 ,(snd (at 4 3)))) (aneq2d (Lsyl Teqeq2 (Lsyl xEq2 ,(snd (at 4 3)))))) ,(snd 'anr))))
								,(tr2 (snd (at 4 1)) (snd (fst (at 4 2))))))
							`(sylc absurd (Lsyl hn ,(fst (fst (up 4)))) (mpbid (Lsyl abpS_ubCong ,(fst (at 4 3))) ,(fst 'anr))))))))

		(theorem F lct_onDet ((S K class) (a b c set)) #"iterEdge a c (obl_det S) /\ pr c b e. lct_on S K -> pr a b e. lct_on S K"
			`(!! lct_onStep e u d (Lsyl lct_onHere anr) (Lsyl obl_detNoUb anl)
				,(note `(Lsyl obl_detOnly (iand ,(fst (fst (up 1))) ,(snd (up 1))))
					(split (at 1 0)
						`(sylc xElL ,(cong2 `(opsSym ,(snd (at 2 1))) `(opsSym ,(snd 'anr))) ,(snd (fst (fst (up 2)))))
						`(sylc absurd ,(fst 'anr) ,(fst (at 2 1)))))))
		(def F local lct_back ((S K class) (a b set) (dummy v set)) class #"{v | pr v b e. lct_on S K -> pr a b e. lct_on S K}")
		(theorem F lct_backAt ((S K class) (a b v set)) #"v ec. lct_back S K a b <-> (pr v b e. lct_on S K -> pr a b e. lct_on S K)"
			'(!! mBeta x (imeq1d (Lsyl obl_elL (Lsyl xEq1 (bi2i mSetEq))))))
		(theorem F lct_backStep ((G wff) (S K class) (a b v w set))
			#"(G /\ v ec. lct_back S K a b) /\ iterEdge v w (obl_det S) -> w ec. lct_back S K a b"
			`(Lsyl (bi2i lct_backAt) (exp (Lmpd (Lsyl lct_onDet (iand ,(snd (up 1)) anr)) (Lsyl (bi1i lct_backAt) ,(snd (fst (up 1))))))))
		(theorem F pub lct_onRuns ((S K class) (a b c m set)) #"foldVal a (obl_det S) m c /\ pr c b e. lct_on S K -> pr a b e. lct_on S K"
			'(Lmpd anr (Lsyl (bi1i lct_backAt) (Lsyl (!! xReach v w lct_backStep) (iand (iand (La1i tru) (Lsyl (bi2i lct_backAt) (La1i Lid))) anl)))))
		(theorem F pub lct_onExpand ((S K N class) (a b set)) #"pr a b e. blp_expand S (lct_on S K) N -> pr a b e. lct_on S K"
			(uses '(c m) '(!! blp_count c m) `(Lsyl lct_onRuns ,(snd 'anr))))

		# no context has the step, whose bound names are in use
		(theorem F lct_noStep ((P L class) (p set)) #"pr mz p e. yb_step P L -> mz = u1"
			(named `(Lmpd (!! xRelE s1 t1 ,(num 0) ,V) (La1i
				,(foldr (λ (x k) `(!! eex ,x ,k))
					`(imp (Lcom12 ,(foldr (λ (x k) `(!! eex ,x ,k))
						`(exp (sylc absurd (La1i (xPairNe ,V)) (mEqTrd (opsSym ,(fst (fst 'anl))) ,(fst 'anr)))) '(m1 g1 k1 e1 r1))))
					'(s1 t1))))))
		(theorem F lct_ubNe ((S class) (a set)) #"run_ub S a -> ~ a = mz" (with-dummies (p) 'anl))
		(theorem F pub lct_onEnd ((P L K class) (a b set)) #"a = mz /\ b ec. K -> pr a b e. lct_on (yb_step P L) K"
			`(!! lct_onStep e u d anr (Lsyl (Lsyl (ax_mp lct_ubNe con3) notnot1) anl)
				,(wits `((p ,P2))
					`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lct_noStep (sylc xElL ,(cong2 (fst (fst (up 2))) '(opsSym anr)) ,(snd (up 2))))))))
	))
