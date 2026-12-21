# A fuel loop over a Nat fuel, stepping by `N` until a stop `D` or fuel `sx_Z`: whatever it returns, decoded by `Dc`, is
# reached by `foldVal` of `O` from the decoded start, given the step's bridge to `O`; partial correctness, no fuel bound
(define-library (bootstrap sx rec loop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx rec fn) F) bootstrap/sx/rec/fn:)
		(prefix (only (bootstrap sx enc enc) F) bootstrap/sx/enc/enc:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/rec/loop"))
		(import-unit F bootstrap/sx/rec/fn:F)
		(import-unit F bootstrap/sx/enc/enc:F)
		(define refl '(La1i mEqId))
		(define (up p k) (if (= k 0) p (up `(Lsyl ,p anl) (- k 1))))
		(define (iarg X u) `(Lsyl rec_appEqA (sylc ws_prEq ,refl (sylc ws_prEq ,X ,u))))

		# the states `foldVal` of `O` reaches from `s`
		(def F rec_reach ((O class) (s set) (dummy v n set)) class #"{v | E. n foldVal s O n v}")
		(theorem F pub rec_reachAt ((O class) (s b set) (bound n set)) #"b ec. rec_reach O s <-> E. n foldVal s O n b"
			'(!! mBeta v @ !! exeqd n foldR))
		(theorem F lp_cl0 ((Dc R P Q class) (bound x set)) #"P = Q -> (rec_app Dc P e. R <-> rec_app Dc Q e. R)"
			`(!! exeqd x @ aneq1d @ Teqeqd ,refl rec_appEqA))
		(theorem F lp_cl ((Dc R P Q class)) #"P = Q -> (rec_app Dc P e. R <-> rec_app Dc Q e. R)" (with-dummies (x) (quote lp_cl0)))
		(def F local lp_Q ((G A Dc O W X class) (s set) (dummy u n y set)) wff
			#"A. u A. n A. y (u ec. W -> y = rec_app Dc u -> foldVal s O n y -> rec_app Dc (rec_app G (ws_pr A (ws_pr X u))) e. rec_reach O s)")
		(theorem F lp_QEq ((G A Dc O W X Y class) (s set)) #"X = Y -> (lp_Q G A Dc O W X s <-> lp_Q G A Dc O W Y s)"
			`(!! aleqd u @ !! aleqd n @ !! aleqd y @ imeq2d @ imeq2d @ imeq2d @ Lsyl lp_cl ,(iarg 'Lid refl)))
		(def F local lp_P ((G A Dc O W class) (s set) (dummy f set)) class #"{f | sx_isNat f -> lp_Q G A Dc O W f s}")
		(theorem F lp_PAt ((G A Dc O W class) (s b set))
			#"b ec. lp_P G A Dc O W s <-> (sx_isNat b -> lp_Q G A Dc O W b s)"
			'(!! mBeta f @ imeqd (Lsyl sx_indCong (bi2i mSetEq)) (Lsyl lp_QEq (bi2i mSetEq))))
		# a returned state is reached in the steps that reached it
		(theorem F lp_base ((G A Dc O X class) (u s set) (bound n y set))
			#"rec_app G (ws_pr A (ws_pr X u)) = u -> y = rec_app Dc u -> foldVal s O n y -> rec_app Dc (rec_app G (ws_pr A (ws_pr X u))) e. rec_reach O s"
			'(exp @ exp @ Lsyl iex @ iand (mEqTrd (Lsyl anr anl) (Lsyl Teqcom (Lsyl rec_appEqA (Lsyl anl anl))))
				(Lsyl (bi2i rec_reachAt) (Lsyl iex anr))))
		(theorem F lp_inst0 ((G A Dc O W X class) (s t k w set) (bound u n y set))
			#"lp_Q G A Dc O W X s -> t ec. W -> w = rec_app Dc t -> foldVal s O k w -> rec_app Dc (rec_app G (ws_pr A (ws_pr X t))) e. rec_reach O s"
			`(Lsyl (! get y w _ _ (bi1d @ imeq2d @ imeqd (Teqeqd (bi2i mSetEq) ,refl) (imeqd foldR biidd)))
				(Lsyl (! get n k _ _ (bi1d @ !! aleqd y @ imeq2d @ imeq2d @ imeqd foldL biidd))
					(! get u t _ _ (bi1d @ !! aleqd n @ !! aleqd y @ imeqd rec_ecEq @ imeqd (Teqeqd ,refl (Lsyl rec_appEqA (bi2i mSetEq)))
						@ imeq2d @ Lsyl lp_cl ,(iarg refl '(bi2i mSetEq)))))))
		(theorem F lp_inst ((G A Dc O W X class) (s t k w set))
			#"lp_Q G A Dc O W X s -> t ec. W -> w = rec_app Dc t -> foldVal s O k w -> rec_app Dc (rec_app G (ws_pr A (ws_pr X t))) e. rec_reach O s"
			(with-dummies (u n y) (quote lp_inst0)))

		(theorem F pub rec_fuelFold ((G A Dc O W D F class) (q r set) (bound f u y w z e t n k set) (N (class u)) (Pd (class f))
				(hd #"sx_isNat f -> u ec. W -> u ec. D -> rec_app G (ws_pr A (ws_pr f u)) = u")
				(hz #"u ec. W -> ~ u ec. D -> rec_app G (ws_pr A (ws_pr sx_Z u)) = u")
				(hs #"sx_isNat f -> ~ f = sx_Z -> u ec. W -> ~ u ec. D -> rec_app G (ws_pr A (ws_pr f u)) = rec_app G (ws_pr A (ws_pr Pd N))")
				(hp #"sx_isNat f -> ~ f = sx_Z -> sx_isNat Pd /\ paLT (natv Pd) (natv f)")
				(hW #"u ec. W -> ~ u ec. D -> N e. W")
				(hb #"u ec. W -> ~ u ec. D -> y = rec_app Dc u -> E. w (w = rec_app Dc N /\ iterEdge y w O)"))
			#"sx_isNat F -> q ec. W -> r = rec_app Dc q -> rec_app Dc (rec_app G (ws_pr A (ws_pr F q))) e. rec_reach O r"
			# C5 = (((H /\ sx_isNat f) /\ u ec. W) /\ y = Dc u) /\ foldVal r O n y
			(lets ((fv 'anr) (yE '(Lsyl anr anl)) (uW '(Lsyl anr (Lsyl anl anl))) (Nf '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
					(H '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(done `(exp (Lmpd ,(up fv 1) (Lmpd ,(up yE 1) (Lsyl lp_base (Lmpd anr (Lmpd ,(up uW 1) (Lsyl hd ,(up Nf 1)))))))))
					(zero `(exp (Lmpd ,(up fv 2) (Lmpd ,(up yE 2)
						(Lsyl lp_base (mEqTrd ,(iarg 'anr refl) (Lmpd (Lsyl anr anl) (Lsyl hz ,(up uW 2)))))))))
					# C7 = (C5 /\ ~ u ec. D) /\ ~ f = sx_Z, then t = N /\ t ec. W, w = Dc N /\ y O w, zSucc n k, e = Pd
					(npd `(Lsyl anl (Lmpd anr (Lsyl hp ,(up Nf 2)))))
					(ieq `(Lmpd (Lsyl anr anl) (Lmpd ,(up uW 2) (Lmpd anr (Lsyl hs ,(up Nf 2))))))
					(tN '(Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anl anl)))))
					(tW '(Lsyl anr (Lsyl anr (Lsyl anl (Lsyl anl anl)))))
					(wD '(Lsyl anl (Lsyl anr (Lsyl anl anl))))
					(wE '(Lsyl anr (Lsyl anr (Lsyl anl anl))))
					(fk `(Lmpd ,wE (Lmpd (Lsyl anr anl) (Lsyl foldSucc ,(up fv 6)))))
					(L `(iand (iand ,(up Nf 6) ,(up 'anr 4)) anr))
					(ih `(Lmpd ,L (Lsyl (! get z e _ _ (bi1d (imeqd (aneq2d (Teqeq1d (bi2i mSetEq))) rec_ecEq))) ,(up H 6))))
					(qe `(Lmpd (mpbird (Lsyl sx_indCong anr) ,(up npd 4)) (Lsyl (bi1i lp_PAt) ,ih)))
					(wt `(mEqTrd ,wD (Lsyl Teqcom (Lsyl rec_appEqA ,tN))))
					(res `(Lmpd ,fk (Lmpd ,wt (Lmpd ,tW (Lsyl lp_inst ,qe)))))
					(eq `(mEqTrd ,(iarg 'anr tN) (Lsyl Teqcom ,(up ieq 4))))
					(step `(exp (Lmpd (Lmpd (Lsyl anr anl) (Lsyl hW ,(up uW 2))) (!! opsElim t @ exp
						(Lmpd (Lmpd ,(up yE 3) (Lmpd (Lsyl anr (Lsyl anl anl)) (Lsyl hb ,(up uW 3)))) (!! opsElim w @ exp
							(!! opsUseSucc k @ !! opsUse e (Lsyl sx_indSet ,(up npd 3)) (mpbid (Lsyl lp_cl ,eq) ,res))))))))
					(core `(casesd ,done (exp (casesd ,zero ,step)))))
				`(:steps
					(stp #"A. z ((sx_isNat f /\ ~ f = sx_Z) /\ z = Pd -> z ec. lp_P G A Dc O W r) -> f ec. lp_P G A Dc O W r"
						(Lsyl (bi2i lp_PAt) (exp (!! iald u @ !! iald n @ !! iald y @ exp @ exp @ exp ,core))))
					(dec #"(sx_isNat f /\ ~ f = sx_Z) /\ z = Pd -> pNat (natv z) /\ paLT (natv z) (natv f)"
						(iand (mpbird (Lsyl bNatCong (Lsyl natvEq anr)) (Lsyl natvNat (Lsyl anl (Lsyl (imp hp) anl))))
							(mpbird (Lsyl word_ltCongL (Lsyl natvEq anr)) (Lsyl anr (Lsyl (imp hp) anl)))))
					(ind #"f ec. lp_P G A Dc O W r" (!! rec_ind f z dec (Lsyl natvEq (bi2i mSetEq)) stp))
					(exp @ exp @ !! opsUse e (Lsyl sx_indSet (Lsyl anl anl)) @ !! opsUseZero k
						(mpbid (Lsyl lp_cl ,(iarg '(Lsyl anr anl) refl))
							(Lmpd (Lsyl foldZero anr) (Lmpd (Lsyl anr (Lsyl anl anl)) (Lmpd (Lsyl anr (Lsyl anl (Lsyl anl anl)))
								(Lsyl lp_inst (Lmpd (mpbird (Lsyl sx_indCong (Lsyl anr anl)) (Lsyl anl (Lsyl anl (Lsyl anl anl))))
									(Lsyl (bi1i lp_PAt) (La1i (! get f e _ _ (bi1d rec_ecEq) (!! ax_gen f ind))))))))))))))))
