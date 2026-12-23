# Runs of the output on 2 names of its own
(define-library (backend object proof regs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof jumps) F) backend/object/proof/jumps:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/regs"))
		(import-unit F backend/object/proof/jumps:F)
		(define V 'xSetS)
		(define Z (num 0))
		(define word (pS (num 0) (num 64)))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		(def F obl_regs ((L A G P Q K T Z Y class)) wff #"obl_env L A G T P Q /\ ((Z = mz \/ pr mz Z e. T) /\ (Y = mz \/ pr (ms (ms K)) Y e. T))")
		(theorem F pub obl_regsLow ((L A G P Q K T U X Y class) (hU #"xSet U")) #"obl_regs L A G P Q K T (pr U X) Y -> yb_at T mz U X"
			'(Lsyl (eor (Lsyl (absurd (xPairNe hU)) Lid) Lid) anrl))
		(theorem F pub obl_regsTop ((L A G P Q K T Z U X class) (hU #"xSet U")) #"obl_regs L A G P Q K T Z (pr U X) -> yb_at T (ms (ms K)) U X"
			'(Lsyl (eor (Lsyl (absurd (xPairNe hU)) Lid) Lid) anrr))

		# the entry Y, if known, of a name that is not the one set
		(define (keep set-x val set-y set-val eq ne at)
			`(Lmpd ,at (eord (La1i orl) (exp (orrd (mpbird (Lsyl ,(mps `(obl_setThere ,set-x ,val ,set-y ,set-val) eq ne) anl) anr))))))
		(theorem F obl_setLow ((L A G P Q K U X Z Y class) (t t2 set) (hU #"xSet U") (hX #"xSet X") (hP #"xSet P") (hQ #"xSet Q") (hY #"xSet Y") (hK #"xSet (ms (ms K))"))
			#"(obl_regs L A G P Q K t Z Y /\ pNat X) /\ ~ ms (ms K) = mz -> t2 = yb_set t mz (pr U X) -> obl_regs L A G P Q K t2 (pr U X) Y"
			`(exp (iand (Lsyl anl ,(mps '(obl_envTmp hU hX hP hQ) '(Lsyl anl (Lsyl anl anll)) '(iand anr (Lsyl anr anll))))
				(iand (orrd (Lsyl (obl_setHere ,Z (xSetP hU hX)) anr))
					,(keep Z '(xSetP hU hX) 'hK 'hY 'anr 'anlr '(Lsyl (Lsyl anr anr) (Lsyl anl anll)))))))
		# a name that the program has not, nor is it of the arena
		(theorem F obl_envOwn ((L A G P Q U X Y class) (t t2 set) (hU #"xSet U") (hX #"xSet X") (hP #"xSet P") (hQ #"xSet Q") (hY #"xSet Y"))
			#"(obl_env L A G t P Q /\ pNat X) /\ (obl_own G Y /\ (~ u1 = Y /\ ~ u2 = Y)) -> t2 = yb_set t Y (pr U X) -> obl_env L A G t2 P Q"
			(let ((env (λ (p) `(Lsyl ,p (Lsyl anl anll)))) (val '(xSetP hU hX))
					(there (λ (n hp ne at) `(mpbird ,(mps `(obl_setThere hY (xSetP hU hX) ,(num n) (xSetP ,word ,hp)) 'anr ne) ,at))))
				`(exp (iand
					(iand ,(mps '(obl_setEnv hY hU hX) 'anr '(Lsyl anr anll) (env '(Lsyl anl anl)))
						(mpbird (Lsyl congr_obl_names (iand ,same (iand ,same (iand ,same anr))))
							(Lsyl (obl_namesTmp hY ,val) (iand ,(env '(Lsyl anr anl)) (Lsyl anl anlr)))))
					(iand ,(there 1 'hP '(Lsyl (Lsyl anl anr) anlr) (env '(Lsyl anl anr)))
						,(there 2 'hQ '(Lsyl (Lsyl anr anr) anlr) (env '(Lsyl anr anr))))))))
		(theorem F obl_setTop ((L A G P Q U X Z Y class) (t t2 k set) (hU #"xSet U") (hX #"xSet X") (hP #"xSet P") (hQ #"xSet Q") (hZ #"xSet Z"))
			#"(obl_regs L A G P Q k t Z Y /\ pNat X) /\ (obl_own G (ms (ms k)) /\ ~ k = mz) -> t2 = yb_set t (ms (ms k)) (pr U X) -> obl_regs L A G P Q k t2 Z (pr U X)"
			`(exp (iand
				,(mps '(obl_envOwn hU hX hP hQ obl_ms2Set) '(Lsyl (iand (iand (Lsyl anl anll) anlr) (iand anrl (iand (La1i obl_ne1) (Lsyl obl_ne2 anrr)))) anl) 'anr)
				(iand ,(keep 'obl_ms2Set '(xSetP hU hX) Z 'hZ 'anr '(La1i (mt Teqcom (obl_msNeC obl_msSet))) '(Lsyl (Lsyl anl anr) (Lsyl anl anll)))
					(orrd (Lsyl (obl_setHere obl_ms2Set (xSetP hU hX)) anr))))))

		(def F obl_on ((S R L A G P Q K Z Y J class) (m b set) (dummy g set)) wff
			#"A. g (obl_regs L A G P Q K g Z Y -> pr (yb_state m g J) b e. obl_expand S R)")
		# in ((C /\ the layout) /\ the rest) /\ the names at g, what hd says of them, and the rest there
		(define here '(Lsyl hd (iand (Lsyl anl anll) anr)))
		(define env '(Lsyl anl (Lsyl anl (Lsyl anl anr))))
		(define rest '(Lmpd anr (Lsyl (!! eal g) anlr)))
		(define (on-let set-x lay set-env ne)
			`(exp (exp (!! iald g (exp ,(mps `(!! obl_runLet h ,set-x hF hJ (xSetP hU hX))
				`(iand (iand (Lsyl ,lay (Lsyl anr anll)) ,env) (iand ,(fst here) (iand ,(pth here 'anr 'anl) (La1i (xPairNe hU)))))
				`(!! iald h (exp (Lmpd
					,(mps set-env `(iand (iand anlr (Lsyl ,(pth here 'anr 'anr) anl)) ,ne) 'anr)
					(Lsyl (!! eal h) (Lsyl anlr anl)))))))))))
		(define not-low '(La1i (obl_msNeC obl_msSet)))
		(theorem F pub obl_onLow ((P D R L A G B E U X F J Z Y class) (m b k set) (bound g set) (C wff) (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hX #"xSet X") (hB #"xSet B") (hE #"xSet E") (hY #"xSet Y")
				(hd #"C /\ obl_regs L A G B E k g Z Y -> obl_does P D F g m U X"))
			#"C -> yb_layout P D -> obl_on (yb_step P D) R L A G B E k (pr U X) Y J m b -> obl_on (yb_step P D) R L A G B E k Z Y (yb_let mz F J) m b"
			(on-let Z 'Lid '(obl_setLow hU hX hB hE hY obl_ms2Set) not-low))
		(theorem F pub obl_onTop ((P D R L A G B E U X F J Z Y class) (m b k set) (bound g set) (C wff) (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hX #"xSet X") (hB #"xSet B") (hE #"xSet E") (hZ #"xSet Z")
				(hd #"C /\ obl_regs L A G B E k g Z Y -> obl_does P D F g m U X"))
			#"C -> yb_layout P D /\ (obl_own G (ms (ms k)) /\ ~ k = mz) -> obl_on (yb_step P D) R L A G B E k Z (pr U X) J m b -> obl_on (yb_step P D) R L A G B E k Z Y (yb_let (ms (ms k)) F J) m b"
			(on-let 'obl_ms2Set 'anl '(obl_setTop hU hX hB hE hZ) '(Lsyl (Lsyl anr (Lsyl anr anll)) anl)))
		(define (on-branch step)
			`(exp (exp (!! iald g (exp ,(mps `(,step hC hI hJ) `(iand (iand (Lsyl anr anll) ,env) ,here) rest))))))
		(theorem F pub obl_onThen ((P D R L A G B E C I J Z Y class) (m b k set) (bound g set) (H wff) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J")
				(hd #"H /\ obl_regs L A G B E k g Z Y -> yb_at g C (yb_bv u1) u1"))
			#"H -> yb_layout P D -> obl_on (yb_step P D) R L A G B E k Z Y I m b -> obl_on (yb_step P D) R L A G B E k Z Y (yb_branch C I J) m b"
			(on-branch 'obl_runBranch1))
		(theorem F pub obl_onElse ((P D R L A G B E C I J Z Y class) (m b k set) (bound g set) (H wff) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J")
				(hd #"H /\ obl_regs L A G B E k g Z Y -> yb_at g C (yb_bv u1) mz"))
			#"H -> yb_layout P D -> obl_on (yb_step P D) R L A G B E k Z Y J m b -> obl_on (yb_step P D) R L A G B E k Z Y (yb_branch C I J) m b"
			(on-branch 'obl_runBranch0))
		(theorem F pub obl_onJump ((P D R L A G B E L2 A2 G2 B2 E2 N C J Z Y class) (m b k set) (bound g set) (H wff) (hN #"xSet N") (hJ #"xSet J") (hC #"xSet C")
				(hd #"H /\ obl_regs L A G B E k g Z Y -> obl_enters P L2 A2 G2 B2 E2 N J g C"))
			#"H -> yb_layout P D -> obl_next (yb_step P D) R L2 A2 G2 B2 E2 J m b -> obl_on (yb_step P D) R L A G B E k Z Y (yb_jump N C) m b"
			`(exp (exp (!! iald g (exp ,(mps '(obl_entersRun hN hJ hC) `(iand (iand (Lsyl anr anll) ,env) ,here) 'anlr))))))

		# --The first step
		(theorem F obl_butEnv ((L A G T P Q K class)) #"obl_env L A G T P Q -> obl_regs L A (obl_but G K) P Q K T mz mz"
			`(iand (iand (iand anll (Lsyl obl_butNames anlr)) anr) (iand (orld ,same) (orld ,same))))
		(define (goes-let set-x set-env ne)
			(let ((given (λ (d . path) (apply pth (cons (at d 2) path)))))
				`(exp (exp ,(mps `(!! obl_goesLet h ,set-x hF hJ (xSetP hU hX)) 'anll
					`(iand (iand ,(given 3 'anl 'anl) ,(given 3 'anl 'anr 'anl 'anl 'anl))
						(iand ,(given 3 'anr 'anl) (iand ,(given 3 'anr 'anr 'anl) (La1i (xPairNe hU)))))
					`(!! iald h (exp (Lmpd
						,(mps set-env `(iand (iand (Lsyl obl_butEnv ,(given 4 'anl 'anr 'anl)) ,(given 4 'anr 'anr 'anr)) ,(ne (given 4 'anl 'anr 'anr))) 'anr)
						(Lsyl (!! eal h) (Lsyl anr anl))))))))))
		(theorem F pub obl_goesOnLow ((P D R L A G B E U X F J class) (a b m t k set) (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hX #"xSet X") (hB #"xSet B") (hE #"xSet E"))
			#"a = yb_state m t (yb_let mz F J) -> (yb_layout P D /\ (obl_env L A G t B E /\ ~ k = mz)) /\ obl_does P D F t m U X -> obl_on (yb_step P D) R L A (obl_but G k) B E k (pr U X) mz J m b -> obl_goes (yb_step P D) R a b"
			(goes-let Z `(obl_setLow hU hX hB hE ,Z obl_ms2Set) (λ (k-ne) not-low)))
		(theorem F pub obl_goesOnTop ((P D R L A G B E U X F J class) (a b m t k set) (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hX #"xSet X") (hB #"xSet B") (hE #"xSet E"))
			#"a = yb_state m t (yb_let (ms (ms k)) F J) -> (yb_layout P D /\ (obl_env L A G t B E /\ ~ k = mz)) /\ obl_does P D F t m U X -> obl_on (yb_step P D) R L A (obl_but G k) B E k mz (pr U X) J m b -> obl_goes (yb_step P D) R a b"
			(goes-let 'obl_ms2Set `(obl_setTop hU hX hB hE ,Z) (λ (k-ne) `(iand (La1i obl_butOwn) ,k-ne))))
		))
