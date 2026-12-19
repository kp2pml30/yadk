# The SX worklist iteration `r34-iter m f u` (binary fuel `f`, stopping early at a stop) against the old fold: from
# a state reached in `n` steps it reaches one stopped or reached in at least `n + natv f` steps, so with the fuel of
# `SX/top/fuel` the state it reaches from `r34-z0` is the old `r34_fin`. SX functions enter as graphs (`sxb_ap`)
(define-library (SX top iter)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX top fuel) F) SX/top/fuel:)
		(prefix (only (SX bridge ap) F) SX/bridge/ap:))
	(export F)
	(begin
		(define F (unit "SX/top/iter"))
		(import-unit F SX/top/fuel:F)
		(import-unit F SX/bridge/ap:F)
		(define (app f h . hs) (fold (λ (acc h) (list 'Lmpd h acc)) (list 'Lsyl f h) hs))
		(define (hyp n i) (if (= i n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (hyp (- n 1) i) 'anl)))
		(define (curry n pf) (if (<= n 1) pf (list 'exp (curry (- n 1) pf))))
		(define (up d p) (if (= d 0) p (list 'Lsyl (up (- d 1) p) 'anl)))
		(define (nat-of-fold fv) `(Lsyl indNatCv (Lsyl bkS_LfoldFin ,fv)))
		(define (ap-eq e) `(sylc sxb_apEq (La1i mEqId) ,e))
		(define (it-eq e1 e2) `(sylc sxtop_itCong ,e1 ,e2))
		(define G "((sxtop_hNx M T St Nx /\\ sxtop_hDn M T St Dn) /\\ sxtop_hIt T Nx Dn It)")
		(define (s . l) (apply string-append l))
		# The SX step `Nx`, stop test `Dn` and iteration `It` on states of type `T`, decoded by `St`: the bridges of
		# `r34-next` and `r34-done`, and the equations of `r34-iter` (at a stop it returns the state, else it splits
		# the fuel `B0 f` into 2 runs on `f`, `B1 f` into a step and 2 runs)
		(def F sxtop_hNx ((M T St Nx class) (dummy u set)) wff
			#"A. u (u ec. T -> (sxb_ap Nx u e. T /\ sxb_ap St (sxb_ap Nx u) = r34_next M (sxb_ap St u)))")
		(def F sxtop_hDn ((M T St Dn class) (dummy u set)) wff
			#"A. u (u ec. T -> (sxb_ap Dn u = sx_True <-> r34_done M (sxb_ap St u)))")
		(def F sxtop_hIt ((T Nx Dn It class) (dummy u f set)) wff
			(s "A. u (u ec. T -> ((A. f (sx_isNat f -> sxb_ap It (ws_pr f u) e. T) /\\ "
				"(sxb_ap Dn u = sx_True -> A. f (sx_isNat f -> sxb_ap It (ws_pr f u) = u))) /\\ "
				"(~ sxb_ap Dn u = sx_True -> (sxb_ap It (ws_pr sx_Z u) = u /\\ A. f (sx_isNat f -> "
				"(sxb_ap It (ws_pr (sx_B0 f) u) = sxb_ap It (ws_pr f (sxb_ap It (ws_pr f u))) /\\ "
				"sxb_ap It (ws_pr (sx_B1 f) u) = sxb_ap It (ws_pr f (sxb_ap It (ws_pr f (sxb_ap Nx u))))))))))"))
		(theorem F sxtop_elCong ((A B C class)) #"A = B -> (A e. C <-> B e. C)" '(!! exeqd x @ aneq1d Teqeq2))
		(theorem F sxtop_itCong ((It F G U V class))
			#"F = G -> U = V -> sxb_ap It (ws_pr F U) = sxb_ap It (ws_pr G V)"
			'(exp @ sylc sxb_apEq (La1i mEqId) @ sylc ws_prEq anl anr))
		# A universal over a type, or over `Nat`, at a class of it
		(theorem F sxtop_inst ((T U class) (bound u w set) (P (wff u)) (Q wff) (h #"u = U -> (P <-> Q)"))
			#"A. u (u ec. T -> P) -> U e. T -> Q"
			(let* ((uw '(Lsyl anl anl))
					(uT `(sylc ax_8b (Lsyl eqcom ,uw) (Lsyl anr anr)))
					(uU `(mEqTrd (Lsyl (bi2i mSetEq) ,uw) (Lsyl anl anr))))
				`(!! opsElim w @ exp @ Lmpd anr @ Lsyl (!! get u @ exp @ exp @ mpbid (Lsyl h ,uU) (Lmpd ,uT (Lsyl anr anl)))
					anl)))
		(theorem F sxtop_instN ((F class) (bound f w set) (P (wff f)) (Q wff) (h #"f = F -> (P <-> Q)"))
			#"A. f (sx_isNat f -> P) -> sx_isNat F -> Q"
			(let* ((fF '(mEqTrd (Lsyl (bi2i mSetEq) (Lsyl anl anl)) (Lsyl anl anr)))
					(nf `(mpbird (Lsyl sx_indCong ,fF) (Lsyl anr anr))))
				`(exp @ Lmpd (Lsyl sx_indSet anr) @ !! opsElim w @ exp @ Lmpd (iand anr (Lsyl anr anl)) @
					Lsyl (!! get f @ exp @ exp @ mpbid (Lsyl h ,fF) (Lmpd ,nf (Lsyl anr anl))) (Lsyl anl anl))))
		# The hypotheses at classes
		(define CL '(Lmpd anr (Lsyl (!! eal u) anl)))
		(define dnU `(Lsyl Teqeq1 ,(ap-eq 'Lid)))
		(theorem F sxtop_nx ((M T St Nx U class))
			#"sxtop_hNx M T St Nx -> U e. T -> (sxb_ap Nx U e. T /\ sxb_ap St (sxb_ap Nx U) = r34_next M (sxb_ap St U))"
			`(!! sxtop_inst u w (aneqd (Lsyl sxtop_elCong ,(ap-eq 'Lid))
				(Teqeqd ,(ap-eq (ap-eq 'Lid)) (Lsyl r34t_nextEq ,(ap-eq 'Lid))))))
		(theorem F sxtop_dn ((M T St Dn U class))
			#"sxtop_hDn M T St Dn -> U e. T -> (sxb_ap Dn U = sx_True <-> r34_done M (sxb_ap St U))"
			`(!! sxtop_inst u w (bieqd ,dnU (Lsyl r34h_doneCong ,(ap-eq 'Lid)))))
		(theorem F sxtop_itT ((T Nx Dn It F U class))
			#"sxtop_hIt T Nx Dn It -> U e. T -> sx_isNat F -> sxb_ap It (ws_pr F U) e. T"
			`(Lsyl (!! sxtop_inst u w (imeq2d (Lsyl sxtop_elCong ,(it-eq '(La1i mEqId) 'Lid))))
				(!! iald u @ exp @ Lsyl (!! sxtop_instN f w (Lsyl sxtop_elCong ,(it-eq 'Lid '(La1i mEqId)))) @
					Lsyl anl @ Lsyl anl ,CL)))
		(theorem F sxtop_itD ((T Nx Dn It F U class))
			#"sxtop_hIt T Nx Dn It -> U e. T -> sxb_ap Dn U = sx_True -> sx_isNat F -> sxb_ap It (ws_pr F U) = U"
			`(Lsyl (!! sxtop_inst u w (imeqd ,dnU (imeq2d (Teqeqd ,(it-eq '(La1i mEqId) 'Lid) Lid))))
				(!! iald u @ exp @ exp @ Lsyl (!! sxtop_instN f w (Lsyl Teqeq1 ,(it-eq 'Lid '(La1i mEqId)))) @
					Lmpd anr @ Lsyl anr @ Lsyl anl @ Lsyl ,CL anl)))
		(theorem F sxtop_itZ ((T Nx Dn It U class))
			#"sxtop_hIt T Nx Dn It -> U e. T -> ~ sxb_ap Dn U = sx_True -> sxb_ap It (ws_pr sx_Z U) = U"
			(with-dummies (f) `(Lsyl (!! sxtop_inst u w (imeqd (noteqd ,dnU) (Teqeqd ,(it-eq '(La1i mEqId) 'Lid) Lid)))
				(!! iald u @ exp @ exp @ Lsyl anl @ Lmpd anr @ Lsyl anr @ Lsyl ,CL anl))))
		(theorem F sxtop_itB ((T Nx Dn It F U class))
			(s "sxtop_hIt T Nx Dn It -> U e. T -> ~ sxb_ap Dn U = sx_True -> sx_isNat F -> "
				"(sxb_ap It (ws_pr (sx_B0 F) U) = sxb_ap It (ws_pr F (sxb_ap It (ws_pr F U))) /\\ "
				"sxb_ap It (ws_pr (sx_B1 F) U) = sxb_ap It (ws_pr F (sxb_ap It (ws_pr F (sxb_ap Nx U)))))")
			(let* ((m '(La1i mEqId))
					(hf `(aneqd (Teqeqd ,(it-eq '(Lsyl sx_B0_eq Lid) m) ,(it-eq 'Lid (it-eq 'Lid m)))
						(Teqeqd ,(it-eq '(Lsyl sx_B1_eq Lid) m) ,(it-eq 'Lid (it-eq 'Lid m)))))
					(hu `(imeqd (noteqd ,dnU) (imeq2d (aneqd (Teqeqd ,(it-eq m 'Lid) ,(it-eq m (it-eq m 'Lid)))
						(Teqeqd ,(it-eq m 'Lid) ,(it-eq m (it-eq m (ap-eq 'Lid)))))))))
				`(Lsyl (!! sxtop_inst u w ,hu)
					(!! iald u @ exp @ exp @ Lsyl (!! sxtop_instN f w ,hf) @ Lsyl anr @ Lmpd anr @ Lsyl anr @ Lsyl ,CL anl))))
		# `X` is a stopped state or one reached in at least `C` steps
		(def F local sxtop_rk ((M C X class) (dummy z n s set)) wff
			#"E. z E. n E. s (((z = r34_z0 /\ foldVal z (r34_R M) n s) /\ s = X) /\ (r34_done M s \/ word_le C n))")
		# witnesses through fresh copies, since `C` may name `n`
		(theorem F sxtop_rkI ((M C X class) (z n s set))
			#"((z = r34_z0 /\ foldVal z (r34_R M) n s) /\ s = X) /\ (r34_done M s \/ word_le C n) -> sxtop_rk M C X"
			(let* ((c '(Lsyl anl (Lsyl anl anl))) (A `(Lsyl anl ,c)) (F0 `(Lsyl anl ,A))
					(ez '(Lsyl anr (Lsyl anl anl))) (en '(Lsyl anr anl)) (es 'anr)
					(sS `(Lsyl (bi2i mSetEq) ,es))
					(fv `(mpbird (Lsyl foldR ,es) (mpbird (Lsyl foldL ,en) (mpbird (Lsyl bkS_LfoldBase ,ez) (Lsyl anr ,F0)))))
					(dj `(Lmpd (Lsyl anr ,c) (eord (exp (orld (mpbird (Lsyl r34h_doneCong ,(up 1 sS)) anr)))
						(exp (orrd (r34h_leEq anr (La1i mEqId) (opsSym (Lsyl (bi2i mSetEq) ,(up 1 en))))))))))
				`(!! opsUse z1 (La1i bkS_Lcp) @ !! opsUse n1 (La1i bkS_Lcp) @ !! opsUse s1 (La1i bkS_Lcp) @
					Lsyl (!! iex z1) @ Lsyl (!! iex n1) @ Lsyl (!! iex s1) @
					iand (iand (iand (mEqTrd (Lsyl (bi2i mSetEq) ,ez) (Lsyl anl ,F0)) ,fv) (mEqTrd ,sS (Lsyl anr ,A))) ,dj)))
		(theorem F sxtop_rk0 ((M X class) (z n s set))
			#"((z = r34_z0 /\ foldVal z (r34_R M) n s) /\ s = X) -> sxtop_rk M n X"
			`(Lsyl sxtop_rkI (iand Lid (orrd (r34h_leRefl ,(nat-of-fold '(Lsyl anr anl)))))))
		(theorem F sxtop_rkX ((M C X Y class)) #"X = Y -> (sxtop_rk M C X <-> sxtop_rk M C Y)"
			'(!! exeqd z @ !! exeqd n @ !! exeqd s @ aneq1d @ aneq2d Teqeq2))
		(theorem F sxtop_rkC ((M A B X class)) #"A = B -> (sxtop_rk M A X <-> sxtop_rk M B X)"
			'(!! exeqd z @ !! exeqd n @ !! exeqd s @ aneq2d @ oreqd biidd (sylc r34h_leCong Lid (La1i mEqId))))
		(theorem F sxtop_rkMono ((G wff) (M A B X class) (nb #"G -> pNat B") (h #"G -> sxtop_rk M A X")
				(le #"G -> word_le B A"))
			#"G -> sxtop_rk M B X"
			`(Lmpd h @ !! opsElim z @ !! opsElim n @ !! opsElim s @ exp @ Lsyl sxtop_rkI @ iand (Lsyl anl anr)
				(Lmpd (Lsyl anr anr) (eord (exp (Lsyl orl anr))
					(exp (orrd (r34h_leTr ,(up 2 'nb) ,(up 2 'le) anr)))))))
		# One more step
		(theorem F sxtop_rkStep ((M A X class)) #"pNat A -> sxtop_rk M A X -> sxtop_rk M (ms A) (r34_next M X)"
			(let* ((zz '(Lsyl anl (Lsyl anl (Lsyl anl anr)))) (fv '(Lsyl anr (Lsyl anl (Lsyl anl anr))))
					(sX '(Lsyl anr (Lsyl anl anr)))
					(nx `(Lsyl r34_nextS (mpbid (Lsyl r34h_doneCong ,(up 1 sX)) anr)))
					(cd `(exp (Lsyl sxtop_rkI (iand (iand (iand ,(up 1 zz) ,(up 1 fv)) (mEqTrd ,(up 1 sX) (opsSym ,nx)))
						(Lsyl orl anr)))))
					(zS '(Lsyl anr anl)) (E 'anr)
					(fv1 `(Lmpd ,E (Lmpd ,zS (Lsyl foldSucc ,(up 3 fv)))))
					(sN `(mEqTrd (Lsyl (bi1i r34_RAt) ,E) (Lsyl r34t_nextEq ,(up 3 sX))))
					(le `(r34h_leEq (r34h_leS ,(up 3 'anl) (Lsyl anr (Lsyl anl anl))) (La1i mEqId)
						(opsSym (Lsyl mSuccBridge ,zS))))
					(cw `(exp (!! opsUse n2 (La1i successorExists) @ !! opsUse s2 (La1i (!! eal s r34_Rtot)) @
						Lsyl sxtop_rkI (iand (iand (iand ,(up 3 zz) ,fv1) ,sN) (orrd ,le))))))
				`(!! opsElim z @ !! opsElim n @ !! opsElim s @ exp @ Lmpd (Lsyl anr anr) (eord ,cd ,cw))))
		# The claim for fuel `F`, from every typed state reached in `n` steps
		(def F local sxtop_iQ ((M T St It F class) (dummy u z n s set)) wff
			(s "A. u A. z A. n A. s ((u ec. T /\\ ((z = r34_z0 /\\ foldVal z (r34_R M) n s) /\\ s = sxb_ap St u)) -> "
				"sxtop_rk M (pAdd n (natv F)) (sxb_ap St (sxb_ap It (ws_pr F u))))"))
		(theorem F sxtop_iQcong ((M T St It F G class))
			#"F = G -> (sxtop_iQ M T St It F <-> sxtop_iQ M T St It G)"
			`(!! aleqd u @ !! aleqd z @ !! aleqd n @ !! aleqd s @ imeq2d @
				bitrd (Lsyl sxtop_rkC (Taddeq2d (Lsyl natvEq Lid))) (Lsyl sxtop_rkX ,(ap-eq (it-eq 'Lid '(La1i mEqId))))))
		(theorem F sxtop_iQi ((M T St It F U class) (bound z n s set))
			(s "sxtop_iQ M T St It F -> ((z = r34_z0 /\\ foldVal z (r34_R M) n s) /\\ s = sxb_ap St U) -> U e. T -> "
				"sxtop_rk M (pAdd n (natv F)) (sxb_ap St (sxb_ap It (ws_pr F U)))")
			(let* ((uU '(Lsyl anl anr))
					(prem `(iand (Lsyl anr anr) (iand (Lsyl anl (Lsyl anr anl))
						(mEqTrd (Lsyl anr (Lsyl anr anl)) (opsSym ,(ap-eq uU))))))
					(inst '(Lsyl (!! eal s) @ Lsyl (!! eal n) @ Lsyl (!! eal z) @ Lsyl (!! eal u) (Lsyl anl anl))))
				`(exp @ !! opsElim u @ exp @
					mpbid (Lsyl sxtop_rkX ,(ap-eq (it-eq '(La1i mEqId) uU))) (Lmpd ,prem ,inst))))
		# 2 runs on fuel `X`
		(theorem F sxtop_dbl ((M T St Nx Dn It X U class) (bound z n s set))
			(s "sxtop_hDn M T St Dn -> sxtop_hIt T Nx Dn It -> sxtop_iQ M T St It X -> sx_isNat X -> U e. T -> "
				"((z = r34_z0 /\\ foldVal z (r34_R M) n s) /\\ s = sxb_ap St U) -> "
				"sxtop_rk M (pAdd n (Tb0 (natv X))) (sxb_ap St (sxb_ap It (ws_pr X (sxb_ap It (ws_pr X U)))))")
			(let* ((p (λ (i) (hyp 6 i)))
					(t1 (app 'sxtop_itT (p 2) (p 5) (p 4)))
					(r1 (app 'sxtop_iQi (p 3) (p 6) (p 5)))
					(q (λ (x) (up 2 x)))
					(A2 '(Lsyl anl (Lsyl anr anl))) (F2 `(Lsyl anl ,A2)) (sE2 `(Lsyl anr ,A2))
					(dU1 `(mpbid (Lsyl r34h_doneCong ,sE2) anr))
					(dn1 `(mpbird ,(app 'sxtop_dn (q (p 1)) (q t1)) ,dU1))
					(e1 (app 'sxtop_itD (q (p 2)) (q t1) dn1 (q (p 4))))
					(cd `(exp (Lsyl sxtop_rkI (iand (iand ,F2 (mEqTrd ,sE2 (opsSym ,(ap-eq e1)))) (Lsyl orl anr)))))
					(r2 (app 'sxtop_iQi (q (p 3)) A2 (q t1)))
					(pv `(Lsyl natvNat ,(q (p 4))))
					(pn (nat-of-fold `(Lsyl anr (Lsyl anl ,(q (p 6))))))
					(pn2 (nat-of-fold `(Lsyl anr ,F2)))
					(le1 `(r34h_leAddR (sylc pAddNat ,pn ,pv) ,pn2 ,pv anr))
					(le `(r34h_leEq ,le1 (Daddass ,pn ,pv ,pv) (La1i mEqId)))
					(cw `(exp (sxtop_rkMono (sylc pAddNat ,pn (sylc pAddNat ,pv ,pv)) ,r2 ,le))))
				(curry 6 `(Lmpd ,r1 @ !! opsElim z2 @ !! opsElim n2 @ !! opsElim s2 @ exp @
					Lmpd (Lsyl anr anr) (eord ,cd ,cw)))))
		# The induction steps
		(define (state-parts)
			(list '(Lsyl sx_elOf (Lsyl anl anr)) '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr)) '(Lsyl anr anr)))
		(theorem F sxtop_iZ ((M T St Nx Dn It class)) (s G " -> sxtop_iQ M T St It sx_Z")
			(let* ((parts (state-parts)) (uT (car parts)) (F0 (cadr parts)) (sE (caddr parts))
					(gI '(Lsyl anr anl)) (fv `(Lsyl anr ,F0)) (pn (nat-of-fold fv))
					(eqZ `(casesda ,(app 'sxtop_itD (up 1 gI) (up 1 uT) 'anr '(La1i sx_isNat_Z))
						,(app 'sxtop_itZ (up 1 gI) (up 1 uT) 'anr)))
					(E `(mEqTrd (Taddeq2d (La1i natv_Z)) (Dadd02 ,pn)))
					(le `(r34h_leEq (r34h_leRefl ,pn) (opsSym ,E) (La1i mEqId))))
				`(!! iald u @ !! iald z @ !! iald n @ !! iald s @ exp @
					Lsyl sxtop_rkI (iand (iand ,F0 (mEqTrd ,sE (opsSym ,(ap-eq eqZ)))) (orrd ,le)))))
		# At a stop the run returns the state, reached as it is
		(define (done-case gD gI uT F0 sE nF)
			(let* ((e (app 'sxtop_itD (up 1 gI) (up 1 uT) 'anr (up 1 nF)))
					(dS `(mpbid ,(app 'sxtop_dn (up 1 gD) (up 1 uT)) anr))
					(ds `(mpbird (Lsyl r34h_doneCong ,(up 1 sE)) ,dS)))
				`(Lsyl sxtop_rkI (iand (iand ,(up 1 F0) (mEqTrd ,(up 1 sE) (opsSym ,(ap-eq e)))) (orld ,ds)))))
		(theorem F sxtop_iB0 ((M T St Nx Dn It X class))
			(s "sx_isNat X -> ~ X = sx_Z -> (" G " -> sxtop_iQ M T St It X) -> " G " -> sxtop_iQ M T St It (sx_B0 X)")
			(let* ((k (λ (i) (list 'Lsyl (hyp 4 i) 'anl)))
					(g (k 4)) (gD `(Lsyl anr (Lsyl anl ,g))) (gI `(Lsyl anr ,g)) (iqX `(Lmpd ,g ,(k 3)))
					(nX (k 1)) (nz (k 2))
					(parts (state-parts)) (uT (car parts)) (F0 (cadr parts)) (sE (caddr parts)) (st (cadddr parts))
					(nB0 `(sylc sx_isNat_B0 ,nX ,nz))
					(e `(Lsyl anl ,(app 'sxtop_itB (up 1 gI) (up 1 uT) 'anr (up 1 nX))))
					(d (app 'sxtop_dbl (up 1 gD) (up 1 gI) (up 1 iqX) (up 1 nX) (up 1 uT) (up 1 st)))
					(cE `(Taddeq2d (sylc natv_B0 ,(up 1 nX) ,(up 1 nz))))
					(nd `(mpbird (Lsyl sxtop_rkC ,cE) (mpbird (Lsyl sxtop_rkX ,(ap-eq e)) ,d))))
				(curry 4 `(!! iald u @ !! iald z @ !! iald n @ !! iald s @ exp @
					casesda ,(done-case gD gI uT F0 sE nB0) ,nd))))
		(theorem F sxtop_iB1 ((M T St Nx Dn It X class))
			(s "sx_isNat X -> (" G " -> sxtop_iQ M T St It X) -> " G " -> sxtop_iQ M T St It (sx_B1 X)")
			(let* ((k (λ (i) (list 'Lsyl (hyp 3 i) 'anl)))
					(g (k 3)) (gN `(Lsyl anl (Lsyl anl ,g))) (gD `(Lsyl anr (Lsyl anl ,g))) (gI `(Lsyl anr ,g))
					(iqX `(Lmpd ,g ,(k 2))) (nX (k 1))
					(parts (state-parts)) (uT (car parts)) (F0 (cadr parts)) (st (cadddr parts))
					(sE (caddr parts)) (fv `(Lsyl anr ,F0))
					(nB1 `(Lsyl sx_isNat_B1 ,nX))
					# in the case not stopped
					(e `(Lsyl anr ,(app 'sxtop_itB (up 1 gI) (up 1 uT) 'anr (up 1 nX))))
					(nxs (app 'sxtop_nx (up 1 gN) (up 1 uT)))
					(pn (nat-of-fold (up 1 fv)))
					(r1 `(mpbird (Lsyl sxtop_rkX (Lsyl anr ,nxs)) (sylc sxtop_rkStep ,pn (Lsyl sxtop_rk0 ,(up 1 st)))))
					(w (λ (x) (up 2 x)))
					(A2 '(Lsyl anl (Lsyl anr anl))) (F2 `(Lsyl anl ,A2)) (sE2 `(Lsyl anr ,A2))
					(tN `(Lsyl anl ,nxs))
					(dN `(mpbid (Lsyl r34h_doneCong ,sE2) anr))
					(dn1 `(mpbird ,(app 'sxtop_dn (w (up 1 gD)) (w tN)) ,dN))
					(e1 (app 'sxtop_itD (w (up 1 gI)) (w tN) dn1 (w (up 1 nX))))
					(eqT `(mEqTrd ,(w e) (mEqTrd ,(it-eq '(La1i mEqId) e1) ,e1)))
					(cd `(exp (Lsyl sxtop_rkI (iand (iand ,F2 (mEqTrd ,sE2 (opsSym ,(ap-eq eqT)))) (Lsyl orl anr)))))
					(d (app 'sxtop_dbl (w (up 1 gD)) (w (up 1 gI)) (w (up 1 iqX)) (w (up 1 nX)) (w tN) A2))
					(d2 `(mpbird (Lsyl sxtop_rkX ,(ap-eq (w e))) ,d))
					(pv `(Lsyl natvNat ,(w (up 1 nX)))) (pW `(sylc pAddNat ,pv ,pv)) (pn1 (w pn))
					(pn2 (nat-of-fold `(Lsyl anr ,F2)))
					(le1 `(r34h_leAddR (Lsyl pSuccNat ,pn1) ,pn2 ,pW anr))
					(eC `(mEqTrd (DaddS1 ,pn1 ,pW) (mEqTrd (opsSym (DaddS2 ,pn1 ,pW))
						(opsSym (Taddeq2d (Lsyl natv_B1 ,(w (up 1 nX))))))))
					(nb `(sylc pAddNat ,pn1 (Lsyl natvNat (Lsyl sx_isNat_B1 ,(w (up 1 nX))))))
					(cw `(exp (sxtop_rkMono ,nb ,d2 (r34h_leEq ,le1 ,eC (La1i mEqId)))))
					(nd `(Lmpd ,r1 @ !! opsElim z2 @ !! opsElim n2 @ !! opsElim s2 @ exp @
						Lmpd (Lsyl anr anr) (eord ,cd ,cw))))
				(curry 3 `(!! iald u @ !! iald z @ !! iald n @ !! iald s @ exp @
					casesda ,(done-case gD gI uT F0 sE nB1) ,nd))))
		(theorem F sxtop_iAll ((M T St Nx Dn It F class)) (s "sx_isNat F -> " G " -> sxtop_iQ M T St It F")
			(let* ((H '(imeq2d (Lsyl sxtop_iQcong Lid)))
					(ih (λ (p) `(Lsyl (!! sx_abE y v ,H) (Lsyl sx_elOf ,p))))
					(hz `(ax_mp sxtop_iZ (ax_mp sx_Z_set (!! sx_abI y v ,H))))
					(h0 `(exp (exp (sylc (!! sx_abI y v ,H) (La1i (ax_mp ws_setSet sx_B0_set))
						,(app 'sxtop_iB0 '(Lsyl anl anl) 'anr (ih '(Lsyl anr anl)))))))
					(h1 `(exp (sylc (!! sx_abI y v ,H) (La1i (ax_mp ws_setSet sx_B1_set)) ,(app 'sxtop_iB1 'anl (ih 'anr))))))
				`(Lsyl (!! sx_abE y v ,H) (!! sx_isNatInd x ,hz ,h0 ,h1))))
		(define hyps6
			(s "sxtop_hNx M T St Nx -> sxtop_hDn M T St Dn -> sxtop_hIt T Nx Dn It -> Z0 e. T -> sxb_ap St Z0 = r34_z0 -> "
				"sx_isNat F -> "))
		(define out "(sxb_ap St (sxb_ap It (ws_pr F Z0)))")
		(theorem F sxtop_iRk ((M T St Nx Dn It Z0 F class)) (s hyps6 "sxtop_rk M (natv F) " out)
			(let* ((p (λ (i) (hyp 6 i)))
					(iq (app 'sxtop_iAll (p 6) `(iand (iand ,(p 1) ,(p 2)) ,(p 3))))
					(zz '(Lsyl anr (Lsyl anl anl))) (ze '(Lsyl anr anl)) (ss 'anr)
					(fv `(mpbird (Lsyl foldR ,ss) (Lsyl foldZero ,ze)))
					(sE `(mEqTrd (Lsyl (bi2i mSetEq) ,ss) (mEqTrd ,zz (opsSym ,(up 3 (p 5))))))
					(r (app 'sxtop_iQi (up 3 iq) `(iand (iand ,zz ,fv) ,sE) (up 3 (p 4))))
					(eC `(mEqTrd (Lsyl Taddeq1 (Lsyl mZeroBridge ,ze)) (Dadd01 (Lsyl natvNat ,(up 3 (p 6)))))))
				(curry 6 `(!! opsUse z (La1i r34h_z0S) @ !! opsUseZero n @ !! opsUse s (La1i bkS_Lcp) @
					mpbid (Lsyl sxtop_rkC ,eC) ,r))))
		(define bound
			"(pAdd (pAdd (bk_len (r34_W r34_z0)) (pMul sxtop_k4 (bk_len P))) (pAdd (ws_len (ws_funcs M)) (ws_len (ws_funcs M))))")
		# A state stopped or reached in at least the fuel bound of `SX/top/fuel` is the old `r34_fin`
		(theorem F sxtop_rkFin ((M P C X class))
			(s "sxtop_cov M P -> pNat C -> ~ paLT C " bound " -> sxtop_rk M C X -> r34_done M X /\\ r34_fin M = X")
			(let* ((p (λ (i) (up 1 (hyp 4 i))))
					(A '(Lsyl anl anr)) (F0 `(Lsyl anl ,A)) (zz `(Lsyl anl ,F0)) (fv `(Lsyl anr ,F0)) (sE `(Lsyl anr ,A))
					(pC (up 1 (p 2)))
					(L `(r34h_leTr (Lsyl pSuccNat ,(up 1 pC)) (r34h_leS ,(up 1 pC) (Lsyl anr anl)) anr))
					(nlt `(mtd ,(up 1 (p 3)) (exp ,L)))
					(st (app 'sxtop_fuel (up 1 (p 1)) (nat-of-fold (up 1 fv)) nlt))
					(B3 'anr) (zz3 `(Lsyl anl (Lsyl anl ,B3))) (nn3 `(Lsyl anl (Lsyl anr (Lsyl anl ,B3))))
					(fv3 `(Lsyl anr (Lsyl anr (Lsyl anl ,B3)))) (ds3 `(Lsyl anr ,B3))
					(zs `(Lsyl (bi1i mSetEq) (mEqTrd ,zz3 (opsSym ,(up 2 zz)))))
					(fv3z `(mpbid (Lsyl bkS_LfoldBase ,zs) ,fv3))
					(QI `(Lsyl (!! eal s3) @ Lsyl (!! eal n3) @ Lsyl anr @ Lsyl r34t_runQ ,(up 2 fv)))
					(sEq3 `(Lmpd ,ds3 (Lmpd ,fv3z (Lmpd (orrd ,nn3) ,QI))))
					(cw `(exp (Lmpd ,st @ !! opsElim z3 @ !! opsElim n3 @ !! opsElim s3 @ exp @
						mpbird (Lsyl r34h_doneCong ,sEq3) ,ds3)))
					(ds `(Lmpd (Lsyl anr anr) (eord (exp anr) ,cw))))
				(curry 4 `(Lmpd ,(hyp 4 4) @ !! opsElim z @ !! opsElim n @ !! opsElim s @ exp @
					iand (mpbid (Lsyl r34h_doneCong ,sE) ,ds) (mEqTrd ,(app 'r34t_fin zz fv ds) ,sE)))))
		# The iteration with fuel `F` from the decoded `r34-z0`, past the bound of `SX/top/fuel`, reaches `r34_fin`
		(theorem F pub sxtop_iter ((M T St Nx Dn It Z0 F P class))
			(s hyps6 "sxtop_cov M P -> ~ paLT (natv F) " bound " -> r34_done M " out " /\\ r34_fin M = " out)
			(let ((p (λ (i) (hyp 8 i))))
				(curry 8 (app 'sxtop_rkFin (p 7) `(Lsyl natvNat ,(p 6)) (p 8)
					(app 'sxtop_iRk (p 1) (p 2) (p 3) (p 4) (p 5) (p 6))))))))
