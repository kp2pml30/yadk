# Fuel for the worklist of R3.1.3: with every reachable code listed in `P`, the traversal stops within
# `3 + 4 |P| + 2 F` steps (`F` functions), the fuel of the SX compiler's `r34-fin` for `|P| = 3 + funcs-size`.
# The potential of `R3.1.3/top/term` with the codes of `P` counted in place of certificate rows, weight 4
(define-library (SX top fuel)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top term) F) R3.1.3/top/term:)
		(only (R3.1.3 top term) r34h-nat r34h-sucs r34h-addR r34h-addL r34h-leS r34h-st)
		(only (R3.1.3 top coverS) r34c-at r34c-app r34c-rw)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cc))
	(export F)
	(begin
		(define F (unit "SX/top/fuel"))
		(import-unit F R3.1.3/top/term:F)
		(define (hyp n i) (if (= i n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (hyp (- n 1) i) 'anl)))
		(define (curry n pf) (if (<= n 1) pf (list 'exp (curry (- n 1) pf))))
		(define (up d p) (if (= d 0) p (list 'Lsyl (up (- d 1) p) 'anl)))
		(define (auxes n) (map (λ (i) (string->symbol (string-append "aux" (number->string i)))) (iota 1 1 (+ n 1))))
		# The codes listed in `P`, and how many of its entries have a block in `B`
		(def F sxtop_el ((P class) (dummy x j set)) class #"{x | E. j (word_below (bk_len P) j /\ bk_at P j = x)}")
		(def F sxtop_cov ((M P class) (dummy x set)) wff #"A. x (x ec. fe_sub M -> x ec. sxtop_el P)")
		(def F sxtop_cG ((P Q class) (dummy j v set)) class #"relationClass j v (v = r34c_ix Q (bk_at P j))")
		(def F sxtop_cnt ((P B class)) class #"bk_sum (sxtop_cG P (r34c_sq B)) (bk_len P)")
		(def F local sxtop_one ((dummy j v set)) class #"relationClass j v (v = u1)")
		(theorem F sxtop_elAt ((P class) (x set) (bound j set)) #"x ec. sxtop_el P <-> E. j (word_below (bk_len P) j /\ bk_at P j = x)"
			'(!! clabE aux1 @ !! exeqd j @ aneq2d @ Lsyl Teqeq2 (bi2i mSetEq)))
		(theorem F sxtop_elE ((P C class) (bound j set)) #"C e. sxtop_el P -> E. j (word_below (bk_len P) j /\ bk_at P j = C)"
			'(!! eex x @ mpbid (!! exeqd j @ aneq2d @ Lsyl Teqeq2 anl) (Lsyl (bi1i sxtop_elAt) anr)))
		(theorem F sxtop_cGv ((Q P K L class)) #"K = L -> r34c_ix Q (bk_at P K) = r34c_ix Q (bk_at P L)"
			(mm1-proof (mm1-with-dummies ,(auxes 4) (ws-cc '(r34c_ix Q (bk_at P K)) 'K))))
		(theorem F sxtop_cGAt ((P Q class) (j set)) #"x_at (sxtop_cG P Q) j = r34c_ix Q (bk_at P j)"
			(r34c-at 'r34c_sIxNat 'sxtop_cGv))
		(theorem F sxtop_oneAt ((j set)) #"x_at sxtop_one j = u1"
			(r34c-at 'bkS_su1Nat '(La1i mEqId)))
		(theorem F sxtop_cH ((P Q Q2 N class) (bound x set))
			#"A. x (x ec. Q -> x ec. Q2) -> r34c_sH (sxtop_cG P Q) (sxtop_cG P Q2) N"
			'(!! iald i @ a1d @ Lmpd (iand (iand (La1i r34c_sIxNat) (La1i r34c_sIxNat)) r34c_sIxLe)
				(sylc r34c_sPt (La1i sxtop_cGAt) (La1i sxtop_cGAt))))
		(theorem F sxtop_ixLe1 ((Q X class)) #"paLT (r34c_ix Q X) u1 \/ r34c_ix Q X = u1"
			'(cases (Lsyl orr ws_ifT) (Lsyl orl (mpbird (Lsyl word_ltCongL ws_ifF) (La1i bkS_nzLt1)))))
		(theorem F sxtop_oneH ((P Q N class)) #"r34c_sH (sxtop_cG P Q) sxtop_one N"
			'(!! ax_gen i @ La1i @ ax_mp (iani (iani r34c_sIxNat bkS_su1Nat) sxtop_ixLe1) @ ax_mp sxtop_oneAt @
				ax_mp sxtop_cGAt r34c_sPt))
		(theorem F sxtop_oneSum ((N class)) #"pNat N -> bk_sum sxtop_one N = N"
			'(sylc
				(!! interpIndD x y (Teqeqd bkS_ucong Lid) (Teqeqd bkS_ucong Lid) (Teqeqd bkS_ucong Lid)
					(Teqeqd bkS_ucong Lid) (La1i bkS_sumZero)
					(exp @ mEqTrd (Lsyl bkS_sumSucc (Lsyl anr anl)) @ mEqTrd (Taddeqd anr (La1i sxtop_oneAt)) @
						bkS_nadd1 (Lsyl anr anl)))
				Lid Lid))
		(theorem F pub sxtop_cntNat ((P B class)) #"pNat (sxtop_cnt P B)"
			'bkS_sumNat)
		(theorem F pub sxtop_cntLe ((P B class)) #"~ paLT (bk_len P) (sxtop_cnt P B)"
			'(ax_mp
				(ax_mp (ax_mp sxtop_oneH r34c_sSumLe2)
					(mpbid
						(oreqd (La1i (ax_mp (ax_mp r34h_lenNat sxtop_oneSum) ordLtCongR))
							(La1i (ax_mp (ax_mp r34h_lenNat sxtop_oneSum) Teqeq2)))
						Lid))
				(ax_mp sxtop_cntNat r34c_leNlt)))
		(theorem F pub sxtop_cntMono ((P B B2 class) (bound c set))
			#"A. c (r34_seen B c -> r34_seen B2 c) -> ~ paLT (sxtop_cnt P B2) (sxtop_cnt P B)"
			'(Lsyl (ax_mp sxtop_cntNat r34c_leNlt) @ Lsyl r34c_sSumLe2 @ Lsyl (!! sxtop_cH aux1) r34c_sqSub))
		(theorem F pub sxtop_cntInc ((M P B B2 C class) (bound c set))
			#"sxtop_cov M P -> A. c (r34_seen B c -> r34_seen B2 c) -> C e. fe_sub M -> r34_seen B2 C -> ~ r34_seen B C -> paLT (sxtop_cnt P B) (sxtop_cnt P B2)"
			(let* ((h (λ (i) (up 1 (hyp 5 i))))
					(in2 `(sylc r34c_elSq (Lsyl fgt_tySet ,(h 3)) ,(h 4)))
					(nin `(mtd ,(h 5) (La1i r34c_elSqE)))
					(ilt (r34c-app 'r34c_sIxLt in2 nin '(Lsyl Teqcom (Lsyl anr anr))))
					(lt (r34c-app 'r34c_sSumLt '(La1i r34h_lenNat) `(Lsyl (!! sxtop_cH aux1) (Lsyl r34c_sqSub ,(h 2)))
						'(Lsyl anl anr) `(mpbird ,(r34c-rw 'sxtop_cGAt) ,ilt)))
					(el `(Lmpd ,(hyp 5 3) (Lsyl (!! r34c_sElMono x2) ,(hyp 5 1)))))
				(curry 5 `(Lmpd (Lsyl sxtop_elE ,el) (!! opsElim j (exp ,lt))))))
		# The potential and the invariant, as in `R3.1.3/top/term` with `sxtop_cnt P` and weight 4
		(def F sxtop_k4 () class #"ms (ms (ms (ms mz)))")
		(theorem F sxtop_k4Nat () #"pNat sxtop_k4"
			'(pSuccNat @ pSuccNat @ pSuccNat @ pSuccNat pZeroNat))
		(theorem F sxtop_k4cNat ((P B class)) #"pNat (pMul sxtop_k4 (sxtop_cnt P B))"
			'(ax_mp sxtop_cntNat (ax_mp sxtop_k4Nat pMulNat)))
		(def F sxtop_pot ((P C U class)) class
			#"pAdd (pAdd C (pMul sxtop_k4 (sxtop_cnt P (r34_B U)))) (pAdd (r34_I U) (r34_I U))")
		(def F local sxtop_inv ((M P C N U class)) wff #"r34_done M U \/ word_le (r34h_T N U) (sxtop_pot P C U)")
		(theorem F sxtop_cntLeD
			((G wff) (P B B2 class) (bound c set) (h #"G -> A. c (r34_seen B c -> r34_seen B2 c)"))
			#"G -> word_le (sxtop_cnt P B) (sxtop_cnt P B2)"
			'(r34h_nlt (La1i sxtop_cntNat) (La1i sxtop_cntNat) (Lsyl sxtop_cntMono h)))
		(theorem F sxtop_potLe
			((G wff) (P C X J V class) (hc #"G -> pNat C") (hx #"G -> pNat X") (hj #"G -> pNat J")
				(hle #"G -> word_le X (sxtop_cnt P (r34_B V))") (hI #"G -> r34_I V = J"))
			#"G -> word_le (pAdd (pAdd C (pMul sxtop_k4 X)) (pAdd J J)) (sxtop_pot P C V)"
			(let* ((nx '(sylc pMulNat (La1i sxtop_k4Nat) hx)))
				`(r34h_leEq
					(r34h_leAddR (sylc pAddNat hc ,nx) (sylc pAddNat hc (La1i sxtop_k4cNat))
						(sylc pAddNat hj hj) (r34h_leAddL ,nx hc (r34h_leMul (La1i sxtop_k4Nat) hx hle)))
					(La1i mEqId) (Taddeq2d (Taddeqd (opsSym hI) (opsSym hI))))))
		(theorem F sxtop_potNat ((P C U class)) #"pNat C -> pNat (r34_I U) -> pNat (sxtop_pot P C U)"
			'(exp @ sylc pAddNat (Lsyl (Lcom12 pAddNat sxtop_k4cNat) anl) (sylc pAddNat anr anr)))
		# A step that pops a seen code keeps the potential and the sum `n + |W|`
		(theorem F sxtop_caseD
			((G wff) (M P C N U V class) (hc #"G -> pNat C") (hn #"G -> pNat N") (hok #"G -> r34_ok M U")
				(hV #"G -> V = r34_next M U") (hle #"G -> word_le (r34h_T N U) (sxtop_pot P C U)")
				(hne #"G -> ~ r34_W U = cz") (hs #"G -> r34_seen (r34_B U) (bk_fst (r34_W U))"))
			#"G -> word_le (r34h_T (ms N) V) (sxtop_pot P C V)"
			(let* ((dF '(Lmpd hne (sylc r34h_dec (Lsyl r34h_okW hok) (Lsyl r34h_okWl hok))))
					(sS (list 'Lsyl 'anlr dF)) (lE (list 'Lsyl 'anl (list 'Lsyl 'anrr dF)))
					(nR (list 'Lsyl 'anl (list 'Lsyl 'anrl dF)))
					(eV '(mEqTrd hV (sylc r34_nextD hne hs))) (hB '(Lsyl r34h_okB hok)) (hI '(Lsyl r34h_okI hok))
					(sI (list 'Lsyl 'r34h_natSet hI))
					(eB (r34h-st 'r34h_eB eV hB sS sI)) (eW (r34h-st 'r34h_eW eV hB sS sI))
					(eI (r34h-st 'r34h_eI eV hB sS sI))
					(eT (list 'mEqTrd (list 'Taddeq2d lE)
						(list 'mEqTrd (list 'DaddS2 'hn nR)
							(list 'mEqTrd (list 'opsSym (list 'DaddS1 'hn nR))
								(list 'Taddeq2d (list 'Lsyl 'bkLc_k_bk_len_0 (list 'opsSym eW))))))))
				(with-dummies (aux1 aux2 aux3)
					(list 'r34h_leTr '(sylc pAddNat (Lsyl pSuccNat hn) (La1i r34h_lenNat)) (list 'r34h_leEq 'hle eT '(La1i mEqId))
						(list 'sxtop_potLe 'hc '(La1i sxtop_cntNat) hI (list 'sxtop_cntLeD (list 'r34h_seenInc eB)) eI)))))
		# Taking the next function body adds 2 to both sides
		(theorem F sxtop_caseP
			((G wff) (M P C N U V class) (hc #"G -> pNat C") (hn #"G -> pNat N") (hok #"G -> r34_ok M U")
				(hV #"G -> V = r34_next M U") (hle #"G -> word_le (r34h_T N U) (sxtop_pot P C U)")
				(hW #"G -> r34_W U = cz") (hlt #"G -> paLT (r34_I U) (ws_len (ws_funcs M))"))
			#"G -> word_le (r34h_T (ms N) V) (sxtop_pot P C V)"
			(let* ((eV '(mEqTrd hV (sylc r34_nextP hW hlt))) (hB '(Lsyl r34h_okB hok))
					(hI '(Lsyl r34h_okI hok)) (sW '(La1i (ir_pairIsSet fev_setS ir_czIsSet)))
					(nn '(Lsyl pSuccNat hn))
					(sI (list 'Lsyl 'r34h_natSet (list 'Lsyl 'pSuccNat hI)))
					(nQ '(sylc pAddNat hc (La1i sxtop_k4cNat))) (nZ (list 'sylc 'pAddNat hI hI))
					(eB (r34h-st 'r34h_eB eV hB sW sI)) (eW (r34h-st 'r34h_eW eV hB sW sI))
					(eI (r34h-st 'r34h_eI eV hB sW sI))
					(lW (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_len_0 eW)
						'(La1i (bkS_listLen (r34h_cons fev_setS ir_czIsSet r34h_list0)))))
					(eZ (list 'mEqTrd (list 'DaddS2 (list 'Lsyl 'pSuccNat hI) hI) (list 'Tsuceqd (list 'DaddS1 hI hI))))
					(eT1 '(mEqTrd (Taddeq2d (mEqTrd (Lsyl bkLc_k_bk_len_0 hW) (La1i r34h_len0))) (Dadd02 hn)))
					(eT2 (list 'mEqTrd (list 'Taddeq2d lW)
						(list 'mEqTrd (list 'DaddS2 nn '(La1i pZeroNat)) (list 'Tsuceqd (list 'Dadd02 nn)))))
					(eL (list 'mEqTrd (list 'Taddeq2d eZ) (r34h-addR 2 nQ nZ))))
				(begin
					(list 'r34h_leTr '(sylc pAddNat (Lsyl pSuccNat hn) (La1i r34h_lenNat))
						(list 'r34h_leEq (r34h-leS 2 'hn (list 'r34h_leEq 'hle eT1 '(La1i mEqId))) (list 'opsSym eT2) (list 'opsSym eL))
						(list 'sxtop_potLe 'hc '(La1i sxtop_cntNat) (list 'Lsyl 'pSuccNat hI)
							(list '!! 'sxtop_cntLeD 'aux1 (list 'r34h_seenInc eB)) eI)))))
		# Emitting a block adds 4 to `n + |W|` and at least 4 to the potential
		(theorem F sxtop_caseA
			((G wff) (M P C N U V class) (hc #"G -> pNat C") (hn #"G -> pNat N") (hok #"G -> r34_ok M U")
				(hV #"G -> V = r34_next M U") (hf #"G -> sxtop_cov M P")
				(hle #"G -> word_le (r34h_T N U) (sxtop_pot P C U)") (hne #"G -> ~ r34_W U = cz")
				(hns #"G -> ~ r34_seen (r34_B U) (bk_fst (r34_W U))"))
			#"G -> word_le (r34h_T (ms N) V) (sxtop_pot P C V)"
			(let* ((dF '(Lmpd hne (sylc r34h_dec (Lsyl r34h_okW hok) (Lsyl r34h_okWl hok))))
					(eV '(mEqTrd hV (sylc r34_nextA hne hns))) (hB '(Lsyl r34h_okB hok))
					(hI '(Lsyl r34h_okI hok)) (nQ '(sylc pAddNat hc (La1i sxtop_k4cNat)))
					(nKc '(La1i sxtop_k4cNat))
					(sF (list 'Lsyl 'anll dF)) (sS (list 'Lsyl 'anlr dF)) (lS (list 'Lsyl 'anrl dF))
					(lE (list 'Lsyl 'anl (list 'Lsyl 'anrr dF)))
					(nth (list 'Lsyl 'anr (list 'Lsyl 'anrr dF))) (sI (list 'Lsyl 'r34h_natSet hI))
					(nZ (list 'sylc 'pAddNat hI hI))
					(sBlk (list 'Lsyl 'r34h_blkS sF)) (pP (list 'sylc 'r34h_push sS lS))
					(nR (list 'Lsyl 'anl lS))
					(sB (list 'sylc 'ir_pairIsSet sBlk hB)) (sW (list 'Lsyl 'anl pP))
					(eB (r34h-st 'r34h_eB eV sB sW sI)) (eW (r34h-st 'r34h_eW eV sB sW sI))
					(eI (r34h-st 'r34h_eI eV sB sW sI)) (nT0 (list 'Lsyl 'pSuccNat (list 'sylc 'pAddNat 'hn nR)))
					(lW (list 'mEqTrd (list 'Lsyl 'bkLc_k_bk_len_0 eW) (list 'Lsyl 'bkS_listLen (list 'Lsyl 'anr pP))))
					(eT1 (list 'mEqTrd (list 'Taddeq2d lE) (list 'DaddS2 'hn nR)))
					(e1 (list 'mEqTrd '(DmulS2 (La1i sxtop_k4Nat) (La1i sxtop_cntNat))
						(list 'mEqTrd (r34h-addR 4 nKc '(La1i pZeroNat)) (r34h-sucs 4 (list 'Dadd02 nKc)))))
					(eT2 (list 'mEqTrd (list 'Taddeq2d lW)
						(list 'mEqTrd (r34h-addR 4 '(Lsyl pSuccNat hn) nR) (r34h-sucs 4 (list 'DaddS1 'hn nR)))))
					(eL (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'mEqTrd (list 'Taddeq2d e1) (r34h-addR 4 'hc nKc)))
						(r34h-addL 4 nQ nZ)))
					(inc (list '!! 'iald 'c
						(list 'exp (list 'mpbird (list 'Lsyl 'r34h_seenCong (list 'anwl eB))
							(list 'Lmpd 'anr (list 'Lmpd (list 'anwl hB) (list 'Lsyl 'r34_seenMono (list 'anwl sBlk))))))))
					(sub (list 'Lmpd nth (list 'Lmpd sF (list 'Lsyl 'r34h_subTop '(Lsyl r34h_okSub hok)))))
					(new (list 'mpbird (list 'Lsyl 'r34h_seenCong eB) (list 'sylc 'r34_seenNew sF hB)))
					(lt (list 'Lmpd 'hns (list 'Lmpd new (list 'Lmpd sub (list 'Lmpd inc '(Lsyl sxtop_cntInc hf)))))))
				(with-dummies ,(auxes 10)
					(list 'r34h_leTr '(sylc pAddNat (Lsyl pSuccNat hn) (La1i r34h_lenNat))
						(list 'r34h_leEq (r34h-leS 4 nT0 (list 'r34h_leEq 'hle eT1 '(La1i mEqId))) (list 'opsSym eT2) (list 'opsSym eL))
						(list 'sxtop_potLe 'hc '(La1i (pSuccNat sxtop_cntNat)) hI (list 'Lsyl 'r34h_ltLe lt) eI)))))
		# One step keeps the invariant
		(theorem F sxtop_step ((M P C N U V class))
			#"sxtop_cov M P -> pNat C -> pNat N -> r34_ok M U -> V = r34_next M U -> sxtop_inv M P C N U -> sxtop_inv M P C (ms N) V"
			(let* ((h (λ (d i) (up d (hyp 6 i))))
					(hle `(Lmpd ,(h 1 6) (eord (exp (sylc absurd (Lsyl anr anl) anr)) idd)))
					(c (λ (d) (list (h d 2) (h d 3) (h d 4) (h d 5))))
					(pb `(sxtop_caseP ,@(c 2) ,(up 1 hle) anr
						(Lmpd (Lsyl anr anl) (con1d (exp (iand (Lsyl anr anl) anr))))))
					(db `(sxtop_caseD ,@(c 3) ,(up 2 hle) (Lsyl anr anl) anr))
					(ab `(sxtop_caseA ,@(c 3) ,(h 3 1) ,(up 2 hle) (Lsyl anr anl) anr)))
				(curry 6
					`(casesda
						(orld (mpbird (Lsyl r34h_doneCong (mEqTrd ,(h 1 5) (Lsyl r34_nextS anr))) anr))
						(orrd (casesda ,pb (casesda ,db ,ab)))))))
		(theorem F sxtop_invCong ((M P C A B U class))
			#"A = B -> (sxtop_inv M P C A U <-> sxtop_inv M P C B U)"
			'(oreqd biidd (sylc r34h_leCong Taddeq1 (La1i mEqId))))
		(def F local sxtop_P ((M P C class) (z set) (A class) (dummy n s set)) wff
			#"E. n E. s ((n = A /\ foldVal z (r34_R M) n s) /\ sxtop_inv M P C A s)")
		(theorem F sxtop_Pcong ((M P C A B class) (z set))
			#"A = B -> (sxtop_P M P C z A <-> sxtop_P M P C z B)"
			'(!! exeqd n @ !! exeqd s @ aneqd (aneq1d Teqeq2) sxtop_invCong))
		(theorem F sxtop_base ((M P class) (z set) (bound n set) (s set))
			#"z = r34_z0 -> zEmpty n -> s =s z -> (n = mz /\ foldVal z (r34_R M) n s) /\ sxtop_inv M P (bk_len (r34_W z)) mz s"
			(let* ((fvb '(mpbird (Lsyl foldR anr) (Lsyl foldZero anlr)))
					(hIs (list 'Lsyl 'r34h_okI (list 'sylc '(! r34_runOk M z n s) 'anll fvb)))
					(eWs '(Lsyl bkS_ffstCong (Lsyl bkS_fsndCong (Lsyl (bi2i mSetEq) anr))))
					(eT (list 'opsSym (list 'mEqTrd '(Dadd01 (La1i r34h_lenNat)) (list 'Lsyl 'bkLc_k_bk_len_0 eWs)))))
				(list 'exp (list 'exp
					(list 'iand (list 'iand '(Lsyl mZeroBridge anlr) fvb)
						(list 'orrd (list 'r34h_leEq
							(list 'r34h_leTr '(La1i r34h_lenNat) '(r34h_leAdd (La1i (! sxtop_k4cNat P (r34_B s))))
								(list 'r34h_leAdd (list 'sylc 'pAddNat hIs hIs)))
							eT '(La1i mEqId))))))))
		# The invariant holds after every number of steps
		(theorem F sxtop_ind ((M P A class) (z set))
			#"z = r34_z0 /\ sxtop_cov M P -> pNat A -> sxtop_P M P (bk_len (r34_W z)) z A"
			(let* ((zz 'anl) (hf 'anr)
					(base (list '!! 'opsUseZero 'n
						(list '!! 'opsUse 's '(La1i bkS_Lcp)
							(list 'Lsyl '(!! iex n) (list 'Lsyl '(!! iex s) (r34c-app 'sxtop_base (up 2 zz) '(Lsyl anr anl) 'anr))))))
					(X0 (up 2 'anl)) (gt (λ (p) (list 'Lsyl p (list 'Lsyl 'anl X0)))) (py (list 'Lsyl 'anr X0))
					(ph '(anwll anr)) (zS '(anwl anr)) (E 'anr)
					(fv0 (list 'Lsyl 'anlr ph)) (n0y (list 'Lsyl 'anll ph)) (inv0 (list 'Lsyl 'anr ph))
					(nEq (list 'mEqTrd (list 'Lsyl 'mSuccBridge zS) (list 'Tsuceqd n0y)))
					(fv1 (list 'Lmpd E (list 'Lmpd zS (list 'Lsyl 'foldSucc fv0))))
					(inv1 (r34c-app 'sxtop_step (gt hf) '(La1i r34h_lenNat) py (list 'sylc 'r34_runOk (gt zz) fv0)
						(list 'Lsyl '(bi1i r34_RAt) E) inv0))
					(step (list '!! 'opsElim 'n0 (list '!! 'opsElim 's0 (list 'exp
						(list '!! 'opsUse 'n '(La1i successorExists)
							(list '!! 'opsUse 's '(La1i (!! eal s0 r34_Rtot))
								(list 'Lsyl '(!! iex n) (list 'Lsyl '(!! iex s) (list 'iand (list 'iand nEq fv1) inv1))))))))))
				(list '!! 'interpIndD 'x 'y 'sxtop_Pcong 'sxtop_Pcong 'sxtop_Pcong 'sxtop_Pcong base step)))
		# Stopped after `N` steps if `N` reaches the bound: a state not stopped has a code on its worklist or a function
		# left, so `N` would be below the potential bound
		(def F sxtop_stops ((M N class) (dummy z n s set)) wff
			#"E. z E. n E. s ((z = r34_z0 /\ (n = N /\ foldVal z (r34_R M) n s)) /\ r34_done M s)")
		(theorem F pub sxtop_fuel ((M P N class))
			#"sxtop_cov M P -> pNat N -> ~ paLT N (pAdd (pAdd (bk_len (r34_W r34_z0)) (pMul sxtop_k4 (bk_len P))) (pAdd (ws_len (ws_funcs M)) (ws_len (ws_funcs M)))) -> sxtop_stops M N"
			(let* ((g (λ (d i) (up d (hyp 3 i))))
					(nN (g 4 2)) (zz (up 3 'anr)) (X (up 2 'anr))
					(bnd `(r34h_nlt ,nN (sylc pAddNat (sylc pAddNat (La1i r34h_lenNat)
						(sylc pMulNat (La1i sxtop_k4Nat) (La1i r34h_lenNat))) (sylc pAddNat (La1i fgt_lenNat) (La1i fgt_lenNat)))
						,(g 4 3)))
					(fv `(Lsyl anlr ,X)) (le (up 1 'anr))
					(ok `(sylc r34_runOk ,zz ,fv)) (hI `(Lsyl r34h_okI ,ok)) (nF '(La1i fgt_lenNat))
					(hIF `(r34h_nlt ,nF ,hI (Lsyl r34h_okIF ,ok)))
					(nC '(La1i r34h_lenNat)) (nNp '(La1i r34h_lenNat))
					(cEq `(Lsyl bkLc_k_bk_len_0 (Lsyl bkS_ffstCong (Lsyl bkS_fsndCong ,zz))))
					(cR `(Lsyl Taddeq1 (Lsyl Taddeq1 ,cEq)))
					(nKc '(La1i sxtop_k4cNat)) (nKN '(sylc pMulNat (La1i sxtop_k4Nat) (La1i r34h_lenNat)))
					(nQc `(sylc pAddNat ,nC ,nKc)) (nQN `(sylc pAddNat ,nC ,nKN))
					(nII `(sylc pAddNat ,hI ,hI)) (nFF `(sylc pAddNat ,nF ,nF))
					(cntLe '(r34h_nlt (La1i r34h_lenNat) (La1i sxtop_cntNat) (La1i sxtop_cntLe)))
					(qLe `(r34h_leAddL ,nKc ,nC (r34h_leMul (La1i sxtop_k4Nat) (La1i sxtop_cntNat) ,cntLe)))
					# `A + A <= B + B` from `A <= B`
					(dbl (λ (na nb h) `(r34h_leTr (sylc pAddNat ,na ,na) (r34h_leAddR ,na ,nb ,na ,h) (r34h_leAddL ,na ,nb ,h))))
					(potLe `(r34h_leTr (sylc sxtop_potNat ,nC ,hI) (r34h_leAddR ,nQc ,nQN ,nII ,qLe)
						(r34h_leAddL ,nII ,nQN ,(dbl hI nF hIF))))
					(potN `(r34h_leTr (sylc sxtop_potNat ,nC ,hI) (r34h_leEq ,potLe (La1i mEqId) ,cR) ,bnd))
					(nT `(sylc pAddNat ,nN (La1i r34h_lenNat)))
					(nLeT `(r34h_leAdd (La1i r34h_lenNat)))
					(no (λ (d p) `(sylc absurd (Lsyl r34h_leNo ,(up d nN)) ,p)))
					# a code on the worklist: `ms N <= T <= pot <= N`
					(dec `(Lmpd anr (sylc r34h_dec (Lsyl r34h_okW ,(up 1 ok)) (Lsyl r34h_okWl ,(up 1 ok)))))
					(lE `(Lsyl anl (Lsyl anrr ,dec))) (nR `(Lsyl anl (Lsyl anrl ,dec)))
					(eT `(mEqTrd (Taddeq2d ,lE) (DaddS2 ,(up 1 nN) ,nR)))
					(msT `(r34h_leEq (r34h_leS ,(up 1 nN) (r34h_leAdd ,nR)) (La1i mEqId) (opsSym ,eT)))
					(caseNZ (no 1 `(r34h_leTr (Lsyl pSuccNat ,(up 1 nN)) ,msT (r34h_leTr ,(up 1 nT) ,(up 1 le) ,(up 1 potN)))))
					# a function left: `ms (ms pot) <= bound`
					(hlt '(Lmpd (Lsyl anr anl) (con1d (exp (iand (Lsyl anr anl) anr)))))
					(nsI `(Lsyl pSuccNat ,(up 1 hI)))
					(eZ `(mEqTrd (DaddS2 ,nsI ,(up 1 hI)) (Tsuceqd (DaddS1 ,(up 1 hI) ,(up 1 hI)))))
					(e2 `(mEqTrd (opsSym ,(r34h-addR 2 (up 1 nQc) (up 1 nII))) (Taddeq2d (opsSym ,eZ))))
					(B1 `(r34h_leTr (sylc pAddNat ,(up 1 nQc) (sylc pAddNat ,nsI ,nsI))
						(r34h_leAddR ,(up 1 nQc) ,(up 1 nQN) (sylc pAddNat ,nsI ,nsI) ,(up 1 qLe))
						(r34h_leAddL (sylc pAddNat ,nsI ,nsI) ,(up 1 nQN) ,(dbl nsI (up 1 nF) `(Lsyl r34h_ltLe ,hlt)))))
					(pot2 `(r34h_leEq ,B1 (opsSym ,e2) ,(up 1 cR)))
					(nPot `(sylc sxtop_potNat ,(up 1 nC) ,(up 1 hI)))
					(n2 `(r34h_leS (Lsyl pSuccNat ,(up 1 nN)) (r34h_leS ,(up 1 nN)
						(r34h_leTr ,(up 1 nN) ,(up 1 nLeT) ,(up 1 le)))))
					(caseZ (no 1 `(r34h_leTr (Lsyl pSuccNat ,(up 1 nN))
						(r34h_leUp (Lsyl pSuccNat ,(up 1 nN)) (r34h_leRefl (Lsyl pSuccNat ,(up 1 nN))))
						(r34h_leTr (Lsyl pSuccNat (Lsyl pSuccNat ,(up 1 nN))) ,n2
							(r34h_leTr (Lsyl pSuccNat (Lsyl pSuccNat ,nPot)) ,pot2 ,(up 1 bnd))))))
					(done `(Lmpd (Lsyl anr anr) (eord idd (exp (casesda anr (casesda ,caseZ ,caseNZ))))))
					(out `(Lsyl (!! iex z) (Lsyl (!! iex n) (Lsyl (!! iex s)
						(iand (iand (Lsyl anr anl) (Lsyl anl anr)) ,done))))))
				(with-dummies (d1 d2)
					(curry 3
						`(!! opsUse z (La1i r34h_z0S)
							(Lmpd (Lmpd ,(g 1 2) (Lsyl sxtop_ind (iand anr ,(g 1 1))))
								(!! opsElim n (!! opsElim s (exp ,out)))))))))))
