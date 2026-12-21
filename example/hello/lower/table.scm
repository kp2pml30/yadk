# Transpiled once from R3.2.1/lower/table.mm1 at 970aedb02225; this is the source
(define-library (example hello lower table)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example hello lower list) F) example/hello/lower/list:)
		(only (example hello elf writer) wrW_growN))
	(export F lwT_t5 lwT_t5%m lwT_t3 lwT_t3%m lwT_nm lwT_nats lwT_lt5s lwT_row lwT_seg lwT_seg%m lwT_phase lwT_graph lwT_p5 lwT_p3 lwT_rowEq lwT_nsys lwT_ysys lwT_okRow)
	(begin
		(define F (unit "example/hello/lower/table"))
		(import-unit F example/hello/lower/list:F)
		# The lowered instruction table
		(define (lwT_t5 op f) (list op (list op (list op (f 0) (f 1)) (list op (f 2) (f 3))) (f 4)))
		(define (lwT_t5%m op f)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind (mm1-call f 0)
							(lambda (%v1)
								(tac-bind (mm1-call f 1) (lambda (%v2) (tac-return (list op %v1 %v2))))))
						(lambda (%v5)
							(tac-bind
								(tac-bind (mm1-call f 2) (lambda (%v3) (tac-bind (mm1-call f 3) (lambda (%v4) (tac-return (list op %v3 %v4))))))
								(lambda (%v6) (tac-return (list op %v5 %v6))))))
					(lambda (%v7) (tac-bind (mm1-call f 4) (lambda (%v8) (tac-return (list op %v7 %v8))))))))
		(define (lwT_t3 op f) (list op (list op (f 0) (f 1)) (f 2)))
		(define (lwT_t3%m op f)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call f 0)
						(lambda (%v9)
							(tac-bind (mm1-call f 1) (lambda (%v10) (tac-return (list op %v9 %v10))))))
					(lambda (%v11) (tac-bind (mm1-call f 2) (lambda (%v12) (tac-return (list op %v11 %v12))))))))
		(define (lwT_nm p i j) (string->symbol (string-append p (mm1-string i) (mm1-string j))))
		(define lwT_nats '(pZeroNat tu1 tu2 (gd1 tu1) tu4))
		(define lwT_lt5s '(lwT_l0 lwT_l1 lwT_l2 lwA_lt35 lwT_l4))
		(theorem F lwT_insCong
			((P wff) (G L X J Q T V F K R U W E class) (ej #"P -> J = K") (eq #"P -> Q = R")
				(et #"P -> T = U") (ev #"P -> V = W") (ef #"P -> F = E"))
			#"P -> (lw_ins G L X J Q T V F <-> lw_ins G L X K R U W E)"
			(let*
				((hd '(aneqd (Lsyl Teqeq1 eq) (Lsyl Teqeq1 et)))
					(rc `(aneqd ,hd (aneqd (Lsyl Teqeq1 ev) (Lsyl Teqeq1 ef))))
					(ro `(aneqd ,hd (aneqd (Teqeqd ev (Lsyl lw_offsetCong ej)) (Lsyl Teqeq1 ef))))
					(rk `(aneqd ,hd (aneqd (Teqeqd ev (Lsyl lw_countCong ej)) (Lsyl Teqeq1 ef)))))
				`(oreqd
					(aneqd (aneqd (Lsyl bNatCong ej) (Lsyl word_ltCongL ej))
						(oreqd (oreqd (oreqd ,rc ,rc) (oreqd ,ro ,rk)) ,rc))
					(aneqd (Lsyl Teqeq1 ej) (oreqd (oreqd ,rc ,rc) ,rc)))))
		(theorem F lwT_lt ((A B C class) (na #"pNat A") (h1 #"paLT A B") (h2 #"paLT B C")) #"paLT A C"
			'(ax_mp h2 @ ax_mp h1 @ ax_mp na ordTrans))
		(theorem F lwT_neOf ((A B class) (na #"pNat A") (lt #"paLT A B")) #"~ A = B"
			'(mt (mpbird (Lsyl ordLtCongR Lid) (La1i lt)) (ordIrrefl na)))
		(theorem F lwT_s01 () #"paLT mz u1"
			'(mpbi (ordLtCongR lw_s0) (ordLtSuccSelf pZeroNat)))
		(theorem F lwT_s12 () #"paLT u1 u2"
			'(mpbi (ordLtCongR lw_s1) (ordLtSuccSelf tu1)))
		(theorem F lwT_s23 () #"paLT u2 (Tb1 u1)"
			'(mpbi (ordLtCongR lw_s2) (ordLtSuccSelf tu2)))
		(theorem F lwT_s34 () #"paLT (Tb1 u1) u4"
			'(mpbi (ordLtCongR lw_s3) (ordLtSuccSelf (gd1 tu1))))
		(theorem F lwT_l4 () #"paLT u4 lw_five"
			'(mpbi (ordLtCongR lw_s4) (ordLtSuccSelf tu4)))
		(theorem F lwT_l2 () #"paLT u2 lw_five"
			'(lwT_lt tu2 lwT_s23 lwA_lt35))
		(theorem F lwT_l1 () #"paLT u1 lw_five"
			'(lwT_lt tu1 lwT_s12 lwT_l2))
		(theorem F lwT_l0 () #"paLT mz lw_five"
			'(lwT_lt pZeroNat lwT_s01 lwT_l1))
		(theorem F lwT_ne01 () #"~ mz = u1"
			'(lwT_neOf pZeroNat lwT_s01))
		(theorem F lwT_ne12 () #"~ u1 = u2"
			'(lwT_neOf tu1 lwT_s12))
		(theorem F lwT_ne23 () #"~ u2 = Tb1 u1"
			'(lwT_neOf tu2 lwT_s23))
		(theorem F lwT_ne34 () #"~ Tb1 u1 = u4"
			'(lwT_neOf (gd1 tu1) lwT_s34))
		(theorem F lwT_lt02 () #"paLT mz u2"
			'(lwT_lt pZeroNat lwT_s01 lwT_s12))
		(theorem F lwT_lt13 () #"paLT u1 (Tb1 u1)"
			'(lwT_lt tu1 lwT_s12 lwT_s23))
		(theorem F lwT_lt24 () #"paLT u2 u4"
			'(lwT_lt tu2 lwT_s23 lwT_s34))
		(theorem F lwT_lt03 () #"paLT mz (Tb1 u1)"
			'(lwT_lt pZeroNat lwT_s01 lwT_lt13))
		(theorem F lwT_lt14 () #"paLT u1 u4"
			'(lwT_lt tu1 lwT_s12 lwT_lt24))
		(theorem F lwT_lt04 () #"paLT mz u4"
			'(lwT_lt pZeroNat lwT_s01 lwT_lt14))
		(theorem F lwT_ne02 () #"~ mz = u2"
			'(lwT_neOf pZeroNat lwT_lt02))
		(theorem F lwT_ne13 () #"~ u1 = Tb1 u1"
			'(lwT_neOf tu1 lwT_lt13))
		(theorem F lwT_ne24 () #"~ u2 = u4"
			'(lwT_neOf tu2 lwT_lt24))
		(theorem F lwT_ne03 () #"~ mz = Tb1 u1"
			'(lwT_neOf pZeroNat lwT_lt03))
		(theorem F lwT_ne14 () #"~ u1 = u4"
			'(lwT_neOf tu1 lwT_lt14))
		(theorem F lwT_ne04 () #"~ mz = u4"
			'(lwT_neOf pZeroNat lwT_lt04))
		(define (lwT_row i j)
			(if (= i j)
				'(iand
					(iand (mEqTrd (Lsyl anlr anl) (opsSym (Lsyl anlr anr)))
						(mEqTrd (Lsyl anrl anl) (opsSym (Lsyl anrl anr))))
					(mEqTrd (Lsyl anrr anl) (opsSym (Lsyl anrr anr))))
				(if (< i j)
					`(sylc absurd (La1i ,(lwT_nm "lwT_ne" i j))
						(mEqTrd (opsSym (Lsyl anll anl)) (Lsyl anll anr)))
					`(sylc absurd (La1i ,(lwT_nm "lwT_ne" j i))
						(mEqTrd (opsSym (Lsyl anll anr)) (Lsyl anll anl))))))
		(define (lwT_seg tr) (tr 'eori (lambda (i) (tr 'eord (lambda (j) (list 'exp (lwT_row i j)))))))
		(define (lwT_seg%m tr)
			(mm1-lazy
				(mm1-call tr 'eori
					(mm1-efn
						(lambda (i) (mm1-lazy (mm1-call tr 'eord (lambda (j) (list 'exp (lwT_row i j))))))))))
		(define (lwT_phase i)
			`(iand (mpbird (Lsyl bNatCong anll) (La1i ,(mm1-nth i lwT_nats)))
				(mpbird (Lsyl word_ltCongL anll) (La1i ,(mm1-nth i lwT_lt5s)))))
		(theorem F lwT_fun5 ((G L J Q T V F T2 V2 F2 class))
			#"((((Q = mz /\ T = x_movRax) /\ (V = u1 /\ F = mz)) \/ ((Q = u1 /\ T = x_movRdi) /\ (V = u1 /\ F = mz))) \/ (((Q = u2 /\ T = x_movRsi) /\ (V = lw_offset G L J /\ F = u1)) \/ ((Q = Tb1 u1 /\ T = x_movRdx) /\ (V = lw_count G L J /\ F = mz))) \/ ((Q = u4 /\ T = x_syscall) /\ (V = mz /\ F = mz))) -> ((((Q = mz /\ T2 = x_movRax) /\ (V2 = u1 /\ F2 = mz)) \/ ((Q = u1 /\ T2 = x_movRdi) /\ (V2 = u1 /\ F2 = mz))) \/ (((Q = u2 /\ T2 = x_movRsi) /\ (V2 = lw_offset G L J /\ F2 = u1)) \/ ((Q = Tb1 u1 /\ T2 = x_movRdx) /\ (V2 = lw_count G L J /\ F2 = mz))) \/ ((Q = u4 /\ T2 = x_syscall) /\ (V2 = mz /\ F2 = mz))) -> (T = T2 /\ V = V2) /\ F = F2"
			(lwT_seg lwT_t5))
		(theorem F lwT_fun3 ((G X Q T V F T2 V2 F2 class))
			#"((((Q = mz /\ T = x_movRax) /\ (V = x_exitNr /\ F = mz)) \/ ((Q = u1 /\ T = x_movRdi) /\ (V = lw_bit G X /\ F = mz))) \/ ((Q = u2 /\ T = x_syscall) /\ (V = mz /\ F = mz))) -> ((((Q = mz /\ T2 = x_movRax) /\ (V2 = x_exitNr /\ F2 = mz)) \/ ((Q = u1 /\ T2 = x_movRdi) /\ (V2 = lw_bit G X /\ F2 = mz))) \/ ((Q = u2 /\ T2 = x_syscall) /\ (V2 = mz /\ F2 = mz))) -> (T = T2 /\ V = V2) /\ F = F2"
			(lwT_seg lwT_t3))
		(theorem F lwT_insFun ((G L X J Q T V F T2 V2 F2 class))
			#"lw_ins G L X J Q T V F -> lw_ins G L X J Q T2 V2 F2 -> (T = T2 /\ V = V2) /\ F = F2"
			'(eori
				(eord (exp @ sylc lwT_fun5 (Lsyl anr anl) (Lsyl anr anr))
					(exp @ sylc absurd (La1i (ordIrrefl lwA_lenNat))
						(mpbid (Lsyl word_ltCongL (Lsyl anl anr)) (Lsyl anlr anl))))
				(eord
					(exp @ sylc absurd (La1i (ordIrrefl lwA_lenNat))
						(mpbid (Lsyl word_ltCongL (Lsyl anl anl)) (Lsyl anlr anr)))
					(exp @ sylc lwT_fun3 (Lsyl anr anl) (Lsyl anr anr)))))
		(theorem F lwT_insSeg ((G L X J Q T V F class))
			#"lw_ins G L X J Q T V F -> (pNat J /\ pNat Q) /\ paLT Q lw_five"
			(let* ((q5 (lwT_t5 'eori lwT_phase)) (q3 (lwT_t3 'eori lwT_phase)))
				`(eori (iand (iand anll (Lsyl anl (Lsyl ,q5 anr))) (Lsyl anr (Lsyl ,q5 anr)))
					(iand (iand (mpbird (Lsyl bNatCong anl) (La1i lwA_lenNat)) (Lsyl anl (Lsyl ,q3 anr)))
						(Lsyl anr (Lsyl ,q3 anr))))))
		(theorem F lwT_out ((G L X J Q T V F I J2 Q2 T2 V2 F2 class))
			#"lw_ins G L X J Q T V F -> I = lw_idx J Q -> I = lw_idx J2 Q2 -> lw_ins G L X J2 Q2 T2 V2 F2 -> (J2 = J /\ Q2 = Q) /\ ((T2 = T /\ V2 = V) /\ F2 = F)"
			(let*
				((s1 '(Lsyl lwT_insSeg an3l)) (s2 '(Lsyl lwT_insSeg anr))
					(jq
						`(lwA_injD (Lsyl anll ,s2) (Lsyl anlr ,s2) (Lsyl anll ,s1) (Lsyl anlr ,s1)
							(Lsyl anr ,s2) (Lsyl anr ,s1) (mEqTrd (opsSym anlr) anllr))))
				`(exp
					(exp
						(exp
							(iand ,jq
								(sylc lwT_insFun (mpbid (lwT_insCong (Lsyl anl ,jq) (Lsyl anr ,jq) (La1i mEqId) (La1i mEqId) (La1i mEqId)) anr) an3l)))))))
		(theorem F lwT_in
			((P wff) (G L X J Q T V F I J2 Q2 T2 V2 F2 class) (ins #"P -> lw_ins G L X J Q T V F")
				(e #"P -> I = lw_idx J Q") (ej #"P -> J2 = J") (eq #"P -> Q2 = Q") (et #"P -> T2 = T")
				(ev #"P -> V2 = V") (ef #"P -> F2 = F"))
			#"P -> I = lw_idx J2 Q2 /\ lw_ins G L X J2 Q2 T2 V2 F2"
			'(iand (mEqTrd e @ mEqTrd (Lsyl Taddeq1 @ Lsyl Tmuleq1 @ opsSym ej) (Lsyl Taddeq2 @ opsSym eq))
				(mpbid (lwT_insCong (opsSym ej) (opsSym eq) (opsSym et) (opsSym ev) (opsSym ef)) ins)))
		(theorem F lwT_ex
			((P wff) (bound x set) (A class) (R (wff x)) (s #"P -> quote_isSet A") (h #"P /\ x = A -> R"))
			#"P -> E. x R"
			'(Lmpd s @ !! eximd x @ exp h))
		(theorem F lwT_natSet ((A class)) #"pNat A -> quote_isSet A"
			'(!! eximi aux1 anr))
		(theorem F lwT_atEq
			((P wff) (M V class) (i set) (bound b set) (h #"P -> (bytes_at M i b <-> b = V)")
				(hs #"P -> quote_isSet V"))
			#"P -> x_at M i = V"
			'(!! iald k @ syl5bb (!! x_atEdge b) @ bitrd (!! exeqd b @ aneq1d h)
				(!! quote_onePtD b (Lsyl bankBit anr) hs)))
		(theorem F lwT_gT ((G L X class) (i t set) (bound j q v f set))
			#"bytes_at (lw_T G L X) i t <-> E. j E. q E. v E. f (i = lw_idx j q /\ lw_ins G L X j q t v f)"
			'(!! relationAt a b @ exp @ !! exeqd j @ !! exeqd q @ !! exeqd v @ !! exeqd f @ aneqd
				(Lsyl bEqSet1 anl)
				(lwT_insCong (La1i mEqId) (La1i mEqId) (Lsyl (bi2i mSetEq) anr) (La1i mEqId) (La1i mEqId))))
		(theorem F lwT_gV ((G L X class) (i v set) (bound j q t f set))
			#"bytes_at (lw_V G L X) i v <-> E. j E. q E. t E. f (i = lw_idx j q /\ lw_ins G L X j q t v f)"
			'(!! relationAt a b @ exp @ !! exeqd j @ !! exeqd q @ !! exeqd t @ !! exeqd f @ aneqd
				(Lsyl bEqSet1 anl)
				(lwT_insCong (La1i mEqId) (La1i mEqId) (La1i mEqId) (Lsyl (bi2i mSetEq) anr) (La1i mEqId))))
		(theorem F lwT_gF ((G L X class) (i f set) (bound j q t v set))
			#"bytes_at (lw_F G L X) i f <-> E. j E. q E. t E. v (i = lw_idx j q /\ lw_ins G L X j q t v f)"
			'(!! relationAt a b @ exp @ !! exeqd j @ !! exeqd q @ !! exeqd t @ !! exeqd v @ aneqd
				(Lsyl bEqSet1 anl)
				(lwT_insCong (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (Lsyl (bi2i mSetEq) anr))))
		(define (lwT_graph gr s2 s3 et ev ef pick)
			(mm1-lazy
				(refine
					`(ibid
						(exp
							(!! quote_use4 j q v f (Lsyl (bi1i ,gr) anr)
								(Lsyl ,pick (Lmpd anrr (Lmpd anrl (sylc lwT_out (Lsyl anll anll) (Lsyl anlr anll)))))))
						(exp
							(Lsyl (bi2i ,gr)
								(!! lwT_ex aux1 (Lsyl lwT_natSet (Lsyl anll (Lsyl lwT_insSeg (Lsyl anll anl)))) (!! lwT_ex aux2 (Lsyl lwT_natSet (Lsyl anlr (Lsyl lwT_insSeg (Lsyl anll anll)))) (!! lwT_ex aux3 ,s2 (!! lwT_ex aux4 ,s3 (lwT_in (Lsyl anll an5l) (Lsyl anlr an5l) an3lr anllr ,et ,ev ,ef)))))))))))
		(theorem F lwT_bT ((G L X J Q T V F class) (i b set))
			#"(lw_ins G L X J Q T V F /\ i = lw_idx J Q) /\ ((quote_isSet T /\ quote_isSet V) /\ quote_isSet F) -> (bytes_at (lw_T G L X) i b <-> b = T)"
			(mm1-proof
				(lwT_graph 'lwT_gT '(Lsyl anlr (Lsyl anr an3l)) '(Lsyl anr (Lsyl anr an4l)) 'an4lr 'anlr 'anr
					'(Lsyl anll anr))))
		(theorem F lwT_bV ((G L X J Q T V F class) (i b set))
			#"(lw_ins G L X J Q T V F /\ i = lw_idx J Q) /\ ((quote_isSet T /\ quote_isSet V) /\ quote_isSet F) -> (bytes_at (lw_V G L X) i b <-> b = V)"
			(mm1-proof
				(lwT_graph 'lwT_gV '(Lsyl anll (Lsyl anr an3l)) '(Lsyl anr (Lsyl anr an4l)) 'anlr 'an4lr 'anr
					'(Lsyl anlr anr))))
		(theorem F lwT_bF ((G L X J Q T V F class) (i b set))
			#"(lw_ins G L X J Q T V F /\ i = lw_idx J Q) /\ ((quote_isSet T /\ quote_isSet V) /\ quote_isSet F) -> (bytes_at (lw_F G L X) i b <-> b = F)"
			(mm1-proof
				(lwT_graph 'lwT_gF '(Lsyl anll (Lsyl anr an3l)) '(Lsyl anlr (Lsyl anr an4l)) 'anlr 'anr 'an4lr
					'anrr)))
		(theorem F lwT_xT ((G L X J Q T V F class) (i set))
			#"(lw_ins G L X J Q T V F /\ i = lw_idx J Q) /\ ((quote_isSet T /\ quote_isSet V) /\ quote_isSet F) -> x_at (lw_T G L X) i = T"
			'(!! lwT_atEq aux1 lwT_bT (Lsyl anll anr)))
		(theorem F lwT_xV ((G L X J Q T V F class) (i set))
			#"(lw_ins G L X J Q T V F /\ i = lw_idx J Q) /\ ((quote_isSet T /\ quote_isSet V) /\ quote_isSet F) -> x_at (lw_V G L X) i = V"
			'(!! lwT_atEq aux1 lwT_bV (Lsyl anlr anr)))
		(theorem F lwT_xF ((G L X J Q T V F class) (i set))
			#"(lw_ins G L X J Q T V F /\ i = lw_idx J Q) /\ ((quote_isSet T /\ quote_isSet V) /\ quote_isSet F) -> x_at (lw_F G L X) i = F"
			'(!! lwT_atEq aux1 lwT_bF (Lsyl anr anr)))
		(theorem F lw_tableAt ((G L X J Q T V F class))
			#"lw_ins G L X J Q T V F -> pNat Q -> quote_isSet T -> quote_isSet V -> quote_isSet F -> (x_at (lw_T G L X) (lw_idx J Q) = T /\ x_at (lw_V G L X) (lw_idx J Q) = V) /\ x_at (lw_F G L X) (lw_idx J Q) = F"
			(mm1-proof
				(let* ((pb '(iand (iand (anwl an4l) anrr) (iand (iand (anwl anllr) (anwl anlr)) (anwl anr)))))
					(refine
						`(exp
							(exp
								(exp (exp (!! opsUseNat i (sylc lw_idxNat (Lsyl anll (Lsyl lwT_insSeg an4l)) an3lr) (iand (iand (mEqTrd (Lsyl x_atCong (opsSym anrr)) (Lsyl lwT_xT ,pb)) (mEqTrd (Lsyl x_atCong (opsSym anrr)) (Lsyl lwT_xV ,pb))) (mEqTrd (Lsyl x_atCong (opsSym anrr)) (Lsyl lwT_xF ,pb))))))))))))
		(theorem F lwT_nNat ((L class)) #"pNat (lw_N L)"
			'(ax_mp (gd1 tu1) @ ax_mp lwA_lenNat lw_idxNat))
		(theorem F lwT_ripNat ((G L X class)) #"pNat (lw_rip G L X (lw_N L))"
			'(ax_mp lwT_nNat wr_ripNat))
		# The three table reads of a lowered instruction whose value is a natural
		(theorem F lwT_tab ((G L X J Q T V F class))
			#"lw_ins G L X J Q T V F -> pNat Q -> quote_isSet T -> pNat V -> pNat F -> (x_at (lw_T G L X) (lw_idx J Q) = T /\ x_at (lw_V G L X) (lw_idx J Q) = V) /\ x_at (lw_F G L X) (lw_idx J Q) = F"
			'(exp @ exp @ exp @ exp @ Lmpd (Lsyl lwT_natSet anr) @ Lmpd (Lsyl lwT_natSet anlr) @ Lmpd anllr @
				sylc lw_tableAt an4l an3lr))
		(theorem F lw_immFlat ((G L X J Q T V class))
			#"lw_ins G L X J Q T V mz -> pNat Q -> quote_isSet T -> pNat V -> lw_imm G L X (lw_idx J Q) = V"
			(let* ((tab '(Lmpd (La1i pZeroNat) (Lmpd anr (Lmpd anlr (sylc lwT_tab an3l anllr))))))
				`(exp
					(exp
						(exp
							(mEqTrd (Lsyl Taddeq1 (Lsyl anlr ,tab))
								(mEqTrd (Lsyl Taddeq2 (Lsyl Tmuleq1 (Lsyl anr ,tab))) (mEqTrd (Lsyl Taddeq2 (Dmul01 (La1i lwT_ripNat))) (Dadd02 anr)))))))))
		(theorem F lw_immReloc ((G L X J Q T V class))
			#"lw_ins G L X J Q T V u1 -> pNat Q -> quote_isSet T -> pNat V -> lw_imm G L X (lw_idx J Q) = pAdd V (lw_rip G L X (lw_N L))"
			(let* ((tab '(Lmpd (La1i tu1) (Lmpd anr (Lmpd anlr (sylc lwT_tab an3l anllr))))))
				`(exp
					(exp
						(exp
							(mEqTrd (Lsyl Taddeq1 (Lsyl anlr ,tab))
								(mEqTrd (Lsyl Taddeq2 (Lsyl Tmuleq1 (Lsyl anr ,tab))) (Lsyl Taddeq2 (La1i (ax_mp lwT_ripNat wrLe_scaleOne))))))))))
		# Tags, flags and bounds of the lowered rows
		(theorem F lwT_two ((A class)) #"pNat A -> pMul A u2 = Tb0 A"
			(let* ((one '(mEqTrd (La1i (Tmuleq2 Tb10)) (Dmul12 Lid))))
				`(mEqTrd (Dmuladd Lid (La1i tu1) (La1i tu1)) (mEqTrd (Lsyl Taddeq1 ,one) (Lsyl Taddeq2 ,one)))))
		(theorem F lwT_parity ((A B class)) #"pNat A -> pNat B -> ~ Tb0 A = Tb1 B"
			(let*
				((r0
						'(iand (La1i lwT_lt02)
							(word_quoI anll
								(mEqTrd (Dadd02 (sylc pMulNat anll (La1i tu2))) (Lsyl lwT_two anll)))))
					(r1
						'(mpbird (Lsyl word_remCongT anr)
							(iand (La1i lwT_s12)
								(word_quoI anlr (mEqTrd (Lsyl Taddeq1 (Lsyl lwT_two anlr)) (mEqTrd (La1i (Taddeq2 Tb10)) (Dadd12 (sylc pAddNat anlr anlr)))))))))
				`(exp (mtd (La1i lwT_ne01) (exp (word_uniqueD (La1i tu2) (La1i pZeroNat) (La1i tu1) ,r0 ,r1))))))
		(theorem F lwT_b1Inj ((A B class)) #"pNat A -> pNat B -> Tb1 A = Tb1 B -> A = B"
			(let* ((e '(mpbid (sylc pPeano2 (sylc pAddNat anll anll) (sylc pAddNat anlr anlr)) anr)))
				`(exp
					(exp
						(lwA_quoW (La1i tu2) (La1i pZeroNat) (La1i pZeroNat) anll anlr (La1i lwT_lt02)
							(La1i lwT_lt02)
							(mEqTrd (Dadd02 (sylc pMulNat anll (La1i tu2)))
								(mEqTrd (Lsyl lwT_two anll) (mEqTrd ,e (opsSym (mEqTrd (Dadd02 (sylc pMulNat anlr (La1i tu2))) (Lsyl lwT_two anlr)))))))))))
		(theorem F lwT_neRax () #"~ x_movRax = x_syscall"
			'(ax_mp tu2 @ ax_mp (gd0 (gd0 (gd1 (gd1 (gd1 tu2))))) lwT_parity))
		(theorem F lwT_neRdx () #"~ x_movRdx = x_syscall"
			'(ax_mp tu2 @ ax_mp (gd1 (gd0 (gd1 (gd1 (gd1 tu2))))) lwT_parity))
		(theorem F lwT_neRsi () #"~ x_movRsi = x_syscall"
			'(ax_mp tu2 @ ax_mp (gd1 (gd1 (gd1 (gd1 (gd1 tu2))))) lwT_parity))
		(theorem F lwT_neRdi () #"~ x_movRdi = x_syscall"
			'(mt (Lsyl Teqcom @ ax_mp tu2 @ ax_mp (gd1 (gd1 (gd1 (gd1 (gd1 tu2))))) lwT_b1Inj)
				(ax_mp (gd1 (gd1 (gd1 (gd1 tu2)))) @ ax_mp tu1 lwT_parity)))
		(theorem F lwT_tagRax () #"wr_tagOk x_movRax"
			'(ax_mp (ax_mp (ax_mp mEqId orl) orl) orl))
		(theorem F lwT_tagRdx () #"wr_tagOk x_movRdx"
			'(ax_mp (ax_mp (ax_mp mEqId orr) orl) orl))
		(theorem F lwT_tagRsi () #"wr_tagOk x_movRsi"
			'(ax_mp (ax_mp (ax_mp mEqId orl) orr) orl))
		(theorem F lwT_tagRdi () #"wr_tagOk x_movRdi"
			'(ax_mp (ax_mp (ax_mp mEqId orr) orr) orl))
		(theorem F lwT_tagSys () #"wr_tagOk x_syscall"
			'(ax_mp mEqId orr))
		(theorem F lwT_tagCong ((A B class)) #"A = B -> (wr_tagOk A <-> wr_tagOk B)"
			'(oreqd (oreqd (oreqd Teqeq1 Teqeq1) (oreqd Teqeq1 Teqeq1)) Teqeq1))
		(theorem F lwT_flZ () #"mz = mz \/ mz = u1"
			'(ax_mp mEqId orl))
		(theorem F lwT_flO () #"u1 = mz \/ u1 = u1"
			'(ax_mp mEqId orr))
		(theorem F lwT_w1 () #"paLT u1 word_mod64"
			'(mpbi (word_ltCongL lw_s0) word_bound1w64))
		(theorem F lwT_w0 () #"paLT mz word_mod64"
			'(lwT_lt pZeroNat lwT_s01 lwT_w1))
		(theorem F lwT_dblLt ((A B class) (na #"pNat A") (nb #"pNat B") (lt #"paLT A B"))
			#"paLT (Tb0 A) (Tb0 B)"
			'(lwT_lt (gd0 na) (ax_mp lt @ ax_mp na @ ax_mp na wrW_ltAddL)
				(ax_mp lt @ out_addLt (La1i na) (La1i nb) Lid)))
		(theorem F lwT_exitNat () #"pNat x_exitNr"
			'(gd0 (gd0 (gd1 (gd1 (gd1 tu1))))))
		(theorem F lwT_e15 () #"paLT x_elfF u10"
			'(mpbi (ordLtCongR @ Teqtr (Tsucb1 (gd1 (gd1 tu1))) (Tb0eq wrW_s7))
				(ordLtSuccSelf (gd1 (gd1 (gd1 tu1))))))
		(theorem F lwT_e60 () #"paLT x_exitNr u40"
			'(lwT_dblLt (gd0 (gd1 (gd1 (gd1 tu1)))) tu20 @ lwT_dblLt (gd1 (gd1 (gd1 tu1))) tu10 lwT_e15))
		(theorem F lwT_wExit () #"paLT x_exitNr word_mod64"
			(list 'anri (wrW_growN 58 'lwT_exitNat '(iani tu40 lwT_e60))))
		(theorem F lwT_wBig () #"paLT (pAdd u400000 (ms u80000000)) word_mod64"
			(list 'anri
				(wrW_growN 17 '(ax_mp (ax_mp tu80000000 pSuccNat) (ax_mp tu400000 pAddNat))
					'(iani tu800000000000 wrImg_ltAddr))))
		(theorem F lwT_insOk
			((P wff) (G L X J Q T V F class) (ins #"P -> lw_ins G L X J Q T V F") (nq #"P -> pNat Q")
				(tag #"P -> wr_tagOk T") (fl #"P -> F = mz \/ F = u1") (nv #"P -> pNat V")
				(imm #"P -> paLT (lw_imm G L X (lw_idx J Q)) word_mod64")
				(sys #"P -> T = x_syscall -> V = mz /\ F = mz"))
			#"P -> wr_insOk (lw_T G L X) (lw_V G L X) (lw_F G L X) (lw_N L) (lw_idx J Q)"
			(let*
				((tab
						'(Lmpd (Lsyl wrCode_flagNat fl)
							(Lmpd nv (Lmpd (Lsyl lwT_natSet (Lsyl wrW_tagNat tag)) (sylc lwT_tab ins nq)))))
					(xT `(Lsyl anll ,tab)) (xV `(Lsyl anlr ,tab)) (xF `(Lsyl anr ,tab))
					(s `(Lmpd (mEqTrd (opsSym (anwl ,xT)) anr) (anwl sys))))
				`(iand
					(iand (mpbird (Lsyl lwT_tagCong ,xT) tag)
						(mpbird (oreqd (Lsyl Teqeq1 ,xF) (Lsyl Teqeq1 ,xF)) fl))
					(iand (iand (mpbird (Lsyl bNatCong ,xV) nv) imm)
						(exp (iand (mEqTrd (anwl ,xV) (Lsyl anl ,s)) (mEqTrd (anwl ,xF) (Lsyl anr ,s))))))))
		(define (lwT_p5 i x)
			(let ((%m12 i))
				(cond ((equal? %m12 0) (list 'orld (list 'orld (list 'orld x))))
					((equal? %m12 1) (list 'orld (list 'orld (list 'orrd x))))
					((equal? %m12 2) (list 'orld (list 'orrd (list 'orld x))))
					((equal? %m12 3) (list 'orld (list 'orrd (list 'orrd x))))
					((equal? %m12 4) (list 'orrd x)) (else (error "match: no arm matches" %m12)))))
		(define (lwT_p3 i x)
			(let ((%m13 i))
				(cond ((equal? %m13 0) (list 'orld (list 'orld x)))
					((equal? %m13 1) (list 'orld (list 'orrd x))) ((equal? %m13 2) (list 'orrd x))
					(else (error "match: no arm matches" %m13)))))
		(define lwT_rowEq '(iand (iand anr (La1i mEqId)) (iand (La1i mEqId) (La1i mEqId))))
		(define (lwT_nsys ne) (list 'La1i (list 'ax_mp ne 'absurd)))
		(define lwT_ysys '(La1i (La1i (iani mEqId mEqId))))
		(define (lwT_okRow ins tag fl nv bound reloc sys)
			(define st (list 'Lsyl 'lwT_natSet (list 'Lsyl 'wrW_tagNat tag)))
			(define eqi
				(if reloc (list 'Lmpd nv (list 'Lmpd st (list 'sylc 'lw_immReloc ins '(anwl nq))))
					(list 'Lmpd nv (list 'Lmpd st (list 'sylc 'lw_immFlat ins '(anwl nq))))))
			(list 'exp
				(list 'lwT_insOk ins '(anwl nq) tag fl nv (list 'mpbird (list 'Lsyl 'word_ltCongL eqi) bound)
					sys)))
		(theorem F lwT_okA
			((P wff) (G L X J Q A N class) (nj #"P -> pNat J") (lt #"P -> paLT J (lw_len L)")
				(nq #"P -> pNat Q") (lq #"P -> paLT Q lw_five") (eo #"P -> lw_offset G L J = A")
				(ec #"P -> lw_count G L J = N") (na #"P -> pNat A") (nn #"P -> pNat N")
				(bn #"P -> paLT N word_mod64") (ba #"P -> paLT (pAdd A (lw_rip G L X (lw_N L))) word_mod64"))
			#"P -> wr_insOk (lw_T G L X) (lw_V G L X) (lw_F G L X) (lw_N L) (lw_idx J Q)"
			(let*
				((ins (lambda (i) (list 'orld (list 'iand '(iand (anwl nj) (anwl lt)) (lwT_p5 i lwT_rowEq))))))
				(list 'Lmpd '(sylc lw_lt5 nq lq)
					(lwT_t5 'eord
						(lambda (i)
							(let ((%m14 i))
								(cond ((equal? %m14 0) (lwT_okRow (ins 0) '(La1i lwT_tagRax) '(La1i lwT_flZ) '(La1i tu1) '(La1i lwT_w1) #false (lwT_nsys 'lwT_neRax))) ((equal? %m14 1) (lwT_okRow (ins 1) '(La1i lwT_tagRdi) '(La1i lwT_flZ) '(La1i tu1) '(La1i lwT_w1) #false (lwT_nsys 'lwT_neRdi))) ((equal? %m14 2) (lwT_okRow (ins 2) '(La1i lwT_tagRsi) '(La1i lwT_flO) '(mpbird (Lsyl bNatCong (anwl eo)) (anwl na)) '(mpbird (Lsyl word_ltCongL (Lsyl Taddeq1 (anwl eo))) (anwl ba)) #true (lwT_nsys 'lwT_neRsi))) ((equal? %m14 3) (lwT_okRow (ins 3) '(La1i lwT_tagRdx) '(La1i lwT_flZ) '(mpbird (Lsyl bNatCong (anwl ec)) (anwl nn)) '(mpbird (Lsyl word_ltCongL (anwl ec)) (anwl bn)) #false (lwT_nsys 'lwT_neRdx))) ((equal? %m14 4) (lwT_okRow (ins 4) '(La1i lwT_tagSys) '(La1i lwT_flZ) '(La1i pZeroNat) '(La1i lwT_w0) #false lwT_ysys)) (else (error "match: no arm matches" %m14)))))))))
		(theorem F lwT_okB
			((P wff) (G L X J Q B class) (ej #"P -> J = lw_len L") (nq #"P -> pNat Q")
				(lq #"P -> paLT Q (Tb1 u1)") (eb #"P -> lw_bit G X = B") (nb #"P -> pNat B")
				(bb #"P -> paLT B word_mod64"))
			#"P -> wr_insOk (lw_T G L X) (lw_V G L X) (lw_F G L X) (lw_N L) (lw_idx J Q)"
			(let* ((ins (lambda (i) (list 'orrd (list 'iand '(anwl ej) (lwT_p3 i lwT_rowEq))))))
				(list 'Lmpd '(sylc lw_lt3 nq lq)
					(lwT_t3 'eord
						(lambda (i)
							(let ((%m15 i))
								(cond ((equal? %m15 0) (lwT_okRow (ins 0) '(La1i lwT_tagRax) '(La1i lwT_flZ) '(La1i lwT_exitNat) '(La1i lwT_wExit) #false (lwT_nsys 'lwT_neRax))) ((equal? %m15 1) (lwT_okRow (ins 1) '(La1i lwT_tagRdi) '(La1i lwT_flZ) '(mpbird (Lsyl bNatCong (anwl eb)) (anwl nb)) '(mpbird (Lsyl word_ltCongL (anwl eb)) (anwl bb)) #false (lwT_nsys 'lwT_neRdi))) ((equal? %m15 2) (lwT_okRow (ins 2) '(La1i lwT_tagSys) '(La1i lwT_flZ) '(La1i pZeroNat) '(La1i lwT_w0) #false lwT_ysys)) (else (error "match: no arm matches" %m15)))))))))
		(theorem F lwT_leTr
			((G wff) (A B C class) (na #"G -> pNat A") (l1 #"G -> word_le A B") (l2 #"G -> word_le B C"))
			#"G -> word_le A C"
			'(!! opsUse d l1 @ !! opsUse e (anwl l2) @ word_leI
				(sylc pAddNat (Lsyl indNatCv (anwl anrl)) (Lsyl indNatCv anrl)) @ mEqTrd
				(opsSym @ Daddass (anwll na) (Lsyl indNatCv (anwl anrl)) (Lsyl indNatCv anrl)) @ mEqTrd
				(Lsyl Taddeq1 (anwl anrr)) anrr))
		(theorem F lwT_leLt
			((G wff) (A B M class) (na #"G -> pNat A") (le #"G -> word_le A B") (lt #"G -> paLT B M"))
			#"G -> paLT A M"
			'(!! opsUse d le @ !! opsUse e (anwl lt) @ word_ltI
				(sylc pAddNat (Lsyl indNatCv (anwl anrl)) (Lsyl indNatCv anrl)) @ mEqTrd
				(opsSym @ Daddass (Lsyl pSuccNat (anwll na)) (Lsyl indNatCv (anwl anrl))
					(Lsyl indNatCv anrl)) @ mEqTrd
				(Lsyl Taddeq1 @ mEqTrd (DaddS1 (anwll na) (Lsyl indNatCv (anwl anrl)))
					(Tsuceqd (anwl anrr))) anrr))
		# The relocated data address of a statement's slice stays below 2^64
		(theorem F lwT_relocBound
			((P wff) (G L X D class) (a n set) (span #"P -> quote_span D a n")
				(sz #"P -> paLT (wr_size (lw_T G L X) (lw_N L) D) (ms u80000000)") (na #"P -> pNat a"))
			#"P -> paLT (pAdd a (lw_rip G L X (lw_N L))) word_mod64"
			(mm1-proof
				(let*
					((nk '(Lsyl xSqNat (Lsyl anll anr))) (nO '(La1i (ax_mp lwT_nNat wr_offNat)))
						(nE '(La1i x_elf78Nat)) (nU '(La1i tu400000)) (nB '(La1i lwT_ripNat)) (nA '(anwl na))
						(nn '(Lsyl anl (Lsyl anr (anwl span)))) (nS '(La1i (ax_mp lwT_nNat wr_sizeNat))))
					(let* ((nan `(sylc pAddNat ,nA ,nn)))
						(let*
							((lank `(Lmpd (Lsyl anr anr) (eord (exp (word_leI (La1i pZeroNat) (mEqTrd (Dadd02 (anwl ,nan)) anr))) (exp (word_ltLe (anwl ,nan) anr))))))
							(let* ((lak `(lwT_leTr ,nA (word_leI ,nn (La1i mEqId)) ,lank)))
								(let* ((le `(!! opsUse d ,lak (word_leI (Lsyl indNatCv anrl) (mEqTrd (Daddrass (anwl ,nA) (anwl ,nB) (Lsyl indNatCv anrl)) (mEqTrd (Lsyl Taddeq1 anrr) (mEqTrd (Daddcom (anwl ,nk) (anwl ,nB)) (mEqTrd (Daddass (anwl ,nU) (sylc pAddNat (anwl ,nE) (anwl ,nO)) (anwl ,nk)) (mEqTrd (Lsyl Taddeq2 (Daddass (anwl ,nE) (anwl ,nO) (anwl ,nk))) (Lsyl Taddeq2 (Lsyl Taddeq2 (Lsyl Taddeq2 (opsSym (Lsyl x_seqLength (anwl (Lsyl anll anr))))))))))))))) (lt `(lwA_syl3 ordTrans (sylc pAddNat ,nU ,nS) (lwA_syl3 wrW_ltAddL ,nS ,nU (anwl sz)) (La1i lwT_wBig)))) (with-dummies (aux1 aux2 aux3) `(!! opsUse k (Lsyl anl span) (lwT_leLt (sylc pAddNat ,nA ,nB) ,le ,lt))))))))))
		(theorem F lwT_segNat ((L class) (j q set)) #"lw_seg L j q -> pNat j"
			'(eori (Lsyl anl anl) (mpbird (Lsyl bNatCong anl) (La1i lwA_lenNat))))
		(theorem F lwT_okSeg ((M D G L X class) (j q set))
			#"lw_ok M D G L X -> finiteNat j -> lw_seg L j q -> wr_insOk (lw_T G L X) (lw_V G L X) (lw_F G L X) (lw_N L) (lw_idx j q)"
			(mm1-proof
				(let*
					((acc '(Lsyl anl (Lsyl anll anl))) (fj '(Lsyl anlr anl)) (lt '(Lsyl anlr anr))
						(va '(Lsyl anrl (Lsyl anl anr))) (vn '(Lsyl anrr (Lsyl anl anr))))
					(let*
						((ca
								`(!! opsUse l (lwA_syl3 lw_restExists ,acc ,fj (orrd ,lt)) (!! quote_use6 w r x y a n (Lmpd anr (lwA_syl3 lw_stmtAt (anwl ,acc) (anwl ,fj) (anwl ,lt))) (lwT_okA (anwll (Lsyl anll anr)) (anwll ,lt) (anwll (Lsyl anrl anr)) (anwll (Lsyl anrr anr)) (Lsyl anlr (Lsyl anr anr)) (Lsyl anrr anr) (Lsyl anl (Lsyl anl ,va)) (Lsyl anl (Lsyl anl ,vn)) (Lsyl anr (Lsyl quote_typedWord (Lsyl anl ,vn))) (lwT_relocBound (Lsyl anll (Lsyl anr anr)) (anwll (Lsyl anr (Lsyl anll anl))) (Lsyl anl (Lsyl anl ,va)))))))
							(cb
								`(!! opsUse b (Lsyl lw_bitVal ,acc) (lwT_okB (anwl (Lsyl anl anr)) (anwl (Lsyl anrl anr)) (anwl (Lsyl anrr anr)) anrr (Lsyl anl (Lsyl anl anrl)) (Lsyl anr (Lsyl quote_typedWord (Lsyl anl anrl)))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) `(exp (exp (Lmpd anr (eord (exp ,ca) (exp ,cb))))))))))
		(theorem F lwT_nNz ((L class)) #"~ lw_N L = mz"
			(let* ((n5 '(ax_mp lw_fiveNat (ax_mp lwA_lenNat pMulNat))))
				`(mpbir (noteqi (Teqeq1 (ax_mp tu2 (ax_mp ,n5 pAddS))))
					(ax_mp (ax_mp tu2 (ax_mp ,n5 pAddNat)) pPeano1))))
		# Every supported block lowers to a supported writer input
		(theorem F pub lw_wrOk ((M D G L X class))
			#"lw_ok M D G L X -> wr_ok (lw_T G L X) (lw_V G L X) (lw_F G L X) (lw_N L) D"
			(with-dummies (aux1)
				'(iand
					(iand
						(iand (La1i lwT_nNat) @ !! iald k @ exp @ !! quote_use2 j q
							(sylc lw_idxSplit (Lsyl indNatCv anrl) anrr) @ mpbird (Lsyl wrCode_insOkCong anrl)
							@ lwA_syl3 lwT_okSeg (Lsyl anl anl) (Lsyl lit_fin (Lsyl lwT_segNat anrr)) anrr)
						(La1i lwT_nNz)) (iand (Lsyl (!! eex m (Lsyl x_seqView anl)) (Lsyl an3lr anl)) anr))))))
