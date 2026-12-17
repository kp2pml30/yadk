# Transpiled once from R3.4b/bktTerm.mm1 at d09142bf0df9; this is the source
(define-library (R3.4b bktTerm)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4b bktLt) F) R3.4b/bktLt:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.3 a64 sem) bkM-lt)
		(only (R3.2.3 bk dcell) sApp sCat sElim sExps sH)
		(only (R3.2.3 x xsLib) xs-cnat xs-ev)
		(only (R3.4b bkt) bkt-eq)
		(only (R3.4b bktSrc) bkt-ls bkt-lv bkt-p))
	(export F bkt-disp)
	(begin
		(define F (unit "R3.4b/bktTerm"))
		(import-unit F R3.4b/bktLt:F)
		# The hypothesis at a later slot, from the one of the inner induction
		(theorem F bkt_qAll ((L D class) (c0 set) (Y class) (p r tr set) (K class) (k3 set) (bound k2 set))
			#"A. k2 (paLT K k2 -> bkt_q L D c0 Y p r tr k2) -> paLT K k3 -> bkt_q L D c0 Y p r tr k3"
			'(Lcom12 @ !! sem_getd k2 @ exp @ exp @ mpbid (Lsyl bkt_qCong (Lsyl (bi2i mSetEq) anll)) @ Lmpd
				(mpbird (Lsyl ordLtCongR (Lsyl (bi2i mSetEq) anll)) anlr) anr))
		(theorem F bkt_ihLt ((L D class) (c0 set) (Y class) (p r tr set) (K K2 class) (bound k2 set))
			#"A. k2 (paLT K k2 -> bkt_q L D c0 Y p r tr k2) -> pNat K2 -> paLT K K2 -> bkt_q L D c0 Y p r tr K2"
			(mm1-proof
				(let* ((LT (list 'mpbird '(Lsyl ordLtCongR (Lsyl anr anr)) (list 'Lsyl (sH 3 3) 'anl))))
					(refine
						(sExps 3
							(list '!! 'opsUseNat 'k3 (sH 3 2)
								(list 'mpbid '(Lsyl bkt_qCong (Lsyl anr anr)) (sApp 'bkt_qAll (list 'Lsyl (sH 3 1) 'anl) LT))))))))
		(theorem F bkt_ltPlus ((X Q class)) #"pNat X -> pNat Q -> paLT mz Q -> paLT X (pAdd X Q)"
			(sExps 3
				(list 'mpbid
					(list 'bitrd (list 'Lsyl 'word_ltCongL (list 'Dadd01 (sH 3 1)))
						(list 'Lsyl 'ordLtCongR (list 'Daddcom (sH 3 2) (sH 3 1))))
					(sApp 'bkP4_ltAddR '(La1i pZeroNat) (sH 3 1) (sH 3 3)))))
		# Phase `Q > 0` of a node lies after its phase 0
		(theorem F bkt_ihQ ((L D class) (c0 set) (Y class) (p r tr j M T set) (Q class) (bound k2 set))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> pNat Q -> paLT mz Q -> A. k2 (paLT (bk_idx L j M T mz) k2 -> bkt_q L D c0 Y p r tr k2) -> bkt_q L D c0 Y p r tr (bk_idx L j M T Q)"
			(mm1-proof
				(let* ((SN '(La1i bkS_sumNat)))
					(letrec
						((nI
								(lambda (q) (list 'sylc 'pAddNat SN (list 'sylc 'pAddNat SN (list 'sylc 'pAddNat SN q))))))
						(let
							((EQ (list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_idx_4 (list 'opsSym (list 'Dadd01 (sH 7 5)))) (sApp 'bk_idxPlus (sH 7 1) (sH 7 2) (sH 7 3) (sH 7 4) '(La1i pZeroNat) (sH 7 5)))))
							(let
								((LT (list 'mpbird (list 'Lsyl 'ordLtCongR EQ) (sApp 'bkt_ltPlus (nI '(La1i pZeroNat)) (sH 7 5) (sH 7 6)))))
								(refine (sExps 7 (sApp 'bkt_ihLt (sH 7 7) (nI (sH 7 5)) LT)))))))))
		# The else arm of a spine branch lies after the branch node
		(theorem F bkt_elseLt ((L D class) (j M set))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> bk_isBr (bk_node L j M mz) -> bk_size L j M mz = Tb0 (Tb1 u1) -> paLT (bk_idx L j M mz mz) (bk_idx L j (ms M) mz mz)"
			(mm1-proof
				(let* ((SN '(La1i bkS_sumNat)) (Z0 '(La1i pZeroNat)))
					(let ((IB (sApp 'bk_idxBr (sH 5 1) (sH 5 2) (sH 5 3) (sH 5 4))))
						(let ((nM (list 'word_belowNat (sH 5 3))))
							(let ((GL (sApp 'bkt_ltNat '(La1i tu1) (list 'Lsyl 'anl IB))))
								(let ((L0 (list 'bkS_Tsyl3 'ordTrans Z0 (list 'La1i (bkM-lt 0 1)) (list 'Lsyl 'anl IB)))) (let ((SZ0 (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'mEqTrd '(La1i (bkL_szAt pZeroNat)) (sH 5 5))) (list 'La1i (bkM-lt 0 6))))) (let ((SUMLT (sApp 'bkS_sumLt GL '(La1i bkL_szH) Z0 L0 Z0 SZ0))) (let ((POS (list 'mpbid (list 'Lsyl 'word_ltCongL (list 'mEqTrd '(La1i (Taddeq1 bkS_sumZero)) (list 'Dadd02 Z0))) SUMLT))) (let ((nsZ (list 'mEqTrd '(La1i (Taddeq1 bkS_sumZero)) (list 'Dadd02 Z0)))) (let ((EQI (list 'mEqTrd (list 'Taddeq2d (list 'Taddeq2d nsZ)) (list 'Taddeq2d (list 'Dadd02 SN))))) (let ((GSS (list 'mEqTrd (list 'Lsyl 'bkS_sumSucc nM) (list 'Taddeq2d (list 'Lsyl 'bkL_gszAt nM))))) (let ((EQ2 (list 'mEqTrd EQI (list 'Taddeq2d GSS)))) (let ((LT2 (sApp 'bkP4_ltAddR SN SN (sApp 'bkt_ltPlus SN SN POS)))) (with-dummies (aux1) (sExps 5 (list 'mpbid (list 'bitrd (list 'Lsyl 'word_ltCongL (list 'mEqTrd (list 'Daddcom SN SN) (list 'opsSym EQI))) (list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'Daddcom (list 'sylc 'pAddNat SN SN) SN) (list 'opsSym EQ2)))) LT2))))))))))))))))))
		# Node kinds with their existentials folded, and pulled to the front: mm0-rs refuses to eliminate a variable that is
		# bound anywhere in the context, so every elimination starts from a folded fact
		(theorem F bkt_pull1 ((bound x set) (P wff) (Q (wff x))) #"P /\ E. x Q -> E. x (P /\ Q)"
			'(imp @ !! eximd x @ exp @ iand anl anr))
		(theorem F bkt_pull2 ((bound x y set) (P wff) (Q (wff x y))) #"P /\ E. x E. y Q -> E. x E. y (P /\ Q)"
			'(imp @ !! eximd x @ !! eximd y @ exp @ iand anl anr))
		(theorem F bkt_pull3 ((bound x y z set) (P wff) (Q (wff x y z)))
			#"P /\ E. x E. y E. z Q -> E. x E. y E. z (P /\ Q)"
			'(imp @ !! eximd x @ !! eximd y @ !! eximd z @ exp @ iand anl anr))
		(theorem F bkt_fk4P ((L class) (f a set) (bound v s j b set))
			#"bkS_fk4 L f a -> E. v E. s E. j E. b ((f = ir_fAddr v s /\ a = cz) /\ (word_below (bk_nb L) j /\ bk_at L j = ir_block v s b))"
			'(!! eximi v @ !! eximi s bkt_pull2))
		(theorem F bkt_fk6P ((L J M T class) (f a set) (bound e x y set))
			#"bkS_fk6 L J M T f a -> E. e E. x E. y (f = ir_fGet e /\ (a = ir_l2 x y /\ (bk_arg L J M T x (ir_tTable ir_w64 e) /\ bk_arg L J M T y (ir_tWord ir_w64))))"
			'(!! eximi e bkt_pull2))
		(theorem F bkt_effP ((L J M T class) (bound f a k e x y z set))
			#"bk_effOk L J M T -> E. f E. a E. k E. e E. x E. y E. z (bk_node L J M T = ir_eff f a k /\ (f = ir_eSet e /\ (a = ir_l3 x y z /\ (bk_arg L J M T x (ir_tTable ir_w64 e) /\ (bk_arg L J M T y (ir_tWord ir_w64) /\ bk_arg L J M T z e)))))"
			'(Lsyl
				(!! eximi f @ !! eximi a @ !! eximi k @ !! eximi e @ Lsyl bkt_pull3 @ iand anl
					(Lsyl bkt_pull3 anr)) (!! eximi f @ !! eximi a @ !! eximi k bkt_pull1)))
		(def F local bkt_kBr ((L J M T class) (dummy b c x set)) wff
			#"T = mz /\ E. x E. b E. c (bk_node L J M T = ir_br x b c /\ bk_arg L J M T x (ir_tWord ir_w1))")
		(def F local bkt_kEx ((L J M T class) (dummy x set)) wff
			#"E. x (bk_node L J M T = ir_exit x /\ (bk_arg L J M T x (ir_tWord ir_w1) /\ ~ paLT bk_fs (bk_en L J M T)))")
		(def F local bkt_jRest ((L J M T x a class) (dummy i s t u y set)) wff
			#"E. s (bk_arg L J M T x (ir_tCode s) /\ ((bk_list a (bk_len s) /\ ~ paLT bk_fs (pAdd (bk_en L J M T) (bk_len s))) /\ A. t A. i (word_below (bk_len s) t -> pAdd (pAdd i t) u1 = bk_len s -> E. y E. u ((bk_nth a t y /\ bk_nth s i u) /\ bk_arg L J M T y u))))")
		(def F local bkt_kJm ((L J M T class) (dummy a x set)) wff
			#"E. x E. a (bk_node L J M T = ir_jmp x a /\ bkt_jRest L J M T x a)")
		(theorem F bkt_kind ((L D class) (j M T set))
			#"bk_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> (bk_midOk L D j M T /\ (bk_isOp (bk_node L j M T) \/ bk_isEff (bk_node L j M T))) \/ bkt_kBr L j M T \/ ((bkt_kEx L j M T \/ bkt_kJm L j M T) /\ bk_isEnd (bk_node L j M T))"
			(with-dummies (aux1 aux2 aux3) (sExps 4 (sApp 'bk_kind (sH 4 1) (sH 4 2) (sH 4 3) (sH 4 4)))))
		(theorem F bkt_kBrP ((L J M T class) (bound x b c set))
			#"bkt_kBr L J M T -> E. x E. b E. c (T = mz /\ (bk_node L J M T = ir_br x b c /\ bk_arg L J M T x (ir_tWord ir_w1)))"
			'bkt_pull3)
		# The jump step, until its template is proved
		(def F local bkt_jstep ((L D class) (c0 set) (Y class) (p r tr set) (dummy M T a b g j m o s w x set)) wff
			#"A. j A. M A. T A. g A. w A. s A. b A. m A. x A. a A. o (word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> a64f_seen Y p r tr (bk_addr (bk_idx L j M T mz)) b m -> bk_mem L D m -> bk_here L D c0 j M T g w s m -> bk_node L j M T = ir_jmp x a -> ir_out word_V (bk_prog L) s o -> bkt_goal L D c0 Y p r tr o)")
		(define (bkt-disp)
			(mm1-lazy
				(let
					((h
							(lambda (D i)
								(if (= D 0) (sH 13 i) (list 'Lsyl (sH 13 i) (mm1-apply-variadic bkt-p (bkt-ls D)))))))
					(let ((lv (lambda (D j . xs) (mm1-apply-variadic bkt-lv D j xs))))
						(letrec ((src (lambda (D) (list 'Lsyl 'anl (h D 1)))))
							(letrec
								((posQ (lambda (q) (mm1-lazy (tac-bind (xs-ev q) (lambda (ev) (tac-return (list 'La1i (list 'mpbir (list 'ordLtCongR (mm1-nth 1 ev)) (bkM-lt 0 (car ev)))))))))))
								(letrec ((IH (lambda (D q) (mm1-lazy (tac-bind (tac-bind (xs-cnat q) (lambda (%v73) (tac-return (list 'La1i %v73)))) (lambda (%v74) (tac-bind (posQ q) (lambda (%v75) (tac-return (sApp 'bkt_ihQ (src D) (h D 3) (h D 4) (h D 5) %v74 %v75 (h D 12))))))))))) (letrec ((base (lambda (D) (list (h D 1) (h D 3) (h D 4) (h D 5) (h D 6) (h D 7) (h D 8))))) (letrec ((tail (lambda (D) (list (h D 11) (h D 9) (h D 10))))) (letrec ((st (lambda (th D mid ih) (mm1-apply-variadic sApp th (sCat (base D) (sCat mid (sCat (tail D) ih))))))) (letrec ((opNode2 (lambda (D) (list 'mEqTrd (lv D 3) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (lv D 5 'anl) '(La1i mEqId)))))))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (IH 5 'u2) (lambda (%v76) (tac-return (list %v76)))) (lambda (%v77) (tac-return (st 'bkt_stepC1 5 (list (lv 5 3) (lv 5 5 'anl 'anl) (lv 5 5 'anl 'anr) (lv 5 5 'anr)) %v77)))) (lambda (%v78) (tac-return (sElim '(l) %v78)))) (lambda (%v79) (tac-return (list 'Lmpd (lv 4 4) %v79)))) (lambda (%v80) (tac-return (list 'exp %v80)))) (lambda (K1) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (IH 5 'u2) (lambda (%v81) (tac-return (list %v81)))) (lambda (%v82) (tac-return (st 'bkt_stepC64 5 (list (lv 5 3) (lv 5 5 'anl 'anl) (lv 5 5 'anl 'anr) (lv 5 5 'anr)) %v82)))) (lambda (%v83) (tac-return (sElim '(l) %v83)))) (lambda (%v84) (tac-return (list 'Lmpd (lv 4 4) %v84)))) (lambda (%v85) (tac-return (list 'exp %v85)))) (lambda (K2) (letrec ((bin (lambda (th q) (mm1-lazy (tac-bind (tac-bind (tac-bind (IH 6 q) (lambda (%v89) (tac-return (list %v89)))) (lambda (%v90) (tac-return (st th 6 (list (opNode2 6) (lv 6 6)) %v90)))) (lambda (%v91) (tac-return (list 'exp %v91)))))))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bin 'bkt_stepEq '(Tb1 (Tb1 u1))) (lambda (%v92) (tac-bind (bin 'bkt_stepAdd 'u4) (lambda (%v93) (tac-return (list 'eord %v92 %v93)))))) (lambda (%v94) (tac-bind (bin 'bkt_stepSub 'u4) (lambda (%v95) (tac-return (list 'eord %v94 %v95)))))) (lambda (%v96) (tac-bind (bin 'bkt_stepLt '(Tb0 (Tb1 (Tb1 u1)))) (lambda (%v97) (tac-return (list 'eord %v96 %v97)))))) (lambda (%v98) (tac-return (list 'Lmpd (lv 5 4 'anl) %v98)))) (lambda (%v99) (tac-return (sElim '(x y) %v99)))) (lambda (%v100) (tac-return (list 'Lmpd (lv 4 4 'anr) %v100)))) (lambda (%v101) (tac-return (list 'exp %v101)))) (lambda (K3) (let ((PARTS (list 'Lsyl 'bkS_fblockParts (lv 5 5 'anr 'anr)))) (let ((BLK (list 'Lsyl '(!! iex b9) (list 'mpbid (list 'Lsyl 'irt_elCong (list 'sylc 'ir_pairEq (list 'Lsyl 'anl PARTS) (list 'sylc 'ir_pairEq (list 'Lsyl 'anrl PARTS) (list 'Lsyl 'anrr PARTS)))) (sApp 'bkS_fblockIn (src 5) (lv 5 5 'anr 'anl)))))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (IH 5 'u2) (lambda (%v102) (tac-return (list %v102)))) (lambda (%v103) (tac-return (st 'bkt_stepAddr 5 (list (lv 5 3) (lv 5 5 'anl 'anl) (lv 5 5 'anl 'anr) BLK) %v103)))) (lambda (%v104) (tac-return (sElim '(v q j9 b9) %v104)))) (lambda (%v105) (tac-return (list 'Lmpd (list 'Lsyl 'bkt_fk4P (lv 4 4)) %v105)))) (lambda (%v106) (tac-return (list 'exp %v106)))) (lambda (K4) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (IH 5 'u2) (lambda (%v107) (tac-return (list %v107)))) (lambda (%v108) (tac-return (st 'bkt_stepTab 5 (list (lv 5 3) (lv 5 5 'anl 'anl) (lv 5 5 'anl 'anr)) %v108)))) (lambda (%v109) (tac-return (sElim '(h9 e9) %v109)))) (lambda (%v110) (tac-return (list 'Lmpd (lv 4 4) %v110)))) (lambda (%v111) (tac-return (list 'exp %v111)))) (lambda (K5) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (IH 5 '(Tb1 u4)) (lambda (%v112) (tac-return (list (h 5 2) %v112)))) (lambda (%v113) (tac-return (st 'bkt_stepGet 5 (list (lv 5 3) (lv 5 5 'anl) (lv 5 5 'anr 'anl)) %v113)))) (lambda (%v114) (tac-return (sElim '(e9 x y) %v114)))) (lambda (%v115) (tac-return (list 'Lmpd (list 'Lsyl 'bkt_fk6P (lv 4 4)) %v115)))) (lambda (%v116) (tac-return (list 'exp %v116)))) (lambda (K6) (let ((FE (sApp 'bkS_fokE (sApp 'bkS_fopOk (src 3) (h 3 3) (h 3 4) (h 3 5) (lv 3 3)) (lv 3 3)))) (let ((OPC (list 'exp (list 'Lmpd (lv 2 2) (sElim '(f a k) (list 'Lmpd (list 'Lsyl 'anr FE) (list 'eord (list 'eord (list 'eord (list 'eord (list 'eord K1 K2) K3) K4) K5) K6))))))) (let ((ABS (list 'exp (list 'Lmpd (lv 3 2) (sElim '(f a k) (list 'sylc 'absurd (list 'Lsyl 'bkS_notOpEff (lv 4 4)) (list 'Lsyl 'bkS_fopIs (lv 4 3)))))))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (IH 4 '(Tb1 u4)) (lambda (%v117) (tac-return (list (h 4 2) %v117)))) (lambda (%v118) (tac-return (st 'bkt_stepSet 4 (list (lv 4 4 'anl) (lv 4 4 'anr 'anl) (lv 4 4 'anr 'anr 'anl)) %v118)))) (lambda (%v119) (tac-return (sElim '(f a k e9 x y z) %v119)))) (lambda (%v120) (tac-return (list 'Lmpd (list 'Lsyl 'bkt_effP (lv 3 3)) %v120)))) (lambda (%v121) (tac-return (list 'exp %v121)))) (lambda (EOK) (let ((EFC (list 'exp (list 'Lmpd (lv 2 1 'anl) (list 'eord ABS EOK))))) (let ((CASEA (list 'exp (list 'Lmpd (lv 1 1 'anr) (list 'eord OPC EFC))))) (let ((nT (lambda (D) (list 'word_belowNat (h D 5))))) (letrec ((TZ (lambda (D) (lv D 2 'anl)))) (letrec ((NB (lambda (D) (lv D 2 'anr 'anl)))) (letrec ((SZ (lambda (D) (sApp 'bk_sizeBr (NB D))))) (letrec ((THEN (lambda (D) (mm1-lazy (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkt-eq '(ms mz) 'u1) (lambda (%v128) (tac-return (list 'La1i %v128)))) (lambda (%v129) (tac-return (list 'mEqTrd (list 'Lsyl 'Tsuceq (TZ D)) %v129)))) (lambda (%v130) (tac-return (list 'Lsyl 'bkSc_k_bk_idx_3 %v130)))) (lambda (%v131) (tac-return (list 'mEqTrd (list 'Lsyl 'bkL_nextT (nT D)) %v131)))) (lambda (%v132) (tac-return (list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_idx_4 (list 'opsSym (SZ D))) %v132)))) (lambda (EQ) (tac-bind (IH D '(Tb0 (Tb1 u1))) (lambda (%v133) (tac-return (list 'mpbid (list 'Lsyl 'bkt_qCong EQ) %v133)))))))))) (letrec ((ELSE (lambda (D) (let* ((NB0 (list 'mEqTrd (list 'Lsyl 'bkS_fnodeCongT (list 'opsSym (TZ D))) (NB D)))) (define LT (list 'mpbird (list 'Lsyl 'word_ltCongL (list 'Lsyl 'bkSc_k_bk_idx_3 (TZ D))) (sApp 'bkt_elseLt (src D) (h D 3) (h D 4) (list 'Lsyl 'bkL_isBrI NB0) (sApp 'bk_sizeBr NB0)))) (define NI (list 'sylc 'pAddNat '(La1i bkS_sumNat) (list 'sylc 'pAddNat '(La1i bkS_sumNat) (list 'sylc 'pAddNat '(La1i bkS_sumNat) '(La1i pZeroNat))))) (sApp 'bkt_ihLt (h D 12) NI LT))))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (THEN 2) (lambda (%v134) (tac-return (list %v134 (ELSE 2))))) (lambda (%v135) (tac-return (st 'bkt_stepBr 2 (list (NB 2)) %v135)))) (lambda (%v136) (tac-return (sElim '(x b9 c9) %v136)))) (lambda (%v137) (tac-return (list 'Lmpd (list 'Lsyl 'bkt_kBrP (lv 1 1)) %v137)))) (lambda (%v138) (tac-return (list 'exp %v138)))) (lambda (CASEB) (let ((EXIT (list 'exp (list 'Lmpd (lv 2 2) (sElim '(x) (mm1-apply-variadic sApp 'bkt_stepExit (sCat (base 3) (list (lv 3 3 'anl) (h 3 11))))))))) (let ((JS (list 'Lsyl '(!! eal o) (list 'Lsyl '(!! eal a) (list 'Lsyl '(!! eal x) (list 'Lsyl '(!! eal m) (list 'Lsyl '(!! eal b) (list 'Lsyl '(!! eal s) (list 'Lsyl '(!! eal w) (list 'Lsyl '(!! eal g) (list 'Lsyl '(!! eal T) (list 'Lsyl '(!! eal M) (list 'Lsyl '(!! eal j) (h 3 13)))))))))))))) (let ((JMP (list 'exp (list 'Lmpd (lv 2 2) (sElim '(x a) (foldl (list (h 3 3) (h 3 4) (h 3 5) (h 3 6) (h 3 7) (h 3 8) (lv 3 3 'anl) (h 3 11)) JS (lambda (acc p) (list 'Lmpd p acc)))))))) (let ((CASEC (list 'exp (list 'Lmpd (lv 1 1 'anl) (list 'eord EXIT JMP))))) (tac-return (sExps 13 (list 'Lmpd (sApp 'bkt_kind (src 0) (h 0 3) (h 0 4) (h 0 5)) (list 'eord (list 'eord CASEA CASEB) CASEC)))))))))))))))))))))))))))))))))))))))))))))))))
		# The step of one node position, by its kind; jumps by the jump step
		(theorem F bkt_nodeStep
			((L D class) (c0 set) (Y class) (p r set) (bound tr j M T g w s b m c o k2 set))
			#"bk_ok L D -> bkB_range L D c0 -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> a64f_seen Y p r tr (bk_addr (bk_idx L j M T mz)) b m -> bk_mem L D m -> bk_here L D c0 j M T g w s m -> bkB_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> ir_out word_V (bk_prog L) s o -> A. k2 (paLT (bk_idx L j M T mz) k2 -> bkt_q L D c0 Y p r tr k2) -> bkt_jstep L D c0 Y p r tr -> bkt_goal L D c0 Y p r tr o"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkt-disp))))
		(theorem F bkt_ihEq ((L D class) (c0 set) (Y class) (p r tr set) (K K2 class) (bound k2 set))
			#"K = K2 -> (A. k2 (paLT K k2 -> bkt_q L D c0 Y p r tr k2) <-> A. k2 (paLT K2 k2 -> bkt_q L D c0 Y p r tr k2))"
			'(!! aleqd k2 @ imeq1d @ Lsyl word_ltCongL Lid))
		# The `step` obligation of `bkt_termOf`, from the node position and the jump step
		(theorem F bkt_stepAll
			((L D Y class) (c0 w p r set) (bound tr o k k2 c s set)
				(hj #"bkt_pre L D Y c0 w p -> bkt_jstep L D c0 Y p r tr"))
			#"bkt_pre L D Y c0 w p -> yReach (bk_mach L) c0 c -> bkt_node L D c0 Y p r tr c s k -> ir_out word_V (bk_prog L) s o -> A. k2 (paLT k k2 -> bkt_q L D c0 Y p r tr k2) -> bkt_goal L D c0 Y p r tr o"
			(mm1-proof
				(let*
					((h
							(lambda (D i)
								(if (= D 0) (sH 5 i) (list 'Lsyl (sH 5 i) (mm1-apply-variadic bkt-p (bkt-ls D))))))
						(N (lambda xs (mm1-apply-variadic bkt-lv 1 1 xs))))
					(let ((KEQ (N 'anl 'anr 'anl)))
						(let
							((OK (list 'Lsyl 'anl (list 'Lsyl '(bi1i bk_okIff) (list 'Lsyl 'anl (list 'Lsyl 'anll (h 1 1)))))))
							(let
								((SEEN (list 'mpbid (list 'Lsyl 'bkt_seenCongP (list 'Lsyl 'bkL_addrCong KEQ)) (N 'anr 'anl))))
								(let ((IH (list 'mpbid (list 'Lsyl 'bkt_ihEq KEQ) (h 1 5)))) (refine (sExps 5 (list 'Lmpd (h 0 3) (sElim '(j M T g w2 b m) (sApp 'bkt_nodeStep OK (list 'Lsyl 'anr (h 1 1)) (N 'anl 'anl 'anl 'anl) (N 'anl 'anl 'anl 'anr) (N 'anl 'anl 'anr) SEEN (N 'anr 'anr 'anl 'anl) (N 'anr 'anr 'anl 'anr) (N 'anr 'anr 'anr) (h 1 2) (h 1 4) IH (list 'Lsyl 'hj (h 1 1))))))))))))))
		# `bk_term` from the jump step
		(theorem F bkt_termJ
			((L D Y class) (c0 w p r bit set) (bound tr set)
				(hj #"bkt_pre L D Y c0 w p -> bkt_jstep L D c0 Y p r tr"))
			#"bk_compile L D = bk_okv Y -> bk_init L D c0 w -> a64_start Y p -> bkB_range L D c0 -> bk_exits L c0 bit -> bkB_nativeExit Y p r bit"
			'(!! bkt_termOf tr o k k2 c s (bkt_stepAll hj)))))
