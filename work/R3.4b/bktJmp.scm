# Transpiled once from R3.4b/bktJmp.mm1 at d09142bf0df9; this is the source
(define-library (R3.4b bktJmp)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4b bktTerm) F) R3.4b/bktTerm:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.3 a64 sem) bkM-lt bkM-nat)
		(only (R3.2.3 bk dcell) sApp sElim sExps sH sUp)
		(only (R3.4b bkt) bkt-eq)
		(only (R3.4b bktLt) bkt-NEq)
		(only (R3.4b bktSrc) bkt-ls bkt-lv bkt-p))
	(export F bkt-jst bkt-jloop bkt-cong2 bkt-sucEq bkt-jstep)
	(begin
		(define F (unit "R3.4b/bktJmp"))
		(import-unit F R3.4b/bktTerm:F)
		# Template `jump`: rcx gets the code value, the arguments go to frame cells `en + t` (phase A), then to cells `t`
		# (phase B), and `JMP RCX` enters the target block. The phase invariants are definitions so that their existentials
		# are eliminated under fresh names
		(def F local bkt_jIA ((L D class) (c0 set) (Y class) (p r tr j M T g w s a S set) (CV I class) (dummy X b2 t w2 set)) wff
			#"E. w2 E. b2 (a64f_seen Y p r tr (bk_addr (bk_idx L j M T (pAdd (pMul u2 I) u1))) b2 w2 /\ ((x_reg b2 x_rcx = CV /\ bk_mem L D w2) /\ (bk_here L D c0 j M T g w s w2 /\ A. t A. X (word_below I t -> bk_jarg L D S a g t X -> a64_rd w2 (bk_ca L (pAdd (bk_en L j M T) t)) X))))")
		(def F local bkt_jIB ((L D Y class) (p r tr j M T g w a S set) (CV K I class) (dummy X b2 t w2 set)) wff
			#"E. w2 E. b2 (a64f_seen Y p r tr (bk_addr (bk_idx L j M T (pAdd (pMul u2 (pAdd K I)) u1))) b2 w2 /\ ((x_reg b2 x_rcx = CV /\ bk_mem L D w2) /\ (bk_world L D w w2 /\ A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t I -> a64_rd w2 (bk_ca L t) X) /\ (~ paLT t I -> a64_rd w2 (bk_ca L (pAdd (bk_en L j M T) t)) X)))))")
		# The value of argument `I` in phase B is still in its frame cell `E + I`
		(theorem F bkt_cellB ((L D S a class) (g m set) (E class) (I X0 set) (bound t X set))
			#"word_below (bk_len a) I -> bk_jarg L D S a g I X0 -> A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t I -> a64_rd m (bk_ca L t) X) /\ (~ paLT t I -> a64_rd m (bk_ca L (pAdd E t)) X)) -> a64_rd m (bk_ca L (pAdd E I)) X0"
			(mm1-proof
				(let* ((TE '(Lsyl anl anlr)) (XE '(Lsyl anl anl)) (G '(Lsyl anr anlr)))
					(let ((tI (list 'Lsyl '(bi2i mSetEq) TE)))
						(let ((xX (list 'Lsyl '(bi2i mSetEq) XE)))
							(let ((WB (list 'mpbird (list 'Lsyl 'bkS_sbelowCong TE) (list 'Lsyl 'anl G))))
								(let ((JA (list 'mpbird (list 'bitrd (list 'Lsyl 'bkP4_k_bk_jarg_5 tI) (list 'Lsyl 'bkP4_k_bk_jarg_6 xX)) (list 'Lsyl 'anr G)))) (let ((NL (list 'mpbird (list 'noteqd (list 'Lsyl 'word_ltCongL tI)) (list 'Lsyl 'ordIrrefl (list 'Lsyl 'indNatCv (list 'Lsyl 'anl (list 'Lsyl 'anl G))))))) (let ((RD (list 'Lmpd NL (list 'Lsyl 'anr (list 'Lmpd JA (list 'Lmpd WB 'anr)))))) (let ((B2 (list 'mpbid (list 'bkS_frdD (list 'Lsyl 'bkLc_k_bk_ca_1 (list 'Lsyl 'Taddeq2 tI)) xX) RD))) (refine (list 'exp (list '!! 'sem_getd 't (list 'exp (list 'exp (list 'sylc (list '!! 'sem_getd 'X (list 'exp (list 'exp B2))) 'anl 'anr))))))))))))))))
		(theorem F bkt_jqFs ((L J M T class) (a S set))
			#"bkS_jQ L J M T a S -> ~ paLT bk_fs (pAdd (bk_en L J M T) (bk_len a))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) '(mpbird (noteqd @ Lsyl ordLtCongR @ Lsyl Taddeq2 @ Lsyl bkS_listLen anll) anlr)))
		(define (bkt-jst B)
			(mm1-lazy
				(let ((n (if (mm1-truthy B) 10 8)))
					(letrec
						((H
								(lambda (d i) (if (= d 0) (sH n i) (list 'Lsyl (sH n i) (mm1-apply-variadic bkt-p (bkt-ls d)))))))
						(let ((lv (lambda (D j . xs) (mm1-apply-variadic bkt-lv D j xs))))
							(letrec ((src (lambda (d) (list 'Lsyl 'anl (H d 1)))))
								(letrec ((nI (lambda (d) (list 'word_belowNat (H d 7))))) (letrec ((ltI (lambda (d) (list 'Lsyl 'anr (H d 7))))) (let ((nN '(La1i bkL_lenNat))) (let ((ENN '(La1i bkS_enNat))) (letrec ((JFS (lambda (d) (list 'Lsyl 'bkt_jqFs (H d 6))))) (letrec ((JC (lambda (d) (sApp 'bkP4_jcell ENN nN (nI d) (ltI d) (JFS d))))) (letrec ((KEQ (lambda (d) (H d 10)))) (letrec ((KQ (lambda (d) (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 (list 'Lsyl 'Taddeq1 (KEQ d))))))) (letrec ((nK0 (lambda (d) (if (mm1-truthy B) (list 'mpbird (list 'Lsyl 'bNatCong (KEQ d)) nN) nN)))) (letrec ((ltIK (lambda (d) (if (mm1-truthy B) (list 'mpbird (list 'Lsyl 'ordLtCongR (KEQ d)) (ltI d)) (ltI d))))) (letrec ((SIZE (lambda (d) (if (mm1-truthy B) (list 'mEqTrd (sApp 'bk_sizeJmp (H d 5)) (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 (list 'opsSym (KEQ d))))) (sApp 'bk_sizeJmp (H d 5)))))) (letrec ((sizeLt (lambda (d lt) (list 'mpbird (list 'Lsyl 'ordLtCongR (SIZE d)) lt)))) (letrec ((sucEq (lambda (nx) (list 'mEqTrd '(La1i (Taddeq2 Tb10)) (list 'Dadd12 nx))))) (letrec ((base (lambda (d) (if (mm1-truthy B) (list 'sylc 'pMulNat '(La1i tu2) (list 'sylc 'pAddNat (nK0 d) (nI d))) (list 'sylc 'pMulNat '(La1i tu2) (nI d)))))) (letrec ((q1n (lambda (d) (list 'sylc 'pAddNat (base d) '(La1i tu1))))) (letrec ((q1lt (lambda (d) (if (mm1-truthy B) (sApp 'bkP4_jqC (nI d) (nK0 d) (list 'orld (ltIK d))) (sApp 'bkP4_jqA (nI d) nN (ltI d)))))) (letrec ((q2eq (lambda (d) (list 'mEqTrd (list 'opsSym (sucEq (q1n d))) (list 'Lsyl 'bkP4_jsA (base d)))))) (letrec ((q2n (lambda (d) (list 'Lsyl 'pSuccNat (q1n d))))) (letrec ((q2lt (lambda (d) (list 'mpbird (list 'Lsyl 'word_ltCongL (q2eq d)) (if (mm1-truthy B) (sApp 'bkP4_jqD (nI d) (nK0 d) (ltIK d)) (sApp 'bkP4_jqB (nI d) nN (ltI d))))))) (letrec ((q3eq (lambda (d) (list 'mEqTrd (list 'Lsyl 'Tsuceq (q2eq d)) (list 'mEqTrd (list 'opsSym (sucEq (list 'sylc 'pAddNat (base d) '(La1i tu2)))) (if (mm1-truthy B) (sApp 'bkP4_jsC (nK0 d) (nI d)) (list 'Lsyl 'bkP4_jsB (nI d)))))))) (letrec ((INS (lambda (d leaf) (sApp 'bkP4_insJ (H d 5) (list 'orld (list 'orrd (sApp 'bkP4_jc (H d 7) leaf))))))) (letrec ((INS1 (lambda (d) (INS d (if (mm1-truthy B) (list 'orld (list 'orrd (list 'iand (KQ d) '(La1i mEqId)))) (list 'orld (list 'orld (list 'orld (list 'iand '(La1i mEqId) '(La1i mEqId)))))))))) (letrec ((INS2 (lambda (d) (INS d (if (mm1-truthy B) (list 'orrd (list 'iand (list 'mEqTrd (q2eq d) (KQ d)) '(La1i mEqId))) (list 'orld (list 'orld (list 'orrd (list 'iand (q2eq d) '(La1i mEqId)))))))))) (letrec ((slot (lambda (d qn qlt ins mem) (sApp 'bkt_slotQ (H d 1) mem (H d 2) (H d 3) (H d 4) qn (sizeLt d qlt) ins)))) (letrec ((nK (lambda (d qn qlt) (sApp 'bkt_idxNatQ (src d) (H d 2) (H d 3) (H d 4) qn (sizeLt d qlt))))) (letrec ((nP (lambda (d qn qlt) (list 'Lsyl 'bk_addrNat (nK d qn qlt))))) (letrec ((moveTo (lambda (d qn qlt s) (list 'mpbird (list 'Lsyl 'bkt_seenCongP (list 'opsSym (sApp 'bkt_nextSlot (src d) (H d 2) (H d 3) (H d 4) qn (nK d qn qlt)))) s)))) (let ((sM '(La1i ir_setIsSet))) (letrec ((IV (lambda (d . xs) (mm1-apply-spread lv d 1 xs)))) (let ((LV (if (mm1-truthy B) 3 2))) (letrec ((RD (lambda (d) (lv d LV)))) (letrec ((VAL (lambda (d) (if (mm1-truthy B) (lv d 2) (sApp 'bkP4_jArgX (H d 6) (H d 7) (list 'Lsyl 'anrl (IV d 'anr 'anr 'anl)) (RD d)))))) (letrec ((nx (lambda (d) (list 'Lsyl 'anl (list 'Lsyl 'bk_rdWord (RD d)))))) (letrec ((B1s (lambda (d) (sApp 'a64f_bankSet '(La1i ir_setIsSet) '(La1i (bkLc_natSet pZeroNat)) (list 'Lsyl 'bkLc_natSet (nx d)))))) (letrec ((natC (lambda (d) (if (mm1-truthy B) (nI d) (list 'sylc 'pAddNat ENN (nI d)))))) (letrec ((ltCfs (lambda (d) (if (mm1-truthy B) (list 'Lsyl 'anr (JC d)) (list 'Lsyl 'anl (JC d)))))) (let ((low0 (list 'La1i (list 'iani 'pZeroNat (bkM-lt 0 8))))) (letrec ((LA (lambda (d) (if (mm1-truthy B) (sApp 'bkP4_jca (H d 1) (list 'sylc 'pAddNat ENN (nI d)) (list 'Lsyl 'anl (JC d))) (sApp 'bkP4_jXa (H d 6) (H d 7) (H d 1) (list 'mtd (JFS d) (list 'exp (list 'bkS_Tsyl3 'wrW_ltAddR '(La1i tu40) (list 'anwl nN) 'anr)))))))) (letrec ((S1 (lambda (d) (mm1-lazy (let* ((SL (slot d (q1n d) (q1lt d) (INS1 d) (IV d 'anr 'anl 'anr)))) (tac-bind (tac-bind (tac-bind (bkt-eq '(pAdd u8 u2) 'bk_ten) (lambda (%v33) (tac-return (list 'La1i %v33)))) (lambda (%v34) (tac-return (sApp 'bkt_pads SL (nP d (q1n d) (q1lt d)) (B1s d) sM '(La1i tu8) '(La1i tu2) %v34 '(La1i bkt_nopsAbs) (sApp 'bkt_adv (sApp 'bkt_loadD SL low0 (list 'Lsyl 'anl (LA d)) (list 'Lsyl 'anr (LA d)) (nx d) (RD d)) (list 'Lsyl 'bkLc_natSet (list 'sylc 'pAddNat (nP d (q1n d) (q1lt d)) '(La1i tu8))) (B1s d) sM (IV d 'anl)))))) (lambda (%v35) (tac-return (moveTo d (q1n d) (q1lt d) %v35))))))))) (letrec ((ltCnc (lambda (d) (sApp 'wrW_ltAddR (natC d) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) (ltCfs d))))) (letrec ((WR0 (lambda (d) (sApp 'bkt_storeW (H d 1) (IV d 'anr 'anl 'anr) (natC d) (ltCnc d) (list 'Lsyl 'bk_rdWord (RD d)))))) (let ((M2 (+ LV 1))) (letrec ((WR (lambda (d) (list 'Lsyl (WR0 (- d 1)) 'anl)))) (letrec ((WRw (lambda (d) (list 'mpbird '(Lsyl bkt_cWr3 anr) (WR d))))) (letrec ((CA (lambda (d) (sApp 'bkP4_jca (H d 1) (natC d) (ltCfs d))))) (letrec ((rax (lambda (d) (sApp 'bankValue '(La1i pZeroNat) (nx d))))) (letrec ((mem2 (lambda (d) (sApp 'bk_wrMem (IV d 'anr 'anl 'anr) (WRw d) (list 'Lsyl 'anl (CA d)) (list 'Lsyl 'bkP2_caNlt (natC d)))))) (letrec ((ST (lambda (d) (sApp 'bkt_storeD (slot d (q2n d) (q2lt d) (INS2 d) (IV d 'anr 'anl 'anr)) low0 (list 'Lsyl 'anl (CA d)) (list 'Lsyl 'anr (CA d)) (list 'mpbid (list 'bkM_wrD '(La1i mEqId) '(La1i mEqId) (list 'opsSym (rax d))) (WR d)))))) (letrec ((STW (lambda (d) (mm1-lazy (tac-bind (tac-bind (tac-bind (S1 (- d 1)) (lambda (%v39) (tac-return (list 'Lsyl %v39 'anl)))) (lambda (%v40) (tac-return (sApp 'bkt_adv (ST d) (list 'Lsyl 'bkLc_natSet (list 'sylc 'pAddNat (nP d (q2n d) (q2lt d)) '(La1i tu8))) (B1s d) '(Lsyl (!! iex w2) anr) %v40)))) (lambda (%v41) (tac-return (list 'mpbird (sApp 'bkt_seenCongSM '(La1i mEqId) 'anr) %v41)))))))) (letrec ((S3 (lambda (d) (mm1-lazy (tac-bind (tac-bind (tac-bind (tac-bind (bkt-eq '(pAdd u8 u2) 'bk_ten) (lambda (%v47) (tac-return (list 'La1i %v47)))) (lambda (%v48) (tac-bind (STW d) (lambda (%v49) (tac-return (sApp 'bkt_pads (slot d (q2n d) (q2lt d) (INS2 d) (mem2 d)) (nP d (q2n d) (q2lt d)) (B1s d) sM '(La1i tu8) '(La1i tu2) %v48 '(La1i bkt_nopsAbs) %v49)))))) (lambda (%v50) (tac-return (moveTo d (q2n d) (q2lt d) %v50)))) (lambda (%v51) (tac-return (list 'mpbird (list 'Lsyl 'bkt_seenCongP (list 'Lsyl 'bkL_addrCong (list 'Lsyl 'bkSc_k_bk_idx_4 (list 'opsSym (q3eq d))))) %v51)))))))) (letrec ((SEEN (lambda (d) (mm1-lazy (S3 d))))) (letrec ((RCX (lambda (d) (list 'mEqTrd (sApp 'bkK_movO (list 'La1i (bkM-nat 1)) (sApp 'x_putMove '(La1i pZeroNat) (nx d)) (bkt-NEq 1 0)) (IV d 'anr 'anl 'anl))))) (letrec ((KEEP (lambda (d) (if (mm1-truthy B) (sApp 'bk_worldWr (H d 1) (IV d 'anr 'anr 'anl) (WRw d) (nI d) (list 'Lsyl 'anr (JC d))) (sApp 'bk_hereWr (H d 1) (IV d 'anr 'anr 'anl) (WRw d) (natC d) (sApp 'bkS_fnlt ENN (nI d)) (list 'Lsyl 'anl (JC d))))))) (letrec ((CELLS (lambda (d) (sApp (if (mm1-truthy B) 'bkP4_jstB 'bkP4_jstA) (src d) (WRw d) ENN (nI d) (VAL d) (IV d 'anr 'anr 'anr))))) (let ((CONG '(aneqd (sylc bkt_seenCongSM Lid (La1i mEqId)) (aneq1d (aneq1d (Lsyl Teqeq1 (Lsyl bkR_atCongM Lid))))))) (letrec ((FIN (lambda (d) (mm1-lazy (tac-bind (tac-bind (SEEN d) (lambda (%v54) (tac-return (list 'iand %v54 (list 'iand (list 'iand (RCX d) (mem2 d)) (list 'iand (KEEP d) (CELLS d))))))) (lambda (%v55) (tac-return (list '!! 'n1f_exD 'b2 (B1s d) CONG %v55)))))))) (let ((MAT (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (WR0 (- M2 1)))))))) (tac-bind (tac-bind (tac-bind (tac-bind (FIN M2) (lambda (%v56) (tac-return (list 'exp %v56)))) (lambda (%v57) (tac-return (list '!! 'eximd 'w2 %v57)))) (lambda (%v58) (tac-return (list 'Lmpd MAT %v58)))) (lambda (BODY) (let ((VALUE (if (mm1-truthy B) (list 'Lmpd (sApp 'bkP4_jArgE (H 1 6) (H 1 7) (H 1 9)) (sElim '(x9) (list 'Lmpd (sApp 'bkt_cellB (H 2 7) (lv 2 2) (IV 2 'anr 'anr 'anr)) (list 'exp BODY)))) (list 'Lmpd (sApp 'bkP4_jRd (H 1 6) (H 1 7) (list 'Lsyl 'anrl (IV 1 'anr 'anr 'anl))) (sElim '(x9) BODY))))) (tac-return (sExps n (list 'Lmpd (H 0 8) (sElim '(m b) VALUE))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F bkt_jStepA
			((L D class) (c0 set) (Y class) (p r j M T g w s S set) (CV class) (bound tr x a I set))
			#"bk_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_jmp x a -> bkS_jQ L j M T a S -> word_below (bk_len a) I -> bkt_jIA L D c0 Y p r tr j M T g w s a S CV I -> bkt_jIA L D c0 Y p r tr j M T g w s a S CV (ms I)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33) (bkt-jst #false))))
		(theorem F bkt_jStepB ((L D Y class) (p r j M T g w S set) (CV K class) (bound tr x a I m0 set))
			#"bk_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_jmp x a -> bkS_jQ L j M T a S -> word_below (bk_len a) I -> bkt_jIB L D Y p r tr j M T g w a S CV K I -> E. m0 bk_frame L D j M T g m0 -> K = bk_len a -> bkt_jIB L D Y p r tr j M T g w a S CV K (ms I)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33) (bkt-jst #true))))
		# The two copy loops, by induction on the argument count
		(theorem F bkt_jIACong ((L D class) (c0 set) (Y class) (p r tr j M T g w s a S set) (CV Z Z2 class))
			#"Z = Z2 -> (bkt_jIA L D c0 Y p r tr j M T g w s a S CV Z <-> bkt_jIA L D c0 Y p r tr j M T g w s a S CV Z2)"
			'(!! exeqd w2 @ !! exeqd b2 @ aneqd
				(Lsyl bkt_seenCongP @ Lsyl bkL_addrCong @ Lsyl bkSc_k_bk_idx_4 @ Lsyl Taddeq1 @ Lsyl
					Tmuleq2 Lid) @ aneq2d @ aneq2d @ !! aleqd t @ !! aleqd X @ imeq1d @ aneq2d @ Lsyl
				ordLtCongR Lid))
		(theorem F bkt_jIBCong ((L D Y class) (p r tr j M T g w a S set) (CV K Z Z2 class))
			#"Z = Z2 -> (bkt_jIB L D Y p r tr j M T g w a S CV K Z <-> bkt_jIB L D Y p r tr j M T g w a S CV K Z2)"
			'(!! exeqd w2 @ !! exeqd b2 @ aneqd
				(Lsyl bkt_seenCongP @ Lsyl bkL_addrCong @ Lsyl bkSc_k_bk_idx_4 @ Lsyl Taddeq1 @ Lsyl
					Tmuleq2 @ Lsyl Taddeq2 Lid) @ aneq2d @ aneq2d @ !! aleqd t @ !! aleqd X @ imeq2d @
				imeq2d @ aneqd (imeq1d @ Lsyl ordLtCongR Lid) (imeq1d @ noteqd @ Lsyl ordLtCongR Lid)))
		(def F local bkt_jPA ((L D class) (c0 set) (Y class) (p r tr j M T g w s a S set) (CV Z class)) wff
			#"~ paLT (bk_len a) Z -> bkt_jIA L D c0 Y p r tr j M T g w s a S CV Z")
		(def F local bkt_jPB ((L D Y class) (p r tr j M T g w a S set) (CV K Z class)) wff
			#"~ paLT K Z -> bkt_jIB L D Y p r tr j M T g w a S CV K Z")
		(theorem F bkt_jPACong ((L D class) (c0 set) (Y class) (p r tr j M T g w s a S set) (CV Z Z2 class))
			#"Z = Z2 -> (bkt_jPA L D c0 Y p r tr j M T g w s a S CV Z <-> bkt_jPA L D c0 Y p r tr j M T g w s a S CV Z2)"
			'(imeqd (noteqd ordLtCongR) bkt_jIACong))
		(theorem F bkt_jPBCong ((L D Y class) (p r tr j M T g w a S set) (CV K Z Z2 class))
			#"Z = Z2 -> (bkt_jPB L D Y p r tr j M T g w a S CV K Z <-> bkt_jPB L D Y p r tr j M T g w a S CV K Z2)"
			'(imeqd (noteqd ordLtCongR) bkt_jIBCong))
		(define (bkt-jloop B)
			(mm1-lazy
				(let ((n (if (mm1-truthy B) 9 7)))
					(letrec ((G (lambda (i) (list 'Lsyl (sH n i) '(Lsyl anl anll)))))
						(let ((NY '(Lsyl anr anll)))
							(let ((nLen '(La1i bkL_lenNat)))
								(let ((nK (if (mm1-truthy B) (list 'mpbird (list 'Lsyl 'bNatCong (sH n 9)) nLen) nLen))) (let ((nKs (if (mm1-truthy B) (list 'mpbird (list 'Lsyl 'bNatCong (G 9)) nLen) nLen))) (let ((YLT (list 'mpbid (list 'Lsyl 'ordLtCongR (list 'Dadd01 nKs)) (sApp 'bkP4_ltPlus NY nKs '(La1i pZeroNat) 'anr)))) (let ((YLTa (if (mm1-truthy B) (list 'mpbid (list 'Lsyl 'ordLtCongR (G 9)) YLT) YLT))) (let ((WBY (list 'iand (sApp 'bkS_fltFin YLTa nLen) YLTa))) (let ((IH (list 'Lmpd (sApp 'bkK_asym NY YLT) 'anlr))) (let ((STEP (list 'exp (list 'exp (if (mm1-truthy B) (sApp 'bkt_jStepB (G 1) (G 2) (G 3) (G 4) (G 5) (G 6) WBY IH (G 8) (G 9)) (sApp 'bkt_jStepA (G 1) (G 2) (G 3) (G 4) (G 5) (G 6) WBY IH)))))) (let ((IND (list '!! 'interpIndD 'x9 'y (if (mm1-truthy B) 'bkt_jPBCong 'bkt_jPACong) (if (mm1-truthy B) 'bkt_jPBCong 'bkt_jPACong) (if (mm1-truthy B) 'bkt_jPBCong 'bkt_jPACong) (if (mm1-truthy B) 'bkt_jPBCong 'bkt_jPACong) (list 'a1d (sH n 7)) STEP))) (refine (sExps n (list 'Lmpd (list 'Lsyl 'ordIrrefl nK) (list 'Lmpd nK IND))))))))))))))))))
		(theorem F bkt_jLoopA
			((L D class) (c0 set) (Y class) (p r j M T g w s S set) (CV class) (bound tr x a set))
			#"bk_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_jmp x a -> bkS_jQ L j M T a S -> bkt_jIA L D c0 Y p r tr j M T g w s a S CV mz -> bkt_jIA L D c0 Y p r tr j M T g w s a S CV (bk_len a)"
			(mm1-proof (bkt-jloop #false)))
		(theorem F bkt_jLoopB ((L D Y class) (p r j M T g w S set) (CV K class) (bound tr x a m0 set))
			#"bk_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_jmp x a -> bkS_jQ L j M T a S -> bkt_jIB L D Y p r tr j M T g w a S CV K mz -> E. m0 bk_frame L D j M T g m0 -> K = bk_len a -> bkt_jIB L D Y p r tr j M T g w a S CV K K"
			(mm1-proof (bkt-jloop #true)))
		# Slot 0 loads the code value into rcx; phase A starts with no argument copied
		(define bkt-cong2
			'(aneqd (sylc bkt_seenCongSM Lid (La1i mEqId))
				(aneq1d (aneq1d (Lsyl Teqeq1 (Lsyl bkR_atCongM Lid))))))
		(define bkt-sucEq (lambda (nx) (list 'mEqTrd '(La1i (Taddeq2 Tb10)) (list 'Dadd12 nx))))
		(theorem F bkt_jStart
			((L D class) (c0 set) (Y class) (p r j M T g w s S v b set) (bound tr x a m set))
			#"bk_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_jmp x a -> bkS_jQ L j M T a S -> a64f_seen Y p r tr (bk_addr (bk_idx L j M T mz)) b m -> bk_mem L D m -> bk_here L D c0 j M T g w s m -> bk_arg L j M T x (ir_tCode S) -> a64_rd m (bk_xa L (bk_en L j M T) x) (bk_cv L v) -> bkt_jIA L D c0 Y p r tr j M T g w s a S (bk_cv L v) mz"
			(mm1-proof
				(let* ((H (lambda (i) (sH 11 i))) (Z0 '(La1i pZeroNat)) (sM '(La1i ir_setIsSet)))
					(let ((src (list 'Lsyl 'anl (H 1))))
						(let ((n4k '(sylc pMulNat (La1i tu4) (La1i bkL_lenNat))))
							(let
								((LT0 (sApp 'bkP4_zLt (list 'sylc 'pAddNat n4k Z0) (sApp 'wrW_ltAddL Z0 n4k (list 'La1i (bkM-lt 0 2))))))
								(let ((SLT (list 'mpbird (list 'Lsyl 'ordLtCongR (sApp 'bk_sizeJmp (H 5))) LT0))) (let ((INS0 (sApp 'bkP4_insJ (H 5) '(orld (orld (iand (La1i mEqId) (La1i mEqId))))))) (let ((SL (sApp 'bkt_slotQ (H 1) (H 8) (H 2) (H 3) (H 4) Z0 SLT INS0))) (let ((FSE (list 'mtd (list 'Lsyl 'bkt_jqFs (H 6)) (list 'exp (list 'bkS_Tsyl3 'wrW_ltAddR '(La1i tu40) '(anwl (La1i bkL_lenNat)) 'anr))))) (let ((XA (sApp 'bkK_xaLt (H 1) (H 10) FSE))) (let ((NCV (list 'Lsyl 'anl (list 'Lsyl 'bk_rdWord (H 11))))) (let ((LD (sApp 'bkt_loadD SL (list 'La1i (list 'iani (bkM-nat 1) (bkM-lt 1 8))) (list 'Lsyl 'anl XA) (list 'Lsyl 'anr XA) NCV (H 11)))) (let ((B1s (sApp 'a64f_bankSet sM (list 'La1i (list 'bkLc_natSet (bkM-nat 1))) (list 'Lsyl 'bkLc_natSet NCV)))) (let ((nK0 (sApp 'bkt_idxNatQ src (H 2) (H 3) (H 4) Z0 SLT))) (let ((nP0 (list 'Lsyl 'bk_addrNat nK0))) (let ((ADV (sApp 'bkt_adv LD (list 'Lsyl 'bkLc_natSet (list 'sylc 'pAddNat nP0 '(La1i tu8))) B1s sM (H 7)))) (tac-bind (tac-bind (tac-bind (bkt-eq '(pAdd u8 u2) 'bk_ten) (lambda (%v61) (tac-return (list 'La1i %v61)))) (lambda (%v62) (tac-return (sApp 'bkt_pads SL nP0 B1s sM '(La1i tu8) '(La1i tu2) %v62 '(La1i bkt_nopsAbs) ADV)))) (lambda (PADS) (let ((S1 (list 'mpbird (list 'Lsyl 'bkt_seenCongP (list 'opsSym (sApp 'bkt_nextSlot src (H 2) (H 3) (H 4) Z0 nK0))) PADS))) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (bkt-eq '(pAdd (pMul u2 mz) u1) '(ms mz)) (lambda (%v63) (tac-return (list 'La1i %v63)))) (lambda (%v64) (tac-return (list 'Lsyl 'bkSc_k_bk_idx_4 %v64)))) (lambda (%v65) (tac-return (list 'Lsyl 'bkL_addrCong %v65)))) (lambda (%v66) (tac-return (list 'Lsyl 'bkt_seenCongP %v66)))) (lambda (%v67) (tac-return (list 'mpbird %v67 S1)))) (lambda (S1u) (let ((RCX (sApp 'bankValue (list 'La1i (bkM-nat 1)) NCV))) (let ((CELLS0 '(La1i (!! ax_gen t (!! ax_gen X (exp (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anl anl))) (Lsyl anr anl)))))))) (refine (sExps 11 (list 'Lsyl '(!! iex m) (list '!! 'n1f_exD 'b2 B1s bkt-cong2 (list 'iand S1u (list 'iand (list 'iand RCX (H 8)) (list 'iand (H 9) CELLS0)))))))))))))))))))))))))))))))
		# Phase A ends where phase B starts
		(theorem F bkt_cellsK ((L D S a class) (g m set) (E K K2 class) (bound t X set))
			#"K = K2 -> (A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t K -> a64_rd m (bk_ca L t) X) /\ (~ paLT t K -> a64_rd m (bk_ca L (pAdd E t)) X)) <-> A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t K2 -> a64_rd m (bk_ca L t) X) /\ (~ paLT t K2 -> a64_rd m (bk_ca L (pAdd E t)) X)))"
			'(!! aleqd t @ !! aleqd X @ imeq2d @ imeq2d @ aneqd (imeq1d @ Lsyl ordLtCongR Lid)
				(imeq1d @ noteqd @ Lsyl ordLtCongR Lid)))
		(theorem F bkt_jAB ((L D class) (c0 set) (Y class) (p r tr j M T g w s a S set) (CV K class))
			#"bkt_jIA L D c0 Y p r tr j M T g w s a S CV (bk_len a) -> K = bk_len a -> bkt_jIB L D Y p r tr j M T g w a S CV K mz"
			(mm1-proof
				(let* ((X (lambda xs (mm1-apply-variadic bkt-p 'anr xs))) (KEQ '(Lsyl anr anl)))
					(let ((nK (list 'mpbird (list 'Lsyl 'bNatCong KEQ) '(La1i bkL_lenNat))))
						(let
							((EQ (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 (list 'opsSym KEQ))) (list 'opsSym (list 'Lsyl 'bkP4_jsN nK)))))
							(let
								((SEEN (list 'mpbird (list 'Lsyl 'bkt_seenCongP (list 'Lsyl 'bkL_addrCong (list 'Lsyl 'bkSc_k_bk_idx_4 (list 'opsSym EQ)))) (X 'anl))))
								(with-dummies (aux1 aux2) (sExps 2 (list 'Lmpd (sH 2 1) (sElim '(m9 b9) (list 'Lsyl '(!! iex m9) (list 'Lsyl '(!! iex b9) (list 'iand SEEN (list 'iand (X 'anr 'anl) (list 'iand (list 'Lsyl 'anrr (X 'anr 'anr 'anl)) (list 'Lsyl 'bkP4_jAB (X 'anr 'anr 'anr)))))))))))))))))
		# `JMP RCX` after phase B: rcx holds the code value, frame cells `0 .. k - 1` the encoded arguments
		(def F local bkt_jFin ((L D Y class) (p r tr w a S g set) (CV class) (dummy X b m t set)) wff
			#"E. b E. m (a64f_seen Y p r tr CV b m /\ (bk_mem L D m /\ (bk_world L D w m /\ A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L t) X))))")
		(theorem F bkt_jEnd ((L D Y class) (p r j M T g w S v set) (K class) (bound tr x a set))
			#"bk_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_jmp x a -> K = bk_len a -> bkt_jIB L D Y p r tr j M T g w a S (bk_cv L v) K K -> bkt_jFin L D Y p r tr w a S g (bk_cv L v)"
			(mm1-proof
				(let*
					((H (lambda (i) (list 'Lsyl (sH 7 i) 'anl)))
						(X (lambda xs (mm1-apply-variadic bkt-p 'anr xs))))
					(let ((KEQ (H 6)))
						(let ((nK (list 'mpbird (list 'Lsyl 'bNatCong KEQ) '(La1i bkL_lenNat))))
							(let ((n4K (list 'sylc 'pMulNat '(La1i tu4) nK)))
								(let ((nQ (list 'sylc 'pAddNat n4K '(La1i tu1)))) (let ((SIZE (list 'mEqTrd (sApp 'bk_sizeJmp (H 5)) (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 (list 'opsSym KEQ)))))) (let ((LTQ (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'mEqTrd (list 'opsSym (list 'Lsyl 'bkP4_jsA n4K)) (bkt-sucEq nQ))) (list 'Lsyl 'ordLtSuccSelf nQ)))) (let ((INS (sApp 'bkP4_insJ (H 5) (list 'orrd (list 'iand (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 KEQ)) '(La1i mEqId)))))) (let ((SL (sApp 'bkt_slotQ (H 1) (X 'anr 'anl 'anr) (H 2) (H 3) (H 4) nQ (list 'mpbird (list 'Lsyl 'ordLtCongR SIZE) LTQ) INS))) (let ((SEENQ (list 'mpbid (list 'Lsyl 'bkt_seenCongP (list 'Lsyl 'bkL_addrCong (list 'Lsyl 'bkSc_k_bk_idx_4 (list 'Lsyl 'bkP4_jsE nK)))) (X 'anl)))) (let ((RCX (X 'anr 'anl 'anl))) (let ((SN (list 'Lsyl 'bkLc_natSet (list 'mpbird (list 'Lsyl 'bNatCong RCX) '(La1i (ax_mp bkS_sumNat bk_addrNat)))))) (let ((ADV (sApp 'bkt_adv (list 'Lsyl 'bkt_jmpD SL) SN '(La1i ir_setIsSet) '(La1i ir_setIsSet) SEENQ))) (let ((SEEN (list 'mpbid (list 'Lsyl 'bkt_seenCongP RCX) ADV))) (let ((CELLS (list 'Lsyl 'bkP4_jBA (list 'mpbid (list 'Lsyl 'bkt_cellsK KEQ) (X 'anr 'anr 'anr))))) (with-dummies (aux1 aux2) (sExps 7 (list 'Lmpd (sH 7 7) (sElim '(m9 b9) (list 'Lsyl '(!! iex b9) (list 'Lsyl '(!! iex m9) (list 'iand SEEN (list 'iand (X 'anr 'anl 'anr) (list 'iand (X 'anr 'anr 'anl) CELLS))))))))))))))))))))))))))
		# R3.2.3's `bk_enterJmp` with the entry `q` of the source jump given: the target block's start position
		(def F local bkt_jTgt ((L D class) (c0 q w v m set) (dummy b4 j2 s3 set)) wff
			#"E. j2 E. s3 ((((word_below (bk_nb L) j2 /\ bk_cv L v = bk_addr (bk_idx L j2 mz mz mz)) /\ bk_bv L j2 = v) /\ E. b4 (b4 = bk_body L j2 /\ ir_start b4 q s3)) /\ bk_here L D c0 j2 mz mz q w s3 m)")
		(theorem F bkt_jEnter ((bound X t set) (L D class) (c0 J M T g w s m m0 x a S v q set) (bound o set))
			#"bk_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> bk_node L J M T = ir_jmp x a -> bk_arg L J M T x (ir_tCode S) -> bk_srcAt L c0 J (bk_node L J M T) g w s -> bk_frame L D J M T g m0 -> bk_world L D w m -> ir_look g x v -> A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L t) X) -> bk_argv g a w q -> A. o (ir_out word_V (bk_prog L) s o <-> yJmp o v q) -> bkt_jTgt L D c0 q w v m"
			(mm1-proof
				(let* ((G (lambda (k d) (sUp d (sH 13 k)))) (TT (lambda (k d) (sUp (- d k) 'anr))))
					(letrec ((SRC (lambda (d) (list 'Lsyl 'anl (G 1 d)))))
						(letrec
							((JQ (lambda (d) (sApp 'bkS_jQS (SRC d) (G 2 d) (G 3 d) (G 4 d) (G 5 d) (G 6 d)))))
							(letrec ((ARGV (lambda (d) (list 'Lsyl 'anl (TT 3 d)))))
								(letrec ((LAST (lambda (d) (sApp 'bkS_fiLast '(La1i bkL_lenNat) (sApp 'bkS_jH2 (JQ d) (ARGV d)))))) (let ((T1 (TT 1 5))) (let ((X1 (list 'Lsyl 'anl (TT 2 3)))) (let ((X2 (list 'Lsyl 'anr (TT 2 3)))) (let ((IFF (list 'Lsyl 'anr (TT 3 3)))) (let ((ZC (list 'Lsyl 'anl (TT 4 5)))) (let ((REACH (list 'Lsyl 'anr (TT 4 5)))) (let ((WB (list 'Lsyl 'anl T1))) (let ((BV (list 'Lsyl 'anrl T1))) (let ((SIG (list 'Lsyl 'anl (list 'Lsyl 'anrr T1)))) (let ((BOD (list 'Lsyl 'anr (list 'Lsyl 'anrr T1)))) (let ((Sx (list 'Lsyl 'anll X2))) (let ((Bx (list 'Lsyl 'anlr X2))) (let ((OUTSUB (list 'Lsyl 'anr (list 'Lsyl 'anr X2)))) (let ((CVEQ (list 'mEqTrd (list 'Lsyl 'bkSc_k_bk_addr_0 (list 'Lsyl 'bkSc_k_bk_bs_1 (sApp 'bkS_jBlkEq (SRC 5) WB BV))) (list 'Lsyl 'bkSc_k_bk_addr_0 (list 'opsSym (list 'Lsyl 'anl (sApp 'bk_idxBlock (SRC 5) (list 'Lsyl 'indNatCv (list 'Lsyl 'anl WB)) (list 'Lsyl 'anr WB)))))))) (let ((RG (sApp 'bkS_jReach (SRC 3) (G 2 3) (list 'Lsyl 'anll X1) (list 'Lsyl 'anlr X1) (list 'Lsyl 'anl Sx) (list 'Lsyl 'anr Sx) (list 'Lsyl 'anl Bx) (list 'Lsyl 'anr Bx) (list 'Lsyl 'anr X1) OUTSUB IFF '(La1i (! bkS_jOut v q))))) (let ((TYPED (sApp 'bkS_jTyped (SRC 5) WB SIG (G 8 5) (JQ 5) (ARGV 5) (G 11 5)))) (let ((HERE (list 'iand (sApp 'bkS_jSrcAt (list 'opsSym BV) ZC REACH SIG TYPED BOD (TT 5 5) (LAST 5)) (list 'iand (sApp 'bkS_jFrame SIG (G 8 5) (JQ 5) (ARGV 5) (G 11 5)) (G 9 5))))) (let ((FIN (list 'Lsyl '(!! iex j3) (list 'Lsyl '(!! iex s3) (list 'iand (list 'iand (list 'iand (list 'iand WB CVEQ) BV) (list 'Lsyl '(!! iex b3) (list 'iand (list 'opsSym BOD) (TT 5 5)))) HERE))))) (with-dummies (aux1 aux2 aux3 aux4) (sExps 13 (list 'Lmpd (sApp 'bkS_jBlk (SRC 0) (sApp 'bkS_jValV (G 8 0) (G 6 0) (G 10 0))) (sElim '(j3 b3) (list 'Lmpd (G 7 1) (sElim '(v1 e1 c1 S1 b1 s1) (list 'Lmpd (list 'iand (G 12 2) (G 13 2)) (list 'exp (list 'Lmpd RG (sElim '(c2) (list 'Lmpd (list 'Lsyl '(! bkS_startExists s3 b3 q w) (LAST 4)) (sElim '(s3) FIN)))))))))))))))))))))))))))))))))))))
		# A jump outcome determines its target configuration
		(theorem F bkt_jcInj ((o c d set)) #"yJc o c -> yJc o d -> c =s d"
			'(!! eex z @ Lcom12 @ !! eex z2 @ exp @ Lsyl anr @ sylc opInject (Lsyl anr anr) (Lsyl anr anl)))
		(define (bkt-jstep)
			(define h
				(lambda (D i)
					(if (= D 0) (sH 9 i) (list 'Lsyl (sH 9 i) (mm1-apply-variadic bkt-p (bkt-ls D))))))
			(define lv (lambda (D j . xs) (mm1-apply-variadic bkt-lv D j xs)))
			(define (src D) (list 'Lsyl 'anl (h D 1))) (define (ARG D) (lv D 1 'anl))
			(define (JQ D) (lv D 1 'anr)) (define (FR D) (list 'Lsyl 'anrl (h D 7)))
			(define RDCV (list 'mpbid (list 'bkS_frdD '(La1i mEqId) '(La1i bkP4_encC)) (lv 4 2 'anr 'anr)))
			(define START
				(sApp 'bkt_jStart (h 4 1) (h 4 2) (h 4 3) (h 4 4) (h 4 8) (JQ 4) (h 4 5) (h 4 6) (h 4 7)
					(ARG 4) RDCV))
			(define LA (sApp 'bkt_jLoopA (h 4 1) (h 4 2) (h 4 3) (h 4 4) (h 4 8) (JQ 4) START))
			(define KEQ (lv 4 4 'anr)) (define AB (sApp 'bkt_jAB LA KEQ))
			(define FRX (list 'Lsyl '(!! iex m) (FR 4)))
			(define LB (sApp 'bkt_jLoopB (h 4 1) (h 4 2) (h 4 3) (h 4 4) (h 4 8) (JQ 4) AB FRX KEQ))
			(define END (sApp 'bkt_jEnd (h 4 1) (h 4 2) (h 4 3) (h 4 4) (h 4 8) KEQ LB))
			(define (F5 . xs) (mm1-apply-spread lv 7 5 xs))
			(define TGT
				(sApp 'bkt_jEnter (h 5 1) (h 5 2) (h 5 3) (h 5 4) (h 5 8) (ARG 5) (list 'Lsyl 'anl (h 5 7))
					(FR 5) (lv 5 5 'anr 'anr 'anl) (lv 5 2 'anl) (lv 5 5 'anr 'anr 'anr) (lv 5 3 'anl)
					(lv 5 3 'anr))) (define (F6 . xs) (mm1-apply-spread lv 7 6 xs))
			(define YJMP (list 'mpbid (list 'Lsyl '(!! eal o) (lv 6 3 'anr)) (h 6 9)))
			(define SEEN
				(list 'mpbid
					(list 'Lsyl 'bkt_seenCongP
						(list 'mEqTrd (F6 'anl 'anl 'anl 'anr) '(La1i (bkL_addrCong bkL_idx0)))) (F5 'anl)))
			(define (U p) (list 'Lsyl p 'anl)) (define CD (sApp 'bkt_jcInj (U (lv 7 7 'anr)) 'anr))
			(define ZOP (list 'mpbid (list 'Lsyl 'opCongP CD) (U (lv 7 7 'anl))))
			(define AT
				(list 'iand
					(list 'iand (U (F6 'anl 'anl 'anl 'anl))
						(list 'Lsyl '(!! iex v) (list 'iand (list 'opsSym (U (F6 'anl 'anl 'anr))) ZOP)))
					(list 'iand (U (F6 'anl 'anr)) (list 'iand (U (F5 'anr 'anl)) (U (F6 'anr))))))
			(define ENT
				(list 'Lsyl '(!! iex j2)
					(list 'Lsyl '(!! iex q)
						(list 'Lsyl '(!! iex w)
							(list 'Lsyl '(!! iex s3)
								(list 'Lsyl '(!! iex b5) (list 'Lsyl '(!! iex m5) (list 'iand (U SEEN) AT))))))))
			(define EXITN
				(list '!! 'iald 'bit
					(list 'exp
						(list 'exp
							(list 'sylc 'absurd (list 'Lsyl 'irt_exitNJ 'anlr)
								(list 'Lsyl (lv 7 7 'anr) 'anll))))))
			(define GOAL (list 'iand (list '!! 'iald 'd (list 'exp ENT)) EXITN))
			(sExps 9
				(list 'Lmpd (sApp 'bkS_jEnd (src 0) (h 0 2) (h 0 3) (h 0 4) (h 0 8))
					(sElim '(S)
						(list 'Lmpd (sApp 'bk_hereArg (h 1 7) (ARG 1))
							(sElim '(v)
								(list 'Lmpd (sApp 'bkS_jSrcJ (h 2 8) (lv 2 2 'anl) (list 'Lsyl 'bkS_jListA (JQ 2)) (sApp 'bkS_jLooks (FR 2) (JQ 2)) (list 'Lsyl 'bkt_hereState (h 2 7))) (sElim '(q) (list '!! 'opsUseNat 'k9 '(La1i bkL_lenNat) (list 'Lmpd END (sElim '(b5 m5) (list 'Lmpd TGT (sElim '(j2 s3) (list 'Lmpd YJMP (sElim '(c7) GOAL)))))))))))))))
		# Template `jump`: the node step. The argument copies run natively, `JMP RCX` reaches the target block's start, and
		# the source jump's target configuration has the native entry
		(theorem F pub bkt_stepJmp
			((L D class) (c0 set) (Y class) (p r set) (bound tr j M T g w s b m x a o set))
			#"bk_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> a64f_seen Y p r tr (bk_addr (bk_idx L j M T mz)) b m -> bk_mem L D m -> bk_here L D c0 j M T g w s m -> bk_node L j M T = ir_jmp x a -> ir_out word_V (bk_prog L) s o -> bkt_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (bkt-jstep)))
		(theorem F bkt_jstepI ((L D class) (c0 set) (Y class) (p r set) (bound tr set))
			#"bk_ok L D -> bkt_jstep L D c0 Y p r tr"
			(foldl '(o a x m b s w g T M j)
				(sExps 9
					(mm1-apply-variadic sApp 'bkt_stepJmp (map (lambda (i) (sH 9 i)) '(1 2 3 4 5 6 7 8 9))))
				(lambda (acc v) (list '!! 'iald v acc))))
		# B1.B `bk_term`: a source run that exits with `bit` is matched by a native run that makes the Linux `exit` call
		# with status `bit` and emits nothing
		(theorem F pub bk_term ((L D Y class) (c0 w p r bit set))
			#"bk_compile L D = bk_okv Y -> bk_init L D c0 w -> a64_start Y p -> bkB_range L D c0 -> bk_exits L c0 bit -> bkB_nativeExit Y p r bit"
			'(!! bkt_termJ tr (Lsyl bkt_jstepI @ Lsyl anl @ Lsyl (bi1i bk_okIff) @ Lsyl anl anll)))))
