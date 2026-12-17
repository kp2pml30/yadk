# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/exec.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk exec)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk encM) F) R3.1.3/stagebe/R3.2.3/bk/encM:)
		(only (R3.2.3 a64 sem) bkM-add bkM-exp bkM-lt bkM-nat bkM-ne bkM-pj))
	(export F bkx-at bkx-code bkx-v bkx-id bkx-rr bkx-abs bkx-e4 bkx-nop bkx-ns bkx-rex2)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/exec"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/encM:F)
		# Instruction execution at a slot, memory reads and writes
		# A step is a silent instruction with the trace kept, or a write
		(theorem F pub bk_stepCases ((p r m tr t t2 set) (bound p2 r2 m2 b z d e set))
			#"a64_cfg p r m tr t -> iterEdge t t2 a64_step -> E. p2 E. r2 E. m2 (a64_cfg p2 r2 m2 tr t2 /\ a64_ins m p r p2 r2 m2) \/ E. p2 E. r2 E. b E. z E. d E. e x_emitStep m p r p2 r2 b z d e"
			'bkM_steps)
		# Configurations are injective and exist
		(theorem F pub bk_cfgInj ((p r m t p2 r2 m2 t2 c set))
			#"a64_cfg p r m t c -> a64_cfg p2 r2 m2 t2 c -> p = p2 /\ (r = r2 /\ (m = m2 /\ t = t2))"
			'bkM_cfgInj)
		(theorem F pub bk_cfgExists ((p r m t set) (bound c set)) #"E. c a64_cfg p r m t c"
			'bkM_cfgExists)
		(theorem F bkM_slotAt ((m P E K class))
			#"bk_slot m P E -> pNat K -> paLT K bk_ten -> a64_at m P K (x_at E K)"
			'(exp @ exp @ !! opsUseNat j anlr @ mpbid
				(aneqd (bkM_fetchD (La1i mEqId) (Lsyl Taddeq2 anrr))
					(Teqeqd (bkM_byteD (La1i mEqId) (Lsyl Taddeq2 anrr)) (Lsyl x_atCong anrr))) @ Lmpd
				(iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL anrr) (Lsyl anr anl)))
				(Lsyl (!! eal j) (Lsyl anll anl))))
		(theorem F bkM_belowNe ((G wff) (A M V class) (na #"pNat A") (lt #"paLT A M") (nv #"G -> pNat V"))
			#"G -> ~ pAdd M V = A"
			'(Lsyl (inotda @ word_noUp (La1i na) anl (La1i lt) anr) nv))
		(theorem F bkM_rexNe ((R B class)) #"pNat R -> pNat B -> ~ a64_rex R B = x_escape"
			(list 'exp
				(list 'bkM_belowNe (bkM-nat 15) (bkM-lt 15 72) '(sylc pAddNat (Lsyl (pMulNat tu4) anl) anr))))
		(define (bkx-at sl k ev)
			`(mpbid (aneq2d (Lsyl Teqeq2 ,ev))
				(Lmpd (La1i ,(bkM-lt k 10)) (Lmpd (La1i ,(bkM-nat k)) (Lsyl bkM_slotAt ,sl)))))
		(define (bkx-code sl k)
			`(Lsyl anr (Lmpd (La1i ,(bkM-lt k 10)) (Lmpd (La1i ,(bkM-nat k)) (Lsyl bkM_slotAt ,sl)))))
		(define (bkx-v th n) (list 'La1i (list 'ax_mp (bkM-nat n) th)))
		(define bkx-id '(La1i mEqId))
		# A slot that does not start with `0F` is neither an `exit` nor a write
		(theorem F pub bk_noSys ((m P E r bit class) (bound n s b z d e set))
			#"bk_slot m P E -> pNat P -> ~ x_at E mz = x_escape -> ~ x_exitStep m P r bit /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep m P r n s b z d e"
			`(exp @ exp @ sylc bkM_noExit
				(Lmpd (La1i ,(bkM-lt 0 10)) (Lmpd (La1i pZeroNat) (Lsyl bkM_slotAt anll))) anr))
		# Nothing executes at address 0
		(theorem F pub bk_deadNo ((m r N S m2 bit class) (bound n s b z d e set))
			#"~ a64_ins m mz r N S m2 /\ (~ x_exitStep m mz r bit /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep m mz r n s b z d e)"
			'bkM_dead)
		# The silent instruction of each slot encoding
		(theorem F pub bk_exMovI ((m P G X r N S m2 class))
			#"bk_slot m P (bk_eMovI G X) -> pNat G -> paLT G u10 -> x_word X -> pNat P -> a64_ins m P r N S m2 -> (N = pAdd P bk_ten /\ m2 = m) /\ x_movEffect r S G X"
			(mm1-proof
				(let* ((g (lambda (i) (bkM-pj i 6))))
					(let* ((hl `(sylc bkMe_hiLo ,(g 2) ,(g 3))) (sl (g 1)))
						(let*
							((at0 (bkx-at sl 0 '(La1i (ax_mp (ax_mp bkMe_hiNat (ax_mp pZeroNat bkMe_rexNat)) bkMe_movIAt0))))
								(at1 (bkx-at sl 1 (list 'La1i (list 'ax_mp (list 'ax_mp 'bkMe_loNat (list 'ax_mp (bkM-nat 184) 'pAddNat)) 'bkMe_movIAt1))))
								(c (lambda (k) (bkx-code sl k))))
							(let*
								((res `(Lmpd ,(g 6) (Lmpd ,at1 (Lmpd ,at0 (Lmpd (Lsyl anlr ,hl) (Lsyl bkM_tMovI (Lsyl anll ,hl))))))) (imm `(mEqTrd (x_digitEq ,(c 2) (x_digitEq ,(c 3) (x_digitEq ,(c 4) (x_digitEq ,(c 5) (x_digitEq ,(c 6) (x_digitEq ,(c 7) (x_digitEq ,(c 8) ,(c 9)))))))) (Lsyl bkMe_movIImm (Lsyl anl ,(g 4))))))
								(refine (bkM-exp 6 `(iand (Lsyl anl ,res) (mpbid (bkM_effD ,bkx-id ,bkx-id (Lsyl anr ,hl) ,imm) (Lsyl anr ,res)))))))))))
		(define (bkx-rr tl op tc)
			(mm1-lazy
				(let* ((g (lambda (i) (bkM-pj i 7))))
					(let*
						((hG `(sylc bkMe_hiLo ,(g 2) ,(g 3))) (hH `(sylc bkMe_hiLo ,(g 4) ,(g 5))) (sl (g 1)))
						(let*
							((at0 (bkx-at sl 0 '(La1i (ax_mp (ax_mp bkMe_hiNat (ax_mp bkMe_hiNat bkMe_rexNat)) bkMe_e3At0))))
								(at1 (bkx-at sl 1 (bkx-v 'bkMe_e3At1 op)))
								(at2 (bkx-at sl 2 '(La1i (ax_mp (ax_mp bkMe_loNat (ax_mp bkMe_loNat bkMe_modrmNat)) bkMe_e3At2)))))
							(let*
								((res `(Lmpd ,(g 7) (Lmpd ,at2 (Lmpd ,at1 (Lmpd ,at0 (Lmpd (Lsyl anlr ,hH) (Lmpd (Lsyl anll ,hH) (Lmpd (Lsyl anlr ,hG) (Lsyl ,tl (Lsyl anll ,hG)))))))))))
								(tac-bind (tac-bind (tac-bind (mm1-call tc `(Lsyl anr ,hH) `(Lsyl anr ,hG)) (lambda (%u1) (tac-return `(iand (Lsyl anl ,res) (mpbid ,%u1 (Lsyl anr ,res)))))) (lambda (%v2) (tac-return (bkM-exp 7 %v2)))) (lambda (%v3) (refine %v3)))))))))
		(theorem F pub bk_exMovR ((m P G H r N S m2 class))
			#"bk_slot m P (bk_eMovR G H) -> pNat G -> paLT G u10 -> pNat H -> paLT H u10 -> pNat P -> a64_ins m P r N S m2 -> (N = pAdd P (Tb1 u1) /\ m2 = m) /\ x_movEffect r S H (x_reg r G)"
			(mm1-proof
				(bkx-rr 'bkM_tMovR 137 (lambda (x y) `(bkM_effD ,bkx-id ,bkx-id ,x (Lsyl x_atCong ,y))))))
		(theorem F pub bk_exAdd ((m P G H r N S m2 class))
			#"bk_slot m P (bk_eAdd G H) -> pNat G -> paLT G u10 -> pNat H -> paLT H u10 -> pNat P -> a64_ins m P r N S m2 -> (N = pAdd P (Tb1 u1) /\ m2 = m) /\ a64_arith r S H (a64_wrap (pAdd (x_reg r H) (x_reg r G)))"
			(mm1-proof
				(bkx-rr 'bkM_tAdd 1
					(lambda (x y)
						`(bkM_arithD ,bkx-id ,bkx-id ,x
							(Lsyl bkM_wrapCong (Taddeqd (Lsyl x_atCong ,x) (Lsyl x_atCong ,y))))))))
		(theorem F pub bk_exSub ((m P G H r N S m2 class))
			#"bk_slot m P (bk_eSub G H) -> pNat G -> paLT G u10 -> pNat H -> paLT H u10 -> pNat P -> a64_ins m P r N S m2 -> (N = pAdd P (Tb1 u1) /\ m2 = m) /\ (a64_arith r S H (x_reg S H) /\ (x_word (x_reg S H) /\ a64_wrap (pAdd (x_reg r G) (x_reg S H)) = a64_wrap (x_reg r H)))"
			(mm1-proof
				(bkx-rr 'bkM_tSub 41
					(lambda (x y)
						`(aneqd (bkM_arithD ,bkx-id ,bkx-id ,x (Lsyl x_atCong ,x))
							(aneqd (Lsyl hWordCong (Lsyl x_atCong ,x))
								(Teqeqd (Lsyl bkM_wrapCong (Taddeqd (Lsyl x_atCong ,y) (Lsyl x_atCong ,x))) (Lsyl bkM_wrapCong (Lsyl x_atCong ,x)))))))))
		(theorem F pub bk_exJrcxz ((m P B r N S m2 class))
			#"bk_slot m P (bk_eJrcxz B) -> pNat B -> paLT B u80 -> pNat P -> paLT P u80000000 -> a64_ins m P r N S m2 -> (S = r /\ m2 = m) /\ (x_reg r x_rcx = mz /\ N = pAdd (pAdd P u2) B \/ ~ x_reg r x_rcx = mz /\ N = pAdd P u2)"
			(mm1-proof
				(let* ((g (lambda (i) (bkM-pj i 6))))
					(let* ((sl (g 1)) (nK `(sylc pAddNat (sylc pAddNat ,(g 4) (La1i tu2)) ,(g 2))))
						(let*
							((res `(Lmpd ,(g 6) (Lsyl bkM_tJrcxz ,(bkx-at sl 0 (bkx-v 'bkMe_e2At0 227)))))
								(cB `(mEqTrd ,(bkx-code sl 1) (Lsyl bkMe_e2At1 ,(g 2))))
								(l1 `(bkM_addLtD (sylc pAddNat ,(g 4) (La1i tu2)) ,(g 2) ,(g 3)))
								(e1 (list 'mEqTrd (list 'Daddass (g 4) '(La1i tu2) (list 'La1i (bkM-nat 128))) (list 'mEqTrd (list 'Lsyl 'Taddeq2 (list 'La1i (bkM-add 2 128))) (list 'Daddcom (g 4) (list 'La1i (bkM-nat 130))))))
								(l2 (list 'bkM_addLtD (list 'La1i (bkM-nat 130)) (g 4) (g 5)))
								(l3 (list 'La1i (list 'mpbi (list 'word_ltCongL (list 'Teqcom (bkM-add 130 2147483648))) (bkM-lt 2147483778 18446744073709551616)))))
							(let*
								((bnd `(Lmpd ,l3 (Lmpd (Lmpd ,l2 (Lmpd (mpbid (Lsyl ordLtCongR ,e1) ,l1) (Lsyl ordTrans ,nK))) (Lsyl ordTrans ,nK)))))
								(let* ((rel `(bitrd (bkM_rel8D ,bkx-id ,cB) (Lmpd ,bnd (Lmpd ,(g 3) (Lmpd ,(g 2) (Lsyl bkM_rel8Fwd ,(g 4)))))))) (refine (bkM-exp 6 `(iand (Lsyl anl ,res) (Lmpd (Lsyl anr ,res) (eord (exp (orld (iand (Lsyl anl anr) (mpbid (anwl ,rel) (Lsyl anr anr))))) (exp (orrd anr))))))))))))))
		(theorem F pub bk_exJmp ((m P r N S m2 class))
			#"bk_slot m P bk_eJmp -> pNat P -> a64_ins m P r N S m2 -> (S = r /\ m2 = m) /\ N = x_reg r x_rcx"
			(mm1-proof
				(let* ((g (lambda (i) (bkM-pj i 3))))
					(refine
						(bkM-exp 3
							`(Lmpd ,(g 3)
								(Lmpd ,(bkx-at (g 1) 1 (bkx-v 'bkMe_e2At1 225)) (Lsyl bkM_tJmp ,(bkx-at (g 1) 0 (bkx-v 'bkMe_e2At0 255))))))))))
		(define (bkx-abs op tl)
			(let* ((g (lambda (i) (bkM-pj i 6))) (sl (bkM-pj 1 6)))
				(let*
					((n8 `(sylc pAddNat (sylc pMulNat (La1i tu8) (Lsyl anl ,(g 2))) (La1i tu4)))
						(c (lambda (k) (bkx-code sl k)))
						(lt32
							(list 'Lmpd (list 'La1i (bkM-lt 2147483648 4294967296))
								(list 'Lmpd (g 4) (list 'Lsyl 'ordTrans (g 3))))))
					(list
						`(Lmpd ,(g 6)
							(Lmpd ,(bkx-at sl 3 (bkx-v 'bkMe_absAt3 37))
								(Lmpd ,(bkx-at sl 2 `(Lsyl bkMe_absAt2 ,n8)) (Lmpd ,(bkx-at sl 1 (bkx-v 'bkMe_absAt1 op)) (Lmpd ,(bkx-at sl 0 (bkx-v 'bkMe_absAt0 72)) (Lsyl ,tl ,(g 2)))))))
						`(mEqTrd (x_digitEq ,(c 4) (x_digitEq ,(c 5) (x_digitEq ,(c 6) ,(c 7))))
							(Lsyl bkMe_absD32 (iand ,(g 3) ,lt32)))))))
		(theorem F pub bk_exLd ((m P G A r N S m2 class) (bound x set))
			#"bk_slot m P (bk_eLd G A) -> a64_low G -> pNat A -> paLT A u80000000 -> pNat P -> a64_ins m P r N S m2 -> (N = pAdd P u8 /\ m2 = m) /\ E. x (a64_rd m A x /\ x_movEffect r S G x)"
			(mm1-proof
				(let ((%m3 (bkx-abs 139 'bkM_tLd)))
					(cond
						((and (mm1-pair? %m3) (mm1-pair? (cdr %m3)) (mm1-null? (cdr (cdr %m3))))
							(let* ((res (car %m3)) (d32 (car (cdr %m3))))
								(with-dummies (aux1) (bkM-exp 6 `(iand (Lsyl anl ,res) (Lmpd (Lsyl anr ,res) (!! eximd x (exp (mpbid (aneq1d (bkM_rdD ,bkx-id (anwl ,d32) ,bkx-id)) anr)))))))))
						(else (mm1-error "match: no arm matches" %m3))))))
		(theorem F pub bk_exSt ((m P G A r N S m2 class))
			#"bk_slot m P (bk_eSt G A) -> a64_low G -> pNat A -> paLT A u80000000 -> pNat P -> a64_ins m P r N S m2 -> (N = pAdd P u8 /\ S = r) /\ a64_wr m A (x_reg r G) m2"
			(mm1-proof
				(let ((%m4 (bkx-abs 137 'bkM_tSt)))
					(cond
						((and (mm1-pair? %m4) (mm1-pair? (cdr %m4)) (mm1-null? (cdr (cdr %m4))))
							(let* ((res (car %m4)) (d32 (car (cdr %m4))))
								(refine (bkM-exp 6 `(iand (Lsyl anl ,res) (mpbid (bkM_wrD ,bkx-id ,d32 ,bkx-id) (Lsyl anr ,res)))))))
						(else (mm1-error "match: no arm matches" %m4))))))
		(define (bkx-e4 n sl op3 tl last)
			(let* ((g (lambda (i) (bkM-pj i n))))
				(list 'Lmpd (g n)
					(list 'Lmpd (bkx-at sl 2 (bkx-v 'bkMe_e4At2 op3))
						(list 'Lmpd (bkx-at sl 1 (bkx-v 'bkMe_e4At1 last))
							(list 'Lsyl tl (bkx-at sl 0 (bkx-v 'bkMe_e4At0 72))))))))
		(theorem F pub bk_exLdx ((m P r N S m2 class) (bound x set))
			#"bk_slot m P bk_eLdx -> pNat P -> a64_ins m P r N S m2 -> (N = pAdd P u4 /\ m2 = m) /\ E. x (a64_rd m (a64_idx r) x /\ x_movEffect r S x_rax x)"
			(mm1-proof
				(let* ((sl (bkM-pj 1 3)))
					(refine
						(bkM-exp 3
							(list 'Lmpd (bkM-pj 3 3)
								(list 'Lmpd (bkx-at sl 3 (bkx-v 'bkMe_e4At3 202)) (list 'Lmpd (bkx-at sl 2 (bkx-v 'bkMe_e4At2 4)) (list 'Lmpd (bkx-at sl 1 (bkx-v 'bkMe_e4At1 139)) (list 'Lsyl 'bkM_tLdx (bkx-at sl 0 (bkx-v 'bkMe_e4At0 72))))))))))))
		(theorem F pub bk_exStx ((m P r N S m2 class))
			#"bk_slot m P bk_eStx -> pNat P -> a64_ins m P r N S m2 -> (N = pAdd P u4 /\ S = r) /\ a64_wr m (a64_idx r) (x_reg r x_rax) m2"
			(mm1-proof
				(let* ((sl (bkM-pj 1 3)))
					(refine
						(bkM-exp 3
							(list 'Lmpd (bkM-pj 3 3)
								(list 'Lmpd (bkx-at sl 3 (bkx-v 'bkMe_e4At3 202)) (list 'Lmpd (bkx-at sl 2 (bkx-v 'bkMe_e4At2 4)) (list 'Lmpd (bkx-at sl 1 (bkx-v 'bkMe_e4At1 137)) (list 'Lsyl 'bkM_tStx (bkx-at sl 0 (bkx-v 'bkMe_e4At0 72))))))))))))
		(theorem F pub bk_exShr ((m P K r N S m2 class) (bound q t set))
			#"bk_slot m P (bk_eShr K) -> pNat K -> paLT K u40 -> pNat P -> a64_ins m P r N S m2 -> (N = pAdd P u4 /\ m2 = m) /\ E. q E. t ((pNat q /\ (pNat t /\ paLT t (a64_pow2 K))) /\ (x_reg r x_rcx = pAdd (pMul q (a64_pow2 K)) t /\ a64_arith r S x_rcx q))"
			(mm1-proof
				(let* ((g (lambda (i) (bkM-pj i 5))) (sl (bkM-pj 1 5)))
					(let*
						((res
								(list 'Lmpd (g 5) (list 'Lmpd (bkx-at sl 2 (bkx-v 'bkMe_e4At2 233)) (list 'Lmpd (bkx-at sl 1 (bkx-v 'bkMe_e4At1 193)) (list 'Lsyl 'bkM_tShr (bkx-at sl 0 (bkx-v 'bkMe_e4At0 72)))))))
							(p2 `(bkM_pow2D (mEqTrd ,(bkx-code sl 3) (Lsyl bkMe_e4At3 ,(g 2))))))
						(with-dummies (aux1 aux2)
							(bkM-exp 5
								`(iand (Lsyl anl ,res) (mpbid (!! exeqd q (!! exeqd t (aneqd (aneq2d (aneq2d (Lsyl ordLtCongR ,p2))) (aneq1d (Lsyl Teqeq2 (Lsyl Taddeq1 (Tmuleq2d ,p2))))))) (Lsyl anr ,res)))))))))
		# A `syscall` slot with rax = 60 has no silent instruction and is not a write
		(theorem F pub bk_exSys ((m P r N S m2 class) (bound n s b z d e set))
			#"bk_slot m P bk_eSys -> pNat P -> x_reg r x_rax = x_exitNr -> ~ a64_ins m P r N S m2 /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep m P r n s b z d e"
			(mm1-proof
				(let* ((g (lambda (i) (bkM-pj i 3))))
					(refine
						(bkM-exp 3
							`(iand (Lsyl bkM_tEsc ,(bkx-at (g 1) 0 (bkx-v 'bkMe_e2At0 15)))
								(!! nexd n (!! nexd s (!! nexd b (!! nexd z (!! nexd d (!! nexd e (Lsyl (con3 bkM_emitRax) (mpbird (noteqd (Teqeq1d ,(g 3))) (La1i ,(bkM-ne 60 1))))))))))))))))
		(define (bkx-nop n)
			(let* ((g (lambda (i) (bkM-pj i n))))
				`(mpbid (Lmpd ,(g 3) (Lsyl bkM_atShift ,(g 2)))
					(mpbid (aneq2d (Lsyl Teqeq2 ,(g 5))) (Lmpd ,(g 4) (Lmpd ,(g 3) (Lsyl bkM_slotAt ,(g 1))))))))
		# NOP padding
		(theorem F pub bk_exNop ((m P E J r N S m2 class))
			#"bk_slot m P E -> pNat P -> pNat J -> paLT J bk_ten -> x_at E J = bk_nopB -> a64_ins m (pAdd P J) r N S m2 -> (N = pAdd (pAdd P J) u1 /\ S = r) /\ m2 = m"
			(bkM-exp 6 (list 'Lmpd (bkM-pj 6 6) (list 'Lsyl 'bkM_tNop (bkx-nop 6)))))
		(theorem F pub bk_nopNoSys ((m P E J r bit class) (bound n s b z d e set))
			#"bk_slot m P E -> pNat P -> pNat J -> paLT J bk_ten -> x_at E J = bk_nopB -> ~ x_exitStep m (pAdd P J) r bit /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep m (pAdd P J) r n s b z d e"
			(bkM-exp 5 (list 'Lmpd (list 'La1i (bkM-ne 144 15)) (list 'Lsyl 'bkM_noExit (bkx-nop 5)))))
		# Memory
		(theorem F pub bk_rdFun ((m A X Y class)) #"a64_rd m A X -> a64_rd m A Y -> X = Y"
			'bkM_rdFun)
		(theorem F pub bk_rdWord ((m A X class)) #"a64_rd m A X -> x_word X"
			'bkM_rdWord)
		(theorem F pub bk_wrRd ((m A X m2 class)) #"a64_wr m A X m2 -> a64_rd m2 A X"
			'bkM_wrRd)
		(theorem F pub bk_wrSeq ((m A X m2 class)) #"a64_wr m A X m2 -> x_seq m2 /\ x_len m2 = x_len m"
			'bkM_wrSeq)
		(theorem F pub bk_wrOther ((m A X m2 B Y class))
			#"a64_wr m A X m2 -> a64_rd m B Y -> pNat A -> pNat B -> (~ paLT A (pAdd B u8) \/ ~ paLT B (pAdd A u8)) -> a64_rd m2 B Y"
			'bkM_wrOther)
		(theorem F pub bk_wrMem ((L D class) (m m2 set) (A X class))
			#"bk_mem L D m -> a64_wr m A X m2 -> pNat A -> ~ paLT A (bk_ca L mz) -> bk_mem L D m2"
			(mm1-proof
				(let*
					((g (lambda (i) (bkM-pj i 4))) (nK (list 'La1i (bkM-nat 4194304)))
						(nY (list 'sylc 'pAddNat (list 'La1i (bkM-nat 120)) '(La1i (ax_mp tu1 wr_offNat))))
						(nT (list 'La1i (list 'ax_mp (bkM-nat 10) 'bkMe_mulNat)))
						(nZ '(sylc pMulNat (La1i tu8) (La1i pZeroNat))))
					(let*
						((ws `(Lsyl bkM_wrSeq ,(g 2))) (nc `(sylc pAddNat (sylc pAddNat ,nY ,nT) ,nZ))
							(eca
								`(mEqTrd (Lsyl Taddeq1 (Daddass ,nK ,nY ,nT)) (Daddass ,nK (sylc pAddNat ,nY ,nT) ,nZ)))
							(eA
								`(mEqTrd (Lsyl Taddeq2 (Lsyl x_offsetCong (opsSym (Dadd02 ,(g 3))))) (mEqTrd (Lsyl anl (Lsyl anll (Lsyl anll (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anlr ,(g 2)))))))) (Dadd02 ,(g 3))))))
						(let*
							((offc `(mEqTrd (Lsyl x_offsetCong ,eca) (Lsyl x_offsetAddr ,nc)))
								(nca `(mpbird (Lsyl bNatCong ,eca) (sylc pAddNat ,nK ,nc)))
								(nf '(Lsyl indNatCv anrl)) (no '(La1i pTheNat)))
							(let*
								((leA `(!! opsUse f (bkM_nlt ,(g 3) ,nca ,(g 4)) (word_leI ,nf (Lmpd (mEqTrd (opsSym (Daddass ,nK (anwl ,nc) ,nf)) (mEqTrd (Lsyl Taddeq1 (opsSym (anwl ,eca))) (mEqTrd anrr (opsSym (anwl ,eA))))) (Lmpd ,nK (sylc word_cancel (sylc pAddNat (anwl ,nc) ,nf) ,no)))))) (L (lambda (x) `(Lsyl ,x anll))))
								(with-dummies (aux1 aux2) (bkM-exp 4 `(iand (iand (Lsyl anl ,ws) (mEqTrd (Lsyl anr ,ws) (Lsyl anr (Lsyl anl ,(g 1))))) (!! iald i (exp (exp (mEqTrd (Lmpd (orld (bkM_ltLe (Lsyl anr anl) (mpbid (Lsyl ordLtCongR ,(L offc)) anr) ,(L leA))) (Lmpd (Lsyl anr anl) (Lsyl (!! eal i) (Lsyl anr ,(L (g 2)))))) (Lmpd anr (Lmpd (Lsyl anr anl) (Lsyl (!! eal i) (Lsyl anr ,(L (g 1)))))))))))))))))))
		# Slot octets: only `bk_eSys` starts with `0F`; the padding after each instruction is NOPs
		(define (bkx-ns at nv ne) `(ax_mp tru (mpbird (noteqd (Teqeq1d (La1i (ax_mp ,nv ,at)))) (La1i ,ne))))
		(define bkx-rex2 '(ax_mp bkMe_hiNat (ax_mp bkMe_hiNat bkM_rexNe)))
		(theorem F pub bk_nsMovI ((G X class)) #"~ x_at (bk_eMovI G X) mz = x_escape"
			(bkx-ns 'bkMe_movIAt0 '(ax_mp bkMe_hiNat (ax_mp pZeroNat bkMe_rexNat))
				'(ax_mp bkMe_hiNat (ax_mp pZeroNat bkM_rexNe))))
		(theorem F pub bk_nsMovR ((G H class)) #"~ x_at (bk_eMovR G H) mz = x_escape"
			(bkx-ns 'bkMe_e3At0 '(ax_mp bkMe_hiNat (ax_mp bkMe_hiNat bkMe_rexNat)) bkx-rex2))
		(theorem F pub bk_nsAdd ((G H class)) #"~ x_at (bk_eAdd G H) mz = x_escape"
			(bkx-ns 'bkMe_e3At0 '(ax_mp bkMe_hiNat (ax_mp bkMe_hiNat bkMe_rexNat)) bkx-rex2))
		(theorem F pub bk_nsSub ((G H class)) #"~ x_at (bk_eSub G H) mz = x_escape"
			(bkx-ns 'bkMe_e3At0 '(ax_mp bkMe_hiNat (ax_mp bkMe_hiNat bkMe_rexNat)) bkx-rex2))
		(theorem F pub bk_nsJrcxz ((B class)) #"~ x_at (bk_eJrcxz B) mz = x_escape"
			(bkx-ns 'bkMe_e2At0 (bkM-nat 227) (bkM-ne 227 15)))
		(theorem F pub bk_nsJmp () #"~ x_at bk_eJmp mz = x_escape"
			(bkx-ns 'bkMe_e2At0 (bkM-nat 255) (bkM-ne 255 15)))
		(theorem F pub bk_nsLd ((G A class)) #"~ x_at (bk_eLd G A) mz = x_escape"
			(bkx-ns 'bkMe_absAt0 (bkM-nat 72) (bkM-ne 72 15)))
		(theorem F pub bk_nsSt ((G A class)) #"~ x_at (bk_eSt G A) mz = x_escape"
			(bkx-ns 'bkMe_absAt0 (bkM-nat 72) (bkM-ne 72 15)))
		(theorem F pub bk_nsLdx () #"~ x_at bk_eLdx mz = x_escape"
			(bkx-ns 'bkMe_e4At0 (bkM-nat 72) (bkM-ne 72 15)))
		(theorem F pub bk_nsStx () #"~ x_at bk_eStx mz = x_escape"
			(bkx-ns 'bkMe_e4At0 (bkM-nat 72) (bkM-ne 72 15)))
		(theorem F pub bk_nsShr ((K class)) #"~ x_at (bk_eShr K) mz = x_escape"
			(bkx-ns 'bkMe_e4At0 (bkM-nat 72) (bkM-ne 72 15)))
		(theorem F pub bk_padE2 ((B C I class))
			#"pNat I -> ~ paLT I u2 -> paLT I bk_ten -> x_at (bk_e2 B C) I = bk_nopB"
			'bkMe_padE2)
		(theorem F pub bk_padE3 ((B C D I class))
			#"pNat I -> ~ paLT I (Tb1 u1) -> paLT I bk_ten -> x_at (bk_e3 B C D) I = bk_nopB"
			'bkMe_padE3)
		(theorem F pub bk_padE4 ((B C D E I class))
			#"pNat I -> ~ paLT I u4 -> paLT I bk_ten -> x_at (bk_e4 B C D E) I = bk_nopB"
			'bkMe_padE4)
		(theorem F pub bk_padAbs ((O G A I class))
			#"pNat I -> ~ paLT I u8 -> paLT I bk_ten -> x_at (bk_eAbs O G A) I = bk_nopB"
			'bkMe_padAbs)))
