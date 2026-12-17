# Transpiled once from R3.4a/fixRCode.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixRCode)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixRMem) F) R3.4a/fixRMem:)
		(prefix (only (R3.2.3 x xsLib) xic-tab) xsLib:)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.3 a64 sem) bkM-add bkM-lt bkM-nat bkM-suc)
		(only (R3.2.3 x xiLib) xic-lemma xic-w)
		(only (R3.2.3 x xsLib) snum-x xs-dbody xs-disj xs-injc xs-sub xs-suba xs-under)
		(only (R3.4a dataD) r34d-by r34d-pool)
		(only (R3.4a fixB) r34f-leaf r34f-shape r34f-sum)
		(only (R3.4a fixL) r34f-term)
		(only (R3.4a tmplGen) tm-is))
	(export F xic-tab fr-by fr-t fr-gl fr-sz fr-g1 fr-wits fr-or fr-ins fr-slot)
	(begin
		(define F (unit "R3.4a/fixRCode"))
		# xsLib's table, the last in the import closure (a64fwdWrite's)
		(define xic-tab xsLib:xic-tab)
		(import-unit F R3.4a/fixRMem:F)
		(theorem F r34fr_at () #"bk_at r34f_blocks mz = ir_block fe_aEntry fe_S0 fe_tTrap"
			(with-dummies (aux1) (r34f-term 0 '(ws_ifF r34f_active))))
		(define xic-tab
			(xic-lemma xic-tab 'bk_mcode mm1-undef mm1-undef 'xi_k_bk_mcode_2 'bkP2_mcX 'bkP2_mcY 'xi_k_bk_mcode_5
				mm1-undef))
		(define xic-tab (xic-lemma xic-tab 'pMul 'Tmuleq1 'Tmuleq2))
		(define (fr-by pf)
			(mm1-lazy
				(mm1-focus
					(tac-bind (tac-bind (mm1-refine pf) mm1-refine-value)
						(lambda (%_)
							(let ((pool (r34d-pool 47)))
								(tac-bind (mm1-ref! 0) (lambda (n) (tac-bind (tac-bind (tac-bind (mm1-get-mvars) (lambda (%v12) (mm1-map (mm1-efn (lambda (v) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v7) (tac-return (+ %v7 1)))) (lambda (%v8) (mm1-set! n %v8))) (lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v9) (tac-return (modulo %v9 47)))) (lambda (%v10) (tac-return (nth %v10 pool)))) (lambda (%v11) (mm1-set! v %v11)))))))) %v12))) mm1-refine-value) (lambda (%_) (tac-return mm1-undef)))))))))))
		(define (fr-t k) (list (string->symbol (string-append "tmTrap_" k)) 'r34t_aEntS 'r34fr_at))
		(define (fr-gl i)
			(mm1-lazy
				(tac-bind (r34f-shape "Trap" i 0)
					(lambda (e)
						(let ((d (fr-t (if (= i 0) "d0_0" "d1_0"))))
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (mm1-map (mm1-efn tm-is) (cdr e)) (lambda (%v18) (tac-return (cons (if (= i 0) 'xi_nBrO 'xi_nBrX) %v18)))) (lambda (%v19) (tac-return (list 'mt (list 'bi1i (list 'xi_k_bk_isBr_0 d)) %v19)))) (lambda (%v20) (tac-return (list 'iani %v20 'mEqId)))) (lambda (%v21) (tac-return (list 'orl %v21))))
								(lambda (%v22) (tac-return (list 'xi_glUniq %v22)))))))))
		(define (fr-sz i)
			(mm1-lazy
				(tac-bind
					(tac-bind (r34f-shape "Trap" i 0)
						(lambda (%v25) (r34f-leaf %v25 (fr-t (if (= i 0) "d0_0" "d1_0")))))
					(lambda (%v26) (tac-return (nth 1 %v26))))))
		# a tactic, run where used
		(define fr-g1
			(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (fr-gl 0) (lambda (%v27) (tac-return (list 'xi_k_bk_ns_3 %v27))))
								(lambda (%v31) (tac-bind (tac-bind (tac-bind (tac-bind (fr-sz 0) (lambda (%v28) (tac-return (list 2 %v28)))) (lambda (%v29) (tac-return (r34f-sum 0 'xi_gSz '(0 xi_sumZero) %v29)))) (lambda (%v30) (tac-return (nth 1 %v30)))) (lambda (%v32) (tac-return (list 'Teqtr %v31 %v32))))))
							(lambda (%v33) (tac-return (list 2 %v33))))
						(lambda (%v34) (tac-return (r34f-sum 0 'xi_gGsz '(0 xi_sumZero) %v34))))
					(lambda (%v35) (tac-return (nth 1 %v35)))))
		(define (fr-wits e vals sets p)
			(mm1-lazy
				(if (mm1-null? vals) (tac-return p)
					(let* ((v (nth 1 e)) (b (nth 2 e)))
						(tac-bind (xic-w xic-tab b (list (list v 'Lid)))
							(lambda (%v38)
								(tac-bind (fr-wits (xs-sub b v (car vals)) (cdr vals) (cdr sets) p) (lambda (%v39) (tac-return (list '!! 'xs_ex1 v (car sets) %v38 %v39))))))))))
		(define (fr-or e n i) (xs-disj e n i))
		(define (fr-ins m q he)
			(mm1-lazy
				(tac-bind
					(tac-bind (xs-dbody 'bk_ins) (lambda (%v53) (tac-return (xs-suba %v53 'Q (snum-x q)))))
					(lambda (form)
						(let ((n (fr-or form 5 (if (= m 0) 1 3))))
							(let ((fin (list 'iani 'mEqId (list 'Teqcom he))))
								(if (= m 1) (tac-bind (fr-wits n '((cz)) '(ir_czIsSet) (list 'iani (fr-t "d1_0") (xs-injc 3 (+ q 1) fin))) (lambda (%v54) (tac-return (xs-injc 5 3 %v54)))) (let ((vals '((ir_fConst1 (c1)) (cz) (tmTrap_n1_0)))) (tac-bind (tac-bind (tm-is '(ir_fConst1 (c1))) (lambda (%v55) (tac-return (list %v55 'ir_czIsSet 'tmTrap_s1_0)))) (lambda (sets) (let ((inn (nth 2 (xs-under n '(f a k) vals)))) (let ((arm (fr-or inn 5 (if (= q 0) 1 4)))) (tac-bind (tac-bind (tac-bind (tac-bind (if (= q 0) (tac-bind (tac-bind (tm-is '(c1)) (lambda (%v56) (tac-return (list %v56)))) (lambda (%v57) (fr-wits arm '((c1)) %v57 (list 'iani (xs-injc 2 1 'mEqId) fin)))) (tac-bind (tac-bind (tac-bind (tac-bind (tm-is '(c1)) (lambda (%v58) (tac-return (list %v58)))) (lambda (%v59) (fr-wits (fr-or (nth 1 arm) 2 1) '((c1)) %v59 (xs-injc 2 1 'mEqId)))) (lambda (%v60) (tac-return (xs-injc 2 1 %v60)))) (lambda (%v61) (tac-return (list 'iani %v61 fin))))) (lambda (%v62) (tac-return (xs-injc 5 (if (= q 0) 1 4) %v62)))) (lambda (%v63) (tac-return (list 'iani (fr-t "d0_0") %v63)))) (lambda (%v64) (fr-wits n vals sets %v64))) (lambda (%v65) (tac-return (xs-injc 5 1 %v65))))))))))))))))
		(define (fr-slot m q he)
			(mm1-lazy
				(let ((p (if (= m 0) 0 2)))
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (if (= m 0) (tac-return 'xi_sumZero) fr-g1) (lambda (%v78) (tac-return (list 'pAddEq %v78 (list 'Teqtr '(Taddeq1 xi_sumZero) (bkM-add 0 q)))))) (lambda (%v79) (tac-return (list 'Teqtr %v79 (bkM-add p q)))))
								(lambda (%v80) (tac-return (list 'pAddEq 'xi_sumZero %v80))))
							(lambda (%v81) (tac-return (list 'Teqtr %v81 (bkM-add 0 (+ p q))))))
						(lambda (idx)
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (fr-gl m) (lambda (%v82) (tac-return (list 'ordLtCongR %v82)))) (lambda (%v83) (tac-return (list 'mpbir %v83 (bkM-lt 0 1))))) (lambda (%v86) (tac-bind (tac-bind (tac-bind (fr-sz m) (lambda (%v84) (tac-return (list 'ordLtCongR %v84)))) (lambda (%v85) (tac-return (list 'mpbir %v85 (bkM-lt q (if (= m 0) 2 3)))))) (lambda (%v87) (tac-return (list 'xi_EAt '(ax_mp r34fr_ok anl) 'pZeroNat (list 'mpbir '(ordLtCongR r34f_nb) (bkM-lt 0 7)) (bkM-nat m) (list 'mpbir (list 'ordLtCongR (list 'Teqtr (list 'Tsuceq (fr-t "nsp")) (bkM-suc 1))) (bkM-lt m 2)) 'pZeroNat %v86 (bkM-nat q) %v87 he)))))) (lambda (%v88) (tac-return (list 'Teqtr (list 'x_atCong (list 'Teqcom idx)) %v88))))
								(lambda (%v89) (r34d-by %v89))))))))
		(theorem F r34fr_ca () #"bk_ca r34f_blocks (bk_en r34f_blocks mz mz mz) = r34fr_A"
			`(Teqtr (xi_k_bk_ca_1 ,(fr-t "e0_0")) r34fr_Aeq))
		(theorem F r34fr_xa () #"bk_xa r34f_blocks (bk_en r34f_blocks mz u1 mz) cz = r34fr_A"
			`(Teqtr (xi_k_bk_xa_1 ,(fr-t "e1_0"))
				(Teqtr (xi_k_bk_xa_2 (Teqcom tm_num0))
					(Teqtr (bk_xaCell pZeroNat tu4 (Teqtr (Taddeq1 ,(bkM-add 4 0)) ,(bkM-add 4 1))) r34fr_Aeq))))
		(theorem F r34fr_i0 () #"bk_ins r34f_blocks r34f_data mz mz mz mz (bk_eMovI x_rax u1)"
			(mm1-proof
				(tac-bind (fr-ins 0 0 '(xi_k_bk_eMovI_1 (Teqcom bkM_u1c1))) (lambda (%v90) (fr-by %v90)))))
		(theorem F r34fr_i1 () #"bk_ins r34f_blocks r34f_data mz mz mz u1 (bk_eSt x_rax r34fr_A)"
			(mm1-proof (tac-bind (fr-ins 0 1 '(xi_k_bk_eSt_1 r34fr_ca)) (lambda (%v91) (fr-by %v91)))))
		(theorem F r34fr_i2 () #"bk_ins r34f_blocks r34f_data mz u1 mz mz (bk_eLd x_rdi r34fr_A)"
			(mm1-proof (tac-bind (fr-ins 1 0 '(xi_k_bk_eLd_1 r34fr_xa)) (lambda (%v92) (fr-by %v92)))))
		(theorem F r34fr_i3 () #"bk_ins r34f_blocks r34f_data mz u1 mz u1 (bk_eMovI x_rax x_exitNr)"
			(mm1-proof (tac-bind (fr-ins 1 1 'mEqId) (lambda (%v93) (fr-by %v93)))))
		(theorem F r34fr_i4 () #"bk_ins r34f_blocks r34f_data mz u1 mz u2 bk_eSys"
			(mm1-proof (tac-bind (fr-ins 1 2 'mEqId) (lambda (%v94) (fr-by %v94)))))
		(theorem F pub r34fr_slot0 () #"x_at (bk_E r34f_blocks r34f_data) mz = bk_eMovI x_rax u1"
			(mm1-proof (fr-slot 0 0 'r34fr_i0)))
		(theorem F pub r34fr_slot1 () #"x_at (bk_E r34f_blocks r34f_data) u1 = bk_eSt x_rax r34fr_A"
			(mm1-proof (fr-slot 0 1 'r34fr_i1)))
		(theorem F pub r34fr_slot2 () #"x_at (bk_E r34f_blocks r34f_data) u2 = bk_eLd x_rdi r34fr_A"
			(mm1-proof (fr-slot 1 0 'r34fr_i2)))
		(theorem F pub r34fr_slot3 () #"x_at (bk_E r34f_blocks r34f_data) (Tb1 u1) = bk_eMovI x_rax x_exitNr"
			(mm1-proof (fr-slot 1 1 'r34fr_i3)))
		(theorem F pub r34fr_slot4 () #"x_at (bk_E r34f_blocks r34f_data) u4 = bk_eSys"
			(mm1-proof (fr-slot 1 2 'r34fr_i4)))))
