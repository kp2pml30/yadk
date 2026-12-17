# Transpiled once from R3.4a/fixRTrace.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixRTrace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixRFetch) F) R3.4a/fixRFetch:)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.3 a64 sem) bkM-lt bkM-nat bkM-ne)
		(only (R3.2.3 x xsLib) snum-x xs-cnat xs-ev)
		(only (R3.4a fixRFetch) fr-eq fr-pc))
	(export F fr-offsets fr-p fr-bank fr-mem fr-add fr-effect fr-edge)
	(begin
		(define F (unit "R3.4a/fixRTrace"))
		(import-unit F R3.4a/fixRFetch:F)
		(def F r34fr_r0 () class #"x_put mz x_rax mz")
		(def F r34fr_r1 () class #"x_put r34fr_r0 x_rax u1")
		(def F r34fr_r2 () class #"x_put r34fr_r1 x_rdi u1")
		(def F r34fr_r3 () class #"x_put r34fr_r2 x_rax x_exitNr")
		(theorem F r34fr_v1 () #"x_reg r34fr_r1 x_rax = u1"
			'(bankValue pZeroNat tu1))
		(theorem F r34fr_v2 () #"x_reg r34fr_r2 x_rdi = u1"
			`(bankValue ,(bkM-nat 7) tu1))
		(theorem F r34fr_v3 () #"x_reg r34fr_r3 x_rdi = u1"
			`(Teqtr (bkK_movO ,(bkM-nat 7) (x_putMove pZeroNat ,(bkM-nat 60)) ,(bkM-ne 7 0)) r34fr_v2))
		(theorem F r34fr_sys ()
			#"x_exitStep r34fr_mem (r34fr_pc (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) r34fr_r3 u1"
			(mm1-proof
				(tac-bind (xs-cnat (fr-pc 50))
					(lambda (%u1)
						(tac-return
							`(a64f_sys r34fr_f4 ,%u1 (bankValue pZeroNat ,(bkM-nat 60)) r34fr_v3 (orr mEqId)))))))
		(define fr-offsets '(0 10 20 28 29 30 38 39 40 50))
		(define (fr-p j) (if (= j 0) '(x_entry) (fr-pc (nth j fr-offsets))))
		(define (fr-bank j)
			(nth j
				'((mz) (r34fr_r0) (r34fr_r1) (r34fr_r1) (r34fr_r1) (r34fr_r1) (r34fr_r2) (r34fr_r2) (r34fr_r2)
					(r34fr_r3))))
		(define (fr-mem j) (if (< j 3) '(r34f_image) '(r34fr_mem)))
		(define (fr-add a k) (list 'pAdd a (snum-x k)))
		(define (fr-effect j)
			(mm1-lazy
				(let ((%m16 j))
					(cond
						((mm1-equal? %m16 0)
							(tac-return (list 'a64f_move 'r34fr_entry 'pZeroNat (bkM-lt 0 16) 'pZeroNat)))
						((mm1-equal? %m16 1)
							(tac-return (list 'a64f_move 'r34fr_f0 'pZeroNat (bkM-lt 0 16) 'tu1)))
						((mm1-equal? %m16 2)
							(tac-bind (xs-cnat '(r34fr_A))
								(lambda (%v21) (tac-bind (tac-bind (tac-bind (tac-bind (xs-ev '(r34fr_A)) (lambda (%v18) (tac-return (nth 1 %v18)))) (lambda (%v19) (tac-return (list 'word_ltCongL %v19)))) (lambda (%v20) (tac-return (list 'mpbir %v20 (bkM-lt 4200866 2147483648))))) (lambda (%v22) (tac-return (list 'a64f_store 'r34fr_f1 (list 'iani 'pZeroNat (bkM-lt 0 8)) %v21 %v22 '(mpbir (ax_mp r34fr_v1 a64f_wrV) r34fr_write))))))))
						((mm1-equal? %m16 5)
							(tac-bind (xs-cnat '(r34fr_A))
								(lambda (%v26) (tac-bind (tac-bind (tac-bind (tac-bind (xs-ev '(r34fr_A)) (lambda (%v23) (tac-return (nth 1 %v23)))) (lambda (%v24) (tac-return (list 'word_ltCongL %v24)))) (lambda (%v25) (tac-return (list 'mpbir %v25 (bkM-lt 4200866 2147483648))))) (lambda (%v27) (tac-return (list 'a64f_load 'r34fr_f2 (list 'iani (bkM-nat 7) (bkM-lt 7 8)) %v26 %v27 'tu1 'r34fr_read)))))))
						((mm1-equal? %m16 8)
							(tac-return (list 'a64f_move 'r34fr_f3 'pZeroNat (bkM-lt 0 16) (bkM-nat 60))))
						(#true
							(let ((o (if (< j 5) 20 30)))
								(let ((k (- (nth j fr-offsets) o))) (tac-bind (tac-bind (fr-eq (fr-add (fr-pc o) k) (fr-p j)) (lambda (%v28) (tac-return (list 'bkP4_insP %v28)))) (lambda (%v30) (tac-bind (tac-bind (xs-cnat (fr-pc o)) (lambda (%v29) (tac-return (list 'a64f_nop (if (< j 5) 'r34fr_f1post 'r34fr_f2) %v29 (bkM-nat k) (bkM-lt k 10) (list 'bkMe_padAbs (bkM-nat k) (if (= k 8) '(ordIrrefl tu8) (list 'mt (list 'Lmpd (list 'La1i (bkM-lt 8 9)) (list 'ax_mp (bkM-nat 9) 'ordTrans)) (list 'ordIrrefl (bkM-nat 9)))) (bkM-lt k 10)))))) (lambda (%v31) (tac-return (list 'mpbi %v30 %v31)))))))))
						(else (mm1-error "match: no arm matches" %m16))))))
		(define (fr-edge j)
			(mm1-lazy
				(let ((from (fr-p j)))
					(let ((to (fr-p (+ j 1))))
						(let ((sz (- (nth (+ j 1) fr-offsets) (nth j fr-offsets))))
							(let
								((p (if (= sz 1) (let* ((k (if (< j 5) 20 30))) (fr-add (fr-pc k) (- (nth j fr-offsets) k))) from)))
								(tac-bind (tac-bind (tac-bind (fr-eq (fr-add p sz) to) (lambda (%v36) (tac-return (list 'a64f_insN %v36)))) (lambda (%v37) (tac-bind (fr-effect j) (lambda (%v38) (tac-return (list 'mpbi %v37 %v38)))))) (lambda (%v39) (refine %v39)))))))))
		(theorem F r34fr_e0 () #"a64_ins r34f_image x_entry mz (r34fr_pc bk_ten) r34fr_r0 r34f_image"
			(mm1-proof (fr-edge 0)))
		(theorem F r34fr_e1 ()
			#"a64_ins r34f_image (r34fr_pc bk_ten) r34fr_r0 (r34fr_pc (Tb0 bk_ten)) r34fr_r1 r34f_image"
			(mm1-proof (fr-edge 1)))
		(theorem F r34fr_e2 ()
			#"a64_ins r34f_image (r34fr_pc (Tb0 bk_ten)) r34fr_r1 (r34fr_pc (Tb0 (Tb0 (Tb1 (Tb1 u1))))) r34fr_r1 r34fr_mem"
			(mm1-proof (fr-edge 2)))
		(theorem F r34fr_e3 ()
			#"a64_ins r34fr_mem (r34fr_pc (Tb0 (Tb0 (Tb1 (Tb1 u1))))) r34fr_r1 (r34fr_pc (Tb1 (Tb0 (Tb1 (Tb1 u1))))) r34fr_r1 r34fr_mem"
			(mm1-proof (fr-edge 3)))
		(theorem F r34fr_e4 ()
			#"a64_ins r34fr_mem (r34fr_pc (Tb1 (Tb0 (Tb1 (Tb1 u1))))) r34fr_r1 (r34fr_pc (Tb0 (Tb1 (Tb1 (Tb1 u1))))) r34fr_r1 r34fr_mem"
			(mm1-proof (fr-edge 4)))
		(theorem F r34fr_e5 ()
			#"a64_ins r34fr_mem (r34fr_pc (Tb0 (Tb1 (Tb1 (Tb1 u1))))) r34fr_r1 (r34fr_pc (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 u1)))))) r34fr_r2 r34fr_mem"
			(mm1-proof (fr-edge 5)))
		(theorem F r34fr_e6 ()
			#"a64_ins r34fr_mem (r34fr_pc (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 u1)))))) r34fr_r2 (r34fr_pc (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 u1)))))) r34fr_r2 r34fr_mem"
			(mm1-proof (fr-edge 6)))
		(theorem F r34fr_e7 ()
			#"a64_ins r34fr_mem (r34fr_pc (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 u1)))))) r34fr_r2 (r34fr_pc (Tb0 (Tb0 bk_ten))) r34fr_r2 r34fr_mem"
			(mm1-proof (fr-edge 7)))
		(theorem F r34fr_e8 ()
			#"a64_ins r34fr_mem (r34fr_pc (Tb0 (Tb0 bk_ten))) r34fr_r2 (r34fr_pc (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) r34fr_r3 r34fr_mem"
			(mm1-proof (fr-edge 8)))))
