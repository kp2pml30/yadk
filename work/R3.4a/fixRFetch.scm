# Transpiled once from R3.4a/fixRFetch.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixRFetch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixRCode) F) R3.4a/fixRCode:)
		(prefix (only (R3.4a a64fwdRun) F) R3.4a/a64fwdRun:)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.3 a64 sem) bkM-lt bkM-nat)
		(only (R3.2.3 x xsLib) snum-x xs-cnat xs-ev))
	(export F fr-eq fr-pc fr-addr fr-fetch)
	(begin
		(define F (unit "R3.4a/fixRFetch"))
		(import-unit F R3.4a/fixRCode:F)
		(import-unit F R3.4a/a64fwdRun:F)
		(def F r34fr_pc ((J class)) class #"pAdd x_entry J")
		(theorem F r34fr_imS () #"ir_isSet r34f_image"
			(fresh '(bytes_materialize r34fr_seq)))
		(theorem F r34fr_memS () #"ir_isSet r34fr_mem"
			(fresh '(bytes_materialize (ax_mp (bk_wrSeq r34fr_write) anl))))
		(theorem F r34fr_mem0 ((m set)) #"m = r34f_image -> bk_mem r34f_blocks r34f_data m"
			'(ax_mp r34fr_ok bk_imageMem))
		(theorem F r34fr_aligned () #"~ paLT r34fr_A (bk_ca r34f_blocks mz)"
			(mm1-proof
				(let*
					((expr
							'(pAdd (pAdd (pAdd (x_entry) (x_lenMov)) (pMul (bk_ten) (r34f_slots)))
								(pMul (u8) (mz)))))
					(tac-bind (tac-bind (xs-ev '(r34fr_A)) (lambda (%v1) (tac-return (nth 1 %v1))))
						(lambda (%u2)
							(tac-bind (tac-bind (xs-ev expr) (lambda (%v3) (tac-return (nth 1 %v3))))
								(lambda (%u4) (tac-bind (xs-cnat '(r34fr_A)) (lambda (%u5) (tac-bind (xs-cnat '(r34fr_A)) (lambda (%u6) (tac-return `(mt (Lmpd (La1i (mpbir (ordLtCongR ,%u2) (mpbir (word_ltCongL (Teqtr (Taddeq1 (pAddEq bkI_base (Tmuleq2 r34f_total))) ,%u4)) ,(bkM-lt 4200834 4200866)))) (ax_mp ,%u5 ordTrans)) (ordIrrefl ,%u6))))))))))))))
		(theorem F r34fr_mem1 ((w set)) #"w = r34fr_mem -> bk_mem r34f_blocks r34f_data w"
			(mm1-proof
				(tac-bind
					(tac-bind (xs-cnat '(r34fr_A))
						(lambda (%u7)
							(tac-return
								`(!! opsUse m (La1i r34fr_imS) @ Lmpd (La1i r34fr_aligned) @ Lmpd (La1i ,%u7) @ Lmpd (mpbird (bitrd (bkM_wrD anr sem_ceqidd sem_ceqidd) (Lsyl a64f_wrLast anl)) (La1i r34fr_write)) (Lsyl bk_wrMem (Lsyl r34fr_mem0 anr))))))
					(lambda (%v8) (fresh %v8)))))
		(theorem F r34fr_entry () #"bk_slot r34f_image x_entry (bk_eMovI x_rax mz)"
			(fresh
				'(!! eex m (mpbid (Lsyl a64f_slotM Lid) (Lsyl (ax_mp r34fr_ok bkI_entrySlot) r34fr_mem0))
					r34fr_imS)))
		(define (fr-eq a b)
			(mm1-lazy
				(tac-bind (tac-bind (xs-ev a) (lambda (%v14) (tac-return (nth 1 %v14))))
					(lambda (%v17)
						(tac-bind
							(tac-bind (tac-bind (xs-ev b) (lambda (%v15) (tac-return (nth 1 %v15))))
								(lambda (%v16) (tac-return (list 'Teqcom %v16))))
							(lambda (%v18) (tac-return (list 'Teqtr %v17 %v18))))))))
		(define (fr-pc k) (list 'r34fr_pc (snum-x k)))
		(define (fr-addr k)
			(mm1-lazy
				(tac-bind
					(fr-eq (list 'pAdd '(pAdd (x_entry) (x_lenMov)) (list 'pMul '(bk_ten) (snum-x k)))
						(fr-pc (+ 10 (* 10 k))))
					(lambda (%v20) (tac-return (list 'Teqtr '(Taddeq1 bkI_base) %v20))))))
		(define (fr-fetch k post)
			(mm1-lazy
				(let ((s (string->symbol (string-append "r34fr_slot" (mm1-string k)))))
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (fr-addr k) (lambda (%v28) (tac-return (list 'bkI_slotP %v28)))) (lambda (%v29) (tac-return (list 'La1i %v29)))) (lambda (%v30) (tac-return (list 'bitrd %v30 (list 'La1i (list 'bkI_slotE s)))))) (lambda (%v31) (tac-return (list 'bitrd '(Lsyl a64f_slotM Lid) %v31))))
								(lambda (%v32) (tac-return (list 'mpbid %v32 (list 'Lsyl 'anl (list 'Lmpd (list 'La1i (list 'mpbir '(ordLtCongR r34f_total) (bkM-lt k 640))) (list 'Lmpd (list 'La1i (bkM-nat k)) (list 'Lsyl '(ax_mp r34fr_ok bk_slotAt) (if (mm1-truthy post) 'r34fr_mem1 'r34fr_mem0)))))))))
							(lambda (%v33)
								(tac-return (list '!! 'eex 'm %v33 (if (mm1-truthy post) 'r34fr_memS 'r34fr_imS)))))
						(lambda (%v34) (fresh %v34))))))
		(theorem F r34fr_f0 () #"bk_slot r34f_image (r34fr_pc bk_ten) (bk_eMovI x_rax u1)"
			(mm1-proof (fr-fetch 0 #false)))
		(theorem F r34fr_f1 () #"bk_slot r34f_image (r34fr_pc (Tb0 bk_ten)) (bk_eSt x_rax r34fr_A)"
			(mm1-proof (fr-fetch 1 #false)))
		(theorem F r34fr_f1post () #"bk_slot r34fr_mem (r34fr_pc (Tb0 bk_ten)) (bk_eSt x_rax r34fr_A)"
			(mm1-proof (fr-fetch 1 #true)))
		(theorem F r34fr_f2 ()
			#"bk_slot r34fr_mem (r34fr_pc (Tb0 (Tb1 (Tb1 (Tb1 u1))))) (bk_eLd x_rdi r34fr_A)"
			(mm1-proof (fr-fetch 2 #true)))
		(theorem F r34fr_f3 () #"bk_slot r34fr_mem (r34fr_pc (Tb0 (Tb0 bk_ten))) (bk_eMovI x_rax x_exitNr)"
			(mm1-proof (fr-fetch 3 #true)))
		(theorem F r34fr_f4 () #"bk_slot r34fr_mem (r34fr_pc (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) bk_eSys"
			(mm1-proof (fr-fetch 4 #true)))))
