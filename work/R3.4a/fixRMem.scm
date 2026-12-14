# Transpiled once from R3.4a/fixRMem.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixRMem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixL) F) R3.4a/fixL:)
		(prefix (only (R3.4a a64fwdWrite) F) R3.4a/a64fwdWrite:)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.3 a64 sem) bkM-add bkM-lt)
		(only (R3.2.3 x xsLib) xs-cnat xs-ev))
	(export F)
	(begin
		(define F (unit "R3.4a/fixRMem"))
		(import-unit F R3.4a/fixL:F)
		(import-unit F R3.4a/a64fwdWrite:F)
		(theorem F r34fr_ok () #"bk_ok r34f_blocks r34f_data"
			'(bkM_ok (ax_mp r34f_accept anl)))
		(theorem F r34fr_off10 () #"wr_off bk_T0 u1 = bk_ten"
			`(Teqtr (wrW_offCong Tb10)
				(Teqtr (wr_offSucc pZeroNat)
					(Teqtr (pAddEq wr_offZero (wr_insLenMov bkI_notSys)) ,(bkM-add 0 10)))))
		(def F r34fr_len () class
			#"pAdd x_elf78 (pAdd bk_ten (pAdd (pMul bk_ten r34f_slots) (pMul u8 r34f_cells)))")
		(def F r34fr_offset () class
			#"pAdd (pAdd (pAdd x_elf78 bk_ten) (pMul bk_ten r34f_slots)) (pMul u8 u4)")
		(def F r34fr_tail () class #"pMul u8 (pAdd u40 u4)")
		(def F r34fr_A () class #"x_addr r34fr_offset")
		(def F r34fr_mem () class #"seq_write r34f_image r34fr_offset (wr_le64 u1) u8")
		(theorem F r34fr_size () #"wr_size bk_T0 u1 (bk_code r34f_blocks r34f_data) = r34fr_len"
			'(Taddeq2
				(pAddEq r34fr_off10
					(Teqtr (x_seqLength (r34w_seq (bk_okLayout r34fr_ok)))
						(pAddEq (Tmuleq2 r34f_total) (Tmuleq2 r34f_cellCount))))))
		(theorem F r34fr_seq () #"bytes_seq r34f_image r34fr_len"
			'(mpbi (xSqCong r34fr_size) (bkI_seq r34fr_ok)))
		(theorem F r34fr_Aeq () #"bk_ca r34f_blocks u4 = r34fr_A"
			(mm1-proof
				(let*
					((e
							'(pAdd (pAdd (pAdd (x_entry) (x_lenMov)) (pMul (bk_ten) (r34f_slots)))
								(pMul (u8) (u4)))))
					(tac-bind (tac-bind (xs-ev e) (lambda (%v1) (tac-return (nth 1 %v1))))
						(lambda (%u2)
							(tac-bind (tac-bind (xs-ev '(r34fr_A)) (lambda (%v3) (tac-return (nth 1 %v3))))
								(lambda (%u4) (tac-return `(Teqtr (Taddeq1 (pAddEq bkI_base (Tmuleq2 r34f_total))) (Teqtr ,%u2 (Teqcom ,%u4)))))))))))
		(theorem F r34fr_rest () #"pAdd (pAdd r34fr_offset u8) r34fr_tail = r34fr_len"
			(mm1-proof
				(tac-bind
					(tac-bind (xs-ev '(pAdd (pAdd (r34fr_offset) (u8)) (r34fr_tail)))
						(lambda (%v5) (tac-return (nth 1 %v5))))
					(lambda (%u6)
						(tac-bind (tac-bind (xs-ev '(r34fr_len)) (lambda (%v7) (tac-return (nth 1 %v7))))
							(lambda (%u8) (tac-return `(Teqtr ,%u6 (Teqcom ,%u8)))))))))
		(theorem F pub r34fr_write () #"a64_wr r34f_image r34fr_A u1 r34fr_mem"
			(mm1-proof
				(tac-bind (xs-cnat '(r34fr_offset))
					(lambda (%u9)
						(tac-bind (xs-cnat '(r34fr_tail))
							(lambda (%u10)
								(tac-return `(a64f_store64 r34fr_seq (iani tu1 ,(bkM-lt 1 18446744073709551616)) ,%u9 ,%u10 r34fr_rest))))))))
		(theorem F pub r34fr_read () #"a64_rd r34fr_mem r34fr_A u1"
			'(bk_wrRd r34fr_write))))
