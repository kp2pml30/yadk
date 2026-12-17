# Transpiled once from R3.4a/fixN.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixN)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixA) F) R3.4a/fixA:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.3 x xsLib) xs-ev xs-pf)
		(only (R3.4a dataD) r34d-range))
	(export F)
	(begin
		(define F (unit "R3.4a/fixN"))
		(import-unit F R3.4a/fixA:F)
		# Numeric layout after summing the seven block sizes
		(def F r34f_slots () class #"Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))))")
		(def F r34f_cells () class #"Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))")
		(theorem F r34f_argLenNat () #"pNat (ws_len bytes_empty)"
			'(mpbir (bNatCong ws_lenEmpty) pZeroNat))
		(theorem F r34f_dk () #"bk_dk r34f_data = mz"
			'(r34_dk pZeroNat r34f_argLenNat))
		(theorem F r34f_cell () #"bk_ncell r34f_data = u1"
			'(xs_pwV tu1 (mpbir (xs_pwFC0 r34f_dk) xs_pwZ)))
		(theorem F pub r34f_cellCount () #"bk_ncells r34f_data = r34f_cells"
			(mm1-proof
				(let* ((nine (foldl (r34d-range 0 9) '(mz) (lambda (e _) (list 'ms e)))))
					(tac-bind
						(tac-bind
							(tac-bind (xs-ev (list 'pAdd '(bk_fs) (list 'pMul nine '(u1))))
								(lambda (%v1) (tac-return (nth 1 %v1))))
							(lambda (%v2)
								(tac-return (list 'Teqtr '(Taddeq2 (pMulEq (r34_nt pZeroNat r34f_argLenNat) r34f_cell)) %v2))))
						(lambda (%v3) (refine %v3))))))
		(theorem F pub r34f_boundOfSlots ((h #"bk_total r34f_blocks = r34f_slots")) #"r34f_fits"
			(mm1-proof
				(xs-pf
					'(mpbir (word_ltCongL (pAddEq (pAddEq bkI_base (Tmuleq2 h)) (Tmuleq2 r34f_cellCount)))
						(CLT
							(pAdd (pAdd (pAdd (x_entry) (x_lenMov)) (pMul (bk_ten) (r34f_slots)))
								(pMul (u8) (r34f_cells))) 2147483648)))))))
