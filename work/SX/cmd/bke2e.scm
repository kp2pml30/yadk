# The end-to-end corollary of `ya-prove sx` on the backend (work/SX/cmd/bk.scm): its theorem `p4c_compile_cv Li Di =
# sx_ok O`, wave 3's `sxc_p4c_compileC` at the decoded blocks and data and `sxc_outOk` give `p4c_compile Lo Do =
# bk_okv (sxb_bytes O)`, then R3's `p4c_refines` for the ELF `sxb_bytes O`. The slot facts come from wave 3's
# `sxc_bunTy` through `sxbt_E`, the cell count from `sxbd_dvLen`, the cells from wave 2's `sxbv_dvCellCv`; left are
# typing, the kinds of the entry values and table cells, the heaps' widths and `p4c_src`
(define-library (SX cmd bke2e)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(SX bridge nat tac)
		(prefix (only (SX bridge cc pimage) F) SX/bridge/cc/pimage:)
		(prefix (only (SX bridge cc bun) F) SX/bridge/cc/bun:)
		(prefix (only (SX bridge cc pej3) F) SX/bridge/cc/pej3:)
		(prefix (only (SX cc full bk cv) F) SX/cc/full/bk/cv:)
		(prefix (only (R3.1.3 bk main) F) R3.1.3/bk/main:))
	(export F)
	(begin
		(define F (unit "SX/cmd/bke2e"))
		(import-unit F SX/bridge/cc/pimage:F)
		(import-unit F SX/bridge/cc/bun:F)
		(import-unit F SX/bridge/cc/pej3:F)
		(import-unit F SX/cc/full/bk/cv:F)
		(import-unit F R3.1.3/bk/main:F)
		(define (proj k n) (if (= n 1) 'Lid (apply an (if (= k (- n 1)) '(r) (append (map (λ (_) 'l) (iota 0 1 (- n 1 k))) (if (= k 0) '() '(r)))))))
		(define (curried n f) (fold (λ (p _) `(exp ,p)) (f (λ (k) (proj k n))) (iota 1 1 n)))
		(define Lo "(sxb_gl (sxb_blkG sxb_codeG) Li)")
		(define Do "(sxb_data (sxb_cvG sxb_codeG) Di)")
		(define blk "sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) Li")
		(define dat "sx_isc_Data sxt_c_CodeVal Di")
		(define old "(c_p4_old Di)")
		(define row (string-append "(c_irl_nth_or (c_bk_dt " old ") s sx_Z)"))
		# each entry value of block 0 and each table cell is there and of its type's kind
		(define hJ (string-append "A. j (sx_isNat j -> paLT (natv j) (natv (c_bk_k Li sx_Z)) -> paLT (natv j) (natv (c_irl_len (c_bk_dp " old "))) /\\ "
			"sxbv_kd (c_irl_nth_or (c_bk_sig Li sx_Z) j (sx_tWord sx_w1)) (c_irl_nth_or (c_bk_dp " old ") j (sx_wordV sx_Z)))"))
		(define hT (string-append "A. s (sx_isNat s -> A. t (sx_isNat t -> paLT (natv s) (natv (c_irl_len (c_bk_dt " old "))) -> "
			"paLT (natv t) (natv (c_bk_ncell " old ")) -> paLT (natv t) (natv (c_irl_len (sx_arg3 " row "))) /\\ "
			"sxbv_kd (sx_arg2 " row ") (c_irl_nth_or (sx_arg3 " row ") t (sx_wordV sx_Z))))"))
		(define cells (string-append "A. k (sx_isNat k -> paLT (natv k) (natv (list_len (c_p4c_DV__at_cv_eq Li Di))) -> "
			"A. c (p4c_dcell " Lo " " Do " (natv k) c <-> c = natv (list_nth_or (c_p4c_DV__at_cv_eq Li Di) k sx_Z)))"))
		(define src (string-append "p4c_src " Lo " " Do))
		(theorem F sxc_bkOutEq ((X Y class)) #"X = Y -> sxc_out X = sxc_out Y" '(:steps (by cong)))
		(theorem F sxc_bkCv ((X Y class)) #"c_p4c_compile__at_cv_eq X Y = p4c_compile_cv X Y" 'mEqId)
		# the cells as `sxc_cellsTop` has them, at any typed blocks and data: wave 2's `sxbv_dvCellCv`, bsz's `sxz_blk`
		(theorem F sxc_bkCells ((Li Di class) (bound k a c j s t set))
			(string-append blk " -> " dat " -> " hJ " -> " hT " -> " src " -> " cells)
			(with-dummies (z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15) (curried 5 (λ (h)
				(lets ((w2 (λ (p) `(Lsyl ,p (Lsyl anl anl))))
						(nK '(Lsyl anr anl))
						(bs `(!! iald a (exp (exp ,(mp* '(!! sxz_blk c sxt_c_CodeValSized (La1i sxw_cvSet)) (w2 (h 0)) nK 'anr)))))
						(nth `(Lsyl sx_isNat_elE ,(mp* 'list_nth_orTy (mp* 'c_p4c_DV__at_cv_eqTy (w2 (h 0)) (w2 (h 1))) nK
							'(La1i (ax_mp sx_isNat_Z sx_isNat_el)) '(La1i sxt_NatSized))))
						(cell (mp* 'sxbv_dvCellCv (w2 (h 0)) (w2 (h 1)) (w2 bs) (w2 (h 2)) (w2 (h 3)) nK 'anr)))
					`(!! iald k (exp (exp ,(mp* 'sxc_dcU (w2 (h 4)) `(Lsyl natvNat ,nK) `(Lsyl ws_natSet (Lsyl natvNat ,nth)) cell)))))))))
		# hJ, hT and hH by equations a run decides: no entry values, no tables, no heap or 1 of its declared length
		(define (vac eq lt nat)
			`(Lmpd (mpbid (Lsyl ordLtCongR (mEqTrd (Lsyl natvEq ,eq) (La1i natv_Z))) ,lt) (Lsyl absurd (Lsyl ordZeroLeast (Lsyl natvNat ,nat)))))
		(theorem F pub sxc_bkJ0 ((Li Di class) (bound j set)) (string-append "c_bk_k Li sx_Z = sx_Z -> " hJ)
			`(!! iald j (exp (exp ,(vac (an 'l 'l) 'anr (an 'l 'r))))))
		(theorem F pub sxc_bkT0 ((Di class) (bound s t set)) (string-append "c_irl_len (c_bk_dt " old ") = sx_Z -> " hT)
			`(!! iald s (exp (!! iald t (exp (exp (exp ,(vac (an 'l 'l 'l 'l) (an 'l 'r) (an 'l 'l 'l 'r)))))))))
		(theorem F pub sxc_bkH0 ((Di class)) #"c_p4_nh Di = sx_Z -> sxpb_hOk Di"
			`(!! iald k (exp (exp ,(vac (an 'l 'l) 'anr (an 'l 'r))))))
		(theorem F sxc_bkHk ((X K class)) #"K = sx_Z -> natv (list_len (c_p4_hbytes X K)) = natv (list_len (c_p4_hbytes X sx_Z))"
			'(:steps (by cong)))
		(theorem F sxc_bkHl ((X K class)) #"K = sx_Z -> natv (c_p4_hlen X K) = natv (c_p4_hlen X sx_Z)" '(:steps (by cong)))
		(theorem F pub sxc_bkH1 ((Di class))
			#"c_p4_nh Di = sx_B1 sx_Z -> list_len (c_p4_hbytes Di sx_Z) = c_p4_hlen Di sx_Z -> sxpb_hOk Di"
			(curried 2 (λ (h)
				(lets ((g1 (an 'l 'l 'l)) (g2 (an 'l 'l 'r)) (nk (an 'l 'r))
						(one (tr `(Lsyl natvEq ,g1) '(La1i (ax_mp sx_isNat_Z natv_B1)) '(Lsyl Tb1eq (La1i natv_Z)) '(La1i Tb10)))
						(z `(Lmpd (mpbid (Lsyl ordLtCongR ,one) anr) (Lsyl ordLtOne (Lsyl natvNat ,nk))))
						(kz (mp* 'natvInj nk '(La1i sx_isNat_Z) (tr z '(La1i (ax_mp natv_Z Teqcom))))))
					`(!! iald k (exp (exp ,(tr `(Lsyl sxc_bkHk ,kz) `(Lsyl natvEq ,g2) `(Lsyl Teqcom (Lsyl sxc_bkHl ,kz))))))))))
		(theorem F pub sxc_bk_e2e ((Li Di O class) (c0 w p r tr bit set) (bound k a c o j s t set)
				(hc #"p4c_compile_cv Li Di = sx_ok O")
				(hL #"sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) Li")
				(hD #"sx_isc_Data sxt_c_CodeVal Di")
				(hJ #"A. j (sx_isNat j -> paLT (natv j) (natv (c_bk_k Li sx_Z)) -> paLT (natv j) (natv (c_irl_len (c_bk_dp (c_p4_old Di)))) /\ sxbv_kd (c_irl_nth_or (c_bk_sig Li sx_Z) j (sx_tWord sx_w1)) (c_irl_nth_or (c_bk_dp (c_p4_old Di)) j (sx_wordV sx_Z)))")
				(hT #"A. s (sx_isNat s -> A. t (sx_isNat t -> paLT (natv s) (natv (c_irl_len (c_bk_dt (c_p4_old Di)))) -> paLT (natv t) (natv (c_bk_ncell (c_p4_old Di))) -> paLT (natv t) (natv (c_irl_len (sx_arg3 (c_irl_nth_or (c_bk_dt (c_p4_old Di)) s sx_Z)))) /\ sxbv_kd (sx_arg2 (c_irl_nth_or (c_bk_dt (c_p4_old Di)) s sx_Z)) (c_irl_nth_or (sx_arg3 (c_irl_nth_or (c_bk_dt (c_p4_old Di)) s sx_Z)) t (sx_wordV sx_Z))))")
				(hH #"sxpb_hOk Di")
				(hS #"p4c_src (sxb_gl (sxb_blkG sxb_codeG) Li) (sxb_data (sxb_cvG sxb_codeG) Di)"))
			(string-append "p4c_init " Lo " " Do " c0 w -> a64_start (sxb_bytes O) p -> x_state (sxb_bytes O) p r -> "
				"p4c_run (sxb_bytes O) p r tr bit -> zEmpty tr /\\ E. c E. o ((yReach (ir_machine word_V (bk_prog " Lo ")) c0 c /\\ "
				"yRun (ir_machine word_V (bk_prog " Lo ")) c o) /\\ yExit word_V o bit)")
			(lets ((bun '(ax_mp hD (ax_mp hL (!! sxc_bunTy n3 u3 s3 g3 j3 m3 t3 ga3 gb3 q3 o3 r3 x3 y3 z3 a3 b3 c3 v3))))
					(slot `(!! ax_gen k (ax_mp hS (ax_mp hD (ax_mp hL (!! sxbt_E k a2 j2 m2 t2 q2 (!! sxc_bytesGSet a2) ,bun p4c_EAt))))))
					(len '(ax_mp (ax_mp hD (!! sxbv_nc)) (ax_mp (ax_mp hD (!! sxbv_nt x4 l4 y4 u4 a4)) (ax_mp hD (ax_mp hL sxbd_dvLen)))))
					(cl '(ax_mp hS (ax_mp hT (ax_mp hJ (ax_mp hD (ax_mp hL (!! sxc_bkCells k a c j s t)))))))
					(br `(ax_mp hS (ax_mp hH (ax_mp ,cl (ax_mp ,len (ax_mp ,slot (ax_mp hD (ax_mp hL (!! sxc_p4c_compileC k a c)))))))))
					# under hc's statement: p4c_compile Lo Do = sxc_out (backend) = sxc_out (sx_ok O) = bk_okv (sxb_bytes O)
					(out '(Lsyl sxc_bkOutEq (mEqTrd (La1i sxc_bkCv) Lid)))
					(eq `(ax_mp hc (mEqTrd (La1i (ax_mp ,br Teqcom)) (mEqTrd ,out (La1i sxc_outOk))))))
				`(ax_mp ,eq (!! p4c_refines c o))))
		# the premises a run proves (yaircc.sh's sxy_premises), as 1
		(def F pub sxc_bkPrem ((Li Di class) (dummy j s t set)) wff
			(string-append "(((" blk " /\\ " dat ") /\\ " hJ ") /\\ " hT ") /\\ sxpb_hOk Di"))
		(theorem F sxc_bkPremE ((Li Di class) (bound j s t set))
			(string-append "sxc_bkPrem Li Di -> (((" blk " /\\ " dat ") /\\ " hJ ") /\\ " hT ") /\\ sxpb_hOk Di") 'Lid)
		(theorem F pub sxc_bk_e2eP ((Li Di O class) (c0 w p r tr bit set) (bound k a c o j s t set)
				(hc #"p4c_compile_cv Li Di = sx_ok O")
				(hP #"sxc_bkPrem Li Di")
				(hS #"p4c_src (sxb_gl (sxb_blkG sxb_codeG) Li) (sxb_data (sxb_cvG sxb_codeG) Di)"))
			(string-append "p4c_init " Lo " " Do " c0 w -> a64_start (sxb_bytes O) p -> x_state (sxb_bytes O) p r -> "
				"p4c_run (sxb_bytes O) p r tr bit -> zEmpty tr /\\ E. c E. o ((yReach (ir_machine word_V (bk_prog " Lo ")) c0 c /\\ "
				"yRun (ir_machine word_V (bk_prog " Lo ")) c o) /\\ yExit word_V o bit)")
			(lets ((p (λ (path) `(ax_mp (ax_mp hP (!! sxc_bkPremE j s t)) ,path))))
				`(!! sxc_bk_e2e k a c o j s t hc ,(p (an 'l 'l 'l 'l)) ,(p (an 'l 'l 'l 'r)) ,(p (an 'l 'l 'r)) ,(p (an 'l 'r)) ,(p 'anr) hS)))))
