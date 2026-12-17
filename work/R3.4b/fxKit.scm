# Transpiled once from R3.4b/fxKit.mm1 at d09142bf0df9; this is the source
(define-library (R3.4b fxKit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4b fxTrap) F) R3.4b/fxTrap:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.1.2 fe xcompile) fex-pj)
		(only (R3.2.3 x xsLib) xs-ev xs-pf)
		(only (R3.4a dataD) r34d-range))
	(export F)
	(begin
		(define F (unit "R3.4b/fxKit"))
		(import-unit F R3.4b/fxTrap:F)
		# Instantiation of `r34b_terminates` at the loaded start `x_entry` with the empty register bank
		(theorem F pub r34x_exitOf ((M Args B K class) (p r bit set))
			#"r34b_input M Args B K -> r34b_cap M B K -> r34b_srcExit M B Args bit -> p = x_entry /\ r = mz -> bkB_nativeExit (r34b_y M Args B K) p r bit"
			(mm1-proof
				(let* ((I '(Lsyl anl anll)) (inp (lambda (k) (list 'Lsyl (fex-pj k 6) '(Lsyl anl anll)))))
					(let
						((acc
								(list 'Lmpd (inp 6) (list 'Lmpd (inp 5) (list 'Lmpd (inp 4) (list 'Lmpd (inp 3) (list 'Lsyl 'r34_acceptR (inp 1))))))))
						(let ((start (list 'iand (list 'Lsyl 'anrl acc) '(Lsyl anl anr))))
							(let
								((state (list 'mpbird '(sylc bkR_stateCong (Lsyl anl anr) (Lsyl anr anr)) (list 'Lsyl 'r34f_entryState (list 'Lsyl 'anrr acc)))))
								(refine (list 'exp (list 'exp (list 'exp (list 'mpbid (list 'Lmpd state (list 'Lmpd start (list 'Lmpd '(Lsyl anr anll) (list 'Lsyl 'r34b_terminates I)))) 'anlr)))))))))))
		# The closed form: some start, bank and status equal to `x_entry`, empty and `X` have the native exit
		(theorem F r34x_closedOf
			((Y X class) (bound p r bit set) (sX #"ir_isSet X")
				(h #"p = x_entry /\ r = mz /\ bit = X -> bkB_nativeExit Y p r bit"))
			#"E. p E. r E. bit ((p = x_entry /\ r = mz /\ bit = X) /\ bkB_nativeExit Y p r bit)"
			'(ax_mp (xi_natSet bkI_entryNat) @ !! eximi p @ mpi fev_mzS @ !! eximd r @ exp @ mpi sX @ !! eximd
				bit @ exp @ iand Lid h))
		# The least label depth of a module that validates at depth 0
		(theorem F pub r34x_depth0 ((M class)) #"ws_valid M -> fg_deep M mz -> r34_depth M = mz"
			'(exp @ Lmpd (Lmpd anr (sylc r34_depthLe anl (La1i pZeroNat))) @ eord (La1i Lid)
				(Lsyl absurd (Lsyl ordZeroLeast (Lsyl anl (Lsyl r34_deep anl))))))
		(theorem F r34x_capOf
			((M B K V class) (hd #"r34_depth M = mz") (hk #"a64_pow2 K = V") (h1 #"paLT B V")
				(h2 #"paLT (pMul (ms mz) B) V"))
			#"r34b_cap M B K"
			'(iani (mpbir (ordLtCongR hk) h1)
				(mpbir (word_ltCongL (pMulEq (Tsuceq hd) mEqId)) (mpbir (ordLtCongR hk) h2))))
		# Layout bound from the slot total `T` and the cell count `C`
		(theorem F r34x_fits
			((L D T C class) (h #"bk_total L = T") (c #"bk_ncells D = C")
				(lt #"paLT (pAdd (pAdd (pAdd x_entry x_lenMov) (pMul bk_ten T)) (pMul u8 C)) u80000000"))
			#"paLT (bk_ca L (bk_ncells D)) u80000000"
			'(mpbir (word_ltCongL (pAddEq (pAddEq bkI_base (Tmuleq2 h)) (Tmuleq2 c))) lt))
		# Exponent 3 with no host arguments: 8 cells per table, 136 cells with the frame
		(def F r34x_cells () class #"Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))")
		(theorem F r34x_k3 () #"paLT (Tb1 u1) u20"
			(mm1-proof (xs-pf '(CLT (Tb1 (u1)) 32))))
		(theorem F r34x_k3Nat () #"pNat (Tb1 u1)"
			(mm1-proof (xs-pf '(CNAT (Tb1 (u1))))))
		(theorem F r34x_pw3 () #"a64_pow2 (Tb1 u1) = u8"
			(mm1-proof (xs-pf '(xs_pwV (CNAT (u8)) (PW 3)))))
		(theorem F r34x_cell ((M B class)) #"bk_ncell (r34_data M bytes_empty B (Tb1 u1)) = u8"
			(mm1-proof
				(xs-pf '(xs_pwV (CNAT (u8)) (mpbir (xs_pwFC0 (r34_dk r34x_k3Nat r34f_argLenNat)) (PW 3))))))
		(theorem F pub r34x_cellCount ((M B class))
			#"bk_ncells (r34_data M bytes_empty B (Tb1 u1)) = r34x_cells"
			(mm1-proof
				(let* ((nine (foldl (r34d-range 0 9) '(mz) (lambda (e _) (list 'ms e)))))
					(tac-bind
						(tac-bind
							(tac-bind (xs-ev (list 'pAdd '(bk_fs) (list 'pMul nine '(u8))))
								(lambda (%v1) (tac-return (nth 1 %v1))))
							(lambda (%v2)
								(tac-return (list 'Teqtr '(Taddeq2 (pMulEq (r34_nt r34x_k3Nat r34f_argLenNat) r34x_cell)) %v2))))
						(lambda (%v3) (refine %v3))))))))
