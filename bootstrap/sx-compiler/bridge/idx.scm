# The bridge of `c_idx_nat`: an index counted in binary is R3.1.3's `bk_num` of its count, by induction on `Idx`;
# this discharges `arith`'s premise `sxc_hIdx`
(define-library (bootstrap sx-compiler bridge idx)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(prefix (only (bootstrap sx-compiler bridge arith) F) bootstrap/sx-compiler/bridge/arith:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/idx"))
		(import-unit F bootstrap/sx-compiler/bridge/arith:F)
		(theorem F sxc_czSized () #"sx_sized sx_cz"
			'(anli (ax_mp sx_lsizedZ (ax_mp sx_nilSet (ax_mp (ax_mp sym_cz_nat ws_natSet) sx_sizedNode)))))
		(theorem F sxc_idxNatZ () #"c_idx_nat sx_cz = sx_Z"
			'(mEqTr (ax_mp sx_cz_set c_idx_nat_eq) (mEqTr (ax_mp sxc_czSized ws_ifT) (ax_mp sx_headNode ws_ifT))))
		(theorem F sxc_idxNatS ((A class)) #"ws_isSet A -> sx_sized (sx_s A) -> c_idx_nat (sx_s A) = nat_inc (c_idx_nat A)"
			`(exp ,(tr '(Lsyl c_idx_nat_eq (Lsyl sx_s_set anl)) '(Lsyl ws_ifT anr)
				'(La1i (ax_mp (mtbir (ax_mp sx_headNode Teqeq1) (sxn_necom sym_cz_ne_s)) ws_ifF))
				'(La1i (ax_mp (mEqTr c_idx_nat__rc_app (ax_mp sx_arg1Node c_idx_nat__rcEq)) nat_incEq)))))
		(theorem F sxc_numEq ((A B class)) #"A = B -> bk_num A = bk_num B" '(:steps (by cong)))
		(theorem F sxc_irsEq ((A B class)) #"A = B -> ir_s A = ir_s B" '(:steps (by cong)))
		(def F sxc_idxP ((X class)) wff #"sx_sized X /\ (sx_isNat (c_idx_nat X) /\ bk_num (natv (c_idx_nat X)) = sxb_idx X)")
		(theorem F sxc_idxPCong ((A B class)) #"A = B -> (sxc_idxP A <-> sxc_idxP B)"
			'(aneqd (Lsyl sx_sizedEq Lid) (aneqd (Lsyl sx_indCong (Lsyl c_idx_natEq Lid))
				(Teqeqd (Lsyl sxc_numEq (Lsyl natvEq (Lsyl c_idx_natEq Lid))) (Lsyl sxb_idxEq Lid)))))
		(define sym-set '(ax_mp sym_s_nat ws_natSet))
		(theorem F sxc_idxP0 () #"sxc_idxP sx_cz"
			(let ((z 'sxc_idxNatZ))
				`(iani sxc_czSized (iani (mpbir (ax_mp ,z sx_indCong) sx_isNat_Z)
					(mEqTr (ax_mp (ax_mp ,z natvEq) sxc_numEq) (mEqTr (ax_mp natv_Z sxc_numEq) (mEqTr bkS_numZero (ax_mp sxb_idxZ Teqcom))))))))
		(theorem F sxc_sSized ((A class)) #"ws_isSet A -> sx_sized A -> sx_sized (sx_s A)"
			(let ((set 'anl))
				`(exp (Lsyl anl ,(mp* 'sx_sizedNode `(La1i ,sym-set) `(sylc ws_prSet ,set (La1i sx_nilSet))
					`(Lsyl anl ,(mp* 'sx_lsizedCons set '(La1i sx_nilSet) 'anr '(La1i sx_lsizedZ))))))))
		(theorem F sxc_idxPS ((A class)) #"sx_isc_Idx A -> sxc_idxP A -> sxc_idxP (sx_s A)"
			(lets ((set '(Lsyl sx_indSet anl))
					(sz (mp* 'sxc_sSized set (an 'r 'l)))
					(nt (an 'r 'r 'l))
					(c (mp* 'sxc_idxNatS set sz))
					(n (tr `(Lsyl sxc_numEq (Lsyl natvEq ,c)) `(Lsyl sxc_numEq (Lsyl sxa_incV ,nt))
						`(Lsyl bkS_numSucc (Lsyl natvNat ,nt)) `(Lsyl sxc_irsEq ,(an 'r 'r 'r)) (sym '(Lsyl sxb_idxS anl)))))
				`(exp (iand ,sz (iand (mpbird (Lsyl sx_indCong ,c) (Lsyl nat_incTy ,nt)) ,n)))))
		(theorem F sxc_idxAll ((X class) (bound w v a set)) #"sx_isc_Idx X -> sxc_idxP X"
			'(Lsyl (!! sx_abE w v sxc_idxPCong) (!! sx_isc_IdxInd a
				(ax_mp sxc_idxP0 (ax_mp sx_cz_set (!! sx_abI w v sxc_idxPCong)))
				(exp (sylc (!! sx_abI w v sxc_idxPCong) (Lsyl sx_s_set (Lsyl sx_indSet anl))
					(sylc sxc_idxPS anl (Lsyl (!! sx_abE w v sxc_idxPCong) (Lsyl sx_elOf anr))))))))
		(theorem F pub sxc_idxNat ((X class) (bound w v a set))
			#"sx_isc_Idx X -> sx_isNat (c_idx_nat X) /\ bk_num (natv (c_idx_nat X)) = sxb_idx X"
			'(Lsyl anr (!! sxc_idxAll w v a)))
		(theorem F pub sxc_idxSized ((X class) (bound w v a set)) #"sx_isc_Idx X -> sx_sized X"
			'(Lsyl anl (!! sxc_idxAll w v a)))
		(theorem F pub sxc_hIdxP ((bound x w v a set)) #"sxc_hIdx" '(!! ax_gen x (!! sxc_idxNat w v a)))))
