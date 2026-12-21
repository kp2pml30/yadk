# Bridges of the non-recursive Nat functions of sx-nat and sx-cc-base: `nat_dbl` is `Tb0`
(define-library (bootstrap sx-compiler bridge nat)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler decode bridge) F) bootstrap/sx-compiler/decode/bridge:)
		(prefix (only (bootstrap sx-compiler export base) F) bootstrap/sx-compiler/export/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/nat"))
		(import-unit F bootstrap/sx-compiler/decode/bridge:F)
		(import-unit F bootstrap/sx-compiler/export/base:F)
		(define (sym h) `(Lsyl Teqcom ,h))
		(theorem F pub sxc_natHeadZ ((X class)) #"sx_isNat X -> sx_head X = sym_Z -> X = sx_Z"
			(lets ((contra (λ (xe ne)
						`(sylc absurd (La1i ,ne) (mEqTrd ,(sym '(Lsyl anr anl)) (mEqTrd (Lsyl sx_headEq ,xe) (La1i sx_headNode)))))))
				`(exp @ Lmpd (Lsyl (!! sx_isNatCases w) anl) @ eord
					(eord (exp anr) (Lcom12 @ !! eex w @ Lcom12 @ exp ,(contra '(Lsyl anrr anr) 'sym_Z_ne_B0)))
					(Lcom12 @ !! eex w @ Lcom12 @ exp ,(contra '(Lsyl anr anr) 'sym_Z_ne_B1)))))
		(theorem F pub sxc_tb0z () #"Tb0 mz = mz" '(Tadd0 pZeroNat))
		(theorem F pub sxc_natDbl ((X class)) #"sx_isNat X -> natv (nat_dbl X) = Tb0 (natv X)"
			(lets ((xz '(sylc sxc_natHeadZ anl anr))
					(nz `(Lsyl (ax_mp (mEqTrd sx_headEq (La1i sx_headNode)) con3) anr)))
				`(casesd
					(exp @ mEqTrd (Lsyl natvEq (Lsyl ws_ifT anr)) @ mEqTrd (La1i natv_Z) @
						mEqTrd (La1i (ax_mp sxc_tb0z Teqcom)) (Lsyl Tb0eq ,(sym `(mEqTrd (Lsyl natvEq ,xz) (La1i natv_Z)))))
					(exp @ mEqTrd (Lsyl natvEq (Lsyl ws_ifF anr)) (sylc natv_B0 anl ,nz)))))
		(theorem F pub sxc_natDblT ((X class)) #"sx_isNat X -> sx_isNat (nat_dbl X)"
			(lets ((nz `(Lsyl (ax_mp (mEqTrd sx_headEq (La1i sx_headNode)) con3) anr)))
				`(casesd
					(exp @ mpbird (Lsyl sx_indCong (Lsyl ws_ifT anr)) (La1i sx_isNat_Z))
					(exp @ mpbird (Lsyl sx_indCong (Lsyl ws_ifF anr)) (sylc sx_isNat_B0 anl ,nz)))))))
