# A `let` of a variable does what the dialect does, if the code behind it does
(define-library (frontend lisp lower proof varcase)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx text terms) refl sym tr fst snd)
		(only (frontend lisp push letters) mp* head-ne is-nat digits)
		(only (frontend sx baseline proof tac) pth)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof arms) around whole lisp-let by-code)
		(prefix (only (frontend lisp lower proof arms) F) frontend/lisp/lower/proof/arms:)
		(prefix (only (frontend lisp lower proof looked) F) frontend/lisp/lower/proof/looked:)
		(prefix (only (frontend lisp lower proof smalls) F) frontend/lisp/lower/proof/smalls:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/varcase"))
		(import-unit F frontend/lisp/lower/proof/arms:F)
		(import-unit F frontend/lisp/lower/proof/looked:F)
		(import-unit F frontend/lisp/lower/proof/smalls:F)

		# 2^27 is half of 2^28, which `smalls` has
		(theorem F lzkInc27 () (str "nat_inc " (digits 27) " = " (digits 28))
			`(mEqTr (ax_mp ,(is-nat 13) sxa_inc1) (ax_mp (mEqTr (ax_mp ,(is-nat 6) sxa_inc1) (ax_mp (ax_mp ,(head-ne 'B1 'Z) (ax_mp ,(is-nat 3) sxa_inc0)) sx_B0_eq)) sx_B0_eq)))
		(theorem F lzkPowC ((X Y class)) #"X = Y -> natv (nat_pow2 X) = natv (nat_pow2 Y)" (proof (by congr)))
		(theorem F lzkPow27 () (str "natv (nat_pow2 " (digits 27) ") = u8000000")
			`(ax_mp (mEqTr (ax_mp tru ,(sym `(La1i (ax_mp ,(is-nat 27) sxa_p2S)))) (mEqTr (ax_mp lzkInc27 lzkPowC) lzsPow28))
				(ax_mp ,(bkM-nat (expt 2 27)) (ax_mp (ax_mp (ax_mp ,(is-nat 27) nat_pow2Ty) natvNat) sxn_b0inj))))
		(theorem F lzkFew ((A class)) #"sx_isNat A /\ s_lz_small A = sx_True -> paLT (natv A) u8000000"
			`(mpbid (La1i (ax_mp lzkPow27 ordLtCongR)) (mpbid (sylc sxa_ltV anl (La1i (ax_mp ,(is-nat 27) nat_pow2Ty))) anr)))
		(theorem F lzkFewBits ((N class)) #"pNat N /\ paLT N u8000000 -> yb_bits u40 (ms N)"
			(let ((few `(La1i ,(bkM-nat (expt 2 27)))) (more '(Lsyl pSuccNat anl)))
				`(Lsyl skxBits (iand ,more (Lsyl lzLessUnder (iand (iand ,more (iand (Lsyl pSuccNat ,few) (La1i ,(bkM-nat (expt 2 64)))))
					(iand (Lsyl lzkUnderMore (iand (iand anl ,few) anr)) (La1i ,(bkM-lt (+ (expt 2 27) 1) (expt 2 64))))))))))

		(define result "(s_lz_if_small V (s_lz_with_var X (s_lz_to G) V (s_lz_to N) (nat_inc (s_lz_to N)) Z))")
		(theorem F lzkVarWhole ((p wff) (X G V Q E Z class)) (whole "(ws_if p (s_lz_with_var X G V Q E Z) sx_zNone)") '(lziTestWhole lziIfWhole))
		(theorem F pub lz_varCase ((U I T A O W P Y C L R D N S K G X V M Z class))
			(str (flat #"(lz_around U I T A O W P Y C L R D /\ (((sx_isNat N /\ (sx_isList sxt_OTy S /\ natv (list_len S) = natv N)) /\ sx_isNat K) /\
					(((sx_isNat G /\ sx_isNat X) /\ sx_isNat V) /\ sx_isLTerm M))) /\
				(sx_iss_LzCode Z /\ lz_codeRuns U I T P Y C L M (nat_inc N) (s_lz_types S sx_oAny) (nat_add K sx_Z) Z) ->
				lz_codeRuns U I T P Y C L (sx_ltLet N (sx_loVar G X V) M) N S K ") result)
			(by-code
				(let* ((ns (pth 'anl 'anl 'anr 'anl 'anl)) (n (fst ns)) (k (pth 'anl 'anl 'anr 'anl 'anr)) (typed (pth 'anl 'anl 'anr 'anr))
						(g (pth typed 'anl 'anl 'anl)) (x (pth typed 'anl 'anl 'anr)) (v (pth typed 'anl 'anr)) (z-ty (pth 'anl 'anr 'anl))
						(is `(Lsyl lziSmallVar (Lsyl lzkVarWhole ,(fst 'anr)))) (z-head (fst (snd is)))
						(from `(mpbird (Lsyl lziFromC (iand (Lsyl lziPlus0 ,k) ,(snd (snd (snd is))))) ,(snd 'anr)))
						(behind `(mpbid (Lsyl lziNamesC (iand ,refl (La1i lziAnyC)))
							(Lsyl lziNext (iand (iand ,ns (La1i sx_isOTy_oAny)) (iand ,(pth 'anl 'anr 'anr) (iand ,z-head ,from)))))))
					`(mpbid (Lsyl lziRunsC (iand
							,(lisp-let n (mp* 'sx_isLOp_loVar g x v) (snd typed) '(La1i lpd_opVar))
							(Lsyl lziTermC ,(fst (snd (snd is))))))
						(Lsyl (lz_varRuns sxd_natvSet sxd_natvSet sxd_natvSet sxd_natvSet sxd_trSet sxd_trSet)
							(iand (iand ,(around 'follows (pth 'anl 'anl 'anl)) (Lsyl natvNat ,n))
								(Lsyl (lz_writtenFinds sxd_trSet) (iand
									(iand (iand (iand ,x ,g) (iand ,v ,n)) (Lsyl anl (Lsyl anr (Lsyl lziIs (iand ,z-ty ,z-head)))))
									(iand (Lsyl lzkFewBits (iand (Lsyl natvNat ,v) (Lsyl lzkFew (iand ,v ,(fst is))))) ,behind)))))))))))
