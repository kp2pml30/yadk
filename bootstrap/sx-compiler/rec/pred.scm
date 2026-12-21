# The decrease of a call on the fuel's predecessor `nat_pred`, for `auto` decreases of (bootstrap sx rec gen)
(define-library (bootstrap sx-compiler rec pred)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx rec gen) rec-fn rec-cong-table)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/rec/pred"))
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(theorem F pub rec_natPredDec ((X Z class))
			#"sx_isNat X /\ ~ X = sx_Z -> Z = nat_pred X -> pNat (natv Z) /\ paLT (natv Z) (natv X)"
			(lets ((nz '(Lsyl natvEq anr)) (pn '(Lsyl natvNat (Lsyl nat_predTy (Lsyl anl anl)))))
				`(exp (iand (mpbird (Lsyl bNatCong ,nz) ,pn)
					(mpbird (Lsyl word_ltCongL ,nz)
						(mpbid (Lsyl ordLtCongR (sylc sxa_predV (Lsyl anl anl) (Lsyl anr anl))) (Lsyl ordLtSuccSelf ,pn)))))))
		(theorem F pub rec_natPredDecH ((X Z class))
			#"sx_isNat X /\ ~ sx_head X = sym_Z -> Z = nat_pred X -> pNat (natv Z) /\ paLT (natv Z) (natv X)"
			'(Lsyl rec_natPredDec (iand anl (mtd anr (La1i (mEqTrd (Lsyl sx_headEq Lid) (La1i sx_headNode)))))))
		# a loop shaped as `r34-iter`, arguments (A (fuel state)), a done test, fuel down by `nat_pred`: the decrease is `auto`
		(generate F
			(λ (env m)
				(rec-fn env rec-cong-table 'plp
					'(ws_if (wceq (sx_head (nat_lt (ws_fst X) (ws_snd (ws_snd X)))) (sym_True)) (ws_snd (ws_snd X))
						(ws_if (sx_isNat (ws_fst (ws_snd X)))
							(ws_if (wceq (sx_head (ws_fst (ws_snd X))) (sym_Z)) (ws_snd (ws_snd X))
								(rec_app R (ws_pr (ws_fst X) (ws_pr (nat_pred (ws_fst (ws_snd X))) (ws_snd (ws_snd X))))))
							(mz)))
					'(natv (ws_fst (ws_snd X)))
					'auto)))))
