# Two recursive functions made by the generator (SX rec gen): `dbl`, structural on a natural, and `run`, a loop on
# fuel, `(ws_pr FUEL Y)` counting Y up to 2, the error value `ws_pr mz mz` when the fuel is out.
# A run with --param self makes `dbl` call itself on its argument, --param calls leaves `run`'s call out of `run_L`
(define-library (SX rec demo)
	(import (owl toplevel)
		(core file)
		(only (SX rec gen) rec-fn rec-cong-table)
		(prefix (only (SX rec fn) F) SX/rec/fn:))
	(export F)
	(begin
		(define F (unit "SX/rec/demo"))
		(import-unit F SX/rec/fn:F)
		(define (dbl-body m)
			`(ws_if (pNat X) (ws_if (wceq X (mz)) (mz) (ms (ms (rec_app R ,(if (equal? m "self") 'X '(rec_pd X)))))) (mz)))
		(define run-body
			'(ws_if (pNat (ws_fst X))
				(ws_if (wceq (ws_fst X) (mz)) (ws_pr (mz) (mz))
					(ws_if (wceq (ws_snd X) (ms (ms (mz)))) (ws_pr (ms (mz)) (ws_snd X))
						(rec_app R (ws_pr (rec_pd (ws_fst X)) (ms (ws_snd X))))))
				(ws_pr (mz) (mz))))
		(generate F
			(λ (env m)
				(append
					(rec-fn env rec-cong-table 'dbl (dbl-body m) 'X '((imp (Lsyl rec_pdDec (iand anlr anr)))) #f)
					(rec-fn env rec-cong-table 'run run-body '(ws_fst X) '((imp (Lsyl rec_fuelDec (Lsyl (iand anlr anr) anl)))) m))))
		(theorem F pub dbl_zero () #"dbl mz = mz"
			'(Teqtr (dbl_eqst (ws_natSet pZeroNat))
				(Teqtr (rec_stEq (Teqtr (ws_ifT pZeroNat) (ws_ifT mEqId))) (rec_stId (ws_natSet pZeroNat)))))
		(theorem F pub dbl_one () #"dbl (ms mz) = ms (ms mz)"
			(proof
				(b #"dbl_step dbl_G (ms mz) = ms (ms mz)"
					(Teqtr (ws_ifT (pSuccNat pZeroNat))
						(Teqtr (ws_ifF (pPeano1 pZeroNat)) (Tsuceq (Tsuceq (Teqtr (dblEq (rec_pdS pZeroNat)) dbl_zero))))))
				(Teqtr (dbl_eqst (ws_natSet (pSuccNat pZeroNat)))
					(Teqtr (rec_stEq b) (rec_stId (ws_natSet (pSuccNat (pSuccNat pZeroNat))))))))
		(theorem F pub run_out () #"run (ws_pr mz mz) = ws_pr mz mz"
			(proof
				(s #"ws_isSet (ws_pr mz mz)" (ws_prSet (ws_natSet pZeroNat) (ws_natSet pZeroNat)))
				(b #"run_step run_G (ws_pr mz mz) = ws_pr mz mz"
					(Teqtr (ws_ifT (mpbir (bNatCong ws_fstPr) pZeroNat)) (ws_ifT ws_fstPr)))
				(Teqtr (run_eqst s) (Teqtr (rec_stEq b) (rec_stId s)))))))
