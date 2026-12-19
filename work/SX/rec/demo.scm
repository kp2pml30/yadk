# Three recursive functions made by the generator (SX rec gen): `dbl`, structural on a natural; `run`, a loop on fuel
# `(ws_pr FUEL Y)` counting Y up to 2, failing when the fuel is out; `hlp`, with a helper and a call in a condition
(define-library (SX rec demo)
	(import (owl toplevel)
		(core file)
		(only (SX rec gen) rec-fn rec-cong-table)
		(prefix (only (SX rec fn) F) SX/rec/fn:))
	(export F)
	(begin
		(define F (unit "SX/rec/demo"))
		(import-unit F SX/rec/fn:F)
		(define dbl-body '(ws_if (pNat X) (ws_if (wceq X (mz)) (mz) (ms (ms (rec_app R (rec_pd X))))) (mz)))
		(define run-body
			'(ws_if (pNat (ws_fst X))
				(ws_if (wceq (ws_fst X) (mz)) (rec_fail)
					(ws_if (wceq (ws_snd X) (ms (ms (mz)))) (rec_done (ws_snd X))
						(rec_app R (ws_pr (rec_pd (ws_fst X)) (ms (ws_snd X))))))
				(rec_fail)))
		# a helper taking R, and a call in a condition with a call below it
		(define hlp-helper '(pub (def hlp_h ((reg R class ()) (reg X class ())) (class ()) () (ms (rec_app R (rec_pd X)))) #f))
		(define hlp-body '(ws_if (pNat X) (ws_if (wceq X (mz)) (mz) (ws_if (wceq (rec_app R (rec_pd X)) (mz)) (hlp_h R X) (mz))) (mz)))
		(generate F
			(λ (env m)
				(append
					(rec-fn env rec-cong-table 'dbl dbl-body 'X 'auto)
					(rec-fn env rec-cong-table 'run run-body '(ws_fst X) 'auto)
					(list hlp-helper)
					(rec-fn env rec-cong-table 'hlp hlp-body 'X 'auto (list 'helpers hlp-helper) '(unary hlp1)))))
		(theorem F pub dbl_zero () #"dbl mz = mz"
			'(Teqtr (dbl_eq (ws_natSet pZeroNat) (dbl_stepSet (ws_natSet pZeroNat))) (Teqtr (ws_ifT pZeroNat) (ws_ifT mEqId))))
		(theorem F pub dbl_one () #"dbl (ms mz) = ms (ms mz)"
			(proof
				(s #"ws_isSet (ms mz)" (ws_natSet (pSuccNat pZeroNat)))
				(Teqtr (dbl_eq s (dbl_stepSet s))
					(Teqtr (ws_ifT (pSuccNat pZeroNat))
						(Teqtr (ws_ifF (pPeano1 pZeroNat)) (Tsuceq (Tsuceq (Teqtr (dblEq (rec_pdS pZeroNat)) dbl_zero))))))))
		(theorem F pub run_out () #"run (ws_pr mz mz) = rec_fail"
			(proof
				(b #"run_step run_G (ws_pr mz mz) = rec_fail" (Teqtr (ws_ifT (mpbir (bNatCong ws_fstPr) pZeroNat)) (ws_ifT ws_fstPr)))
				(Teqtr (run_eqst (ws_prSet rec_mzSet rec_mzSet)) (Teqtr (rec_stEq b) (rec_stId rec_failSet)))))
		(theorem F pub run_two () #"run (ws_pr (ms mz) (ms (ms mz))) = rec_done (ms (ms mz))"
			(proof
				(s2 #"ws_isSet (ms (ms mz))" (ws_natSet (pSuccNat (pSuccNat pZeroNat))))
				(b #"run_step run_G (ws_pr (ms mz) (ms (ms mz))) = rec_done (ms (ms mz))"
					(Teqtr (ws_ifT (mpbir (bNatCong ws_fstPr) (pSuccNat pZeroNat)))
						(Teqtr (ws_ifF (con3 (bi1i (Teqeq1 ws_fstPr)) (pPeano1 pZeroNat)))
							(Teqtr (ws_ifT ws_sndPr) (ws_prEq mEqId ws_sndPr)))))
				(Teqtr (run_eqst (ws_prSet (ws_natSet (pSuccNat pZeroNat)) s2)) (Teqtr (rec_stEq b) (rec_stId (rec_doneSet s2))))))
		(theorem F pub hlp_one () #"hlp1 (ms mz) = ms mz"
			(proof
				(z #"hlp1 mz = mz" (Teqtr (hlp_eq (ws_natSet pZeroNat) (hlp_stepSet (ws_natSet pZeroNat))) (Teqtr (ws_ifT pZeroNat) (ws_ifT mEqId))))
				(c #"hlp1 (rec_pd (ms mz)) = mz" (Teqtr (hlpEq (rec_pdS pZeroNat)) z))
				(s #"ws_isSet (ms mz)" (ws_natSet (pSuccNat pZeroNat)))
				(Teqtr (hlp_eq s (hlp_stepSet s))
					(Teqtr (ws_ifT (pSuccNat pZeroNat)) (Teqtr (ws_ifF (pPeano1 pZeroNat)) (Teqtr (ws_ifT c) (Tsuceq c)))))))))
