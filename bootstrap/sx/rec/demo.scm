# Three recursive functions made by the generator (bootstrap sx rec gen): `dbl`, structural on a natural; `run`, a loop on fuel
# `(ws_pr FUEL Y)` counting Y up to 2, failing when the fuel is out; `hlp`, with a helper and a call in a condition
(define-library (bootstrap sx rec demo)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx rec gen) rec-fn rec-cong-table)
		(prefix (only (bootstrap sx rec fn) F) bootstrap/sx/rec/fn:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/rec/demo"))
		(import-unit F bootstrap/sx/rec/fn:F)
		(define dbl-body '(ws_if (pNat X) (ws_if (wceq X (mz)) (mz) (ms (ms (rec_app R (rec_pd X))))) (mz)))
		(define run-body
			'(ws_if (pNat (ws_fst X))
				(ws_if (wceq (ws_fst X) (mz)) (rec_fail)
					(ws_if (wceq (ws_snd X) (ms (ms (mz)))) (rec_done (ws_snd X))
						(rec_app R (ws_pr (rec_pd (ws_fst X)) (ms (ws_snd X))))))
				(rec_fail)))
		# a helper taking R, and a call in a condition with a call below it
		(define hlp-helper '(pub (def hlp_h ((reg R class ()) (reg X class ())) (class ()) () (ms (rec_app R (ws_pr (rec_pd (ws_fst X)) (ms (ws_snd X)))))) #f))
		(define hlp-body
			'(ws_if (pNat (ws_fst X))
				(ws_if (wceq (ws_fst X) (mz)) (mz) (ws_if (wceq (rec_app R (ws_pr (rec_pd (ws_fst X)) (ws_snd X))) (mz)) (hlp_h R X) (mz)))
				(mz)))
		(generate F
			(λ (env m)
				(append
					(rec-fn env rec-cong-table 'dbl dbl-body 'X 'auto)
					(rec-fn env rec-cong-table 'run run-body '(ws_fst X) 'auto)
					(list hlp-helper)
					(rec-fn env rec-cong-table 'hlp hlp-body '(ws_fst X) 'auto (list 'helpers hlp-helper) '(unary hlp1)))))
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
		(theorem F pub hlp_one () #"hlp1 (ws_pr (ms mz) mz) = ms mz"
			(proof
				(n0 #"rec_pd (ws_fst (ws_pr (ms mz) mz)) = mz" (Teqtr (rec_pdEq ws_fstPr) (rec_pdS pZeroNat)))
				(z0 #"hlp1 (ws_pr mz mz) = mz"
					(Teqtr (hlp_eq (ws_prSet rec_mzSet rec_mzSet) (hlp_stepSet (ws_prSet rec_mzSet rec_mzSet)))
						(Teqtr (ws_ifT (mpbir (bNatCong ws_fstPr) pZeroNat)) (ws_ifT ws_fstPr))))
				(z1 #"hlp1 (ws_pr mz (ms mz)) = mz"
					(Teqtr (hlp_eq (ws_prSet rec_mzSet (ws_natSet (pSuccNat pZeroNat))) (hlp_stepSet (ws_prSet rec_mzSet (ws_natSet (pSuccNat pZeroNat)))))
						(Teqtr (ws_ifT (mpbir (bNatCong ws_fstPr) pZeroNat)) (ws_ifT ws_fstPr))))
				(c #"hlp1 (ws_pr (rec_pd (ws_fst (ws_pr (ms mz) mz))) (ws_snd (ws_pr (ms mz) mz))) = mz" (Teqtr (hlpEq (ws_prEq n0 ws_sndPr)) z0))
				(d #"hlp1 (ws_pr (rec_pd (ws_fst (ws_pr (ms mz) mz))) (ms (ws_snd (ws_pr (ms mz) mz)))) = mz"
					(Teqtr (hlpEq (ws_prEq n0 (Tsuceq ws_sndPr))) z1))
				(s #"ws_isSet (ws_pr (ms mz) mz)" (ws_prSet (ws_natSet (pSuccNat pZeroNat)) rec_mzSet))
				(Teqtr (hlp_eq s (hlp_stepSet s))
					(Teqtr (ws_ifT (mpbir (bNatCong ws_fstPr) (pSuccNat pZeroNat)))
						(Teqtr (ws_ifF (con3 (bi1i (Teqeq1 ws_fstPr)) (pPeano1 pZeroNat))) (Teqtr (ws_ifT c) (Tsuceq d)))))))))
