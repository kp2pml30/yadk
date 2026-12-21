# Evaluations of the functions track C generates (bootstrap sx rec demo), on ZF naturals and pairs
(define-library (bootstrap sx eval test crec)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (bootstrap sx rec demo) F) bootstrap/sx/rec/demo:))
	(export F crec-options)
	(begin
		(define crec-options
			'((ctors mz ms ws_pr)
				(equations dbl_eqst run_eqst)
				(congs rec_stEq rec_pdEq dblEq runEq ws_prEq Tsuceq bNatCong)
				(intros pZeroNat pSuccNat ws_natSet ws_prSet)
				(rules rec_stId rec_pdS ws_fstPr ws_sndPr dbl run)
				(nes pPeano1 sxe_msNe ws_prNe sxe_neCar sxe_neCdr)))

		(define F (unit "bootstrap/sx/eval/test/crec"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(import-unit F bootstrap/sx/rec/demo:F)
		(generate F
			(λ (env mutation)
				(sx-eval-goals env 'evc
					'((ev_dbl2 (dbl (ms (ms (mz)))))
						(ev_run (run (ws_pr (ms (ms (ms (mz)))) (mz))) (rec_done (ms (ms (mz)))))
						(ev_runOut (run (ws_pr (ms (mz)) (mz))) (rec_fail)))
					(cons (cons 'mutation mutation) crec-options))))))
