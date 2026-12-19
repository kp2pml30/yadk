# Evaluations of the functions track C generates (SX rec demo), on ZF naturals and pairs
(define-library (SX eval tests crec)
	(import (owl toplevel)
		(core file)
		(only (SX eval eval) sx-eval-goals)
		(prefix (only (SX eval lemmas) F) SX/eval/lemmas:)
		(prefix (only (SX rec demo) F) SX/rec/demo:))
	(export F crec-options)
	(begin
		(define crec-options
			'((ctors mz ms ws_pr)
				(equations dbl_eqst run_eqst)
				(congs rec_stEq rec_pdEq dblEq runEq ws_prEq Tsuceq bNatCong)
				(intros pZeroNat pSuccNat ws_natSet ws_prSet)
				(rules rec_stId rec_pdS ws_fstPr ws_sndPr dbl run)
				(nes pPeano1 sxe_msNe ws_prNe sxe_neCar sxe_neCdr)))

		(define F (unit "SX/eval/tests/crec"))
		(import-unit F SX/eval/lemmas:F)
		(import-unit F SX/rec/demo:F)
		(generate F
			(λ (env mutation)
				(sx-eval-goals env 'evc
					'((ev_dbl2 (dbl (ms (ms (mz)))))
						(ev_run (run (ws_pr (ms (ms (ms (mz)))) (mz))) (rec_done (ms (ms (mz)))))
						(ev_runOut (run (ws_pr (ms (mz)) (mz))) (rec_fail)))
					(cons (cons 'mutation mutation) crec-options))))))
