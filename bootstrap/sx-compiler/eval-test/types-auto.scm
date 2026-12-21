# A timing regression: the YAIR backend input's typings at the hello example, with every typing intro of
# the environment in its order, as cmd/driver/chunk's auto-options picks them, most fitting no goal
(define-library (bootstrap sx-compiler eval-test types-auto)
	(import (owl toplevel)
		(core file)
		(only (mm0 env) env-names)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (bootstrap sx-compiler export fe tmpl) F) bootstrap/sx-compiler/export/fe/tmpl:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/eval-test/types-auto"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(import-unit F bootstrap/sx-compiler/export/fe/tmpl:F)
		(define (starts? s p) (and (>= (string-length s) (string-length p)) (equal? (substring s 0 (string-length p)) p)))
		(define (ends? s p)
			(and (>= (string-length s) (string-length p)) (equal? (substring s (- (string-length s) (string-length p)) (string-length s)) p)))
		# sx_is.._C.. constructor rules and .._el, not the inversions
		(define (intro? s)
			(and (starts? s "sx_is") (not (ends? s "inv")) (not (ends? s "elE"))
				(let loop ((i 5))
					(cond
						((>= (+ i 1) (string-length s)) #f)
						((eqv? (string-ref s i) #\_)
							(let ((c (string-ref s (+ i 1)))) (or (ends? s "_el") (and (char<=? #\A c) (char<=? c #\Z)))))
						(else (loop (+ i 1)))))))
		(generate F
			(λ (env mutation)
				(sx-eval-goals env 'eva
					'((ta_irl
							(fact
								(sx_isc_IrList (sxt_c_Block (sxt_c_CodeVal))
									(sx_pair
										(sx_block (sx_vHelper (sx_cz)) (sx_nil)
											(sx_op (sx_fMem (sx_cz)) (sx_nil)
												(sx_op (sx_fConst64 (sx_Z)) (sx_nil)
													(sx_op (sx_fConst64 (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_Z))))))))) (sx_nil)
														(sx_op (sx_fTrunc8) (sx_pair (sx_cz) (sx_nil))
															(sx_eff (sx_eStore8) (sx_pair (sx_s (sx_s (sx_s (sx_cz)))) (sx_pair (sx_s (sx_s (sx_cz))) (sx_pair (sx_cz) (sx_nil))))
																(sx_op (sx_fConst64 (sx_B1 (sx_Z))) (sx_nil)
																	(sx_op (sx_fConst64 (sx_B1 (sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_Z))))))))) (sx_nil)
																		(sx_op (sx_fTrunc8) (sx_pair (sx_cz) (sx_nil))
																			(sx_eff (sx_eStore8)
																				(sx_pair (sx_s (sx_s (sx_s (sx_s (sx_s (sx_s (sx_cz))))))) (sx_pair (sx_s (sx_s (sx_cz))) (sx_pair (sx_cz) (sx_nil))))
																				(sx_op (sx_fConst1 (sx_Z)) (sx_nil) (sx_exit (sx_cz)))))))))))))
										(sx_nil)))))
						(ta_data
							(fact
								(sx_isc_Data (sxt_c_CodeVal)
									(sx_data (sx_old (sx_Z) (sx_nil) (sx_nil))
										(sx_pair (sx_heap (sx_cz) (sx_B0 (sx_B1 (sx_Z))) (sx_B0 (sx_B1 (sx_Z))) (sx_Cons (sx_Z) (sx_Cons (sx_Z) (sx_Nil)))) (sx_nil)))))))
					(list
						(cons 'intros (map string->symbol (filter intro? (map symbol->string (caddr (env-names env))))))
						'(ctors ws_pr sxt_c_Block sxt_c_CodeVal)))))))
