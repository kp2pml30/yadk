# Facts as goals: a literal module's and natural's types by the constructors' typing rules
(define-library (bootstrap sx-compiler eval-test types)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx eval eval) sx-eval-goals)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (bootstrap sx-compiler export fe wasm) F) bootstrap/sx-compiler/export/fe/wasm:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/eval-test/types"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(import-unit F bootstrap/sx-compiler/export/fe/wasm:F)
		(define types-options
			'((intros sx_isc_Module_Module sx_isc_Func_Func sx_isc_Seq_SCons sx_isc_Seq_SNil sx_isc_Code_CCons sx_isc_Code_CNil
				sx_isc_Instr_C32 sx_isc_Instr_Block sx_isc_Instr_Br sx_isc_ValTy_I32 sx_isNat_Z sx_isNat_B0 sx_isNat_B1
				sx_isc_Func_el sx_isc_ValTy_el sx_isNat_el)))
		(generate F
			(λ (env mutation)
				(sx-eval-goals env 'evt
					'((ty_nat (fact (sx_isNat (sx_B0 (sx_B0 (sx_B1 (sx_Z)))))))
						(ty_mod
							(fact
								(sx_isc_Module
									(sx_Module
										(sx_SCons
											(sx_Func (sx_SCons (sx_I32) (sx_SNil)) (sx_SNil) (sx_SNil)
												(sx_CCons (sx_C32 (sx_B0 (sx_B1 (sx_Z)))) (sx_CCons (sx_Block (sx_SNil) (sx_CCons (sx_Br (sx_Z)) (sx_CNil))) (sx_CNil)))
												(sx_B1 (sx_Z)))
											(sx_SNil))
										(sx_B1 (sx_Z))
										(sx_SCons (sx_B0 (sx_B1 (sx_Z))) (sx_SNil)))))))
					types-options)))))
