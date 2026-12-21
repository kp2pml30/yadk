# The decoders of (bootstrap sx-compiler bridge wasm) on literals, proved by (bootstrap sx eval eval): (sx-cmd-dec ENV GOALS) the declarations
# for (generate F ...), GOALS ((NAME EXPR) ...) each giving local NAME: EXPR = V, V the decoded literal written out
# (ws_pr for the zf1b tuples)
(define-library (cmd driver dec)
	(import (owl toplevel) (only (bootstrap sx eval eval) sx-eval-goals))
	(export sx-cmd-dec)
	(begin
		(define ops '(C32 C64 A32 A64 S32 S64 E32 E64 Z32 Z64 Get Set Block Loop Br BrIf Call Ret Load Store Size))
		(define (named pre xs) (map (λ (x) (string->symbol (string-append pre (symbol->string x)))) xs))

		(define options
			(list
				(cons 'rules
					(append '(sxb_module sxb_funsCons sxb_funsNil sxb_func sxb_vtsCons sxb_vtsNil sxb_vtI32 sxb_vtI64 sxb_codeCons sxb_codeNil)
						(named "sxb_inst" ops)
						'(sxb_natsCons sxb_natsNil natv_Z natv_B0 natv_B1)))
				# the opcodes are nullary defs the evaluator keeps, as its comparison of the value with itself needs
				(cons 'ctors (append '(ws_pr seq_cons ms Tb0 Tb1) (named "ws_t" ops)))
				'(congs sxd_seqConsEq sxd_msEq ws_prEq)
				(cons 'intros
					(append '(sx_isc_Func_Func sx_isc_Seq_SCons sx_isc_Seq_SNil sx_isc_Code_CCons sx_isc_Code_CNil)
						(named "sx_isc_Instr_" ops)
						'(sx_isc_ValTy_I32 sx_isc_ValTy_I64 sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isc_Func_el sx_isc_ValTy_el sx_isNat_el)))))

		(define (sx-cmd-dec env goals)
			(map
				(λ (d) (if (and (eq? (car d) 'pub) (assq (cadr (cadr d)) goals)) (cons 'local (cdr d)) d))
				(sx-eval-goals env 'sxd goals options)))))
