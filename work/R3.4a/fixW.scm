# Transpiled once from R3.4a/fixW.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixW)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1b validation example) F) R3.1.1/stage/R2.2-zf.1b/validation/example:)
		(prefix (only (R3.1.2 fg ty) F) R3.1.2/fg/ty:)
		(only (R3.1.1 stage R2.2-zf.1b validation example) ws-xnth ws-xseq ws-xset))
	(export F)
	(begin
		(define F (unit "R3.4a/fixW"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/validation/example:F)
		(import-unit F R3.1.2/fg/ty:F)
		# The empty function, in a zero-page module with a one-octet active segment
		(def F r34f_fn () class #"ws_func bytes_empty bytes_empty bytes_empty mz mz")
		(def F r34f_fs () class #"seq_cons r34f_fn bytes_empty")
		(def F r34f_mod () class #"ws_module r34f_fs mz (seq_cons mz bytes_empty)")
		(def F r34f_row () class
			#"ws_pr (ws_jdg (seq_cons bytes_empty bytes_empty) mz bytes_empty bytes_empty mz) (ws_aux mz mz mz bytes_empty mz mz mz mz)")
		(def F r34f_cert () class #"seq_cons r34f_row bytes_empty")
		(theorem F r34f_seq () #"seq_of r34f_cert (ms mz) seq_univ"
			(mm1-proof (ws-xseq 'r34f_cert)))
		(theorem F r34f_nth () #"ws_nth r34f_cert mz r34f_row"
			(mm1-proof (ws-xnth 'r34f_cert 0)))
		(theorem F r34f_rowOk ()
			#"ws_rowOk r34f_fs (ws_app bytes_empty bytes_empty) bytes_empty r34f_cert mz r34f_row"
			'(ws_rowOkI @ ian (ian (ian fg_tysEmpty fg_tysEmpty) fg_tysEmpty) @ orl @ orl @ orl @ orl @ orl @
				ian (ian mEqId mEqId) (Teqcom ws_lenEmpty)))
		(theorem F r34f_rows ((i r set))
			#"bytes_at r34f_cert i r -> ws_rowOk r34f_fs (ws_app bytes_empty bytes_empty) bytes_empty r34f_cert i r"
			'(Lmpd (Lsyl anl (seq_bound r34f_seq))
				(ws_caseStep pZeroNat (ws_rowOkAt r34f_seq r34f_nth r34f_rowOk)
					(La1i (absurd bytes_noZeroIndex)))))
		(theorem F r34f_typed () #"ws_typed r34f_fs bytes_empty bytes_empty bytes_empty mz mz"
			(fresh
				'(ws_typedI (orl (orl mEqId)) (orl (orl mEqId)) fg_tysEmpty r34f_seq
					(ian (ws_seqEx r34f_seq) (!! ax_gen i @ !! ax_gen r r34f_rows)) r34f_nth ws_fstPr)))
		(theorem F r34f_byte () #"bytes_seq (seq_cons mz bytes_empty) (ms mz)"
			'(mpbir (wasm_bseqCong (fgt_consOne (ws_natSet pZeroNat))) (bytes_oneSeqC pZeroNat wasm_zeroLt8)))
		(theorem F pub r34f_valid () #"ws_valid r34f_mod"
			(mm1-proof
				(tac-bind (ws-xset 'r34f_fn)
					(lambda (%u1)
						(tac-return `(ws_validOne ,%u1 (fgt_zeroLt tu10000) r34f_byte (ws_funcOkI r34f_typed)))))))
		(theorem F pub r34f_boot () #"ws_boot r34f_mod bytes_empty = ws_bounds mz"
			'(ws_rejectActive (ws_natSet pZeroNat) (! seq_emptySeq seq_univ)))))
