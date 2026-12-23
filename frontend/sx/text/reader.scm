# The 2 steps of the reader together: soundness and uniqueness of the datums, and the types of its functions
(define-library (frontend sx text reader)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(prefix (only (frontend sx text sound) F) frontend/sx/text/sound:)
		(prefix (only (frontend sx text export program) F) frontend/sx/text/export/program:))
	(export F)
	(begin
		(define F (unit "frontend/sx/text/reader"))
		(import-unit F frontend/sx/text/sound:F)
		(import-unit F frontend/sx/text/export/program:F)

		(define (head p) `(mEqTrd (Lsyl sx_headEq ,p) (La1i sx_headNode)))
		(theorem F sxpSome ((T O X class)) #"sx_isOption T O -> O = sx_Some X -> X e. T"
			`(Lsyl (eori
				(exp (sylc absurd (mtbird (Lsyl Teqeq1 ,(head 'anl)) (La1i ,(sx-sym-ne 'None 'Some))) ,(head 'anr)))
				(exp (mpbid (Lsyl sxx_elEq (mEqTrd (Lsyl sx_arg1Eq anr) (La1i sx_arg1Node))) ,(snd 'anl)))) sx_isOptionInv))
		(theorem F pub sxt_readerSound ((I D P class) (bound d set))
			#"sx_isList abs_byte I -> rd_text I = sx_Some D -> ex_program D = sx_Some P -> sx_isList sxt_SFun P /\ (E. d (sxt_text (sxd_bytes I) d /\ ex_program d = sx_Some P) /\ A. d (sxt_text (sxd_bytes I) d -> ex_program d = sx_Some P))"
			(lets ((datum `(Lsyl sx_isDatum_elE (sylc sxpSome (Lsyl rd_textTy ,(fst `(Lsyl abs_octSeq ,(up 2)))) ,(at 2 1))))
					(text `(sylc sxt_textSound ,(up 2) ,(at 2 1)))
					(program (λ (is) (tr `(Lsyl ex_programEq ,is) (down 'anr)))))
				`(exp (exp (iand
					(Lsyl sx_isList_elE (sylc sxpSome (Lsyl ex_programTy ,datum) anr))
					(iand
						(!! sxrPut d (Lsyl sx_indSet ,datum)
							(iand (mpbird (Lsyl sx_indCong ,(pair refl (pair 'anr refl))) ,(down text)) ,(program 'anr)))
						(!! iald d (exp ,(program (sym `(sxn_syl3 sxt_textUnique (La1i xSetS) ,(down text) anr)))))))))))
))
