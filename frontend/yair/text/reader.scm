# The 2 steps of the reader together: soundness and uniqueness of the datums, and the types of its functions
(define-library (frontend yair text reader)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(frontend sx text terms)
		(prefix (only (frontend sx text sound) F) frontend/sx/text/sound:)
		(prefix (only (frontend yair text export program) F) frontend/yair/text/export/program:))
	(export F)
	(begin
		(define F (unit "frontend/yair/text/reader"))
		(import-unit F frontend/sx/text/sound:F)
		(import-unit F frontend/yair/text/export/program:F)

		(define (head p) `(mEqTrd (Lsyl sx_headEq ,p) (La1i sx_headNode)))
		# H /\ O = C X |- X e. T, from H |- .. /\ sx_arg1 O e. T
		(define field `(exp (mpbid (Lsyl sxx_elEq (mEqTrd (Lsyl sx_arg1Eq anr) (La1i sx_arg1Node))) ,(snd 'anl))))
		(theorem F local yrp_some ((T O X class)) #"sx_isOption T O -> O = sx_Some X -> X e. T"
			`(Lsyl (eori
				(exp (sylc absurd (mtbird (Lsyl Teqeq1 ,(head 'anl)) (La1i ,(sx-sym-ne 'None 'Some))) ,(head 'anr)))
				,field) sx_isOptionInv))
		(theorem F local yrp_is ((T O X class)) #"sx_isYRes T O -> O = sx_yIs X -> X e. T"
			`(Lsyl (eori ,field
				(exp (sylc absurd (La1i ,(sx-sym-ne 'yIs 'yNo)) ,(tr (sym (head 'anr)) (fst 'anl))))) sx_isYResInv))
		(theorem F pub yr_readerSound ((I D P class) (bound d set))
			#"sx_isList abs_byte I -> rd_text I = sx_Some D -> yr_program D = sx_yIs P -> sx_isList sxt_BBlock P /\ (E. d (sxt_text (sxd_bytes I) d /\ yr_program d = sx_yIs P) /\ A. d (sxt_text (sxd_bytes I) d -> yr_program d = sx_yIs P))"
			(lets ((datum `(Lsyl sx_isDatum_elE (sylc yrp_some (Lsyl rd_textTy ,(fst `(Lsyl abs_octSeq ,(up 2)))) ,(at 2 1))))
					(text `(sylc sxt_textSound ,(up 2) ,(at 2 1)))
					(program (λ (is) (tr `(Lsyl yr_programEq ,is) (down 'anr)))))
				`(exp (exp (iand
					(Lsyl sx_isList_elE (sylc yrp_is (Lsyl yr_programTy ,datum) anr))
					(iand
						(!! sxrPut d (Lsyl sx_indSet ,datum)
							(iand (mpbird (Lsyl sx_indCong ,(pair refl (pair 'anr refl))) ,(down text)) ,(program 'anr)))
						(!! iald d (exp ,(program (sym `(sxn_syl3 sxt_textUnique (La1i xSetS) ,(down text) anr)))))))))))))
