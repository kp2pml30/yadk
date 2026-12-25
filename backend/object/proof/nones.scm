# Bodies that the lowering refuses
(define-library (backend object proof nones)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(backend object proof simtac)
		(prefix (only (backend object proof effects) F) backend/object/proof/effects:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/nones"))
		(import-unit F backend/object/proof/effects:F)
		(define fits-are (states-of 0 'anl 'anl 'anr))
		(define (refused p) `(sylc absurd (La1i obq_neFT) (mEqTrd (La1i (ax_mp no Teqcom)) ,(fst p))))
		(theorem F obl_refusedLetAt ((P D Q L f class) (x k set) (no #"ol_fits_let f = sx_False")) #"obl_lets P D Q L x f k"
			`(ax_mp tru ,(met-lets (refused `(Lsyl obl_ifThen ,(snd `(Lsyl obl_ifNot (mEqTrd (opsSym (Lsyl obq_fitsLet ,(typed 0))) ,fits-are))))))))
		(theorem F obl_refusedDoAt ((P D Q L f class) (k set) (no #"ol_fits_do f = sx_False")) #"obl_dos P D Q L f k"
			`(ax_mp tru ,(met-dos (refused `(Lsyl obl_ifThen (mEqTrd (opsSym (Lsyl obq_fitsDo ,(typed 0))) ,fits-are))))))
		(theorem F pub obl_refusedLet ((P D Q L f class) (x k set) (no #"ol_fits_let f = sx_False")) #"obl_sims P D Q L (sx_oLet x f k)"
			'(ax_mp (obl_refusedLetAt no) obl_letsSims))
		(theorem F pub obl_refusedDo ((P D Q L f class) (k set) (no #"ol_fits_do f = sx_False")) #"obl_sims P D Q L (sx_oDo f k)"
			'(ax_mp (obl_refusedDoAt no) obl_dosSims))
		))
