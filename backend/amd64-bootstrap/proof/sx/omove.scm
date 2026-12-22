# The code of a jump's arguments: their pushes in order, then their pops to the cells in the reverse order
(define-library (backend amd64-bootstrap proof sx omove)
	(import (owl toplevel)
		(core file)
		(bootstrap sx lib context)
		(prefix (only (backend amd64-bootstrap proof sx oexit) F) backend/amd64-bootstrap/proof/sx/oexit:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/omove"))
		(import-unit F backend/amd64-bootstrap/proof/sx/oexit:F)
		(define refl '(La1i mEqId))
		(theorem F pub abs_winRe ((W J K V class))
			#"pNat J -> pNat K -> abs_win W J K V -> abs_win W (pAdd J K) mz V"
			(lets ((pJ '(Lsyl anl (Lsyl anl anl))) (pK '(Lsyl anr (Lsyl anl anl))) (win '(Lsyl anr anl))
					(pj '(Lsyl anl anr)) (lt '(Lsyl anr anr))
					(ob (mp* 'abs_winE win pj lt))
					(eq (sym (tr `(sylc pAddEq ,refl (Dadd01 ,pj)) `(Daddass ,pJ ,pK ,pj)))))
				`(exp (exp (!! ialda j (mpbid (sylc abs_wObCg ,eq ,refl) ,ob))))))))
