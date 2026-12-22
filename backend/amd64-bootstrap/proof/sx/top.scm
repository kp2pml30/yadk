# What an image of `ab_image` is: the program starts at block 0 and fits, the code ends below the second segment, and the octets are the
# header and the blocks laid out
(define-library (backend amd64-bootstrap proof sx top)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(prefix (only (backend amd64-bootstrap proof export image) F) backend/amd64-bootstrap/proof/export/image:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/top"))
		(import-unit F backend/amd64-bootstrap/proof/export/image:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym p) `(Lsyl Teqcom ,p))
		(define (head-is p) `(mEqTrd (Lsyl sx_headEq ,p) (La1i sx_headNode)))
		# G -> anything, from G -> ab_image B = sx_None and the image E: G -> ab_image B = sx_Some O
		(define (no-none none e)
			`(Lmpd ,(tr (sym '(La1i sx_headNode)) `(Lsyl sx_headEq (mEqTrd (Lsyl Teqcom ,none) ,e)) '(La1i sx_headNode))
				(La1i (ax_mp ,(sx-sym-ne 'None 'Some) absurd))))
		(theorem F pub abs_image ((B O class))
			#"sx_isList sxt_BBlock B -> ab_image B = sx_Some O -> ab_image__1 B = sx_True /\ (nat_lt (sx_arg1 (ab_image__2 B)) (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))))))))))))))))))))))) = sx_True /\ O = ab_head (ab_quad (nat_subb (sx_arg1 (ab_image__2 B)) (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))))))))))))))))) sx_False)) (ab_blocks B (sx_arg2 (ab_image__2 B))))"
			(lets ((inv '(Lsyl sx_isBoolInv (sylc bool_andTy (Lsyl ab_startTy anl) (sylc ab_fits_allTy anl (sylc list_lenTy anl (La1i sxt_BBlockSized))))))
					# under G /\ ab_image__1 B = sx_False
					(f-false `(exp ,(no-none `(Lsyl ws_ifT ,(head-is 'anr)) '(Lsyl anr anl))))
					(fits `(Lmpd ,inv (eord (La1i Lid) ,f-false)))
					(not-f (λ (fits) `(mtbird (Lsyl Teqeq1 ,(head-is fits)) (La1i ,(sx-sym-ne 'True 'False)))))
					(lt-not `(exp ,(no-none `(mEqTrd (Lsyl ws_ifF ,(not-f `(Lsyl ,fits anl))) (Lsyl ws_ifF anr)) '(Lsyl anr anl))))
					(lt `(casesd (La1i Lid) ,lt-not))
					(some (tr `(Lsyl Teqcom anr) `(Lsyl ws_ifF ,(not-f fits)) `(Lsyl ws_ifT ,lt)))
					(img (tr `(Lsyl Teqcom (La1i sx_arg1Node)) `(Lsyl ws_fstEq (Lsyl ws_sndEq ,some)) '(La1i sx_arg1Node))))
				`(exp (iand ,fits (iand ,lt ,img)))))))
