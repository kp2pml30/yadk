# Transpiled once from R2.3.2-hello/source/order.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello source order)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello source images) F) R2.3.2-hello/source/images:)
		(prefix (only (R2.3.2-hello source output) F) R2.3.2-hello/source/output:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/source/order"))
		(import-unit F R2.3.2-hello/source/images:F)
		(import-unit F R2.3.2-hello/source/output:F)
		(def F local imgH () class #"Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))")
		(def F local imgT () class #"Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))")
		(theorem F imgNeHT () #"~ imgH = imgT"
			'(lit_lessNe imgLit_nat104
				(gLt (gd1 imgLit_nat5)
					(Teqtr (Taddeq1 (Tsucb0 imgLit_nat52))
						(Teqtr (Taddb11 imgLit_nat52 imgLit_nat5)
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat26 imgLit_nat2) (Tb1eq (Teqtr (Taddb00 imgLit_nat13 imgLit_nat1) (Tb0eq (Teqtr (Taddb11 imgLit_nat6 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 imgLit_nat6)) (Tsucb0 imgLit_nat3))))))))) (Teqtr (Tsucb1 imgLit_nat28) (Tb0eq (Tsucb0 imgLit_nat14))))))))))
		(theorem F imgHeadsEq
			((bound i b c set) (G (wff i b c)) (eq #"G -> img_head = img_tail") (pos #"G -> i = mz")
				(h #"G -> b = imgH") (t #"G -> c = imgT"))
			#"G -> imgH = imgT"
			'(mEqTrd (opsSym h) @ mEqTrd
				(Lsyl (bi2i mSetEq) @ sylc (!! bytes_unique i b c img_headSeq)
					(sylc (!! lit_get i b (lit_left (lit_left lit_hitOne))) pos h)
					(mpbird (Lsyl sys_edgeCong eq)
						(sylc (!! lit_get i c (lit_left (lit_left lit_hitOne))) pos t))) t))
		(theorem F pub img_distinct () #"~ img_head = img_tail"
			(fresh
				'(mt
					(!! opsUseNat i (La1i pZeroNat) @ !! opsUseNat b (La1i imgLit_nat104) @ !! opsUseNat c
						(La1i imgLit_nat116) @ !! imgHeadsEq i b c an3l (Lsyl anr anllr) (Lsyl anr anlr) anrr)
					imgNeHT)))
		(theorem F pub img_noReversedTrace ((tr set) (R D S F U G V J class))
			#"fix_twoTrace tr img_head R D img_tail S F -> ~ fix_twoTrace tr img_tail U G img_head V J"
			'(mtani img_distinct @ Lsyl an5l @ sylc out_twoDecode anl anr))))
