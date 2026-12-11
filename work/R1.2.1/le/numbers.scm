# Transpiled once from R1.2.1/le/numbers.mm1 at b4bcc39179ce; this is the source
(define-library (R1.2.1 le numbers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R1.2.1 le le) F) R1.2.1/le/le:))
	(export F)
	(begin
		(define F (unit "R1.2.1/le/numbers"))
		(import-unit F R1.2.1/le/le:F)
		(def F bytes_x12 () class #"Tb0 (Tb1 u4)")
		(def F bytes_x34 () class #"Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1))))")
		(def F bytes_x1234 () class #"Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 bytes_x12)))))))")
		(theorem F leNat12 () #"pNat bytes_x12"
			'(gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat))))))
		(theorem F leNat34 () #"pNat bytes_x34"
			'(gd0 (gd0 (gd1 (gd0 (gd1 (gd1 pZeroNat)))))))
		(theorem F leNat1234 () #"pNat bytes_x1234"
			'(gd0 (gd0 (gd1 (gd0 (gd1 (gd1 (gd0 (gd0 (gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat))))))))))))))
		(theorem F leLt12 () #"paLT bytes_x12 word_mod8"
			'(gLt (gd1 (gd0 (gd1 (gd1 (gd0 (gd1 (gd1 (gd1 pZeroNat))))))))
				(Teqtr (Taddeq1 (Tsucb0 (gd1 (gd0 (gd0 (gd1 pZeroNat))))))
					(Teqtr
						(Taddb11 (gd1 (gd0 (gd0 (gd1 pZeroNat))))
							(gd0 (gd1 (gd1 (gd0 (gd1 (gd1 (gd1 pZeroNat))))))))
						(Tb0eq
							(Teqtr
								(Tsuceq (Teqtr (Taddb10 (gd0 (gd0 (gd1 pZeroNat))) (gd1 (gd1 (gd0 (gd1 (gd1 (gd1 pZeroNat))))))) (Tb1eq (Teqtr (Taddb01 (gd0 (gd1 pZeroNat)) (gd1 (gd0 (gd1 (gd1 (gd1 pZeroNat)))))) (Tb1eq (Teqtr (Taddb01 (gd1 pZeroNat) (gd0 (gd1 (gd1 (gd1 pZeroNat))))) (Tb1eq (Teqtr (Taddb10 pZeroNat (gd1 (gd1 (gd1 pZeroNat)))) (Tb1eq (Tadd01 (gd1 (gd1 (gd1 pZeroNat)))))))))))))
								(Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat)))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 pZeroNat)))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 pZeroNat))) (Tb0eq (Teqtr (Tsucb1 (gd1 pZeroNat)) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))
		(theorem F leLt34 () #"paLT bytes_x34 word_mod8"
			'(gLt (gd1 (gd1 (gd0 (gd1 (gd0 (gd0 (gd1 (gd1 pZeroNat))))))))
				(Teqtr (Taddeq1 (Tsucb0 (gd0 (gd1 (gd0 (gd1 (gd1 pZeroNat)))))))
					(Teqtr
						(Taddb11 (gd0 (gd1 (gd0 (gd1 (gd1 pZeroNat)))))
							(gd1 (gd0 (gd1 (gd0 (gd0 (gd1 (gd1 pZeroNat))))))))
						(Tb0eq
							(Teqtr
								(Tsuceq (Teqtr (Taddb01 (gd1 (gd0 (gd1 (gd1 pZeroNat)))) (gd0 (gd1 (gd0 (gd0 (gd1 (gd1 pZeroNat))))))) (Tb1eq (Teqtr (Taddb10 (gd0 (gd1 (gd1 pZeroNat))) (gd1 (gd0 (gd0 (gd1 (gd1 pZeroNat)))))) (Tb1eq (Teqtr (Taddb01 (gd1 (gd1 pZeroNat)) (gd0 (gd0 (gd1 (gd1 pZeroNat))))) (Tb1eq (Teqtr (Taddb10 (gd1 pZeroNat) (gd0 (gd1 (gd1 pZeroNat)))) (Tb1eq (Teqtr (Taddb10 pZeroNat (gd1 (gd1 pZeroNat))) (Tb1eq (Tadd01 (gd1 (gd1 pZeroNat))))))))))))))
								(Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat)))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 pZeroNat)))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 pZeroNat))) (Tb0eq (Teqtr (Tsucb1 (gd1 pZeroNat)) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))
		(theorem F leExact1234 () #"pAdd (pMul bytes_x12 word_mod8) bytes_x34 = bytes_x1234"
			'(Teqtr
				(Taddeq1
					(Teqtr
						(Tmuladd leNat12 (gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat))))))))
							(gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))))))
						(Tb0eq
							(Teqtr
								(Tmuladd leNat12 (gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat))))))) (gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat))))))))
								(Tb0eq (Teqtr (Tmuladd leNat12 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))) (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat))))))) (Tb0eq (Teqtr (Tmuladd leNat12 (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat))))) (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))) (Tb0eq (Teqtr (Tmuladd leNat12 (gd0 (gd0 (gd0 (gd1 pZeroNat)))) (gd0 (gd0 (gd0 (gd1 pZeroNat))))) (Tb0eq (Teqtr (Tmuladd leNat12 (gd0 (gd0 (gd1 pZeroNat))) (gd0 (gd0 (gd1 pZeroNat)))) (Tb0eq (Teqtr (Tmuladd leNat12 (gd0 (gd1 pZeroNat)) (gd0 (gd1 pZeroNat))) (Tb0eq (Teqtr (Tmuladd leNat12 (gd1 pZeroNat) (gd1 pZeroNat)) (Tb0eq (Teqtr (Tmuleq2 Tb10) (Tmul12 leNat12)))))))))))))))))))
				(Teqtr
					(Taddb00 (gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat))))))))))))
						(gd0 (gd1 (gd0 (gd1 (gd1 pZeroNat))))))
					(Tb0eq
						(Teqtr
							(Taddb00
								(gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat)))))))))))
								(gd1 (gd0 (gd1 (gd1 pZeroNat)))))
							(Tb0eq
								(Teqtr (Taddb01 (gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat)))))))))) (gd0 (gd1 (gd1 pZeroNat)))) (Tb1eq (Teqtr (Taddb00 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat))))))))) (gd1 (gd1 pZeroNat))) (Tb0eq (Teqtr (Taddb01 (gd0 (gd0 (gd0 (gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat)))))))) (gd1 pZeroNat)) (Tb1eq (Teqtr (Taddb01 (gd0 (gd0 (gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat))))))) pZeroNat) (Tb1eq (Tadd0 (gd0 (gd0 (gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat))))))))))))))))))))))))
