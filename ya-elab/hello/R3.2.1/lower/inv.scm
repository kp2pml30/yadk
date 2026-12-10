# Transpiled from R3.2.1/lower/inv.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R3.2.1 lower inv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R3.2.1 lower table) F) R3.2.1/lower/table:)
		(prefix (only (hello R3.2.1 lower step) F) R3.2.1/lower/step:)
		(only (base R0.2b library logic) foldl))
	(export F lwI-ap lwI-path lwI-movCase lwI-offNat lwI-anl lwI-pj lwI-at lwI-tag lwI-tOff lwI-split lwI-split%m lwI-up lwI-cond lwI-tagOf lwI-nth lwI-wok lwI-kk lwI-cfg lwI-pq lwI-st lwI-rg lwI-ins4 lwI-liveCase lwI-liveW4 lwI-liveE2)
	(begin
		(define F (unit "R3.2.1/lower/inv.mm1"))
		(import-unit F R3.2.1/lower/table:F)
		(import-unit F R3.2.1/lower/step:F)
		(theorem F lwI_nat1 () #"pNat (Tb1 mz)"
			'(gd1 pZeroNat))
		(theorem F lwI_nat2 () #"pNat (Tb0 (Tb1 mz))"
			'(gd0 lwI_nat1))
		(theorem F lwI_nat5 () #"pNat (Tb1 (Tb0 (Tb1 mz)))"
			'(gd1 lwI_nat2))
		(theorem F lwI_nat11 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			'(gd1 lwI_nat5))
		(theorem F lwI_nat23 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			'(gd1 lwI_nat11))
		(theorem F lwI_nat46 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd0 lwI_nat23))
		(theorem F lwI_nat92 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd0 lwI_nat46))
		(theorem F lwI_nat184 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd0 lwI_nat92))
		(theorem F lwI_nat93 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 lwI_nat46))
		(theorem F lwI_nat186 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd0 lwI_nat93))
		(theorem F lwI_nat47 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd1 lwI_nat23))
		(theorem F lwI_nat95 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 lwI_nat47))
		(theorem F lwI_nat190 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd0 lwI_nat95))
		(theorem F lwI_nat191 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd1 lwI_nat95))
		(theorem F lwI_nat3 () #"pNat (Tb1 (Tb1 mz))"
			'(gd1 lwI_nat1))
		(theorem F lwI_nat7 () #"pNat (Tb1 (Tb1 (Tb1 mz)))"
			'(gd1 lwI_nat3))
		(theorem F lwI_nat15 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			'(gd1 lwI_nat7))
		(theorem F lwI_nat30 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd0 lwI_nat15))
		(theorem F lwI_nat60 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 lwI_nat30))
		(theorem F lwI_nat6 () #"pNat (Tb0 (Tb1 (Tb1 mz)))"
			'(gd0 lwI_nat3))
		(theorem F lwI_nat4 () #"pNat (Tb0 (Tb0 (Tb1 mz)))"
			'(gd0 lwI_nat2))
		(theorem F lwI_nat22 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			'(gd0 lwI_nat11))
		(theorem F lwI_nat44 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd0 lwI_nat22))
		(theorem F lwI_nat89 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 lwI_nat44))
		(theorem F lwI_nat178 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd0 lwI_nat89))
		(theorem F lwI_nat45 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd1 lwI_nat22))
		(theorem F lwI_nat90 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd0 lwI_nat45))
		(theorem F lwI_nat180 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd0 lwI_nat90))
		(theorem F lwI_nat185 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd1 lwI_nat92))
		(theorem F lwI_nat14 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			'(gd0 lwI_nat7))
		(theorem F lwI_nat29 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd1 lwI_nat14))
		(theorem F lwI_nat58 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 lwI_nat29))
		(theorem F lwI_lt0_1 () #"paLT mz (Tb1 mz)"
			'(gLt pZeroNat (Teqtr (Taddeq1 (Teqcom Tb10)) (Tadd0 lwI_nat1))))
		(theorem F lwI_lt0_2 () #"paLT mz (Tb0 (Tb1 mz))"
			'(gLt lwI_nat1
				(Teqtr (Taddeq1 (Teqcom Tb10))
					(Teqtr (Taddb11 pZeroNat pZeroNat)
						(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))
		(theorem F lwI_lt0_3 () #"paLT mz (Tb1 (Tb1 mz))"
			'(gLt lwI_nat2
				(Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb10 pZeroNat lwI_nat1) (Tb1eq (Tadd01 lwI_nat1))))))
		(theorem F lwI_lt0_4 () #"paLT mz (Tb0 (Tb0 (Tb1 mz)))"
			'(gLt lwI_nat3
				(Teqtr (Taddeq1 (Teqcom Tb10))
					(Teqtr (Taddb11 pZeroNat lwI_nat1)
						(Tb0eq
							(Teqtr (Tsuceq (Tadd01 lwI_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))
		(theorem F lwI_lt0_5 () #"paLT mz (Tb1 (Tb0 (Tb1 mz)))"
			'(gLt lwI_nat4
				(Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb10 pZeroNat lwI_nat2) (Tb1eq (Tadd01 lwI_nat2))))))
		(theorem F lwI_lt1_2 () #"paLT (Tb1 mz) (Tb0 (Tb1 mz))"
			'(gLt pZeroNat (Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))) (Tadd0 lwI_nat2))))
		(theorem F lwI_lt1_3 () #"paLT (Tb1 mz) (Tb1 (Tb1 mz))"
			'(gLt lwI_nat1
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))
					(Teqtr (Taddb01 lwI_nat1 pZeroNat) (Tb1eq (Tadd0 lwI_nat1))))))
		(theorem F lwI_lt1_4 () #"paLT (Tb1 mz) (Tb0 (Tb0 (Tb1 mz)))"
			'(gLt lwI_nat2
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))
					(Teqtr (Taddb00 lwI_nat1 lwI_nat1)
						(Tb0eq
							(Teqtr (Taddb11 pZeroNat pZeroNat)
								(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))
		(theorem F lwI_lt1_5 () #"paLT (Tb1 mz) (Tb1 (Tb0 (Tb1 mz)))"
			'(gLt lwI_nat3
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))
					(Teqtr (Taddb01 lwI_nat1 lwI_nat1)
						(Tb1eq
							(Teqtr (Taddb11 pZeroNat pZeroNat)
								(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))
		(theorem F lwI_lt2_3 () #"paLT (Tb0 (Tb1 mz)) (Tb1 (Tb1 mz))"
			'(gLt pZeroNat (Teqtr (Taddeq1 (Tsucb0 lwI_nat1)) (Tadd0 lwI_nat3))))
		(theorem F lwI_lt2_4 () #"paLT (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz)))"
			'(gLt lwI_nat1
				(Teqtr (Taddeq1 (Tsucb0 lwI_nat1))
					(Teqtr (Taddb11 lwI_nat1 pZeroNat)
						(Tb0eq
							(Teqtr (Tsuceq (Tadd0 lwI_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))
		(theorem F lwI_lt2_5 () #"paLT (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz)))"
			'(gLt lwI_nat2
				(Teqtr (Taddeq1 (Tsucb0 lwI_nat1))
					(Teqtr (Taddb10 lwI_nat1 lwI_nat1)
						(Tb1eq
							(Teqtr (Taddb11 pZeroNat pZeroNat)
								(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))
		(theorem F lwI_lt3_4 () #"paLT (Tb1 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz)))"
			'(gLt pZeroNat
				(Teqtr
					(Taddeq1 (Teqtr (Tsucb1 lwI_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))
					(Tadd0 lwI_nat4))))
		(theorem F lwI_lt3_5 () #"paLT (Tb1 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz)))"
			'(gLt lwI_nat1
				(Teqtr
					(Taddeq1 (Teqtr (Tsucb1 lwI_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))
					(Teqtr (Taddb01 lwI_nat2 pZeroNat) (Tb1eq (Tadd0 lwI_nat2))))))
		(theorem F lwI_lt4_5 () #"paLT (Tb0 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz)))"
			'(gLt pZeroNat (Teqtr (Taddeq1 (Tsucb0 lwI_nat2)) (Tadd0 lwI_nat5))))
		(theorem F lwI_lt5_184 ()
			#"paLT (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gLt lwI_nat178
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 lwI_nat2) (Tb0eq (Tsucb0 lwI_nat1))))
					(Teqtr (Taddb00 lwI_nat3 lwI_nat89)
						(Tb0eq
							(Teqtr (Taddb11 lwI_nat1 lwI_nat44)
								(Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 pZeroNat lwI_nat22) (Tb1eq (Tadd01 lwI_nat22)))) (Teqtr (Tsucb1 lwI_nat22) (Tb0eq (Tsucb0 lwI_nat11)))))))))))
		(theorem F lwI_lt5_186 ()
			#"paLT (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gLt lwI_nat180
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 lwI_nat2) (Tb0eq (Tsucb0 lwI_nat1))))
					(Teqtr (Taddb00 lwI_nat3 lwI_nat90)
						(Tb0eq
							(Teqtr (Taddb10 lwI_nat1 lwI_nat45)
								(Tb1eq (Teqtr (Taddb11 pZeroNat lwI_nat22) (Tb0eq (Teqtr (Tsuceq (Tadd01 lwI_nat22)) (Tsucb0 lwI_nat11)))))))))))
		(theorem F lwI_lt5_190 ()
			#"paLT (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gLt lwI_nat184
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 lwI_nat2) (Tb0eq (Tsucb0 lwI_nat1))))
					(Teqtr (Taddb00 lwI_nat3 lwI_nat92)
						(Tb0eq
							(Teqtr (Taddb10 lwI_nat1 lwI_nat46)
								(Tb1eq (Teqtr (Taddb10 pZeroNat lwI_nat23) (Tb1eq (Tadd01 lwI_nat23))))))))))
		(theorem F lwI_lt5_191 ()
			#"paLT (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gLt lwI_nat185
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 lwI_nat2) (Tb0eq (Tsucb0 lwI_nat1))))
					(Teqtr (Taddb01 lwI_nat3 lwI_nat92)
						(Tb1eq
							(Teqtr (Taddb10 lwI_nat1 lwI_nat46)
								(Tb1eq (Teqtr (Taddb10 pZeroNat lwI_nat23) (Tb1eq (Tadd01 lwI_nat23))))))))))
		(theorem F lwI_lt1_60 () #"paLT (Tb1 mz) (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gLt lwI_nat58
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))
					(Teqtr (Taddb00 lwI_nat1 lwI_nat29)
						(Tb0eq
							(Teqtr (Taddb11 pZeroNat lwI_nat14)
								(Tb0eq (Teqtr (Tsuceq (Tadd01 lwI_nat14)) (Tsucb0 lwI_nat7)))))))))
		(theorem F lwI_lt0_6 () #"paLT mz (Tb0 (Tb1 (Tb1 mz)))"
			'(gLt lwI_nat5
				(Teqtr (Taddeq1 (Teqcom Tb10))
					(Teqtr (Taddb11 pZeroNat lwI_nat2)
						(Tb0eq (Teqtr (Tsuceq (Tadd01 lwI_nat2)) (Tsucb0 lwI_nat1)))))))
		(theorem F lwI_lt0_7 () #"paLT mz (Tb1 (Tb1 (Tb1 mz)))"
			'(gLt lwI_nat6
				(Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb10 pZeroNat lwI_nat3) (Tb1eq (Tadd01 lwI_nat3))))))
		(theorem F lwI_lt2_6 () #"paLT (Tb0 (Tb1 mz)) (Tb0 (Tb1 (Tb1 mz)))"
			'(gLt lwI_nat3
				(Teqtr (Taddeq1 (Tsucb0 lwI_nat1))
					(Teqtr (Taddb11 lwI_nat1 lwI_nat1)
						(Tb0eq
							(Teqtr
								(Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))
								(Tsucb0 lwI_nat1)))))))
		(theorem F lwI_lt2_7 () #"paLT (Tb0 (Tb1 mz)) (Tb1 (Tb1 (Tb1 mz)))"
			'(gLt lwI_nat4
				(Teqtr (Taddeq1 (Tsucb0 lwI_nat1))
					(Teqtr (Taddb10 lwI_nat1 lwI_nat2)
						(Tb1eq (Teqtr (Taddb10 pZeroNat lwI_nat1) (Tb1eq (Tadd01 lwI_nat1))))))))
		(theorem F lwI_lt6_7 () #"paLT (Tb0 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz)))"
			'(gLt pZeroNat (Teqtr (Taddeq1 (Tsucb0 lwI_nat3)) (Tadd0 lwI_nat7))))
		(define lwI-ap
			(mm1-fix-variadic
				(lambda (lwI-ap %args)
					(let* ((f (list-ref %args 0)) (h (list-ref %args 1)) (hs (list-tail %args 2)))
						(foldl hs (list 'Lsyl f h) (lambda (acc x) (list 'Lmpd x acc)))))))
		(theorem F lwI_ne07 () #"~ x_rax = x_rdi"
			'(lit_lessNe pZeroNat lwI_lt0_7))
		(theorem F lwI_ne06 () #"~ x_rax = x_rsi"
			'(lit_lessNe pZeroNat lwI_lt0_6))
		(theorem F lwI_ne02 () #"~ x_rax = x_rdx"
			'(lit_lessNe pZeroNat lwI_lt0_2))
		(theorem F lwI_ne76 () #"~ x_rdi = x_rsi"
			'(mt Teqcom @ lit_lessNe lwI_nat6 lwI_lt6_7))
		(theorem F lwI_ne72 () #"~ x_rdi = x_rdx"
			'(mt Teqcom @ lit_lessNe lwI_nat2 lwI_lt2_7))
		(theorem F lwI_ne62 () #"~ x_rsi = x_rdx"
			'(mt Teqcom @ lit_lessNe lwI_nat2 lwI_lt2_6))
		(theorem F lwI_neExit () #"~ x_exitNr = u1"
			'(mt Teqcom @ lit_lessNe lwI_nat1 lwI_lt1_60))
		(theorem F lwI_neRax () #"~ x_movRax = x_syscall"
			'(mt Teqcom @ lit_lessNe lwI_nat5 lwI_lt5_184))
		(theorem F lwI_neRdi () #"~ x_movRdi = x_syscall"
			'(mt Teqcom @ lit_lessNe lwI_nat5 lwI_lt5_191))
		(theorem F lwI_neRsi () #"~ x_movRsi = x_syscall"
			'(mt Teqcom @ lit_lessNe lwI_nat5 lwI_lt5_190))
		(theorem F lwI_neRdx () #"~ x_movRdx = x_syscall"
			'(mt Teqcom @ lit_lessNe lwI_nat5 lwI_lt5_186))
		(theorem F lwI_asym ((A B class) (ha #"pNat A") (hl #"paLT B A")) #"~ paLT A B"
			'(mt (Lmpd (La1i hl) @ ax_mp ha ordTrans) (ordIrrefl ha)))
		(theorem F lwI_ripCong ((G L X A B class)) #"A = B -> lw_rip G L X A = lw_rip G L X B"
			'(Lsyl Taddeq2 @ Lsyl Taddeq2 wrW_offCong))
		(theorem F lwI_immCong ((G L X A B class)) #"A = B -> lw_imm G L X A = lw_imm G L X B"
			'(sylc pAddEq x_atCong (Lsyl Tmuleq1 x_atCong)))
		(theorem F lwI_regsCong ((G L X J Q P R class))
			#"Q = P -> (lw_regs G L X J Q R <-> lw_regs G L X J P R)"
			'(aneqd (aneqd (imeq1d ordLtCongR) (imeq1d ordLtCongR))
				(aneqd (imeq1d ordLtCongR) (imeq1d ordLtCongR))))
		(theorem F lwI_segCong ((L J Q K P class)) #"J = K -> Q = P -> (lw_seg L J Q <-> lw_seg L K P)"
			'(exp @ bitrd
				(oreq1d @ aneqd (aneqd (Lsyl bNatCong anl) (Lsyl word_ltCongL anl))
					(aneqd (Lsyl bNatCong anr) (Lsyl word_ltCongL anr)))
				(oreq2d @ aneqd (Lsyl Teqeq1 anl) (aneqd (Lsyl bNatCong anr) (Lsyl word_ltCongL anr)))))
		(theorem F lwI_atCongM ((A B I class)) #"A = B -> x_at A I = x_at B I"
			(fresh
				'(!! iald k @ bitr3g (bicom (!! xAtBit i b)) (bicom (!! xAtBit i b))
					(!! exeqd i @ !! exeqd b @ aneq1d @ aneq2d wrW_atCongM))))
		(theorem F lwI_wordCong ((A B class)) #"A = B -> (x_word A <-> x_word B)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F lwI_stateCong ((M P R P2 R2 class))
			#"P = P2 -> R = R2 -> (x_state M P R <-> x_state M P2 R2)"
			(fresh
				'(exp @ aneqd (aneq2d @ Lsyl lwI_wordCong anl)
					(!! aleqd j @ imeq2d @ Lsyl lwI_wordCong @ Lsyl lwI_atCongM anr))))
		(theorem F lwI_destCong ((I K J class)) #"I = K -> (x_moveDest I J <-> x_moveDest K J)"
			'(bitrd (oreq1d @ bitrd (oreq1d @ aneq1d Teqeq1) (oreq2d @ aneq1d Teqeq1))
				(oreq2d @ bitrd (oreq1d @ aneq1d Teqeq1) (oreq2d @ aneq1d Teqeq1))))
		(theorem F lwI_isSetEq ((A class) (bound a set)) #"a = A -> quote_isSet A"
			'(!! iex a))
		(theorem F lwI_segJ ((L J Q class)) #"lw_seg L J Q -> pNat J"
			'(eori (Lsyl anl anl) (mpbird (Lsyl bNatCong anl) (La1i lw_lenNat))))
		(theorem F lwI_segQ ((L J Q class)) #"lw_seg L J Q -> pNat Q"
			'(eori (Lsyl anl anr) (Lsyl anl anr)))
		(theorem F lwI_segW ((L J Q K class))
			#"pNat J /\ paLT J (lw_len L) -> Q = K -> pNat K -> paLT K lw_five -> lw_seg L J Q"
			'(exp @ exp @ exp @ Lsyl orl @ iand an3l @ iand (mpbird (Lsyl bNatCong anllr) anlr)
				(mpbird (Lsyl word_ltCongL anllr) anr)))
		(theorem F lwI_segE ((L J Q K class))
			#"J = lw_len L -> Q = K -> pNat K -> paLT K (Tb1 u1) -> lw_seg L J Q"
			'(exp @ exp @ exp @ Lsyl orr @ iand an3l @ iand (mpbird (Lsyl bNatCong anllr) anlr)
				(mpbird (Lsyl word_ltCongL anllr) anr)))
		# The `mov` frame at a register other than the destination
		(theorem F lwI_frame ((R S J V A class))
			#"pNat A -> ~ A = J -> x_movEffect R S J V -> x_reg S A = x_reg R A"
			(fresh
				(let* ((xA '(Lsyl anr anr)) (eff '(Lsyl anr anl)) (ne '(Lsyl anr (Lsyl anl anl))))
					`(exp
						(exp
							(!! opsUseNat x anll
								(sylc Teqtr (Lsyl x_atCong (Lsyl Teqcom ,xA)) (sylc Teqtr (Lmpd (mpbird (noteqd (Lsyl Teqeq1 ,xA)) ,ne) (Lsyl (!! eal x) (Lsyl anr ,eff))) (Lsyl x_atCong ,xA)))))))))
		(theorem F lwI_regOld
			((P wff) (R S J W V A I Q K class) (ho #"P -> paLT I Q -> x_reg R A = V") (hq #"P -> Q = K")
				(hl #"paLT I K") (ha #"pNat A") (hn #"~ A = J") (he #"P -> x_movEffect R S J W"))
			#"P -> x_reg S A = V"
			'(sylc Teqtr (Lsyl (ax_mp hn @ ax_mp ha lwI_frame) he)
				(Lmpd (mpbird (Lsyl ordLtCongR hq) (La1i hl)) ho)))
		(theorem F lwI_regNew
			((P wff) (R S J G L X Jj Q K class) (hq #"P -> Q = K")
				(he #"P -> x_movEffect R S J (lw_imm G L X (lw_idx Jj Q))"))
			#"P -> x_reg S J = lw_imm G L X (lw_idx Jj K)"
			(fresh '(sylc Teqtr (Lsyl anl he) (Lsyl lwI_immCong @ Lsyl Taddeq2 hq))))
		(theorem F lwI_regsZero ((G L X J R class)) #"lw_regs G L X J mz R"
			'(iani
				(iani (ax_mp (ax_mp pZeroNat ordZeroLeast) absurd)
					(ax_mp (ax_mp lwI_nat1 ordZeroLeast) absurd))
				(iani (ax_mp (ax_mp lwI_nat2 ordZeroLeast) absurd)
					(ax_mp (ax_mp lwI_nat3 ordZeroLeast) absurd))))
		(theorem F lwI_regs0 ((G L X J Q R S class))
			#"Q = mz -> lw_regs G L X J Q R -> x_movEffect R S x_rax (lw_imm G L X (lw_idx J Q)) -> lw_regs G L X J u1 S"
			'(exp @ exp @ iand (iand (a1d @ lwI_regNew anll anr) (La1i @ ax_mp (ordIrrefl lwI_nat1) absurd))
				(iand (La1i @ ax_mp (lwI_asym lwI_nat2 lwI_lt1_2) absurd)
					(La1i @ ax_mp (lwI_asym lwI_nat3 lwI_lt1_3) absurd))))
		(theorem F lwI_regs1 ((G L X J Q R S class))
			#"Q = u1 -> lw_regs G L X J Q R -> x_movEffect R S x_rdi (lw_imm G L X (lw_idx J Q)) -> lw_regs G L X J u2 S"
			'(exp @ exp @ iand
				(iand (a1d @ lwI_regOld (Lsyl anll anlr) anll lwI_lt0_1 pZeroNat lwI_ne07 anr)
					(a1d @ lwI_regNew anll anr))
				(iand (La1i @ ax_mp (ordIrrefl lwI_nat2) absurd)
					(La1i @ ax_mp (lwI_asym lwI_nat3 lwI_lt2_3) absurd))))
		(theorem F lwI_regs2 ((G L X J Q R S class))
			#"Q = u2 -> lw_regs G L X J Q R -> x_movEffect R S x_rsi (lw_imm G L X (lw_idx J Q)) -> lw_regs G L X J (Tb1 u1) S"
			'(exp @ exp @ iand
				(iand (a1d @ lwI_regOld (Lsyl anll anlr) anll lwI_lt0_2 pZeroNat lwI_ne06 anr)
					(a1d @ lwI_regOld (Lsyl anlr anlr) anll lwI_lt1_2 lwI_nat7 lwI_ne76 anr))
				(iand (a1d @ lwI_regNew anll anr) (La1i @ ax_mp (ordIrrefl lwI_nat3) absurd))))
		(theorem F lwI_regs3 ((G L X J Q R S class))
			#"Q = Tb1 u1 -> lw_regs G L X J Q R -> x_movEffect R S x_rdx (lw_imm G L X (lw_idx J Q)) -> lw_regs G L X J u4 S"
			'(exp @ exp @ iand
				(iand (a1d @ lwI_regOld (Lsyl anll anlr) anll lwI_lt0_3 pZeroNat lwI_ne02 anr)
					(a1d @ lwI_regOld (Lsyl anlr anlr) anll lwI_lt1_3 lwI_nat7 lwI_ne72 anr))
				(iand (a1d @ lwI_regOld (Lsyl anrl anlr) anll lwI_lt2_3 lwI_nat6 lwI_ne62 anr)
					(a1d @ lwI_regNew anll anr))))
		# The body of `lw_inv` at witnesses `j q p r t l`
		(def F local lwI_at ((M D G L X class) (s h tr n c j q p r t l set)) wff
			#"((c = quote_pair p (quote_pair r t) /\ n = lw_idx j q) /\ (lw_seg L j q /\ p = lw_rip G L X n)) /\ ((x_state (lw_image D G L X) p r /\ lw_regs G L X j q r) /\ (lw_rest L j l /\ lw_src M D G L s h tr j l t))")
		# Context of one invariant step from `n`, `c` to `m`, `w`
		(def F local lwI_ctx ((M D G L X class) (s h tr n m c w j q p r t l set)) wff
			#"(lw_ok M D G L X /\ quote_world D s h) /\ ((zSucc n m /\ iterEdge c w (lw_step (lw_image D G L X))) /\ lwI_at M D G L X s h tr n c j q p r t l)")
		(theorem F lwI_cOk ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> lw_ok M D G L X"
			'(Lsyl anl anl))
		(theorem F lwI_cWorld ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> quote_world D s h"
			'(Lsyl anr anl))
		(theorem F lwI_cSucc ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> zSucc n m"
			'(Lsyl anl @ Lsyl anl anr))
		(theorem F lwI_cEdge ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> iterEdge c w (lw_step (lw_image D G L X))"
			'(Lsyl anr @ Lsyl anl anr))
		(theorem F lwI_cC ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> c = quote_pair p (quote_pair r t)"
			'(Lsyl anll @ Lsyl anl @ Lsyl anr anr))
		(theorem F lwI_cN ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> n = lw_idx j q"
			'(Lsyl anlr @ Lsyl anl @ Lsyl anr anr))
		(theorem F lwI_cSeg ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> lw_seg L j q"
			'(Lsyl anrl @ Lsyl anl @ Lsyl anr anr))
		(theorem F lwI_cP ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> p = lw_rip G L X n"
			'(Lsyl anrr @ Lsyl anl @ Lsyl anr anr))
		(theorem F lwI_cState ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> x_state (lw_image D G L X) p r"
			'(Lsyl anll @ Lsyl anr @ Lsyl anr anr))
		(theorem F lwI_cRegs ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> lw_regs G L X j q r"
			'(Lsyl anlr @ Lsyl anr @ Lsyl anr anr))
		(theorem F lwI_cRest ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> lw_rest L j l"
			'(Lsyl anrl @ Lsyl anr @ Lsyl anr anr))
		(theorem F lwI_cSrc ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> lw_src M D G L s h tr j l t"
			'(Lsyl anrr @ Lsyl anr @ Lsyl anr anr))
		(theorem F lwI_cWok ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> wr_ok (lw_T G L X) (lw_V G L X) (lw_F G L X) (lw_N L) D"
			'(Lsyl lw_wrOk lwI_cOk))
		(theorem F lwI_cK ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> pNat (lw_idx j q) /\ paLT (lw_idx j q) (lw_N L)"
			'(Lsyl lw_segBound lwI_cSeg))
		(theorem F lwI_cJ ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> pNat j"
			'(Lsyl lwI_segJ lwI_cSeg))
		(theorem F lwI_cQ ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> pNat q"
			'(Lsyl lwI_segQ lwI_cSeg))
		(theorem F lwI_cPK ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> p = wr_rip (lw_T G L X) (lw_idx j q)"
			'(mEqTrd lwI_cP (Lsyl lwI_ripCong lwI_cN)))
		(theorem F lwI_cM ((M D G L X class) (s h tr n m c w j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> m = ms (lw_idx j q)"
			'(mEqTrd (Lsyl mSuccBridge lwI_cSucc) (Lsyl Tsuceq lwI_cN)))
		(theorem F lwI_invI
			((M D G L X class) (s h tr n c set) (bound j q p r t l set) (P (wff j q p r t l))
				(hb #"P -> lwI_at M D G L X s h tr n c j q p r t l"))
			#"P -> lw_inv M D G L X s h tr n c"
			'(Lsyl (!! iex j) @ Lsyl (!! iex q) @ Lsyl (!! iex p) @ Lsyl (!! iex r) @ Lsyl (!! iex t) @ Lsyl
				(!! iex l) hb))
		(theorem F lwI_offNat ((M D G L X class) (j l set))
			#"quote_accepted M D G L X -> pNat j -> paLT j (lw_len L) -> lw_rest L j l -> pNat (lw_offset G L j) /\ pNat (lw_count G L j)"
			(fresh
				`(exp @ exp @ exp @ !! quote_use6 w2 r2 x y a k
					,(lwI-ap 'lw_stmtAt 'an3l '(Lsyl lit_fin anllr) 'anlr 'anr) @ iand
					(mpbird (Lsyl bNatCong @ Lsyl anlr @ Lsyl anr anr)
						(Lsyl anl @ Lsyl anl @ Lsyl anl @ Lsyl anlr anr))
					(mpbird (Lsyl bNatCong @ Lsyl anr @ Lsyl anr anr)
						(Lsyl anl @ Lsyl anl @ Lsyl anr @ Lsyl anlr anr)))))
		# A `mov` step keeps the invariant, given the next phase is valid and its registers hold
		(theorem F lwI_mov
			((M D G L X T F J class) (s h tr n m c w set) (bound j q p r t l q2 r2 set) (V (class j))
				(P (wff j q p r t l q2)) (hc #"P -> lwI_ctx M D G L X s h tr n m c w j q p r t l")
				(hi #"P -> lw_ins G L X j q T V F") (hT #"P -> quote_isSet T") (hV #"P -> quote_isSet V")
				(hF #"P -> quote_isSet F") (hd #"P -> x_moveDest T J") (hq #"P -> zSucc q q2")
				(hs #"P -> lw_seg L j q2")
				(hr #"P -> x_movEffect r r2 J (lw_imm G L X (lw_idx j q)) -> lw_regs G L X j q2 r2"))
			#"P -> lw_inv M D G L X s h tr m w"
			(fresh
				(let*
					((kk '(Lsyl lwI_cK hc)) (hc2 '(Lsyl hc anl))
						(tab (lwI-ap 'lw_tableAt 'hi '(Lsyl lwI_cQ hc) 'hT 'hV 'hF))
						(mv
							(lwI-ap 'lw_movAt '(Lsyl lwI_cWok hc) `(Lsyl anl ,kk) `(Lsyl anr ,kk)
								`(mpbird (Lsyl lwI_destCong (Lsyl anll ,tab)) hd) '(Lsyl lwI_cPK hc)
								'(Lsyl lwI_cState hc) '(Lsyl lwI_cC hc) '(Lsyl lwI_cEdge hc))))
					`(!! quote_use2 p2 r2 ,mv
						(lwI_invI
							(iand
								(iand (iand (Lsyl anll anr) (mEqTrd (Lsyl lwI_cM ,hc2) (mEqTrd ,(lwI-ap 'lw_idxSucc `(Lsyl lwI_cJ ,hc2) `(Lsyl lwI_cQ ,hc2)) (Lsyl Taddeq2 (Lsyl Teqcom (Lsyl mSuccBridge (Lsyl hq anl))))))) (iand (Lsyl hs anl) (mEqTrd (Lsyl anlr anr) (Lsyl lwI_ripCong (Lsyl Teqcom (Lsyl lwI_cM ,hc2))))))
								(iand (iand (Lsyl anrr anr) (Lmpd (Lsyl anrl anr) (Lsyl hr anl))) (iand (Lsyl lwI_cRest ,hc2) (Lsyl lwI_cSrc ,hc2)))))))))
		(define (lwI-path ps e) (if (null? ps) e (list 'Lsyl (car ps) (lwI-path (cdr ps) e))))
		(define (lwI-movCase exit path sK natK2 ltK2 natT hV hF dest regsK)
			(mm1-lazy
				(let ((hc '(Lsyl anl anl)))
					(let ((W '(Lsyl anl (Lsyl anr anl))))
						(let ((qk '(Lsyl anr (Lsyl anr anl))))
							(let
								((q2E `(mEqTrd (Lsyl mSuccBridge anr) (mEqTrd (Lsyl Tsuceq ,qk) (La1i ,sK)))))
								(let ((hi `(Lsyl ,(if exit 'orr 'orl) (iand ,W ,(lwI-path path `(iand (iand ,qk (La1i mEqId)) (La1i (iani mEqId mEqId)))))))) (let ((hs (lwI-ap (if exit 'lwI_segE 'lwI_segW) W q2E `(La1i ,natK2) `(La1i ,ltK2)))) (let ((hr `(exp (mpbird (Lsyl lwI_regsCong (Lsyl ,q2E anl)) (Lmpd anr (Lmpd (Lsyl lwI_cRegs (Lsyl ,hc anl)) (Lsyl ,regsK (Lsyl ,qk anl)))))))) (fresh `(exp (!! opsUseSucc q2 (lwI_mov ,hc ,hi (La1i (quote_natIsSet ,natT)) ,hV ,hF ,dest anr ,hs ,hr)))))))))))))
		(define (lwI-offNat)
			(lwI-ap 'lwI_offNat '(Lsyl anl (Lsyl lwI_cOk (Lsyl anl anl)))
				'(Lsyl anl (Lsyl anl (Lsyl anr anl))) '(Lsyl anr (Lsyl anl (Lsyl anr anl)))
				'(Lsyl lwI_cRest (Lsyl anl anl))))
		(theorem F lwI_w0 ((M D G L X class) (s h tr n m c w set) (bound j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> (pNat j /\ paLT j (lw_len L)) /\ q = mz -> lw_inv M D G L X s h tr m w"
			(mm1-proof
				(lwI-movCase #false '(orl orl orl) 'lw_s0 'lwI_nat1 'lwI_lt1_5 'lwI_nat184
					'(La1i (quote_natIsSet lwI_nat1)) '(La1i quote_zeroIsSet)
					'(Lsyl orl (Lsyl orl (La1i (iani mEqId mEqId)))) 'lwI_regs0)))
		(theorem F lwI_w1 ((M D G L X class) (s h tr n m c w set) (bound j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> (pNat j /\ paLT j (lw_len L)) /\ q = u1 -> lw_inv M D G L X s h tr m w"
			(mm1-proof
				(lwI-movCase #false '(orl orl orr) 'lw_s1 'lwI_nat2 'lwI_lt2_5 'lwI_nat191
					'(La1i (quote_natIsSet lwI_nat1)) '(La1i quote_zeroIsSet)
					'(Lsyl orl (Lsyl orr (La1i (iani mEqId mEqId)))) 'lwI_regs1)))
		(theorem F lwI_w2 ((M D G L X class) (s h tr n m c w set) (bound j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> (pNat j /\ paLT j (lw_len L)) /\ q = u2 -> lw_inv M D G L X s h tr m w"
			(mm1-proof
				(lwI-movCase #false '(orl orr orl) 'lw_s2 'lwI_nat3 'lwI_lt3_5 'lwI_nat190
					`(Lsyl quote_natIsSet (Lsyl anl ,(lwI-offNat))) '(La1i (quote_natIsSet lwI_nat1))
					'(Lsyl orr (Lsyl orl (La1i (iani mEqId mEqId)))) 'lwI_regs2)))
		(theorem F lwI_w3 ((M D G L X class) (s h tr n m c w set) (bound j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> (pNat j /\ paLT j (lw_len L)) /\ q = Tb1 u1 -> lw_inv M D G L X s h tr m w"
			(mm1-proof
				(lwI-movCase #false '(orl orr orr) 'lw_s3 'lwI_nat4 'lwI_lt4_5 'lwI_nat186
					`(Lsyl quote_natIsSet (Lsyl anr ,(lwI-offNat))) '(La1i quote_zeroIsSet)
					'(Lsyl orr (Lsyl orr (La1i (iani mEqId mEqId)))) 'lwI_regs3)))
		(theorem F lwI_e0 ((M D G L X class) (s h tr n m c w set) (bound j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> j = lw_len L /\ q = mz -> lw_inv M D G L X s h tr m w"
			(mm1-proof
				(lwI-movCase #true '(orl orl) 'lw_s0 'lwI_nat1 'lwI_lt1_3 'lwI_nat184
					'(La1i (quote_natIsSet lwI_nat60)) '(La1i quote_zeroIsSet)
					'(Lsyl orl (Lsyl orl (La1i (iani mEqId mEqId)))) 'lwI_regs0)))
		(theorem F lwI_e1 ((M D G L X class) (s h tr n m c w set) (bound j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> j = lw_len L /\ q = u1 -> lw_inv M D G L X s h tr m w"
			(mm1-proof
				(lwI-movCase #true '(orl orr) 'lw_s1 'lwI_nat2 'lwI_lt2_3 'lwI_nat191
					'(!! opsUse b (Lsyl lw_bitVal (Lsyl anl (Lsyl lwI_cOk (Lsyl anl anl))))
						(Lsyl lwI_isSetEq (Lsyl Teqcom (Lsyl anr anr)))) '(La1i quote_zeroIsSet)
					'(Lsyl orl (Lsyl orr (La1i (iani mEqId mEqId)))) 'lwI_regs1)))
		(define (lwI-anl k) (if (= k 0) 'Lid (if (= k 1) 'anl (list 'Lsyl 'anl (lwI-anl (- k 1))))))
		(define (lwI-pj k) (if (= k 0) 'anr (list 'Lsyl 'anr (lwI-anl k))))
		(define (lwI-at k e) (if (= k 0) e (list 'Lsyl e (lwI-anl k))))
		(theorem F lwI_use7
			((bound x y z u v w p set) (G Q wff) (P (wff x y z u v w p))
				(n #"G -> E. x E. y E. z E. u E. v E. w E. p P") (h #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ !! eex u @ !! eex v @ !! eex w @ !! eex p @
				Lcom12 @ exp h))
		(theorem F lwI_idxEq ((J Q K R class)) #"J = K -> Q = R -> lw_idx J Q = lw_idx K R"
			'(exp @ Taddeqd (Lsyl Tmuleq1 anl) anr))
		(theorem F lwI_respCongN ((B N K R D class))
			#"N = K -> (sys_response B N R D <-> sys_response B K R D)"
			'(aneqd (aneqd quote_seqLen quote_fitsCong)
				(oreq1d @ aneq1d @ aneq2d @ bitrd (oreq1d Teqeq2) (oreq2d ordLtCongR))))
		(theorem F lwI_spanLen ((D class) (a n set))
			#"quote_span D a n -> (pAdd a n = x_len D \/ paLT (pAdd a n) (x_len D)) /\ sys_fits n"
			(fresh
				(let* ((lenE '(Lsyl x_seqLength anll)))
					`(iand
						(Lsyl
							(!! eex k
								(mpbird (bitrd (oreq1d (Lsyl Teqeq2 ,lenE)) (oreq2d (Lsyl ordLtCongR ,lenE))) anr))
							anl) anr))))
		# Register values at the `syscall` of write segment `J`
		(theorem F lwI_regVals ((G L X J Q R class) (a n set))
			#"pNat J /\ paLT J (lw_len L) -> Q = u4 -> lw_regs G L X J Q R -> lw_offset G L J = a -> lw_count G L J = n -> pNat a -> pNat n -> (x_reg R x_rax = u1 /\ x_reg R x_rdi = u1) /\ (x_reg R x_rsi = pAdd a (lw_rip G L X (lw_N L)) /\ x_reg R x_rdx = n)"
			(fresh
				(let*
					((W (lwI-anl 6)) (qk (lwI-pj 5)) (rg (lwI-pj 4)) (offE (lwI-pj 3)) (cntE (lwI-pj 2))
						(pa (lwI-pj 1))
						(ins
							(lambda (path)
								`(Lsyl orl (iand ,W ,(lwI-path path '(La1i (iani (iani mEqId mEqId) (iani mEqId mEqId))))))))
						(lt (lambda (pf) `(mpbird (Lsyl ordLtCongR ,qk) (La1i ,pf)))))
					`(exp
						(exp
							(exp
								(exp (exp (exp (iand (iand (mEqTrd (Lmpd ,(lt 'lwI_lt0_4) (Lsyl anll ,rg)) ,(lwI-ap 'lw_immFlat (ins '(orl orl orl)) '(La1i pZeroNat) '(La1i (quote_natIsSet lwI_nat184)) '(La1i lwI_nat1))) (mEqTrd (Lmpd ,(lt 'lwI_lt1_4) (Lsyl anlr ,rg)) ,(lwI-ap 'lw_immFlat (ins '(orl orl orr)) '(La1i lwI_nat1) '(La1i (quote_natIsSet lwI_nat191)) '(La1i lwI_nat1)))) (iand (mEqTrd (Lmpd ,(lt 'lwI_lt2_4) (Lsyl anrl ,rg)) (mEqTrd ,(lwI-ap 'lw_immReloc (ins '(orl orr orl)) '(La1i lwI_nat2) '(La1i (quote_natIsSet lwI_nat190)) `(mpbird (Lsyl bNatCong ,offE) ,pa)) (Lsyl Taddeq1 ,offE))) (mEqTrd (Lmpd ,(lt 'lwI_lt3_4) (Lsyl anrr ,rg)) (mEqTrd ,(lwI-ap 'lw_immFlat (ins '(orl orr orr)) '(La1i lwI_nat3) '(La1i (quote_natIsSet lwI_nat186)) `(mpbird (Lsyl bNatCong ,cntE) anr)) ,cntE)))))))))))))
		# One source statement: a `quote_exec` of the accepted write `ws` whose host answer is `r`, `l`, `e`
		(theorem F lwI_exec ((M D G class) (s h d ws t t2 xo yo set) (bound a n r l e set))
			#"ws = quote_write1 M xo yo -> quote_isSet M -> d = D -> sys_mem s h d -> quote_val G xo quote_tyWord a -> quote_val G yo quote_tyWord n -> quote_span D a n -> sys_response (bytes_slice d a n) n r l -> sys_writeEvent c1 (bytes_slice d a n) r l e -> zOp e t2 t -> quote_exec quote_anyHost M G s h d ws t t2"
			(fresh
				(let* ((vx (lwI-pj 5)) (vy (lwI-pj 4)))
					`(exp
						(exp
							(exp
								(exp (exp (exp (exp (exp (exp (mpbird (Lsyl (quote_execAt anl anr (La1i quote_setIsSet) (La1i quote_setIsSet)) ,(lwI-anl 8)) (iand (La1i mEqId) (Lsyl (!! iex a) (iand ,vx (Lsyl (!! iex n) (iand ,vy (Lsyl (!! iex r) (Lsyl (!! iex l) (Lsyl (!! iex e) (iand (iand (iand (iand (iand (quote_request ,(lwI-pj 7) ,(lwI-pj 6) (Lsyl quote_valWord ,vx) (Lsyl quote_valWord ,vy) ,(lwI-pj 3)) ,(lwI-pj 2)) (La1i eqid)) ,(lwI-pj 1)) (La1i quote_anyIn)) anr))))))))))))))))))))))
		# The source fold takes the step of statement `j`
		(theorem F lwI_srcStep
			((M D G L class) (s h tr set) (bound j j2 l ls t t2 ws d set) (P (wff j j2 l ls t t2 ws))
				(hs #"P -> lw_src M D G L s h tr j l t") (hj #"P -> zSucc j j2") (hw #"P -> zOp ws ls l")
				(he #"P -> d = D -> quote_exec quote_anyHost M G s h d ws t t2"))
			#"P -> lw_src M D G L s h tr j2 ls t2"
			(fresh
				(let* ((B '(Lsyl anr anl)) (up '(Lsyl anl anl)))
					`(!! quote_use3 d z y hs
						(!! opsUse y2 (La1i orderedPairExists)
							(Lsyl (!! iex d)
								(Lsyl (!! iex z) (Lsyl (!! iex y2) (iand (Lsyl anl ,B) (iand (Lsyl (bi1i quote_pairOp) anr) ,(lwI-ap 'foldSucc `(Lsyl anrr ,B) `(Lsyl hj ,up) (lwI-ap 'quote_stepI `(Lsyl (bi2i quote_pairOp) (Lsyl anrl ,B)) 'anr `(Lsyl hw ,up) `(Lmpd (Lsyl anll ,B) (Lsyl he ,up))))))))))))))
		# The write `syscall` keeps the invariant: the source takes the matching statement step
		(theorem F lwI_w4 ((M D G L X class) (s h tr n m c w set) (bound j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> (pNat j /\ paLT j (lw_len L)) /\ q = u4 -> lw_inv M D G L X s h tr m w"
			(fresh
				(let*
					((c0 (lwI-anl 4)) (S (lwI-pj 3)) (Y (lwI-pj 2)) (sj (lwI-pj 1)) (ze 'anr)
						(hc `(Lsyl anl ,c0)) (W `(Lsyl anl (Lsyl anr ,c0))) (qk `(Lsyl anr (Lsyl anr ,c0)))
						(hc1 'anl) (W1 '(Lsyl anl anr)) (kk1 `(Lsyl lwI_cK ,hc1))
						(acc1 `(Lsyl anl (Lsyl lwI_cOk ,hc1)))
						(stmt
							(lwI-ap 'lw_stmtAt acc1 `(Lsyl lit_fin (Lsyl anl ,W1)) `(Lsyl anr ,W1)
								`(Lsyl lwI_cRest ,hc1))) (hc2 `(Lsyl ,hc1 anl)) (kk2 `(Lsyl lwI_cK ,hc2))
						(tab
							(lwI-ap 'lw_tableAt
								'(Lsyl orl (iand (Lsyl anl (Lsyl anr anl)) (Lsyl orr (iand (iand (Lsyl anr (Lsyl anr anl)) (La1i mEqId)) (La1i (iani mEqId mEqId))))))
								`(Lsyl lwI_cQ ,hc2) '(La1i (quote_natIsSet lwI_nat5)) '(La1i quote_zeroIsSet)
								'(La1i quote_zeroIsSet)))
						(sys
							(lwI-ap 'lw_sysAt `(Lsyl lwI_cWok ,hc2) `(Lsyl anl ,kk2) `(Lsyl anr ,kk2)
								`(Lsyl anll ,tab) `(Lsyl lwI_cPK ,hc2) `(Lsyl lwI_cState ,hc2)
								`(Lsyl lwI_cC ,hc2) `(Lsyl lwI_cEdge ,hc2))) (offE `(Lsyl anlr (Lsyl anr ,S)))
						(cntE `(Lsyl anr (Lsyl anr ,S))) (span `(Lsyl anll (Lsyl anr ,S)))
						(vx `(Lsyl anl (Lsyl anlr ,S))) (vy `(Lsyl anr (Lsyl anlr ,S)))
						(pva `(Lsyl anl (Lsyl anl ,vx))) (pvn `(Lsyl anl (Lsyl anl ,vy)))
						(emit `(Lsyl anrl (Lsyl anl ,Y))) (wst `(Lsyl anl ,emit))
						(req `(Lsyl anr (Lsyl anll ,wst)))
						(vals (lwI-ap 'lwI_regVals W qk `(Lsyl lwI_cRegs ,hc) offE cntE pva pvn))
						(bD
							(lwI-ap 'lw_requestData `(Lsyl lwI_cWok ,hc) pva pvn
								`(Lsyl anl (Lsyl lwI_spanLen ,span)) `(Lsyl anrl ,vals) `(Lsyl anrr ,vals) req))
						(j2E `(Lsyl mSuccBridge ,sj)) (e0E `(Lsyl mZeroBridge ,ze)) (k5 (lwI-anl 2))
						(dD 'anlr) (bE `(mEqTrd (Lsyl ,bD ,k5) (Lsyl quote_sliceCong (Lsyl Teqcom ,dD))))
						(he
							`(exp
								(!! opsUse dw (Lsyl lwI_cWorld (Lsyl ,hc anl)) ,(lwI-ap 'lwI_exec `(Lsyl anlr (Lsyl anl ,(lwI-at 2 S))) `(Lsyl ,(lwI-anl 4) (Lsyl anl (Lsyl lwI_cOk (Lsyl ,hc ,k5)))) dD `(mpbird (Lsyl sys_memCong (Lsyl (bi1i mSetEq) (mEqTrd ,dD (Lsyl Teqcom (Lsyl anl anr))))) (Lsyl anr anr)) (lwI-at 2 vx) (lwI-at 2 vy) (lwI-at 2 span) `(mpbid (Lsyl lwI_respCongN (Lsyl anrr (Lsyl ,vals ,k5))) (mpbid (Lsyl quote_respCong ,bE) (Lsyl anlr (Lsyl ,wst ,k5)))) `(mpbid (Lsyl raw_eventCong ,bE) (Lsyl anr (Lsyl ,emit ,k5))) `(Lsyl anrr (Lsyl anl (Lsyl ,Y ,k5))))))))
					`(exp
						(!! quote_use6 ws ls xo yo va vn ,stmt
							(!! lwI_use7 p2 r2 t2 b z dd e ,sys
								(!! opsUseSucc j2 (!! opsUseZero e0 (lwI_invI (iand (iand (iand (Lsyl anll (Lsyl anl ,Y)) (mEqTrd (Lsyl lwI_cM ,hc) (mEqTrd (Lsyl Tsuceq (Lsyl Taddeq2 ,qk)) (mEqTrd ,(lwI-ap 'lw_idxWrap `(Lsyl anl ,W)) (sylc lwI_idxEq (Lsyl Teqcom ,j2E) (Lsyl Teqcom ,e0E)))))) (iand (mpbird (sylc lwI_segCong ,j2E ,e0E) (Lmpd ,(lwI-ap 'ordSuccBound `(Lsyl anl ,W) `(Lsyl anr ,W)) (eord (exp ,(lwI-ap 'lwI_segE 'anr '(La1i mEqId) '(La1i pZeroNat) '(La1i lwI_lt0_3))) (exp ,(lwI-ap 'lwI_segW `(iand (Lsyl pSuccNat (Lsyl anl (Lsyl ,W anl))) anr) '(La1i mEqId) '(La1i pZeroNat) '(La1i lwI_lt0_5)))))) (mEqTrd (Lsyl anlr (Lsyl anl ,Y)) (Lsyl lwI_ripCong (Lsyl Teqcom (Lsyl lwI_cM ,hc)))))) (iand (iand (Lsyl anr ,Y) (mpbird (Lsyl lwI_regsCong ,e0E) (La1i lwI_regsZero))) (iand ,(lwI-ap 'lw_restStep `(Lsyl lwI_cRest ,hc) sj `(Lsyl anll (Lsyl anl ,S))) (lwI_srcStep (Lsyl lwI_cSrc ,hc) ,sj (Lsyl anll (Lsyl anl ,S)) ,he)))))))))))))
		# No step leaves the exit `syscall`: a write needs `rax = 1`, but `rax` holds the exit number
		(theorem F lwI_e2 ((M D G L X class) (s h tr n m c w set) (bound j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> j = lw_len L /\ q = u2 -> lw_inv M D G L X s h tr m w"
			(fresh
				(let*
					((hc 'anl) (JE '(Lsyl anl anr)) (qk '(Lsyl anr anr)) (kk `(Lsyl lwI_cK ,hc))
						(tab
							(lwI-ap 'lw_tableAt
								`(Lsyl orr (iand ,JE (Lsyl orr (iand (iand ,qk (La1i mEqId)) (La1i (iani mEqId mEqId))))))
								`(Lsyl lwI_cQ ,hc) '(La1i (quote_natIsSet lwI_nat5)) '(La1i quote_zeroIsSet)
								'(La1i quote_zeroIsSet)))
						(sys
							(lwI-ap 'lw_sysAt `(Lsyl lwI_cWok ,hc) `(Lsyl anl ,kk) `(Lsyl anr ,kk)
								`(Lsyl anll ,tab) `(Lsyl lwI_cPK ,hc) `(Lsyl lwI_cState ,hc)
								`(Lsyl lwI_cC ,hc) `(Lsyl lwI_cEdge ,hc))) (hc1 `(Lsyl ,hc anl))
						(JE1 `(Lsyl ,JE anl)) (qk1 `(Lsyl ,qk anl))
						(rax
							`(Lmpd (mpbird (Lsyl ordLtCongR ,qk1) (La1i lwI_lt0_2))
								(Lsyl anll (Lsyl lwI_cRegs ,hc1))))
						(flat
							(lwI-ap 'lw_immFlat
								`(Lsyl orr (iand ,JE1 (Lsyl orl (Lsyl orl (La1i (iani (iani mEqId mEqId) (iani mEqId mEqId)))))))
								'(La1i pZeroNat) '(La1i (quote_natIsSet lwI_nat184)) '(La1i lwI_nat60)))
						(raxU
							'(Lsyl anl
								(Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anrl (Lsyl anl anr))))))))))
					`(exp
						(!! lwI_use7 p2 r2 t2 b z dd e ,sys
							(Lsyl (ax_mp lwI_neExit absurd)
								(mEqTrd (Lsyl Teqcom ,flat) (mEqTrd (Lsyl Teqcom ,rax) ,raxU))))))))
		(theorem F lwI_aC ((M D G L X class) (s h tr n c j q p r t l set))
			#"lwI_at M D G L X s h tr n c j q p r t l -> c = quote_pair p (quote_pair r t)"
			'(Lsyl anll anl))
		(theorem F lwI_aN ((M D G L X class) (s h tr n c j q p r t l set))
			#"lwI_at M D G L X s h tr n c j q p r t l -> n = lw_idx j q"
			'(Lsyl anlr anl))
		(theorem F lwI_aSeg ((M D G L X class) (s h tr n c j q p r t l set))
			#"lwI_at M D G L X s h tr n c j q p r t l -> lw_seg L j q"
			'(Lsyl anrl anl))
		(theorem F lwI_aState ((M D G L X class) (s h tr n c j q p r t l set))
			#"lwI_at M D G L X s h tr n c j q p r t l -> x_state (lw_image D G L X) p r"
			'(Lsyl anll anr))
		(theorem F lwI_aRegs ((M D G L X class) (s h tr n c j q p r t l set))
			#"lwI_at M D G L X s h tr n c j q p r t l -> lw_regs G L X j q r"
			'(Lsyl anlr anr))
		(theorem F lwI_aRest ((M D G L X class) (s h tr n c j q p r t l set))
			#"lwI_at M D G L X s h tr n c j q p r t l -> lw_rest L j l"
			'(Lsyl anrl anr))
		(theorem F lwI_aSrc ((M D G L X class) (s h tr n c j q p r t l set))
			#"lwI_at M D G L X s h tr n c j q p r t l -> lw_src M D G L s h tr j l t"
			'(Lsyl anrr anr))
		(theorem F lwI_aK ((M D G L X class) (s h tr n c j q p r t l set))
			#"lwI_at M D G L X s h tr n c j q p r t l -> pNat (lw_idx j q) /\ paLT (lw_idx j q) (lw_N L)"
			'(Lsyl lw_segBound lwI_aSeg))
		(theorem F lwI_aJ ((M D G L X class) (s h tr n c j q p r t l set))
			#"lwI_at M D G L X s h tr n c j q p r t l -> pNat j"
			'(Lsyl lwI_segJ lwI_aSeg))
		(theorem F lwI_aQ ((M D G L X class) (s h tr n c j q p r t l set))
			#"lwI_at M D G L X s h tr n c j q p r t l -> pNat q"
			'(Lsyl lwI_segQ lwI_aSeg))
		(theorem F lwI_aPK ((M D G L X class) (s h tr n c j q p r t l set))
			#"lwI_at M D G L X s h tr n c j q p r t l -> p = wr_rip (lw_T G L X) (lw_idx j q)"
			'(mEqTrd (Lsyl anrr anl) (Lsyl lwI_ripCong lwI_aN)))
		(theorem F lwI_cfgInj ((p r t q s u set))
			#"quote_pair p (quote_pair r t) = quote_pair q (quote_pair s u) -> (p = q /\ r = s) /\ t = u"
			(fresh
				(let*
					((ps '(ax_mp quote_setIsSet (ax_mp quote_setIsSet quote_pairIsSet)))
						(inj
							(lwI-ap 'quote_pairInjC '(La1i quote_setIsSet) `(La1i ,ps) '(La1i quote_setIsSet)
								`(La1i ,ps) 'Lid)) (inner `(Lsyl quote_pairInj (Lsyl anr ,inj))))
					`(iand (iand (Lsyl anl ,inj) (Lsyl (bi2i mSetEq) (Lsyl anl ,inner)))
						(Lsyl (bi2i mSetEq) (Lsyl anr ,inner))))))
		(theorem F lwI_regsCongR ((G L X J Q R S class))
			#"R = S -> (lw_regs G L X J Q R <-> lw_regs G L X J Q S)"
			(fresh (let* ((e '(imeq2d (Lsyl Teqeq1 lwI_atCongM)))) `(aneqd (aneqd ,e ,e) (aneqd ,e ,e)))))
		(theorem F lwI_valCongV ((G X T class) (v w set))
			#"v = w -> (quote_val G X T v <-> quote_val G X T w)"
			(fresh
				'(aneqd (sylc quote_typedCong (La1i mEqId) Lid) @ bitrd
					(oreq1d @ Lsyl Teqeq2 @ sylc quote_pairEq (La1i mEqId) Lid)
					(oreq2d @ !! exeqd i @ aneq2d @ Lsyl quote_inCong @ sylc quote_pairEq (La1i mEqId) @ sylc
						quote_pairEq (La1i mEqId) Lid))))
		(theorem F lwI_upairCong ((a b u set)) #"a =s b -> (upair a a u <-> upair b b u)"
			(fresh '(!! aleqd z @ bieq2d @ bitrd (oreq1d eqeq2) (oreq2d eqeq2))))
		(theorem F lwI_yXCong ((o r w set)) #"r =s w -> (yX o r <-> yX o w)"
			(fresh '(!! exeqd v @ aneq2d @ !! exeqd t @ aneq1d lwI_upairCong)))
		(theorem F lwI_exitCong ((o r w set)) #"r =s w -> (yExit word_V o r <-> yExit word_V o w)"
			'(bitrd (oreq1d @ bitrd (oreq1d @ aneqd wNumCong lwI_yXCong) (oreq2d @ aneqd wNumCong lwI_yXCong))
				(oreq2d @ aneq1d @ aneqd (noteqd wNumCong) (noteqd wNumCong))))
		(theorem F lwI_bitOr ((M D G L X class))
			#"quote_accepted M D G L X -> (lw_bit G X = mz \/ lw_bit G X = u1) /\ pNat (lw_bit G X)"
			(fresh
				(let* ((lbE '(Lsyl anr anr)) (ty '(Lsyl anl (Lsyl anl anr))))
					`(!! opsUse b lw_bitVal
						(iand
							(mpbird (bitrd (oreq1d (Lsyl Teqeq1 ,lbE)) (oreq2d (Lsyl Teqeq1 ,lbE)))
								(Lmpd (Lsyl anr ,ty) (eord (exp (Lsyl anr anr)) (exp (Lsyl (ax_mp quote_bitNe absurd) (Lsyl anl anr))))))
							(mpbird (Lsyl bNatCong ,lbE) (Lsyl anl ,ty)))))))
		(define (lwI-tag exit path natT hV hF)
			(mm1-lazy
				(let ((W '(Lsyl anl anr)))
					(let ((qk '(Lsyl anr anr)))
						(fresh
							`(exp
								(exp (Lsyl anll ,(lwI-ap 'lw_tableAt `(Lsyl ,(if exit 'orr 'orl) (iand ,W ,(lwI-path path `(iand (iand ,qk (La1i mEqId)) (La1i (iani mEqId mEqId)))))) '(Lsyl lwI_aQ anlr) `(La1i (quote_natIsSet ,natT)) hV hF)))))))))
		(define (lwI-tOff)
			(lwI-ap 'lwI_offNat '(Lsyl anl anll) '(Lsyl anl (Lsyl anl anr)) '(Lsyl anr (Lsyl anl anr))
				'(Lsyl lwI_aRest anlr)))
		(theorem F lwI_tW0 ((M D G L X class) (s h tr n c j q p r t l set))
			#"lw_ok M D G L X -> lwI_at M D G L X s h tr n c j q p r t l -> (pNat j /\ paLT j (lw_len L)) /\ q = mz -> x_at (lw_T G L X) (lw_idx j q) = x_movRax"
			(mm1-proof
				(lwI-tag #false '(orl orl orl) 'lwI_nat184 '(La1i (quote_natIsSet lwI_nat1))
					'(La1i quote_zeroIsSet))))
		(theorem F lwI_tW1 ((M D G L X class) (s h tr n c j q p r t l set))
			#"lw_ok M D G L X -> lwI_at M D G L X s h tr n c j q p r t l -> (pNat j /\ paLT j (lw_len L)) /\ q = u1 -> x_at (lw_T G L X) (lw_idx j q) = x_movRdi"
			(mm1-proof
				(lwI-tag #false '(orl orl orr) 'lwI_nat191 '(La1i (quote_natIsSet lwI_nat1))
					'(La1i quote_zeroIsSet))))
		(theorem F lwI_tW2 ((M D G L X class) (s h tr n c j q p r t l set))
			#"lw_ok M D G L X -> lwI_at M D G L X s h tr n c j q p r t l -> (pNat j /\ paLT j (lw_len L)) /\ q = u2 -> x_at (lw_T G L X) (lw_idx j q) = x_movRsi"
			(mm1-proof
				(lwI-tag #false '(orl orr orl) 'lwI_nat190 `(Lsyl quote_natIsSet (Lsyl anl ,(lwI-tOff)))
					'(La1i (quote_natIsSet lwI_nat1)))))
		(theorem F lwI_tW3 ((M D G L X class) (s h tr n c j q p r t l set))
			#"lw_ok M D G L X -> lwI_at M D G L X s h tr n c j q p r t l -> (pNat j /\ paLT j (lw_len L)) /\ q = Tb1 u1 -> x_at (lw_T G L X) (lw_idx j q) = x_movRdx"
			(mm1-proof
				(lwI-tag #false '(orl orr orr) 'lwI_nat186 `(Lsyl quote_natIsSet (Lsyl anr ,(lwI-tOff)))
					'(La1i quote_zeroIsSet))))
		(theorem F lwI_tW4 ((M D G L X class) (s h tr n c j q p r t l set))
			#"lw_ok M D G L X -> lwI_at M D G L X s h tr n c j q p r t l -> (pNat j /\ paLT j (lw_len L)) /\ q = u4 -> x_at (lw_T G L X) (lw_idx j q) = x_syscall"
			(mm1-proof (lwI-tag #false '(orr) 'lwI_nat5 '(La1i quote_zeroIsSet) '(La1i quote_zeroIsSet))))
		(theorem F lwI_tE0 ((M D G L X class) (s h tr n c j q p r t l set))
			#"lw_ok M D G L X -> lwI_at M D G L X s h tr n c j q p r t l -> j = lw_len L /\ q = mz -> x_at (lw_T G L X) (lw_idx j q) = x_movRax"
			(mm1-proof
				(lwI-tag #true '(orl orl) 'lwI_nat184 '(La1i (quote_natIsSet lwI_nat60))
					'(La1i quote_zeroIsSet))))
		(theorem F lwI_tE1 ((M D G L X class) (s h tr n c j q p r t l set))
			#"lw_ok M D G L X -> lwI_at M D G L X s h tr n c j q p r t l -> j = lw_len L /\ q = u1 -> x_at (lw_T G L X) (lw_idx j q) = x_movRdi"
			(mm1-proof
				(lwI-tag #true '(orl orr) 'lwI_nat191
					'(!! opsUse b (Lsyl lw_bitVal (Lsyl anl anll))
						(Lsyl lwI_isSetEq (Lsyl Teqcom (Lsyl anr anr)))) '(La1i quote_zeroIsSet))))
		(theorem F lwI_tE2 ((M D G L X class) (s h tr n c j q p r t l set))
			#"lw_ok M D G L X -> lwI_at M D G L X s h tr n c j q p r t l -> j = lw_len L /\ q = u2 -> x_at (lw_T G L X) (lw_idx j q) = x_syscall"
			(mm1-proof (lwI-tag #true '(orr) 'lwI_nat5 '(La1i quote_zeroIsSet) '(La1i quote_zeroIsSet))))
		(define (lwI-split f) (define seg '(Lsyl lwI_aSeg anlr))
			`(Lmpd ,seg
				(eord
					(exp
						(Lmpd ,(lwI-ap 'lw_lt5 '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr)))
							(eord
								(eord (eord (exp ,(f #false 0)) (exp ,(f #false 1))) (eord (exp ,(f #false 2)) (exp ,(f #false 3))))
								(exp ,(f #false 4)))))
					(exp
						(Lmpd ,(lwI-ap 'lw_lt3 '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr)))
							(eord (eord (exp ,(f #true 0)) (exp ,(f #true 1))) (exp ,(f #true 2))))))))
		(define (lwI-split%m f)
			(mm1-lazy
				(let ((seg '(Lsyl lwI_aSeg anlr)))
					(tac-bind (mm1-call f #false 0)
						(lambda (%u1)
							(tac-bind (mm1-call f #false 1)
								(lambda (%u2) (tac-bind (mm1-call f #false 2) (lambda (%u3) (tac-bind (mm1-call f #false 3) (lambda (%u4) (tac-bind (mm1-call f #false 4) (lambda (%u5) (tac-bind (mm1-call f #true 0) (lambda (%u6) (tac-bind (mm1-call f #true 1) (lambda (%u7) (tac-bind (mm1-call f #true 2) (lambda (%u8) (tac-return `(Lmpd ,seg (eord (exp (Lmpd ,(lwI-ap 'lw_lt5 '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr))) (eord (eord (eord (exp ,%u1) (exp ,%u2)) (eord (exp ,%u3) (exp ,%u4))) (exp ,%u5)))) (exp (Lmpd ,(lwI-ap 'lw_lt3 '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr))) (eord (eord (exp ,%u6) (exp ,%u7)) (exp ,%u8))))))))))))))))))))))))))
		(define (lwI-up e) (lwI-at 2 e))
		(define lwI-cond '(iand (Lsyl anl (Lsyl anr anl)) anr))
		(define (lwI-tagOf exit k) (string->symbol (string-append "lwI_t" (if exit "E" "W") (mm1-string k))))
		(define (lwI-nth k l) (if (= k 0) (car l) (lwI-nth (- k 1) (cdr l))))
		# The only `syscall` positions are the write `syscall` and the exit `syscall`
		(theorem F lwI_tagSys ((M D G L X class) (s h tr n c j q p r t l set))
			#"lw_ok M D G L X -> lwI_at M D G L X s h tr n c j q p r t l -> wr_sys (lw_T G L X) (lw_idx j q) -> j = lw_len L /\ q = u2 \/ (pNat j /\ paLT j (lw_len L)) /\ q = u4"
			(fresh
				`(exp @ exp
					,(lwI-split
						(lambda (exit k)
							(if (if exit (= k 2) #false) `(Lsyl orl ,lwI-cond)
								(if (if exit #false (= k 4)) `(Lsyl orr ,lwI-cond) `(Lsyl (ax_mp ,(lwI-nth k (if exit '(lwI_neRax lwI_neRdi) '(lwI_neRax lwI_neRdi lwI_neRsi lwI_neRdx))) absurd) (mEqTrd (Lsyl Teqcom ,(lwI-ap (lwI-tagOf exit k) (lwI-up 'anll) (lwI-up 'anlr) lwI-cond)) ,(lwI-up 'anr))))))))))
		(theorem F lwI_run
			((M D G L X class) (s h tr o set) (bound d b l u v z n set) (P (wff d b l u v z n))
				(hd #"P -> d = D") (hm #"P -> sys_mem s h d") (hv #"P -> quote_val G X quote_tyBit b")
				(hl #"P -> l = L") (hu #"P -> zOp l tr u") (hn #"P -> finiteNat n")
				(hf #"P -> foldVal u (quote_runStep quote_anyHost M G s h d) n v") (hz #"P -> zOp z z v")
				(he #"P -> zEmpty z") (hy #"P -> yExit word_V o b"))
			#"P -> quote_run quote_anyHost M D G L X s h tr o"
			'(Lsyl (!! iex d) @ Lsyl (!! iex b) @ Lsyl (!! iex l) @ iand (iand (iand (iand hd hm) hv) hl) @
				Lsyl (!! iex u) @ Lsyl (!! iex v) @ Lsyl (!! iex z) @ iand
				(iand (iand hu @ Lsyl (!! iex n) @ iand hn hf) hz) (iand he hy)))
		# The exit `syscall` of an invariant configuration ends a source run with the same trace and bit
		(theorem F lwI_exitReal ((M D G L X class) (s h tr n c q s2 t bit set) (bound j k p r u l o set))
			#"lw_ok M D G L X -> quote_world D s h -> lwI_at M D G L X s h tr n c j k p r u l -> c = quote_pair q (quote_pair s2 t) -> zEmpty t -> x_exitStep (lw_image D G L X) q s2 bit -> j = lw_len L /\ k = u2 -> quote_val G X quote_tyBit bit /\ E. o (quote_run quote_anyHost M D G L X s h tr o /\ yExit word_V o bit)"
			(fresh
				(let*
					((ok0 (lwI-anl 6)) (wd0 (lwI-pj 5)) (at0 (lwI-pj 4)) (cE0 (lwI-pj 3)) (te0 (lwI-pj 2))
						(ex0 (lwI-pj 1)) (acc0 `(Lsyl anl ,ok0)) (JE0 '(Lsyl anl anr)) (kk0 '(Lsyl anr anr))
						(cfg0 `(Lsyl lwI_cfgInj (mEqTrd (Lsyl Teqcom (Lsyl lwI_aC ,at0)) ,cE0)))
						(rs0 `(Lsyl anlr ,cfg0)) (tt0 `(Lsyl anr ,cfg0))
						(rdiR
							`(Lmpd (mpbird (Lsyl ordLtCongR ,kk0) (La1i lwI_lt1_2))
								(Lsyl anlr (Lsyl lwI_aRegs ,at0))))
						(flat1
							(lwI-ap 'lw_immFlat
								`(Lsyl orr (iand ,JE0 (Lsyl orl (Lsyl orr (La1i (iani (iani mEqId mEqId) (iani mEqId mEqId)))))))
								'(La1i lwI_nat1) '(La1i (quote_natIsSet lwI_nat191))
								`(Lsyl anr (Lsyl lwI_bitOr ,acc0))))
						(lb0
							`(mEqTrd (Lsyl Teqcom ,flat1)
								(mEqTrd (Lsyl Teqcom ,rdiR) (mEqTrd (Lsyl lwI_atCongM ,rs0) (Lsyl anl (Lsyl anr ,ex0))))))
						(ue0 `(mpbird (Lsyl emptyEq (Lsyl (bi1i mSetEq) ,tt0)) ,te0))
						(lu0
							`(mEqTrd (Lsyl mZeroBridge ,(lwI-ap 'lw_restEnd acc0 JE0 `(Lsyl lwI_aRest ,at0)))
								(Lsyl Teqcom (Lsyl mZeroBridge ,ue0)))) (S (lwI-pj 3)) (Wd (lwI-pj 2))
						(La (lwI-pj 1)) (Bv 'anr)
						(bBit `(mEqTrd (Lsyl Teqcom (Lsyl anr ,Bv)) ,(lwI-at 4 lb0))) (S5 (lwI-pj 4))
						(Wd5 (lwI-pj 3)) (La5 (lwI-pj 2)) (Bv5 (lwI-pj 1)) (lLE5 `(Lsyl anll ,La5)))
					`(exp
						(exp
							(exp
								(exp (exp (exp (!! quote_use3 d0 z0 y0 (Lsyl lwI_aSrc ,at0) (!! opsUse dw ,(lwI-at 1 wd0) (!! quote_use2 lL vv (Lsyl anr (Lsyl anl (Lsyl anl ,(lwI-at 2 ok0)))) (!! opsUse b (Lsyl lw_bitVal (Lsyl anl ,(lwI-at 3 ok0))) (iand (mpbid (Lsyl lwI_valCongV ,bBit) (Lsyl anl ,Bv)) (Lmpd (La1i progress_exit) (!! eximd o (exp (iand (lwI_run (Lsyl anll ,S5) (mpbird (Lsyl sys_memCong (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anll ,S5) (Lsyl Teqcom (Lsyl anl ,Wd5))))) (Lsyl anr ,Wd5)) (Lsyl anl ,Bv5) ,lLE5 (Lsyl (bi2i quote_pairOp) (mEqTrd (Lsyl anlr ,S5) (sylc quote_pairEq (Lsyl Teqcom ,lLE5) (La1i mEqId)))) (Lsyl lit_fin (Lsyl lwI_aJ ,(lwI-at 5 at0))) (Lsyl anrr ,S5) (Lsyl (bi2i quote_pairOp) (mEqTrd (Lsyl anrl ,S5) (sylc quote_pairEq ,(lwI-at 5 lu0) (La1i mEqId)))) ,(lwI-at 5 ue0) anr) (mpbid (Lsyl lwI_exitCong (Lsyl (bi1i mSetEq) (Lsyl ,bBit anl))) anr)))))))))))))))))))
		(define lwI-wok '(Lsyl lw_wrOk anll))
		(define lwI-kk '(Lsyl lwI_aK anlr))
		(define lwI-cfg '(Lsyl lwI_cfgInj (mEqTrd (Lsyl Teqcom (Lsyl lwI_aC anlr)) anr)))
		(define lwI-pq `(mEqTrd (Lsyl Teqcom (Lsyl anll ,lwI-cfg)) (Lsyl lwI_aPK anlr)))
		(define lwI-st
			`(mpbid (sylc lwI_stateCong (Lsyl anll ,lwI-cfg) (Lsyl anlr ,lwI-cfg)) (Lsyl lwI_aState anlr)))
		(define lwI-rg `(mpbid (Lsyl lwI_regsCongR (Lsyl anlr ,lwI-cfg)) (Lsyl lwI_aRegs anlr)))
		(define lwI-ins4 '(La1i (iani (iani mEqId mEqId) (iani mEqId mEqId))))
		(define-values (lwI-liveCase lwI-liveW4 lwI-liveE2)
			(letrec
				((lwI-liveCase
						(lambda (exit k)
							(if (if exit #false (= k 4)) (lwI-liveW4)
								(if (if exit (= k 2) #false) (lwI-liveE2) `(Lsyl orl (Lsyl orr ,(lwI-ap 'lw_movLive (lwI-up lwI-wok) (lwI-up `(Lsyl anl ,lwI-kk)) (lwI-up `(Lsyl anr ,lwI-kk)) `(mpbird (Lsyl lwI_destCong ,(lwI-ap (lwI-tagOf exit k) (lwI-up 'anll) (lwI-up 'anlr) lwI-cond)) (La1i (ax_mp (ax_mp (iani mEqId mEqId) ,(if (= k 0) 'orl (if (= k 1) 'orr (if (= k 2) 'orl 'orr)))) ,(if (< k 2) 'orl 'orr)))) (lwI-up lwI-pq) (lwI-up lwI-st))))))))
					(lwI-liveW4
						(lambda () (define up (lambda (e) (lwI-at 3 e)))
							(define W '(Lsyl anl (Lsyl anr (Lsyl anl anl)))) (define qk '(Lsyl anr anl))
							(define S 'anr) (define span `(Lsyl anll (Lsyl anr ,S)))
							(define vx `(Lsyl anl (Lsyl anlr ,S))) (define vy `(Lsyl anr (Lsyl anlr ,S)))
							(define vals
								(lwI-ap 'lwI_regVals W qk (up lwI-rg) `(Lsyl anlr (Lsyl anr ,S)) `(Lsyl anr (Lsyl anr ,S)) `(Lsyl anl (Lsyl anl ,vx)) `(Lsyl anl (Lsyl anl ,vy))))
							`(!! quote_use6 ws ls xo yo va vn
								,(lwI-ap 'lw_stmtAt (lwI-up '(Lsyl anl anll)) '(Lsyl lit_fin (Lsyl anl (Lsyl anl (Lsyl anr anl)))) '(Lsyl anr (Lsyl anl (Lsyl anr anl))) (lwI-up '(Lsyl lwI_aRest anlr)))
								(Lsyl orr ,(lwI-ap 'lw_sysLive (up lwI-wok) (up `(Lsyl anl ,lwI-kk)) (up `(Lsyl anr ,lwI-kk)) (lwI-ap 'lwI_tW4 (up 'anll) (up 'anlr) `(iand ,W ,qk)) (up lwI-pq) (up lwI-st) (lwI-ap 'lw_requestOk (up lwI-wok) `(Lsyl anl (Lsyl anl ,vx)) `(Lsyl anl (Lsyl anl ,vy)) `(Lsyl anl (Lsyl lwI_spanLen ,span)) `(Lsyl anl ,vals) `(Lsyl anrl ,vals) `(Lsyl anrr ,vals)) `(mpbird (Lsyl quote_fitsCong (Lsyl anrr ,vals)) (Lsyl anr (Lsyl lwI_spanLen ,span))))))))
					(lwI-liveE2
						(lambda () (define JE '(Lsyl anl (Lsyl anr anl))) (define qk 'anr)
							(define bitP (lwI-up '(Lsyl lwI_bitOr (Lsyl anl anll))))
							`(Lsyl orl
								(Lsyl orl ,(lwI-ap 'lw_exitAt (lwI-up lwI-wok) (lwI-up `(Lsyl anl ,lwI-kk)) (lwI-up `(Lsyl anr ,lwI-kk)) (lwI-ap 'lwI_tE2 (lwI-up 'anll) (lwI-up 'anlr) lwI-cond) (lwI-up lwI-pq) `(mEqTrd (Lmpd (mpbird (Lsyl ordLtCongR ,qk) (La1i lwI_lt0_2)) (Lsyl anll ,(lwI-up lwI-rg))) ,(lwI-ap 'lw_immFlat `(Lsyl orr (iand ,JE (Lsyl orl (Lsyl orl ,lwI-ins4)))) '(La1i pZeroNat) '(La1i (quote_natIsSet lwI_nat184)) '(La1i lwI_nat60))) `(mEqTrd (Lmpd (mpbird (Lsyl ordLtCongR ,qk) (La1i lwI_lt1_2)) (Lsyl anlr ,(lwI-up lwI-rg))) ,(lwI-ap 'lw_immFlat `(Lsyl orr (iand ,JE (Lsyl orl (Lsyl orr ,lwI-ins4)))) '(La1i lwI_nat1) '(La1i (quote_natIsSet lwI_nat191)) `(Lsyl anr ,bitP))) `(Lsyl anl ,bitP)))))))
				(values lwI-liveCase lwI-liveW4 lwI-liveE2)))
		# Progress at an invariant configuration
		(theorem F lwI_liveAt ((M D G L X class) (s h tr n c q s2 t j k p r u l set))
			#"lw_ok M D G L X -> lwI_at M D G L X s h tr n c j k p r u l -> c = quote_pair q (quote_pair s2 t) -> ~ x_faultStep (lw_image D G L X) q /\ ((x_exitStep (lw_image D G L X) q s2 (lw_bit G X) \/ lw_movable (lw_image D G L X) q s2) \/ lw_writable (lw_image D G L X) q s2)"
			(fresh
				`(exp @ exp @ iand
					,(lwI-ap 'lw_noFault lwI-wok `(Lsyl anl ,lwI-kk) `(Lsyl anr ,lwI-kk) lwI-pq)
					,(lwI-split lwI-liveCase))))
		(theorem F lwI_seg00 ((L class)) #"lw_seg L mz mz"
			'(cases (Lmpd (La1i lwI_lt0_3) @ Lmpd (La1i pZeroNat) @ Lmpd (La1i mEqId) @ Lsyl lwI_segE Teqcom)
				(Lmpd (La1i lwI_lt0_5) @ Lmpd (La1i pZeroNat) @ Lmpd (La1i mEqId) @ Lsyl lwI_segW @ iand
					(La1i pZeroNat) (ax_mp lw_lenNat ordNonzero))))
		(theorem F lwI_idx00 () #"lw_idx mz mz = mz"
			'(ax_mp (Tmul01 lw_fiveNat) @ ax_mp (Tadd02 @ ax_mp lw_fiveNat @ ax_mp pZeroNat pMulNat) Teqtr))
		(theorem F lwI_invCong ((M D G L X class) (s h tr n n2 c c2 set))
			#"n =s n2 -> c =s c2 -> (lw_inv M D G L X s h tr n c <-> lw_inv M D G L X s h tr n2 c2)"
			(fresh
				(let* ((nE '(Lsyl (bi2i mSetEq) anl)) (cE '(Lsyl (bi2i mSetEq) anr)))
					`(exp
						(!! exeqd j
							(!! exeqd q
								(!! exeqd p (!! exeqd r (!! exeqd t (!! exeqd l (aneq1d (aneqd (aneqd (Lsyl Teqeq1 ,cE) (Lsyl Teqeq1 ,nE)) (aneq2d (Lsyl Teqeq2 (Lsyl lwI_ripCong ,nE)))))))))))))))
		(theorem F lwI_step ((M D G L X class) (s h tr n m c w set) (bound j q p r t l set))
			#"lwI_ctx M D G L X s h tr n m c w j q p r t l -> lw_inv M D G L X s h tr m w"
			(fresh
				(let* ((cs (lambda (thm) `(exp ,(lwI-ap thm 'anll '(iand (Lsyl anl (Lsyl anr anl)) anr))))))
					`(Lmpd lwI_cSeg
						(eord
							(exp
								(Lmpd ,(lwI-ap 'lw_lt5 '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr))) (eord (eord (eord ,(cs 'lwI_w0) ,(cs 'lwI_w1)) (eord ,(cs 'lwI_w2) ,(cs 'lwI_w3))) ,(cs 'lwI_w4))))
							(exp
								(Lmpd ,(lwI-ap 'lw_lt3 '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr))) (eord (eord ,(cs 'lwI_e0) ,(cs 'lwI_e1)) ,(cs 'lwI_e2)))))))))
		# Simulation invariant
		(theorem F lw_invStart ((M D G L X class) (s h p r tr e c set))
			#"lw_ok M D G L X -> quote_world D s h -> x_start (lw_image D G L X) p -> x_state (lw_image D G L X) p r -> zEmpty e -> c = quote_pair p (quote_pair r tr) -> lw_inv M D G L X s h tr e c"
			(fresh
				(let*
					((C (lwI-anl 9)) (z1 (lwI-pj 8)) (z2 (lwI-pj 7)) (pp (lwI-pj 6)) (rr (lwI-pj 5))
						(tt (lwI-pj 4)) (La (lwI-pj 3)) (Wd (lwI-pj 2)) (zo0 (lwI-pj 1)) (zo1 'anr)
						(cE `(Lsyl anr ,C)) (ze `(Lsyl ,(lwI-pj 1) ,C)) (st `(Lsyl ,(lwI-pj 2) ,C))
						(xs `(Lsyl ,(lwI-pj 3) ,C)) (pP `(Lsyl Teqcom (Lsyl (bi2i mSetEq) ,pp)))
						(rR `(Lsyl Teqcom (Lsyl (bi2i mSetEq) ,rr)))
						(tT `(Lsyl Teqcom (Lsyl (bi2i mSetEq) ,tt))) (lLE `(Lsyl anll ,La))
						(y0E `(mEqTrd (Lsyl (bi1i quote_pairOp) ,zo0) (sylc quote_pairEq ,lLE (La1i mEqId))))
						(y1E `(Lsyl (bi1i quote_pairOp) ,zo1))
						(y01
							`(Lsyl (bi1i mSetEq)
								(mEqTrd (Lsyl (bi1i quote_pairOp) ,zo0) (mEqTrd (sylc quote_pairEq (La1i mEqId) ,tT) (Lsyl Teqcom ,y1E))))))
					`(exp
						(exp
							(exp
								(exp (exp (!! opsUseZero e1 (!! opsUseZero e2 (!! opsUse p1 (La1i ax_6) (!! opsUse r1 (La1i ax_6) (!! opsUse t1 (La1i ax_6) (!! quote_use2 lL vv (Lsyl anr (Lsyl anl (Lsyl anl ,(lwI-at 5 (lwI-anl 5))))) (!! opsUse dw ,(lwI-at 6 (lwI-pj 4)) (!! opsUse y0 (La1i orderedPairExists) (!! opsUse y1 (La1i orderedPairExists) (lwI_invI (iand (iand (iand (mEqTrd ,cE (sylc quote_pairEq ,pP (sylc quote_pairEq ,rR ,tT))) (mEqTrd (Lsyl mZeroBridge ,ze) (mEqTrd (La1i (ax_mp lwI_idx00 Teqcom)) (sylc lwI_idxEq (Lsyl Teqcom (Lsyl mZeroBridge ,z1)) (Lsyl Teqcom (Lsyl mZeroBridge ,z2)))))) (iand (mpbird (sylc lwI_segCong (Lsyl mZeroBridge ,z1) (Lsyl mZeroBridge ,z2)) (La1i lwI_seg00)) (mEqTrd (Lsyl Teqcom ,pP) (mEqTrd (Lsyl anr ,xs) (mEqTrd (La1i (ax_mp wr_entryRip Teqcom)) (Lsyl lwI_ripCong (Lsyl Teqcom (Lsyl mZeroBridge ,ze)))))))) (iand (iand (mpbid (sylc lwI_stateCong ,pP ,rR) ,st) (mpbird (Lsyl lwI_regsCong (Lsyl mZeroBridge ,z2)) (La1i lwI_regsZero))) (iand ,(lwI-ap 'lw_restZero z1 lLE) (Lsyl (!! iex dw) (Lsyl (!! iex y0) (Lsyl (!! iex y1) (iand (iand (Lsyl anl ,Wd) ,y0E) (iand ,y1E (mpbid (Lsyl foldR ,y01) (Lsyl foldZero ,z1))))))))))))))))))))))))))))
		(theorem F lw_invStep ((M D G L X class) (s h tr n m c w set))
			#"lw_ok M D G L X -> quote_world D s h -> lw_inv M D G L X s h tr n c -> zSucc n m -> iterEdge c w (lw_step (lw_image D G L X)) -> lw_inv M D G L X s h tr m w"
			(fresh
				`(exp @ exp @ exp @ exp @ !! quote_use6 j q p r t l ,(lwI-pj 2) @ Lsyl lwI_step @ iand
					,(lwI-anl 4) (iand (iand ,(lwI-pj 2) ,(lwI-pj 1)) anr))))
		(theorem F lw_invReach ((M D G L X class) (s h p r tr n w set))
			#"lw_ok M D G L X -> quote_world D s h -> x_start (lw_image D G L X) p -> x_state (lw_image D G L X) p r -> lw_reach (lw_image D G L X) p r tr n w -> lw_inv M D G L X s h tr n w"
			(fresh
				(let*
					((C1 '(Lsyl anl anl)) (ok (lwI-anl 5)) (wd `(Lsyl anr ,(lwI-anl 4)))
						(xs `(Lsyl anr ,(lwI-anl 3))) (st `(Lsyl anr ,(lwI-anl 2))) (cE '(Lsyl anl anr)))
					`(exp
						(exp
							(exp
								(exp (!! opsUse c0 anr (Lsyl (bi1i (!! relationAt a b lwI_invCong)) (Lmpd (Lsyl anr anr) (Lsyl foldInduction (iand (!! iald e1 (exp (Lsyl (bi2i (!! relationAt a b lwI_invCong)) ,(lwI-ap 'lw_invStart (lwI-at 1 ok) (lwI-at 1 wd) (lwI-at 1 xs) (lwI-at 1 st) 'anr (lwI-at 1 cE))))) (!! iald n1 (!! iald m1 (!! iald v1 (!! iald w1 (exp (exp (exp (Lsyl (bi2i (!! relationAt a b lwI_invCong)) ,(lwI-ap 'lw_invStep (lwI-at 3 ok) (lwI-at 3 wd) `(Lsyl (bi1i (!! relationAt a b lwI_invCong)) ,(lwI-pj 2)) (lwI-pj 1) 'anr)))))))))))))))))))))
		(theorem F lw_invBound ((M D G L X class) (s h tr n c set))
			#"lw_inv M D G L X s h tr n c -> paLT n (lw_N L)"
			(fresh
				'(!! quote_use6 j q p r t l Lid @ mpbird (Lsyl word_ltCongL @ Lsyl lwI_aN anr)
					(Lsyl anr @ Lsyl lwI_aK anr))))
		(theorem F lw_invExit ((M D G L X class) (s h tr n c q s2 t bit set) (bound o set))
			#"lw_ok M D G L X -> quote_world D s h -> lw_inv M D G L X s h tr n c -> c = quote_pair q (quote_pair s2 t) -> zEmpty t -> x_exitStep (lw_image D G L X) q s2 bit -> quote_val G X quote_tyBit bit /\ E. o (quote_run quote_anyHost M D G L X s h tr o /\ yExit word_V o bit)"
			(fresh
				(let*
					((ok1 (lwI-anl 6)) (wd1 (lwI-pj 5)) (cE1 (lwI-pj 3)) (te1 (lwI-pj 2)) (ex1 (lwI-pj 1))
						(A 'anr) (cfg `(Lsyl lwI_cfgInj (mEqTrd (Lsyl Teqcom (Lsyl lwI_aC ,A)) ,cE1)))
						(kk `(Lsyl lwI_aK ,A))
						(sysK
							(lwI-ap 'lw_exitSys `(Lsyl lw_wrOk ,ok1) `(Lsyl anl ,kk) `(Lsyl anr ,kk)
								`(mEqTrd (Lsyl Teqcom (Lsyl anll ,cfg)) (Lsyl lwI_aPK ,A)) ex1))
						(u (lambda (e) (lwI-at 1 e))) (A2 `(Lsyl ,A anl)))
					`(exp
						(exp
							(exp
								(exp (exp (!! quote_use6 j k p r w l ,(lwI-pj 3) (Lmpd ,(lwI-ap 'lwI_tagSys ok1 A sysK) (eord (exp ,(lwI-ap 'lwI_exitReal (u ok1) (u wd1) A2 (u cE1) (u te1) (u ex1) 'anr)) (exp (Lsyl (ax_mp lwI_neExit absurd) (mEqTrd (Lsyl Teqcom (Lsyl anr (Lsyl anl ,(u ex1)))) (mEqTrd (Lsyl Teqcom (Lsyl lwI_atCongM (Lsyl anlr ,(u cfg)))) (mEqTrd (Lmpd (mpbird (Lsyl ordLtCongR (Lsyl anr anr)) (La1i lwI_lt0_4)) (Lsyl anll (Lsyl lwI_aRegs ,A2))) ,(lwI-ap 'lw_immFlat '(Lsyl orl (iand (Lsyl anl anr) (Lsyl orl (Lsyl orl (Lsyl orl (La1i (iani (iani mEqId mEqId) (iani mEqId mEqId)))))))) '(La1i pZeroNat) '(La1i (quote_natIsSet lwI_nat184)) '(La1i lwI_nat1))))))))))))))))))
		(theorem F lw_invLive ((M D G L X class) (s h tr n c q s2 t set))
			#"lw_ok M D G L X -> lw_inv M D G L X s h tr n c -> c = quote_pair q (quote_pair s2 t) -> ~ x_faultStep (lw_image D G L X) q /\ ((x_exitStep (lw_image D G L X) q s2 (lw_bit G X) \/ lw_movable (lw_image D G L X) q s2) \/ lw_writable (lw_image D G L X) q s2)"
			(fresh
				`(exp @ exp @ !! quote_use6 j k p r u l (Lsyl anr anl)
					,(lwI-ap 'lwI_liveAt '(Lsyl anll anl) 'anr '(Lsyl anr anl)))))
		(theorem F lw_invRip ((M D G L X class) (s h tr n c q s2 t set))
			#"lw_inv M D G L X s h tr n c -> c = quote_pair q (quote_pair s2 t) -> q = lw_rip G L X n"
			(fresh
				`(exp @ !! quote_use6 j k p r u l anl @ mEqTrd
					(Lsyl anl
						,(lwI-ap 'quote_pairInjC '(La1i quote_setIsSet)
							'(La1i (quote_pairIsSet quote_setIsSet quote_setIsSet)) '(La1i quote_setIsSet)
							'(La1i (quote_pairIsSet quote_setIsSet quote_setIsSet))
							'(mEqTrd (Lsyl Teqcom (Lsyl anr anl)) (Lsyl lwI_aC anr))))
					(Lsyl anrr @ Lsyl anl anr))))))
