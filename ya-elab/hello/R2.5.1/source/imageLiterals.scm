# Transpiled from R2.5.1/source/imageLiterals.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 source imageLiterals)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.2.1 bytes closure) F) R1.2.1/bytes/closure:)
		(prefix (only (hello R1.2.1 literals helpers) F) R1.2.1/literals/helpers:))
	(export F)
	(begin
		(define F (unit "R2.5.1/source/imageLiterals.mm1"))
		(import-unit F R1.2.1/bytes/closure:F)
		(import-unit F R1.2.1/literals/helpers:F)
		(def F img_5 () class #"(Tb1 (Tb0 (Tb1 mz)))")
		(def F img_12 () class #"(Tb0 (Tb0 (Tb1 (Tb1 mz))))")
		(def F img_hello () class
			#"(bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))))")
		(def F img_head () class
			#"(bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))")
		(def F img_tail () class
			#"(bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb0 (Tb1 mz))))))))")
		(theorem F imgLit_nat1 () #"pNat (Tb1 mz)"
			'(gd1 pZeroNat))
		(theorem F imgLit_nat3 () #"pNat (Tb1 (Tb1 mz))"
			'(gd1 imgLit_nat1))
		(theorem F imgLit_nat6 () #"pNat (Tb0 (Tb1 (Tb1 mz)))"
			'(gd0 imgLit_nat3))
		(theorem F imgLit_nat13 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'(gd1 imgLit_nat6))
		(theorem F imgLit_nat26 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd0 imgLit_nat13))
		(theorem F imgLit_nat52 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 imgLit_nat26))
		(theorem F imgLit_nat104 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 imgLit_nat52))
		(theorem F imgLit_nat2 () #"pNat (Tb0 (Tb1 mz))"
			'(gd0 imgLit_nat1))
		(theorem F imgLit_nat4 () #"pNat (Tb0 (Tb0 (Tb1 mz)))"
			'(gd0 imgLit_nat2))
		(theorem F imgLit_nat9 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			'(gd1 imgLit_nat4))
		(theorem F imgLit_nat18 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd0 imgLit_nat9))
		(theorem F imgLit_nat37 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd1 imgLit_nat18))
		(theorem F imgLit_nat75 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 imgLit_nat37))
		(theorem F imgLit_nat151 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 imgLit_nat75))
		(theorem F imgLit_nat7 () #"pNat (Tb1 (Tb1 (Tb1 mz)))"
			'(gd1 imgLit_nat3))
		(theorem F imgLit_nat15 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			'(gd1 imgLit_nat7))
		(theorem F imgLit_nat31 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd1 imgLit_nat15))
		(theorem F imgLit_nat63 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 imgLit_nat31))
		(theorem F imgLit_nat12 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(gd0 imgLit_nat6))
		(theorem F imgLit_nat25 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd1 imgLit_nat12))
		(theorem F imgLit_nat50 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 imgLit_nat25))
		(theorem F imgLit_nat101 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 imgLit_nat50))
		(theorem F imgLit_nat19 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd1 imgLit_nat9))
		(theorem F imgLit_nat38 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 imgLit_nat19))
		(theorem F imgLit_nat77 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 imgLit_nat38))
		(theorem F imgLit_nat154 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 imgLit_nat77))
		(theorem F imgLit_nat51 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 imgLit_nat25))
		(theorem F imgLit_nat27 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd1 imgLit_nat13))
		(theorem F imgLit_nat54 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 imgLit_nat27))
		(theorem F imgLit_nat108 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 imgLit_nat54))
		(theorem F imgLit_nat36 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 imgLit_nat18))
		(theorem F imgLit_nat73 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 imgLit_nat36))
		(theorem F imgLit_nat147 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 imgLit_nat73))
		(theorem F imgLit_nat55 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 imgLit_nat27))
		(theorem F imgLit_nat111 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 imgLit_nat55))
		(theorem F imgLit_nat72 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 imgLit_nat36))
		(theorem F imgLit_nat144 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 imgLit_nat72))
		(theorem F imgLit_nat14 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			'(gd0 imgLit_nat7))
		(theorem F imgLit_nat28 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd0 imgLit_nat14))
		(theorem F imgLit_nat56 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 imgLit_nat28))
		(theorem F imgLit_nat8 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(gd0 imgLit_nat4))
		(theorem F imgLit_nat16 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd0 imgLit_nat8))
		(theorem F imgLit_nat32 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 imgLit_nat16))
		(theorem F imgLit_nat223 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))"
			'(gd1 imgLit_nat111))
		(theorem F imgLit_nat29 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd1 imgLit_nat14))
		(theorem F imgLit_nat59 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 imgLit_nat29))
		(theorem F imgLit_nat119 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd1 imgLit_nat59))
		(theorem F imgLit_nat17 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd1 imgLit_nat8))
		(theorem F imgLit_nat34 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 imgLit_nat17))
		(theorem F imgLit_nat68 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 imgLit_nat34))
		(theorem F imgLit_nat136 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 imgLit_nat68))
		(theorem F imgLit_nat30 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd0 imgLit_nat15))
		(theorem F imgLit_nat60 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 imgLit_nat30))
		(theorem F imgLit_nat57 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 imgLit_nat28))
		(theorem F imgLit_nat114 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 imgLit_nat57))
		(theorem F imgLit_nat35 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd1 imgLit_nat17))
		(theorem F imgLit_nat70 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 imgLit_nat35))
		(theorem F imgLit_nat141 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 imgLit_nat70))
		(theorem F imgLit_nat100 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 imgLit_nat50))
		(theorem F imgLit_nat155 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 imgLit_nat77))
		(theorem F imgLit_nat5 () #"pNat (Tb1 (Tb0 (Tb1 mz)))"
			'(gd1 imgLit_nat2))
		(theorem F imgLit_nat10 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(gd0 imgLit_nat5))
		(theorem F imgLit_nat61 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 imgLit_nat30))
		(theorem F imgLit_nat122 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 imgLit_nat61))
		(theorem F imgLit_nat245 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))"
			'(gd1 imgLit_nat122))
		(theorem F pub img_helloSeq () #"bytes_seq img_hello img_12"
			'(lit_seqLen
				(Teqtr (Taddb00 imgLit_nat3 imgLit_nat3)
					(Tb0eq
						(Teqtr (Taddb11 imgLit_nat1 imgLit_nat1)
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 imgLit_nat1))))))
				(bytes_catSeq
					(lit_seqLen
						(Teqtr (Taddb11 imgLit_nat1 imgLit_nat1)
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 imgLit_nat1))))
						(bytes_catSeq
							(lit_seqLen (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat104 (gLt imgLit_nat151 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat52)) (Teqtr (Taddb11 imgLit_nat52 imgLit_nat75) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat26 imgLit_nat37) (Tb1eq (Teqtr (Taddb01 imgLit_nat13 imgLit_nat18) (Tb1eq (Teqtr (Taddb10 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat101 (gLt imgLit_nat154 (Teqtr (Taddeq1 (Teqtr (Tsucb1 imgLit_nat50) (Tb0eq (Tsucb0 imgLit_nat25)))) (Teqtr (Taddb00 imgLit_nat51 imgLit_nat77) (Tb0eq (Teqtr (Taddb11 imgLit_nat25 imgLit_nat38) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 imgLit_nat12 imgLit_nat19) (Tb1eq (Teqtr (Taddb01 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))) (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat108 (gLt imgLit_nat147 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat54)) (Teqtr (Taddb11 imgLit_nat54 imgLit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat27 imgLit_nat36) (Tb1eq (Teqtr (Taddb10 imgLit_nat13 imgLit_nat18) (Tb1eq (Teqtr (Taddb10 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))
							(lit_seqLen (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat108 (gLt imgLit_nat147 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat54)) (Teqtr (Taddb11 imgLit_nat54 imgLit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat27 imgLit_nat36) (Tb1eq (Teqtr (Taddb10 imgLit_nat13 imgLit_nat18) (Tb1eq (Teqtr (Taddb10 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat111 (gLt imgLit_nat144 (Teqtr (Taddeq1 (Teqtr (Tsucb1 imgLit_nat55) (Tb0eq (Teqtr (Tsucb1 imgLit_nat27) (Tb0eq (Teqtr (Tsucb1 imgLit_nat13) (Tb0eq (Teqtr (Tsucb1 imgLit_nat6) (Tb0eq (Tsucb0 imgLit_nat3)))))))))) (Teqtr (Taddb00 imgLit_nat56 imgLit_nat72) (Tb0eq (Teqtr (Taddb00 imgLit_nat28 imgLit_nat36) (Tb0eq (Teqtr (Taddb00 imgLit_nat14 imgLit_nat18) (Tb0eq (Teqtr (Taddb00 imgLit_nat7 imgLit_nat9) (Tb0eq (Teqtr (Taddb11 imgLit_nat3 imgLit_nat4) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))) (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat32 (gLt imgLit_nat223 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat16)) (Teqtr (Taddb11 imgLit_nat16 imgLit_nat111) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat8 imgLit_nat55) (Tb1eq (Teqtr (Taddb01 imgLit_nat4 imgLit_nat27) (Tb1eq (Teqtr (Taddb01 imgLit_nat2 imgLit_nat13) (Tb1eq (Teqtr (Taddb01 imgLit_nat1 imgLit_nat6) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat3) (Tb1eq (Tadd01 imgLit_nat3)))))))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))))
					(lit_seqLen
						(Teqtr (Taddb11 imgLit_nat1 imgLit_nat1)
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 imgLit_nat1))))
						(bytes_catSeq
							(lit_seqLen (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat119 (gLt imgLit_nat136 (Teqtr (Taddeq1 (Teqtr (Tsucb1 imgLit_nat59) (Tb0eq (Teqtr (Tsucb1 imgLit_nat29) (Tb0eq (Teqtr (Tsucb1 imgLit_nat14) (Tb0eq (Tsucb0 imgLit_nat7)))))))) (Teqtr (Taddb00 imgLit_nat60 imgLit_nat68) (Tb0eq (Teqtr (Taddb00 imgLit_nat30 imgLit_nat34) (Tb0eq (Teqtr (Taddb00 imgLit_nat15 imgLit_nat17) (Tb0eq (Teqtr (Taddb11 imgLit_nat7 imgLit_nat8) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))) (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat111 (gLt imgLit_nat144 (Teqtr (Taddeq1 (Teqtr (Tsucb1 imgLit_nat55) (Tb0eq (Teqtr (Tsucb1 imgLit_nat27) (Tb0eq (Teqtr (Tsucb1 imgLit_nat13) (Tb0eq (Teqtr (Tsucb1 imgLit_nat6) (Tb0eq (Tsucb0 imgLit_nat3)))))))))) (Teqtr (Taddb00 imgLit_nat56 imgLit_nat72) (Tb0eq (Teqtr (Taddb00 imgLit_nat28 imgLit_nat36) (Tb0eq (Teqtr (Taddb00 imgLit_nat14 imgLit_nat18) (Tb0eq (Teqtr (Taddb00 imgLit_nat7 imgLit_nat9) (Tb0eq (Teqtr (Taddb11 imgLit_nat3 imgLit_nat4) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))) (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat114 (gLt imgLit_nat141 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat57)) (Teqtr (Taddb11 imgLit_nat57 imgLit_nat70) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 imgLit_nat28 imgLit_nat35) (Tb1eq (Teqtr (Taddb01 imgLit_nat14 imgLit_nat17) (Tb1eq (Teqtr (Taddb01 imgLit_nat7 imgLit_nat8) (Tb1eq (Teqtr (Taddb10 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))
							(lit_seqLen (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat108 (gLt imgLit_nat147 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat54)) (Teqtr (Taddb11 imgLit_nat54 imgLit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat27 imgLit_nat36) (Tb1eq (Teqtr (Taddb10 imgLit_nat13 imgLit_nat18) (Tb1eq (Teqtr (Taddb10 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat100 (gLt imgLit_nat155 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat50)) (Teqtr (Taddb11 imgLit_nat50 imgLit_nat77) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat25 imgLit_nat38) (Tb1eq (Teqtr (Taddb10 imgLit_nat12 imgLit_nat19) (Tb1eq (Teqtr (Taddb01 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat10 (gLt imgLit_nat245 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat5)) (Teqtr (Taddb11 imgLit_nat5 imgLit_nat122) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 imgLit_nat2 imgLit_nat61) (Tb1eq (Teqtr (Taddb01 imgLit_nat1 imgLit_nat30) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat15) (Tb1eq (Tadd01 imgLit_nat15)))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))))
		(theorem F imgLit_nat24 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd0 imgLit_nat12))
		(theorem F imgLit_nat48 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 imgLit_nat24))
		(theorem F imgLit_nat97 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 imgLit_nat48))
		(theorem F imgLit_nat39 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd1 imgLit_nat19))
		(theorem F imgLit_nat79 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 imgLit_nat39))
		(theorem F imgLit_nat158 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 imgLit_nat79))
		(theorem F imgLit_nat49 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 imgLit_nat24))
		(theorem F pub img_headSeq () #"bytes_seq img_head img_5"
			'(lit_seqLen
				(Teqtr (Taddb01 imgLit_nat1 imgLit_nat1)
					(Tb1eq
						(Teqtr (Taddb11 pZeroNat pZeroNat)
							(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))
				(bytes_catSeq
					(lit_seqLen
						(Teqtr (Taddb11 pZeroNat pZeroNat)
							(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
						(bytes_catSeq
							(lit_seqLen (Teqcom Tb10)
								(bytes_oneSeqC imgLit_nat104 (gLt imgLit_nat151 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat52)) (Teqtr (Taddb11 imgLit_nat52 imgLit_nat75) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat26 imgLit_nat37) (Tb1eq (Teqtr (Taddb01 imgLit_nat13 imgLit_nat18) (Tb1eq (Teqtr (Taddb10 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
							(lit_seqLen (Teqcom Tb10)
								(bytes_oneSeqC imgLit_nat101 (gLt imgLit_nat154 (Teqtr (Taddeq1 (Teqtr (Tsucb1 imgLit_nat50) (Tb0eq (Tsucb0 imgLit_nat25)))) (Teqtr (Taddb00 imgLit_nat51 imgLit_nat77) (Tb0eq (Teqtr (Taddb11 imgLit_nat25 imgLit_nat38) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 imgLit_nat12 imgLit_nat19) (Tb1eq (Teqtr (Taddb01 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))) (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))
					(lit_seqLen (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))
						(bytes_catSeq
							(lit_seqLen (Teqcom Tb10)
								(bytes_oneSeqC imgLit_nat97 (gLt imgLit_nat158 (Teqtr (Taddeq1 (Teqtr (Tsucb1 imgLit_nat48) (Tb0eq (Tsucb0 imgLit_nat24)))) (Teqtr (Taddb00 imgLit_nat49 imgLit_nat79) (Tb0eq (Teqtr (Taddb11 imgLit_nat24 imgLit_nat39) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat12 imgLit_nat19) (Tb1eq (Teqtr (Taddb01 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))) (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
							(lit_seqLen
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat100 (gLt imgLit_nat155 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat50)) (Teqtr (Taddb11 imgLit_nat50 imgLit_nat77) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat25 imgLit_nat38) (Tb1eq (Teqtr (Taddb10 imgLit_nat12 imgLit_nat19) (Tb1eq (Teqtr (Taddb01 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat32 (gLt imgLit_nat223 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat16)) (Teqtr (Taddb11 imgLit_nat16 imgLit_nat111) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat8 imgLit_nat55) (Tb1eq (Teqtr (Taddb01 imgLit_nat4 imgLit_nat27) (Tb1eq (Teqtr (Taddb01 imgLit_nat2 imgLit_nat13) (Tb1eq (Teqtr (Taddb01 imgLit_nat1 imgLit_nat6) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat3) (Tb1eq (Tadd01 imgLit_nat3)))))))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))
		(theorem F imgLit_nat58 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 imgLit_nat29))
		(theorem F imgLit_nat116 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 imgLit_nat58))
		(theorem F imgLit_nat69 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 imgLit_nat34))
		(theorem F imgLit_nat139 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 imgLit_nat69))
		(theorem F imgLit_nat105 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 imgLit_nat52))
		(theorem F imgLit_nat150 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 imgLit_nat75))
		(theorem F imgLit_nat53 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 imgLit_nat26))
		(theorem F pub img_tailSeq () #"bytes_seq img_tail img_5"
			'(lit_seqLen
				(Teqtr (Taddb01 imgLit_nat1 imgLit_nat1)
					(Tb1eq
						(Teqtr (Taddb11 pZeroNat pZeroNat)
							(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))
				(bytes_catSeq
					(lit_seqLen
						(Teqtr (Taddb11 pZeroNat pZeroNat)
							(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
						(bytes_catSeq
							(lit_seqLen (Teqcom Tb10)
								(bytes_oneSeqC imgLit_nat116 (gLt imgLit_nat139 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat58)) (Teqtr (Taddb11 imgLit_nat58 imgLit_nat69) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat29 imgLit_nat34) (Tb1eq (Teqtr (Taddb10 imgLit_nat14 imgLit_nat17) (Tb1eq (Teqtr (Taddb01 imgLit_nat7 imgLit_nat8) (Tb1eq (Teqtr (Taddb10 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
							(lit_seqLen (Teqcom Tb10)
								(bytes_oneSeqC imgLit_nat97 (gLt imgLit_nat158 (Teqtr (Taddeq1 (Teqtr (Tsucb1 imgLit_nat48) (Tb0eq (Tsucb0 imgLit_nat24)))) (Teqtr (Taddb00 imgLit_nat49 imgLit_nat79) (Tb0eq (Teqtr (Taddb11 imgLit_nat24 imgLit_nat39) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat12 imgLit_nat19) (Tb1eq (Teqtr (Taddb01 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))) (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))
					(lit_seqLen (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))
						(bytes_catSeq
							(lit_seqLen (Teqcom Tb10)
								(bytes_oneSeqC imgLit_nat105 (gLt imgLit_nat150 (Teqtr (Taddeq1 (Teqtr (Tsucb1 imgLit_nat52) (Tb0eq (Tsucb0 imgLit_nat26)))) (Teqtr (Taddb00 imgLit_nat53 imgLit_nat75) (Tb0eq (Teqtr (Taddb11 imgLit_nat26 imgLit_nat37) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat13 imgLit_nat18) (Tb1eq (Teqtr (Taddb10 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))) (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
							(lit_seqLen
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat108 (gLt imgLit_nat147 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat54)) (Teqtr (Taddb11 imgLit_nat54 imgLit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 imgLit_nat27 imgLit_nat36) (Tb1eq (Teqtr (Taddb10 imgLit_nat13 imgLit_nat18) (Tb1eq (Teqtr (Taddb10 imgLit_nat6 imgLit_nat9) (Tb1eq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat4) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat1) (Tb1eq (Tadd01 imgLit_nat1)))))))))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC imgLit_nat10 (gLt imgLit_nat245 (Teqtr (Taddeq1 (Tsucb0 imgLit_nat5)) (Teqtr (Taddb11 imgLit_nat5 imgLit_nat122) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 imgLit_nat2 imgLit_nat61) (Tb1eq (Teqtr (Taddb01 imgLit_nat1 imgLit_nat30) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat15) (Tb1eq (Tadd01 imgLit_nat15)))))))) (Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))
		(theorem F imgLit_nat62 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 imgLit_nat31))
		(theorem F imgLit_nat125 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd1 imgLit_nat62))
		(theorem F imgLit_nat250 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))"
			'(gd0 imgLit_nat125))
		(theorem F imgNat5 () #"pNat (Tb1 (Tb0 (Tb1 mz)))"
			'imgLit_nat5)
		(theorem F imgLt5 () #"paLT (Tb1 (Tb0 (Tb1 mz))) word_mod8"
			'(gLt imgLit_nat250
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 imgLit_nat2) (Tb0eq (Tsucb0 imgLit_nat1))))
					(Teqtr (Taddb00 imgLit_nat3 imgLit_nat125)
						(Tb0eq
							(Teqtr (Taddb11 imgLit_nat1 imgLit_nat62)
								(Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 pZeroNat imgLit_nat31) (Tb1eq (Tadd01 imgLit_nat31)))) (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))
		(theorem F imgNat10 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'imgLit_nat10)
		(theorem F imgLt10 () #"paLT (Tb0 (Tb1 (Tb0 (Tb1 mz)))) word_mod8"
			'(gLt imgLit_nat245
				(Teqtr (Taddeq1 (Tsucb0 imgLit_nat5))
					(Teqtr (Taddb11 imgLit_nat5 imgLit_nat122)
						(Tb0eq
							(Teqtr
								(Tsuceq (Teqtr (Taddb10 imgLit_nat2 imgLit_nat61) (Tb1eq (Teqtr (Taddb01 imgLit_nat1 imgLit_nat30) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat15) (Tb1eq (Tadd01 imgLit_nat15))))))))
								(Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))
		(theorem F imgLit_nat121 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd1 imgLit_nat60))
		(theorem F imgLit_nat243 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))"
			'(gd1 imgLit_nat121))
		(theorem F imgNat12 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'imgLit_nat12)
		(theorem F imgLt12 () #"paLT (Tb0 (Tb0 (Tb1 (Tb1 mz)))) word_mod8"
			'(gLt imgLit_nat243
				(Teqtr (Taddeq1 (Tsucb0 imgLit_nat6))
					(Teqtr (Taddb11 imgLit_nat6 imgLit_nat121)
						(Tb0eq
							(Teqtr
								(Tsuceq (Teqtr (Taddb01 imgLit_nat3 imgLit_nat60) (Tb1eq (Teqtr (Taddb10 imgLit_nat1 imgLit_nat30) (Tb1eq (Teqtr (Taddb10 pZeroNat imgLit_nat15) (Tb1eq (Tadd01 imgLit_nat15))))))))
								(Teqtr (Tsucb1 imgLit_nat63) (Tb0eq (Teqtr (Tsucb1 imgLit_nat31) (Tb0eq (Teqtr (Tsucb1 imgLit_nat15) (Tb0eq (Teqtr (Tsucb1 imgLit_nat7) (Tb0eq (Teqtr (Tsucb1 imgLit_nat3) (Tb0eq (Teqtr (Tsucb1 imgLit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))
		(theorem F imgSum () #"pAdd img_5 img_5 = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(Teqtr (Taddb11 imgLit_nat2 imgLit_nat2)
				(Tb0eq
					(Teqtr
						(Tsuceq
							(Teqtr (Taddb00 imgLit_nat1 imgLit_nat1)
								(Tb0eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))
						(Tsucb0 imgLit_nat2)))))))
