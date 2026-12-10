# Transpiled from R1.2.1/literals/sample.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.2.1 literals sample)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.2.1 bytes closure) F) R1.2.1/bytes/closure:)
		(prefix (only (hello R1.2.1 literals helpers) F) R1.2.1/literals/helpers:))
	(export F)
	(begin
		(define F (unit "R1.2.1/literals/sample.mm1"))
		(import-unit F R1.2.1/bytes/closure:F)
		(import-unit F R1.2.1/literals/helpers:F)
		(def F lit_hdr () class
			#"(bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))")
		(def F lit_code () class
			#"(bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))))")
		(def F lit_data () class
			#"(bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))))")
		(def F lit_changed () class
			#"(bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))))")
		(def F lit_prefix () class #"bytes_cat lit_hdr u2 lit_code")
		(def F lit_image () class #"bytes_cat lit_prefix u4 lit_data")
		(theorem F lit_nat1 () #"pNat (Tb1 mz)"
			'(gd1 pZeroNat))
		(theorem F lit_nat3 () #"pNat (Tb1 (Tb1 mz))"
			'(gd1 lit_nat1))
		(theorem F lit_nat7 () #"pNat (Tb1 (Tb1 (Tb1 mz)))"
			'(gd1 lit_nat3))
		(theorem F lit_nat15 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			'(gd1 lit_nat7))
		(theorem F lit_nat31 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd1 lit_nat15))
		(theorem F lit_nat63 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 lit_nat31))
		(theorem F lit_nat127 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd1 lit_nat63))
		(theorem F lit_nat2 () #"pNat (Tb0 (Tb1 mz))"
			'(gd0 lit_nat1))
		(theorem F lit_nat4 () #"pNat (Tb0 (Tb0 (Tb1 mz)))"
			'(gd0 lit_nat2))
		(theorem F lit_nat8 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(gd0 lit_nat4))
		(theorem F lit_nat16 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd0 lit_nat8))
		(theorem F lit_nat32 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 lit_nat16))
		(theorem F lit_nat64 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 lit_nat32))
		(theorem F lit_nat128 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 lit_nat64))
		(theorem F lit_nat17 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd1 lit_nat8))
		(theorem F lit_nat34 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 lit_nat17))
		(theorem F lit_nat69 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 lit_nat34))
		(theorem F lit_nat5 () #"pNat (Tb1 (Tb0 (Tb1 mz)))"
			'(gd1 lit_nat2))
		(theorem F lit_nat11 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			'(gd1 lit_nat5))
		(theorem F lit_nat23 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			'(gd1 lit_nat11))
		(theorem F lit_nat46 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd0 lit_nat23))
		(theorem F lit_nat93 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 lit_nat46))
		(theorem F lit_nat186 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd0 lit_nat93))
		(theorem F lit_nat35 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd1 lit_nat17))
		(theorem F pub lit_hdr_seq () #"bytes_seq lit_hdr (Tb0 (Tb1 mz))"
			'(lit_seqLen
				(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
				(bytes_catSeq
					(lit_seqLen (Teqcom Tb10)
						(bytes_oneSeqC lit_nat127
							(gLt lit_nat128
								(Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))) (Teqtr (Taddb00 lit_nat64 lit_nat64) (Tb0eq (Teqtr (Taddb00 lit_nat32 lit_nat32) (Tb0eq (Teqtr (Taddb00 lit_nat16 lit_nat16) (Tb0eq (Teqtr (Taddb00 lit_nat8 lit_nat8) (Tb0eq (Teqtr (Taddb00 lit_nat4 lit_nat4) (Tb0eq (Teqtr (Taddb00 lit_nat2 lit_nat2) (Tb0eq (Teqtr (Taddb00 lit_nat1 lit_nat1) (Tb0eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))))))))))
					(lit_seqLen (Teqcom Tb10)
						(bytes_oneSeqC lit_nat69
							(gLt lit_nat186
								(Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat34) (Tb0eq (Tsucb0 lit_nat17)))) (Teqtr (Taddb00 lit_nat35 lit_nat93) (Tb0eq (Teqtr (Taddb11 lit_nat17 lit_nat46) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat8 lit_nat23) (Tb1eq (Teqtr (Taddb01 lit_nat4 lit_nat11) (Tb1eq (Teqtr (Taddb01 lit_nat2 lit_nat5) (Tb1eq (Teqtr (Taddb01 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))) (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))
		(theorem F lit_nat9 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			'(gd1 lit_nat4))
		(theorem F lit_nat18 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd0 lit_nat9))
		(theorem F lit_nat36 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 lit_nat18))
		(theorem F lit_nat72 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 lit_nat36))
		(theorem F lit_nat144 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 lit_nat72))
		(theorem F lit_nat6 () #"pNat (Tb0 (Tb1 (Tb1 mz)))"
			'(gd0 lit_nat3))
		(theorem F lit_nat13 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'(gd1 lit_nat6))
		(theorem F lit_nat27 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd1 lit_nat13))
		(theorem F lit_nat55 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 lit_nat27))
		(theorem F lit_nat111 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 lit_nat55))
		(theorem F lit_nat12 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(gd0 lit_nat6))
		(theorem F lit_nat24 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd0 lit_nat12))
		(theorem F lit_nat48 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 lit_nat24))
		(theorem F lit_nat97 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 lit_nat48))
		(theorem F lit_nat195 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))"
			'(gd1 lit_nat97))
		(theorem F lit_nat30 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd0 lit_nat15))
		(theorem F lit_nat60 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 lit_nat30))
		(theorem F lit_nat49 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 lit_nat24))
		(theorem F lit_nat98 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 lit_nat49))
		(theorem F pub lit_code_seq () #"bytes_seq lit_code (Tb0 (Tb1 mz))"
			'(lit_seqLen
				(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
				(bytes_catSeq
					(lit_seqLen (Teqcom Tb10)
						(bytes_oneSeqC lit_nat144
							(gLt lit_nat111
								(Teqtr (Taddeq1 (Tsucb0 lit_nat72)) (Teqtr (Taddb11 lit_nat72 lit_nat55) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat36 lit_nat27) (Tb1eq (Teqtr (Taddb01 lit_nat18 lit_nat13) (Tb1eq (Teqtr (Taddb01 lit_nat9 lit_nat6) (Tb1eq (Teqtr (Taddb10 lit_nat4 lit_nat3) (Tb1eq (Teqtr (Taddb01 lit_nat2 lit_nat1) (Tb1eq (Teqtr (Taddb01 lit_nat1 pZeroNat) (Tb1eq (Tadd0 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
					(lit_seqLen (Teqcom Tb10)
						(bytes_oneSeqC lit_nat195
							(gLt lit_nat60
								(Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat97) (Tb0eq (Teqtr (Tsucb1 lit_nat48) (Tb0eq (Tsucb0 lit_nat24)))))) (Teqtr (Taddb00 lit_nat98 lit_nat30) (Tb0eq (Teqtr (Taddb00 lit_nat49 lit_nat15) (Tb0eq (Teqtr (Taddb11 lit_nat24 lit_nat7) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat12 lit_nat3) (Tb1eq (Teqtr (Taddb01 lit_nat6 lit_nat1) (Tb1eq (Teqtr (Taddb01 lit_nat3 pZeroNat) (Tb1eq (Tadd0 lit_nat3)))))))) (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))
		(theorem F lit_nat26 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd0 lit_nat13))
		(theorem F lit_nat52 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 lit_nat26))
		(theorem F lit_nat104 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 lit_nat52))
		(theorem F lit_nat37 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd1 lit_nat18))
		(theorem F lit_nat75 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 lit_nat37))
		(theorem F lit_nat151 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 lit_nat75))
		(theorem F lit_nat25 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd1 lit_nat12))
		(theorem F lit_nat50 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 lit_nat25))
		(theorem F lit_nat101 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 lit_nat50))
		(theorem F lit_nat19 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd1 lit_nat9))
		(theorem F lit_nat38 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 lit_nat19))
		(theorem F lit_nat77 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 lit_nat38))
		(theorem F lit_nat154 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 lit_nat77))
		(theorem F lit_nat51 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 lit_nat25))
		(theorem F lit_nat54 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 lit_nat27))
		(theorem F lit_nat108 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 lit_nat54))
		(theorem F lit_nat73 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 lit_nat36))
		(theorem F lit_nat147 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 lit_nat73))
		(theorem F lit_nat14 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			'(gd0 lit_nat7))
		(theorem F lit_nat28 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd0 lit_nat14))
		(theorem F lit_nat56 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 lit_nat28))
		(theorem F lit_nat223 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))"
			'(gd1 lit_nat111))
		(theorem F lit_nat29 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd1 lit_nat14))
		(theorem F lit_nat59 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 lit_nat29))
		(theorem F lit_nat119 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd1 lit_nat59))
		(theorem F lit_nat68 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 lit_nat34))
		(theorem F lit_nat136 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 lit_nat68))
		(theorem F lit_nat57 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 lit_nat28))
		(theorem F lit_nat114 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 lit_nat57))
		(theorem F lit_nat70 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 lit_nat35))
		(theorem F lit_nat141 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 lit_nat70))
		(theorem F lit_nat100 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 lit_nat50))
		(theorem F lit_nat155 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 lit_nat77))
		(theorem F lit_nat10 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(gd0 lit_nat5))
		(theorem F lit_nat61 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 lit_nat30))
		(theorem F lit_nat122 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 lit_nat61))
		(theorem F lit_nat245 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))"
			'(gd1 lit_nat122))
		(theorem F pub lit_data_seq () #"bytes_seq lit_data (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(lit_seqLen
				(Teqtr (Taddb00 lit_nat3 lit_nat3)
					(Tb0eq
						(Teqtr (Taddb11 lit_nat1 lit_nat1)
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 lit_nat1))))))
				(bytes_catSeq
					(lit_seqLen
						(Teqtr (Taddb11 lit_nat1 lit_nat1)
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 lit_nat1))))
						(bytes_catSeq
							(lit_seqLen (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat104 (gLt lit_nat151 (Teqtr (Taddeq1 (Tsucb0 lit_nat52)) (Teqtr (Taddb11 lit_nat52 lit_nat75) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat26 lit_nat37) (Tb1eq (Teqtr (Taddb01 lit_nat13 lit_nat18) (Tb1eq (Teqtr (Taddb10 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat101 (gLt lit_nat154 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat50) (Tb0eq (Tsucb0 lit_nat25)))) (Teqtr (Taddb00 lit_nat51 lit_nat77) (Tb0eq (Teqtr (Taddb11 lit_nat25 lit_nat38) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat12 lit_nat19) (Tb1eq (Teqtr (Taddb01 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))) (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat108 (gLt lit_nat147 (Teqtr (Taddeq1 (Tsucb0 lit_nat54)) (Teqtr (Taddb11 lit_nat54 lit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat27 lit_nat36) (Tb1eq (Teqtr (Taddb10 lit_nat13 lit_nat18) (Tb1eq (Teqtr (Taddb10 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))
							(lit_seqLen (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat108 (gLt lit_nat147 (Teqtr (Taddeq1 (Tsucb0 lit_nat54)) (Teqtr (Taddb11 lit_nat54 lit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat27 lit_nat36) (Tb1eq (Teqtr (Taddb10 lit_nat13 lit_nat18) (Tb1eq (Teqtr (Taddb10 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat111 (gLt lit_nat144 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat55) (Tb0eq (Teqtr (Tsucb1 lit_nat27) (Tb0eq (Teqtr (Tsucb1 lit_nat13) (Tb0eq (Teqtr (Tsucb1 lit_nat6) (Tb0eq (Tsucb0 lit_nat3)))))))))) (Teqtr (Taddb00 lit_nat56 lit_nat72) (Tb0eq (Teqtr (Taddb00 lit_nat28 lit_nat36) (Tb0eq (Teqtr (Taddb00 lit_nat14 lit_nat18) (Tb0eq (Teqtr (Taddb00 lit_nat7 lit_nat9) (Tb0eq (Teqtr (Taddb11 lit_nat3 lit_nat4) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))) (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat32 (gLt lit_nat223 (Teqtr (Taddeq1 (Tsucb0 lit_nat16)) (Teqtr (Taddb11 lit_nat16 lit_nat111) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat8 lit_nat55) (Tb1eq (Teqtr (Taddb01 lit_nat4 lit_nat27) (Tb1eq (Teqtr (Taddb01 lit_nat2 lit_nat13) (Tb1eq (Teqtr (Taddb01 lit_nat1 lit_nat6) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat3) (Tb1eq (Tadd01 lit_nat3)))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))))
					(lit_seqLen
						(Teqtr (Taddb11 lit_nat1 lit_nat1)
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 lit_nat1))))
						(bytes_catSeq
							(lit_seqLen (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat119 (gLt lit_nat136 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat59) (Tb0eq (Teqtr (Tsucb1 lit_nat29) (Tb0eq (Teqtr (Tsucb1 lit_nat14) (Tb0eq (Tsucb0 lit_nat7)))))))) (Teqtr (Taddb00 lit_nat60 lit_nat68) (Tb0eq (Teqtr (Taddb00 lit_nat30 lit_nat34) (Tb0eq (Teqtr (Taddb00 lit_nat15 lit_nat17) (Tb0eq (Teqtr (Taddb11 lit_nat7 lit_nat8) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))) (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat111 (gLt lit_nat144 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat55) (Tb0eq (Teqtr (Tsucb1 lit_nat27) (Tb0eq (Teqtr (Tsucb1 lit_nat13) (Tb0eq (Teqtr (Tsucb1 lit_nat6) (Tb0eq (Tsucb0 lit_nat3)))))))))) (Teqtr (Taddb00 lit_nat56 lit_nat72) (Tb0eq (Teqtr (Taddb00 lit_nat28 lit_nat36) (Tb0eq (Teqtr (Taddb00 lit_nat14 lit_nat18) (Tb0eq (Teqtr (Taddb00 lit_nat7 lit_nat9) (Tb0eq (Teqtr (Taddb11 lit_nat3 lit_nat4) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))) (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat114 (gLt lit_nat141 (Teqtr (Taddeq1 (Tsucb0 lit_nat57)) (Teqtr (Taddb11 lit_nat57 lit_nat70) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat28 lit_nat35) (Tb1eq (Teqtr (Taddb01 lit_nat14 lit_nat17) (Tb1eq (Teqtr (Taddb01 lit_nat7 lit_nat8) (Tb1eq (Teqtr (Taddb10 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))
							(lit_seqLen (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat108 (gLt lit_nat147 (Teqtr (Taddeq1 (Tsucb0 lit_nat54)) (Teqtr (Taddb11 lit_nat54 lit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat27 lit_nat36) (Tb1eq (Teqtr (Taddb10 lit_nat13 lit_nat18) (Tb1eq (Teqtr (Taddb10 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat100 (gLt lit_nat155 (Teqtr (Taddeq1 (Tsucb0 lit_nat50)) (Teqtr (Taddb11 lit_nat50 lit_nat77) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat25 lit_nat38) (Tb1eq (Teqtr (Taddb10 lit_nat12 lit_nat19) (Tb1eq (Teqtr (Taddb01 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat10 (gLt lit_nat245 (Teqtr (Taddeq1 (Tsucb0 lit_nat5)) (Teqtr (Taddb11 lit_nat5 lit_nat122) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat2 lit_nat61) (Tb1eq (Teqtr (Taddb01 lit_nat1 lit_nat30) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat15) (Tb1eq (Tadd01 lit_nat15)))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))))
		(theorem F lit_nat22 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			'(gd0 lit_nat11))
		(theorem F lit_nat45 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd1 lit_nat22))
		(theorem F lit_nat91 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 lit_nat45))
		(theorem F lit_nat183 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd1 lit_nat91))
		(theorem F pub lit_changed_seq () #"bytes_seq lit_changed (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(lit_seqLen
				(Teqtr (Taddb00 lit_nat3 lit_nat3)
					(Tb0eq
						(Teqtr (Taddb11 lit_nat1 lit_nat1)
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 lit_nat1))))))
				(bytes_catSeq
					(lit_seqLen
						(Teqtr (Taddb11 lit_nat1 lit_nat1)
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 lit_nat1))))
						(bytes_catSeq
							(lit_seqLen (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat72 (gLt lit_nat183 (Teqtr (Taddeq1 (Tsucb0 lit_nat36)) (Teqtr (Taddb11 lit_nat36 lit_nat91) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat18 lit_nat45) (Tb1eq (Teqtr (Taddb01 lit_nat9 lit_nat22) (Tb1eq (Teqtr (Taddb10 lit_nat4 lit_nat11) (Tb1eq (Teqtr (Taddb01 lit_nat2 lit_nat5) (Tb1eq (Teqtr (Taddb01 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat101 (gLt lit_nat154 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat50) (Tb0eq (Tsucb0 lit_nat25)))) (Teqtr (Taddb00 lit_nat51 lit_nat77) (Tb0eq (Teqtr (Taddb11 lit_nat25 lit_nat38) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat12 lit_nat19) (Tb1eq (Teqtr (Taddb01 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))) (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat108 (gLt lit_nat147 (Teqtr (Taddeq1 (Tsucb0 lit_nat54)) (Teqtr (Taddb11 lit_nat54 lit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat27 lit_nat36) (Tb1eq (Teqtr (Taddb10 lit_nat13 lit_nat18) (Tb1eq (Teqtr (Taddb10 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))
							(lit_seqLen (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat108 (gLt lit_nat147 (Teqtr (Taddeq1 (Tsucb0 lit_nat54)) (Teqtr (Taddb11 lit_nat54 lit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat27 lit_nat36) (Tb1eq (Teqtr (Taddb10 lit_nat13 lit_nat18) (Tb1eq (Teqtr (Taddb10 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat111 (gLt lit_nat144 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat55) (Tb0eq (Teqtr (Tsucb1 lit_nat27) (Tb0eq (Teqtr (Tsucb1 lit_nat13) (Tb0eq (Teqtr (Tsucb1 lit_nat6) (Tb0eq (Tsucb0 lit_nat3)))))))))) (Teqtr (Taddb00 lit_nat56 lit_nat72) (Tb0eq (Teqtr (Taddb00 lit_nat28 lit_nat36) (Tb0eq (Teqtr (Taddb00 lit_nat14 lit_nat18) (Tb0eq (Teqtr (Taddb00 lit_nat7 lit_nat9) (Tb0eq (Teqtr (Taddb11 lit_nat3 lit_nat4) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))) (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat32 (gLt lit_nat223 (Teqtr (Taddeq1 (Tsucb0 lit_nat16)) (Teqtr (Taddb11 lit_nat16 lit_nat111) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat8 lit_nat55) (Tb1eq (Teqtr (Taddb01 lit_nat4 lit_nat27) (Tb1eq (Teqtr (Taddb01 lit_nat2 lit_nat13) (Tb1eq (Teqtr (Taddb01 lit_nat1 lit_nat6) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat3) (Tb1eq (Tadd01 lit_nat3)))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))))
					(lit_seqLen
						(Teqtr (Taddb11 lit_nat1 lit_nat1)
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 lit_nat1))))
						(bytes_catSeq
							(lit_seqLen (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat119 (gLt lit_nat136 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat59) (Tb0eq (Teqtr (Tsucb1 lit_nat29) (Tb0eq (Teqtr (Tsucb1 lit_nat14) (Tb0eq (Tsucb0 lit_nat7)))))))) (Teqtr (Taddb00 lit_nat60 lit_nat68) (Tb0eq (Teqtr (Taddb00 lit_nat30 lit_nat34) (Tb0eq (Teqtr (Taddb00 lit_nat15 lit_nat17) (Tb0eq (Teqtr (Taddb11 lit_nat7 lit_nat8) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))) (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat111 (gLt lit_nat144 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat55) (Tb0eq (Teqtr (Tsucb1 lit_nat27) (Tb0eq (Teqtr (Tsucb1 lit_nat13) (Tb0eq (Teqtr (Tsucb1 lit_nat6) (Tb0eq (Tsucb0 lit_nat3)))))))))) (Teqtr (Taddb00 lit_nat56 lit_nat72) (Tb0eq (Teqtr (Taddb00 lit_nat28 lit_nat36) (Tb0eq (Teqtr (Taddb00 lit_nat14 lit_nat18) (Tb0eq (Teqtr (Taddb00 lit_nat7 lit_nat9) (Tb0eq (Teqtr (Taddb11 lit_nat3 lit_nat4) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))) (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat114 (gLt lit_nat141 (Teqtr (Taddeq1 (Tsucb0 lit_nat57)) (Teqtr (Taddb11 lit_nat57 lit_nat70) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat28 lit_nat35) (Tb1eq (Teqtr (Taddb01 lit_nat14 lit_nat17) (Tb1eq (Teqtr (Taddb01 lit_nat7 lit_nat8) (Tb1eq (Teqtr (Taddb10 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))
							(lit_seqLen (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat108 (gLt lit_nat147 (Teqtr (Taddeq1 (Tsucb0 lit_nat54)) (Teqtr (Taddb11 lit_nat54 lit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat27 lit_nat36) (Tb1eq (Teqtr (Taddb10 lit_nat13 lit_nat18) (Tb1eq (Teqtr (Taddb10 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat100 (gLt lit_nat155 (Teqtr (Taddeq1 (Tsucb0 lit_nat50)) (Teqtr (Taddb11 lit_nat50 lit_nat77) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat25 lit_nat38) (Tb1eq (Teqtr (Taddb10 lit_nat12 lit_nat19) (Tb1eq (Teqtr (Taddb01 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat10 (gLt lit_nat245 (Teqtr (Taddeq1 (Tsucb0 lit_nat5)) (Teqtr (Taddb11 lit_nat5 lit_nat122) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat2 lit_nat61) (Tb1eq (Teqtr (Taddb01 lit_nat1 lit_nat30) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat15) (Tb1eq (Tadd01 lit_nat15)))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))))
		(theorem F pub lit_prefix_seq () #"bytes_seq lit_prefix (Tb0 (Tb0 (Tb1 mz)))"
			'(lit_seqLen
				(Teqtr (Taddb00 lit_nat1 lit_nat1)
					(Tb0eq
						(Teqtr (Taddb11 pZeroNat pZeroNat)
							(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))
				(bytes_catSeq
					(lit_seqLen
						(Teqtr (Taddb11 pZeroNat pZeroNat)
							(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
						(bytes_catSeq
							(lit_seqLen (Teqcom Tb10)
								(bytes_oneSeqC lit_nat127 (gLt lit_nat128 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))) (Teqtr (Taddb00 lit_nat64 lit_nat64) (Tb0eq (Teqtr (Taddb00 lit_nat32 lit_nat32) (Tb0eq (Teqtr (Taddb00 lit_nat16 lit_nat16) (Tb0eq (Teqtr (Taddb00 lit_nat8 lit_nat8) (Tb0eq (Teqtr (Taddb00 lit_nat4 lit_nat4) (Tb0eq (Teqtr (Taddb00 lit_nat2 lit_nat2) (Tb0eq (Teqtr (Taddb00 lit_nat1 lit_nat1) (Tb0eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))))))))))
							(lit_seqLen (Teqcom Tb10)
								(bytes_oneSeqC lit_nat69 (gLt lit_nat186 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat34) (Tb0eq (Tsucb0 lit_nat17)))) (Teqtr (Taddb00 lit_nat35 lit_nat93) (Tb0eq (Teqtr (Taddb11 lit_nat17 lit_nat46) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat8 lit_nat23) (Tb1eq (Teqtr (Taddb01 lit_nat4 lit_nat11) (Tb1eq (Teqtr (Taddb01 lit_nat2 lit_nat5) (Tb1eq (Teqtr (Taddb01 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))) (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))
					(lit_seqLen
						(Teqtr (Taddb11 pZeroNat pZeroNat)
							(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
						(bytes_catSeq
							(lit_seqLen (Teqcom Tb10)
								(bytes_oneSeqC lit_nat144 (gLt lit_nat111 (Teqtr (Taddeq1 (Tsucb0 lit_nat72)) (Teqtr (Taddb11 lit_nat72 lit_nat55) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat36 lit_nat27) (Tb1eq (Teqtr (Taddb01 lit_nat18 lit_nat13) (Tb1eq (Teqtr (Taddb01 lit_nat9 lit_nat6) (Tb1eq (Teqtr (Taddb10 lit_nat4 lit_nat3) (Tb1eq (Teqtr (Taddb01 lit_nat2 lit_nat1) (Tb1eq (Teqtr (Taddb01 lit_nat1 pZeroNat) (Tb1eq (Tadd0 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
							(lit_seqLen (Teqcom Tb10)
								(bytes_oneSeqC lit_nat195 (gLt lit_nat60 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat97) (Tb0eq (Teqtr (Tsucb1 lit_nat48) (Tb0eq (Tsucb0 lit_nat24)))))) (Teqtr (Taddb00 lit_nat98 lit_nat30) (Tb0eq (Teqtr (Taddb00 lit_nat49 lit_nat15) (Tb0eq (Teqtr (Taddb11 lit_nat24 lit_nat7) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat12 lit_nat3) (Tb1eq (Teqtr (Taddb01 lit_nat6 lit_nat1) (Tb1eq (Teqtr (Taddb01 lit_nat3 pZeroNat) (Tb1eq (Tadd0 lit_nat3)))))))) (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))
		(theorem F pub lit_image_seq () #"bytes_seq lit_image (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(lit_seqLen
				(Teqtr (Taddb00 lit_nat2 lit_nat6)
					(Tb0eq
						(Teqtr (Taddb00 lit_nat1 lit_nat3)
							(Tb0eq
								(Teqtr (Taddb11 pZeroNat lit_nat1) (Tb0eq (Teqtr (Tsuceq (Tadd01 lit_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))
				(bytes_catSeq
					(lit_seqLen
						(Teqtr (Taddb00 lit_nat1 lit_nat1)
							(Tb0eq
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))
						(bytes_catSeq
							(lit_seqLen
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat127 (gLt lit_nat128 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))) (Teqtr (Taddb00 lit_nat64 lit_nat64) (Tb0eq (Teqtr (Taddb00 lit_nat32 lit_nat32) (Tb0eq (Teqtr (Taddb00 lit_nat16 lit_nat16) (Tb0eq (Teqtr (Taddb00 lit_nat8 lit_nat8) (Tb0eq (Teqtr (Taddb00 lit_nat4 lit_nat4) (Tb0eq (Teqtr (Taddb00 lit_nat2 lit_nat2) (Tb0eq (Teqtr (Taddb00 lit_nat1 lit_nat1) (Tb0eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat69 (gLt lit_nat186 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat34) (Tb0eq (Tsucb0 lit_nat17)))) (Teqtr (Taddb00 lit_nat35 lit_nat93) (Tb0eq (Teqtr (Taddb11 lit_nat17 lit_nat46) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat8 lit_nat23) (Tb1eq (Teqtr (Taddb01 lit_nat4 lit_nat11) (Tb1eq (Teqtr (Taddb01 lit_nat2 lit_nat5) (Tb1eq (Teqtr (Taddb01 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))) (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))
							(lit_seqLen
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat144 (gLt lit_nat111 (Teqtr (Taddeq1 (Tsucb0 lit_nat72)) (Teqtr (Taddb11 lit_nat72 lit_nat55) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat36 lit_nat27) (Tb1eq (Teqtr (Taddb01 lit_nat18 lit_nat13) (Tb1eq (Teqtr (Taddb01 lit_nat9 lit_nat6) (Tb1eq (Teqtr (Taddb10 lit_nat4 lit_nat3) (Tb1eq (Teqtr (Taddb01 lit_nat2 lit_nat1) (Tb1eq (Teqtr (Taddb01 lit_nat1 pZeroNat) (Tb1eq (Tadd0 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat195 (gLt lit_nat60 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat97) (Tb0eq (Teqtr (Tsucb1 lit_nat48) (Tb0eq (Tsucb0 lit_nat24)))))) (Teqtr (Taddb00 lit_nat98 lit_nat30) (Tb0eq (Teqtr (Taddb00 lit_nat49 lit_nat15) (Tb0eq (Teqtr (Taddb11 lit_nat24 lit_nat7) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat12 lit_nat3) (Tb1eq (Teqtr (Taddb01 lit_nat6 lit_nat1) (Tb1eq (Teqtr (Taddb01 lit_nat3 pZeroNat) (Tb1eq (Tadd0 lit_nat3)))))))) (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))
					(lit_seqLen
						(Teqtr (Taddb00 lit_nat3 lit_nat3)
							(Tb0eq
								(Teqtr (Taddb11 lit_nat1 lit_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 lit_nat1))))))
						(bytes_catSeq
							(lit_seqLen
								(Teqtr (Taddb11 lit_nat1 lit_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 lit_nat1))))
								(bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat104 (gLt lit_nat151 (Teqtr (Taddeq1 (Tsucb0 lit_nat52)) (Teqtr (Taddb11 lit_nat52 lit_nat75) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat26 lit_nat37) (Tb1eq (Teqtr (Taddb01 lit_nat13 lit_nat18) (Tb1eq (Teqtr (Taddb10 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat101 (gLt lit_nat154 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat50) (Tb0eq (Tsucb0 lit_nat25)))) (Teqtr (Taddb00 lit_nat51 lit_nat77) (Tb0eq (Teqtr (Taddb11 lit_nat25 lit_nat38) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat12 lit_nat19) (Tb1eq (Teqtr (Taddb01 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))) (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat108 (gLt lit_nat147 (Teqtr (Taddeq1 (Tsucb0 lit_nat54)) (Teqtr (Taddb11 lit_nat54 lit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat27 lit_nat36) (Tb1eq (Teqtr (Taddb10 lit_nat13 lit_nat18) (Tb1eq (Teqtr (Taddb10 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat108 (gLt lit_nat147 (Teqtr (Taddeq1 (Tsucb0 lit_nat54)) (Teqtr (Taddb11 lit_nat54 lit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat27 lit_nat36) (Tb1eq (Teqtr (Taddb10 lit_nat13 lit_nat18) (Tb1eq (Teqtr (Taddb10 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat111 (gLt lit_nat144 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat55) (Tb0eq (Teqtr (Tsucb1 lit_nat27) (Tb0eq (Teqtr (Tsucb1 lit_nat13) (Tb0eq (Teqtr (Tsucb1 lit_nat6) (Tb0eq (Tsucb0 lit_nat3)))))))))) (Teqtr (Taddb00 lit_nat56 lit_nat72) (Tb0eq (Teqtr (Taddb00 lit_nat28 lit_nat36) (Tb0eq (Teqtr (Taddb00 lit_nat14 lit_nat18) (Tb0eq (Teqtr (Taddb00 lit_nat7 lit_nat9) (Tb0eq (Teqtr (Taddb11 lit_nat3 lit_nat4) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))) (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat32 (gLt lit_nat223 (Teqtr (Taddeq1 (Tsucb0 lit_nat16)) (Teqtr (Taddb11 lit_nat16 lit_nat111) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat8 lit_nat55) (Tb1eq (Teqtr (Taddb01 lit_nat4 lit_nat27) (Tb1eq (Teqtr (Taddb01 lit_nat2 lit_nat13) (Tb1eq (Teqtr (Taddb01 lit_nat1 lit_nat6) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat3) (Tb1eq (Tadd01 lit_nat3)))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))))
							(lit_seqLen
								(Teqtr (Taddb11 lit_nat1 lit_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 lit_nat1))))
								(bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat119 (gLt lit_nat136 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat59) (Tb0eq (Teqtr (Tsucb1 lit_nat29) (Tb0eq (Teqtr (Tsucb1 lit_nat14) (Tb0eq (Tsucb0 lit_nat7)))))))) (Teqtr (Taddb00 lit_nat60 lit_nat68) (Tb0eq (Teqtr (Taddb00 lit_nat30 lit_nat34) (Tb0eq (Teqtr (Taddb00 lit_nat15 lit_nat17) (Tb0eq (Teqtr (Taddb11 lit_nat7 lit_nat8) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))) (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat111 (gLt lit_nat144 (Teqtr (Taddeq1 (Teqtr (Tsucb1 lit_nat55) (Tb0eq (Teqtr (Tsucb1 lit_nat27) (Tb0eq (Teqtr (Tsucb1 lit_nat13) (Tb0eq (Teqtr (Tsucb1 lit_nat6) (Tb0eq (Tsucb0 lit_nat3)))))))))) (Teqtr (Taddb00 lit_nat56 lit_nat72) (Tb0eq (Teqtr (Taddb00 lit_nat28 lit_nat36) (Tb0eq (Teqtr (Taddb00 lit_nat14 lit_nat18) (Tb0eq (Teqtr (Taddb00 lit_nat7 lit_nat9) (Tb0eq (Teqtr (Taddb11 lit_nat3 lit_nat4) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))) (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat114 (gLt lit_nat141 (Teqtr (Taddeq1 (Tsucb0 lit_nat57)) (Teqtr (Taddb11 lit_nat57 lit_nat70) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat28 lit_nat35) (Tb1eq (Teqtr (Taddb01 lit_nat14 lit_nat17) (Tb1eq (Teqtr (Taddb01 lit_nat7 lit_nat8) (Tb1eq (Teqtr (Taddb10 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat108 (gLt lit_nat147 (Teqtr (Taddeq1 (Tsucb0 lit_nat54)) (Teqtr (Taddb11 lit_nat54 lit_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat27 lit_nat36) (Tb1eq (Teqtr (Taddb10 lit_nat13 lit_nat18) (Tb1eq (Teqtr (Taddb10 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat100 (gLt lit_nat155 (Teqtr (Taddeq1 (Tsucb0 lit_nat50)) (Teqtr (Taddb11 lit_nat50 lit_nat77) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat25 lit_nat38) (Tb1eq (Teqtr (Taddb10 lit_nat12 lit_nat19) (Tb1eq (Teqtr (Taddb01 lit_nat6 lit_nat9) (Tb1eq (Teqtr (Taddb01 lit_nat3 lit_nat4) (Tb1eq (Teqtr (Taddb10 lit_nat1 lit_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC lit_nat10 (gLt lit_nat245 (Teqtr (Taddeq1 (Tsucb0 lit_nat5)) (Teqtr (Taddb11 lit_nat5 lit_nat122) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 lit_nat2 lit_nat61) (Tb1eq (Teqtr (Taddb01 lit_nat1 lit_nat30) (Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat15) (Tb1eq (Tadd01 lit_nat15)))))))) (Teqtr (Tsucb1 lit_nat63) (Tb0eq (Teqtr (Tsucb1 lit_nat31) (Tb0eq (Teqtr (Tsucb1 lit_nat15) (Tb0eq (Teqtr (Tsucb1 lit_nat7) (Tb0eq (Teqtr (Tsucb1 lit_nat3) (Tb0eq (Teqtr (Tsucb1 lit_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))))))
		(theorem F pub lit_image_at0
			((i b set) (pi #"i = mz") (pv #"b = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"))
			#"bytes_at lit_image i b"
			'(lit_readAt (lit_left (lit_left (lit_left lit_hitOne))) pi pv))
		(theorem F pub lit_image_at1
			((i b set) (pi #"i = (Tb1 mz)") (pv #"b = (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"))
			#"bytes_at lit_image i b"
			'(lit_readAt (lit_left (lit_left (lit_right pZeroNat (Tadd0 lit_nat1) lit_hitOne))) pi pv))
		(theorem F pub lit_image_at2
			((i b set) (pi #"i = (Tb0 (Tb1 mz))")
				(pv #"b = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"))
			#"bytes_at lit_image i b"
			'(lit_readAt (lit_left (lit_right pZeroNat (Tadd0 lit_nat2) (lit_left lit_hitOne))) pi pv))
		(theorem F pub lit_image_at3
			((i b set) (pi #"i = (Tb1 (Tb1 mz))")
				(pv #"b = (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))"))
			#"bytes_at lit_image i b"
			'(lit_readAt
				(lit_left
					(lit_right lit_nat1 (Teqtr (Taddb01 lit_nat1 pZeroNat) (Tb1eq (Tadd0 lit_nat1)))
						(lit_right pZeroNat (Tadd0 lit_nat1) lit_hitOne))) pi pv))
		(theorem F pub lit_image_at4
			((i b set) (pi #"i = (Tb0 (Tb0 (Tb1 mz)))")
				(pv #"b = (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"))
			#"bytes_at lit_image i b"
			'(lit_readAt (lit_right pZeroNat (Tadd0 lit_nat4) (lit_left (lit_left (lit_left lit_hitOne)))) pi
				pv))
		(theorem F pub lit_image_at15
			((i b set) (pi #"i = (Tb1 (Tb1 (Tb1 (Tb1 mz))))") (pv #"b = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"))
			#"bytes_at lit_image i b"
			'(lit_readAt
				(lit_right lit_nat11
					(Teqtr (Taddb01 lit_nat2 lit_nat5)
						(Tb1eq
							(Teqtr (Taddb01 lit_nat1 lit_nat2)
								(Tb1eq (Teqtr (Taddb10 pZeroNat lit_nat1) (Tb1eq (Tadd01 lit_nat1)))))))
					(lit_right lit_nat5
						(Teqtr (Taddb01 lit_nat3 lit_nat2)
							(Tb1eq
								(Teqtr (Taddb10 lit_nat1 lit_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))
						(lit_right lit_nat2
							(Teqtr (Taddb10 lit_nat1 lit_nat1)
								(Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))
							(lit_right lit_nat1
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
								(lit_right pZeroNat (Tadd0 lit_nat1) lit_hitOne))))) pi pv))
		(theorem F pub lit_data_at0
			((i b set) (pi #"i = mz") (pv #"b = (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"))
			#"bytes_at lit_data i b"
			'(lit_readAt (lit_left (lit_left (lit_left lit_hitOne))) pi pv))
		(theorem F pub lit_data_at11
			((i b set) (pi #"i = (Tb1 (Tb1 (Tb0 (Tb1 mz))))") (pv #"b = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"))
			#"bytes_at lit_data i b"
			'(lit_readAt
				(lit_right lit_nat5
					(Teqtr (Taddb01 lit_nat3 lit_nat2)
						(Tb1eq
							(Teqtr (Taddb10 lit_nat1 lit_nat1)
								(Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))
					(lit_right lit_nat2
						(Teqtr (Taddb10 lit_nat1 lit_nat1)
							(Tb1eq
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))
						(lit_right lit_nat1
							(Teqtr (Taddb11 pZeroNat pZeroNat)
								(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
							(lit_right pZeroNat (Tadd0 lit_nat1) lit_hitOne)))) pi pv))
		(theorem F pub lit_changed_at0
			((i b set) (pi #"i = mz") (pv #"b = (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"))
			#"bytes_at lit_changed i b"
			'(lit_readAt (lit_left (lit_left (lit_left lit_hitOne))) pi pv))
		(theorem F pub lit_changed_not_old
			((i b set) (pi #"i = mz") (pv #"b = (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"))
			#"~ bytes_at lit_changed i b"
			(fresh
				'(!! lit_readBad x y
					(!! lit_badAll x y lit_changed_seq lit_nat72 (lit_left (lit_left (lit_left lit_hitOne)))
						(lit_lessNe lit_nat72
							(gLt lit_nat31
								(Teqtr (Taddeq1 (Tsucb0 lit_nat36)) (Teqtr (Taddb11 lit_nat36 lit_nat15) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat18 lit_nat7) (Tb1eq (Teqtr (Taddb01 lit_nat9 lit_nat3) (Tb1eq (Teqtr (Taddb11 lit_nat4 lit_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 lit_nat2 pZeroNat) (Tb1eq (Tadd0 lit_nat2)))) (Teqtr (Tsucb1 lit_nat2) (Tb0eq (Tsucb0 lit_nat1))))))))))) (Teqtr (Tsucb1 lit_nat25) (Tb0eq (Teqtr (Tsucb1 lit_nat12) (Tb0eq (Tsucb0 lit_nat6))))))))))))
					pi pv)))))
