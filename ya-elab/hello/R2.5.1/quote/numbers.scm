# Transpiled from R2.5.1/quote/numbers.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 quote numbers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 quote lemmas) F) R2.5.1/quote/lemmas:))
	(export F)
	(begin
		(define F (unit "R2.5.1/quote/numbers.mm1"))
		(import-unit F R2.5.1/quote/lemmas:F)
		(def F quote_swapData () class
			#"(bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) (Tb1 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))")
		(theorem F quoteN_nat1 () #"pNat (Tb1 mz)"
			'(gd1 pZeroNat))
		(theorem F quoteN_nat3 () #"pNat (Tb1 (Tb1 mz))"
			'(gd1 quoteN_nat1))
		(theorem F quoteN_nat7 () #"pNat (Tb1 (Tb1 (Tb1 mz)))"
			'(gd1 quoteN_nat3))
		(theorem F quoteN_nat15 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			'(gd1 quoteN_nat7))
		(theorem F quoteN_nat31 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd1 quoteN_nat15))
		(theorem F quoteN_nat62 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 quoteN_nat31))
		(theorem F quoteN_nat2 () #"pNat (Tb0 (Tb1 mz))"
			'(gd0 quoteN_nat1))
		(theorem F quoteN_nat30 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd0 quoteN_nat15))
		(theorem F quoteN_nat4 () #"pNat (Tb0 (Tb0 (Tb1 mz)))"
			'(gd0 quoteN_nat2))
		(theorem F quoteN_nat8 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(gd0 quoteN_nat4))
		(theorem F quoteN_nat16 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd0 quoteN_nat8))
		(theorem F quoteN_nat5 () #"pNat (Tb1 (Tb0 (Tb1 mz)))"
			'(gd1 quoteN_nat2))
		(theorem F quoteN_nat10 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(gd0 quoteN_nat5))
		(theorem F quoteN_nat6 () #"pNat (Tb0 (Tb1 (Tb1 mz)))"
			'(gd0 quoteN_nat3))
		(theorem F quoteN_nat12 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(gd0 quoteN_nat6))
		(theorem F quoteN_nat13 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'(gd1 quoteN_nat6))
		(theorem F quoteN_nat32 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 quoteN_nat16))
		(theorem F quoteN_nat64 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 quoteN_nat32))
		(theorem F quoteN_nat63 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 quoteN_nat31))
		(theorem F quoteN_nat127 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd1 quoteN_nat63))
		(theorem F quoteN_nat255 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))"
			'(gd1 quoteN_nat127))
		(theorem F quoteN_nat511 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))"
			'(gd1 quoteN_nat255))
		(theorem F quoteN_nat1023 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))"
			'(gd1 quoteN_nat511))
		(theorem F quoteN_nat2047 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))"
			'(gd1 quoteN_nat1023))
		(theorem F quoteN_nat4095 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))"
			'(gd1 quoteN_nat2047))
		(theorem F quoteN_nat8191 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))"
			'(gd1 quoteN_nat4095))
		(theorem F quoteN_nat16383 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))"
			'(gd1 quoteN_nat8191))
		(theorem F quoteN_nat32767 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))"
			'(gd1 quoteN_nat16383))
		(theorem F quoteN_nat65535 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))"
			'(gd1 quoteN_nat32767))
		(theorem F quoteN_nat131071 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))"
			'(gd1 quoteN_nat65535))
		(theorem F quoteN_nat262143 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))"
			'(gd1 quoteN_nat131071))
		(theorem F quoteN_nat524287 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))"
			'(gd1 quoteN_nat262143))
		(theorem F quoteN_nat1048575 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))"
			'(gd1 quoteN_nat524287))
		(theorem F quoteN_nat2097151 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))"
			'(gd1 quoteN_nat1048575))
		(theorem F quoteN_nat4194303 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))"
			'(gd1 quoteN_nat2097151))
		(theorem F quoteN_nat8388607 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))"
			'(gd1 quoteN_nat4194303))
		(theorem F quoteN_nat16777215 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))"
			'(gd1 quoteN_nat8388607))
		(theorem F quoteN_nat33554431 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))"
			'(gd1 quoteN_nat16777215))
		(theorem F quoteN_nat67108863 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))"
			'(gd1 quoteN_nat33554431))
		(theorem F quoteN_nat134217727 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))"
			'(gd1 quoteN_nat67108863))
		(theorem F quoteN_nat268435455 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat134217727))
		(theorem F quoteN_nat536870911 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat268435455))
		(theorem F quoteN_nat1073741823 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat536870911))
		(theorem F quoteN_nat2147483647 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat1073741823))
		(theorem F quoteN_nat4294967295 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat2147483647))
		(theorem F quoteN_nat8589934591 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat4294967295))
		(theorem F quoteN_nat17179869183 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat8589934591))
		(theorem F quoteN_nat34359738367 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat17179869183))
		(theorem F quoteN_nat68719476735 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat34359738367))
		(theorem F quoteN_nat137438953471 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat68719476735))
		(theorem F quoteN_nat274877906943 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat137438953471))
		(theorem F quoteN_nat549755813887 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat274877906943))
		(theorem F quoteN_nat1099511627775 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat549755813887))
		(theorem F quoteN_nat2199023255551 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat1099511627775))
		(theorem F quoteN_nat4398046511103 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat2199023255551))
		(theorem F quoteN_nat8796093022207 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat4398046511103))
		(theorem F quoteN_nat17592186044415 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat8796093022207))
		(theorem F quoteN_nat35184372088831 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat17592186044415))
		(theorem F quoteN_nat70368744177663 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat35184372088831))
		(theorem F quoteN_nat140737488355327 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat70368744177663))
		(theorem F quoteN_nat281474976710655 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat140737488355327))
		(theorem F quoteN_nat562949953421311 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat281474976710655))
		(theorem F quoteN_nat1125899906842623 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat562949953421311))
		(theorem F quoteN_nat2251799813685247 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat1125899906842623))
		(theorem F quoteN_nat4503599627370495 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat2251799813685247))
		(theorem F quoteN_nat9007199254740991 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat4503599627370495))
		(theorem F quoteN_nat18014398509481983 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat9007199254740991))
		(theorem F quoteN_nat36028797018963967 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat18014398509481983))
		(theorem F quoteN_nat72057594037927935 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat36028797018963967))
		(theorem F quoteN_nat144115188075855871 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat72057594037927935))
		(theorem F quoteN_nat288230376151711743 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat144115188075855871))
		(theorem F quoteN_nat576460752303423487 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat288230376151711743))
		(theorem F quoteN_nat1152921504606846975 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat576460752303423487))
		(theorem F quoteN_nat2305843009213693951 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat1152921504606846975))
		(theorem F quoteN_nat4611686018427387902 ()
			#"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd0 quoteN_nat2305843009213693951))
		(theorem F quoteN_nat9223372036854775805 ()
			#"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat4611686018427387902))
		(theorem F quoteN_nat18446744073709551610 ()
			#"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd0 quoteN_nat9223372036854775805))
		(theorem F quoteN_nat2305843009213693950 ()
			#"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd0 quoteN_nat1152921504606846975))
		(theorem F quoteN_nat4611686018427387901 ()
			#"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat2305843009213693950))
		(theorem F quoteN_nat9223372036854775802 ()
			#"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd0 quoteN_nat4611686018427387901))
		(theorem F quoteN_nat18446744073709551605 ()
			#"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat9223372036854775802))
		(theorem F quoteN_nat4611686018427387903 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat2305843009213693951))
		(theorem F quoteN_nat4611686018427387900 ()
			#"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd0 quoteN_nat2305843009213693950))
		(theorem F quoteN_nat9223372036854775801 ()
			#"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat4611686018427387900))
		(theorem F quoteN_nat18446744073709551603 ()
			#"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 quoteN_nat9223372036854775801))
		(theorem F quoteN_nat18446744073709551602 ()
			#"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd0 quoteN_nat9223372036854775801))
		(theorem F quoteN_nat14 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			'(gd0 quoteN_nat7))
		(theorem F quoteN_nat29 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd1 quoteN_nat14))
		(theorem F quoteN_nat58 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 quoteN_nat29))
		(theorem F quoteN_nat116 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 quoteN_nat58))
		(theorem F quoteN_nat17 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd1 quoteN_nat8))
		(theorem F quoteN_nat34 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 quoteN_nat17))
		(theorem F quoteN_nat69 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 quoteN_nat34))
		(theorem F quoteN_nat139 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 quoteN_nat69))
		(theorem F quoteN_nat24 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd0 quoteN_nat12))
		(theorem F quoteN_nat48 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 quoteN_nat24))
		(theorem F quoteN_nat97 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 quoteN_nat48))
		(theorem F quoteN_nat9 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			'(gd1 quoteN_nat4))
		(theorem F quoteN_nat19 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd1 quoteN_nat9))
		(theorem F quoteN_nat39 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd1 quoteN_nat19))
		(theorem F quoteN_nat79 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 quoteN_nat39))
		(theorem F quoteN_nat158 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 quoteN_nat79))
		(theorem F quoteN_nat49 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 quoteN_nat24))
		(theorem F quoteN_nat26 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd0 quoteN_nat13))
		(theorem F quoteN_nat52 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 quoteN_nat26))
		(theorem F quoteN_nat105 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 quoteN_nat52))
		(theorem F quoteN_nat18 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd0 quoteN_nat9))
		(theorem F quoteN_nat37 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd1 quoteN_nat18))
		(theorem F quoteN_nat75 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 quoteN_nat37))
		(theorem F quoteN_nat150 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 quoteN_nat75))
		(theorem F quoteN_nat53 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 quoteN_nat26))
		(theorem F quoteN_nat27 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd1 quoteN_nat13))
		(theorem F quoteN_nat54 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 quoteN_nat27))
		(theorem F quoteN_nat108 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 quoteN_nat54))
		(theorem F quoteN_nat36 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 quoteN_nat18))
		(theorem F quoteN_nat73 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 quoteN_nat36))
		(theorem F quoteN_nat147 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 quoteN_nat73))
		(theorem F quoteN_nat61 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 quoteN_nat30))
		(theorem F quoteN_nat122 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 quoteN_nat61))
		(theorem F quoteN_nat245 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))"
			'(gd1 quoteN_nat122))
		(theorem F quoteN_nat104 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 quoteN_nat52))
		(theorem F quoteN_nat151 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 quoteN_nat75))
		(theorem F quoteN_nat25 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd1 quoteN_nat12))
		(theorem F quoteN_nat50 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 quoteN_nat25))
		(theorem F quoteN_nat101 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 quoteN_nat50))
		(theorem F quoteN_nat38 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 quoteN_nat19))
		(theorem F quoteN_nat77 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 quoteN_nat38))
		(theorem F quoteN_nat154 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 quoteN_nat77))
		(theorem F quoteN_nat51 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 quoteN_nat25))
		(theorem F quoteN_nat100 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 quoteN_nat50))
		(theorem F quoteN_nat155 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 quoteN_nat77))
		(theorem F quoteN_nat55 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 quoteN_nat27))
		(theorem F quoteN_nat111 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 quoteN_nat55))
		(theorem F quoteN_nat223 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))"
			'(gd1 quoteN_nat111))
		(theorem F quote_lt1w64 () #"paLT (Tb1 mz) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gLt quoteN_nat62
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))
					(Teqtr (Taddb00 quoteN_nat1 quoteN_nat31)
						(Tb0eq
							(Teqtr (Taddb11 pZeroNat quoteN_nat15)
								(Tb0eq (Teqtr (Tsuceq (Tadd01 quoteN_nat15)) (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))
		(theorem F quote_lt1w2 () #"paLT (Tb1 mz) (Tb0 (Tb1 mz))"
			'(gLt pZeroNat
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))) (Tadd0 quoteN_nat2))))
		(theorem F quote_lt0w1 () #"paLT mz (Tb1 mz)"
			'(gLt pZeroNat (Teqtr (Taddeq1 (Teqcom Tb10)) (Tadd0 quoteN_nat1))))
		(theorem F quote_lt0w2 () #"paLT mz (Tb0 (Tb1 mz))"
			'(gLt quoteN_nat1
				(Teqtr (Taddeq1 (Teqcom Tb10))
					(Teqtr (Taddb11 pZeroNat pZeroNat)
						(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))
		(theorem F quote_lt1w32 () #"paLT (Tb1 mz) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gLt quoteN_nat30
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))
					(Teqtr (Taddb00 quoteN_nat1 quoteN_nat15)
						(Tb0eq
							(Teqtr (Taddb11 pZeroNat quoteN_nat7)
								(Tb0eq (Teqtr (Tsuceq (Tadd01 quoteN_nat7)) (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))
		(theorem F quote_lt32w64 ()
			#"paLT (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gLt quoteN_nat31
				(Teqtr (Taddeq1 (Tsucb0 quoteN_nat16))
					(Teqtr (Taddb11 quoteN_nat16 quoteN_nat15)
						(Tb0eq
							(Teqtr
								(Tsuceq (Teqtr (Taddb01 quoteN_nat8 quoteN_nat7) (Tb1eq (Teqtr (Taddb01 quoteN_nat4 quoteN_nat3) (Tb1eq (Teqtr (Taddb01 quoteN_nat2 quoteN_nat1) (Tb1eq (Teqtr (Taddb01 quoteN_nat1 pZeroNat) (Tb1eq (Tadd0 quoteN_nat1))))))))))
								(Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))
		(theorem F quote_nat2 () #"pNat (Tb0 (Tb1 mz))"
			'quoteN_nat2)
		(theorem F quote_nat5 () #"pNat (Tb1 (Tb0 (Tb1 mz)))"
			'quoteN_nat5)
		(theorem F quote_nat10 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'quoteN_nat10)
		(theorem F quote_nat12 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'quoteN_nat12)
		(theorem F quote_nat13 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'quoteN_nat13)
		(theorem F quote_nat32 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'quoteN_nat32)
		(theorem F quote_nat64 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'quoteN_nat64)
		(theorem F quote_word5 () #"paLT (Tb1 (Tb0 (Tb1 mz))) word_mod64"
			'(gLt quoteN_nat18446744073709551610
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 quoteN_nat2) (Tb0eq (Tsucb0 quoteN_nat1))))
					(Teqtr (Taddb00 quoteN_nat3 quoteN_nat9223372036854775805)
						(Tb0eq
							(Teqtr (Taddb11 quoteN_nat1 quoteN_nat4611686018427387902)
								(Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 pZeroNat quoteN_nat2305843009213693951) (Tb1eq (Tadd01 quoteN_nat2305843009213693951)))) (Teqtr (Tsucb1 quoteN_nat2305843009213693951) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1152921504606846975) (Tb0eq (Teqtr (Tsucb1 quoteN_nat576460752303423487) (Tb0eq (Teqtr (Tsucb1 quoteN_nat288230376151711743) (Tb0eq (Teqtr (Tsucb1 quoteN_nat144115188075855871) (Tb0eq (Teqtr (Tsucb1 quoteN_nat72057594037927935) (Tb0eq (Teqtr (Tsucb1 quoteN_nat36028797018963967) (Tb0eq (Teqtr (Tsucb1 quoteN_nat18014398509481983) (Tb0eq (Teqtr (Tsucb1 quoteN_nat9007199254740991) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4503599627370495) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2251799813685247) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1125899906842623) (Tb0eq (Teqtr (Tsucb1 quoteN_nat562949953421311) (Tb0eq (Teqtr (Tsucb1 quoteN_nat281474976710655) (Tb0eq (Teqtr (Tsucb1 quoteN_nat140737488355327) (Tb0eq (Teqtr (Tsucb1 quoteN_nat70368744177663) (Tb0eq (Teqtr (Tsucb1 quoteN_nat35184372088831) (Tb0eq (Teqtr (Tsucb1 quoteN_nat17592186044415) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8796093022207) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4398046511103) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2199023255551) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1099511627775) (Tb0eq (Teqtr (Tsucb1 quoteN_nat549755813887) (Tb0eq (Teqtr (Tsucb1 quoteN_nat274877906943) (Tb0eq (Teqtr (Tsucb1 quoteN_nat137438953471) (Tb0eq (Teqtr (Tsucb1 quoteN_nat68719476735) (Tb0eq (Teqtr (Tsucb1 quoteN_nat34359738367) (Tb0eq (Teqtr (Tsucb1 quoteN_nat17179869183) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8589934591) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4294967295) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2147483647) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1073741823) (Tb0eq (Teqtr (Tsucb1 quoteN_nat536870911) (Tb0eq (Teqtr (Tsucb1 quoteN_nat268435455) (Tb0eq (Teqtr (Tsucb1 quoteN_nat134217727) (Tb0eq (Teqtr (Tsucb1 quoteN_nat67108863) (Tb0eq (Teqtr (Tsucb1 quoteN_nat33554431) (Tb0eq (Teqtr (Tsucb1 quoteN_nat16777215) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8388607) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4194303) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2097151) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1048575) (Tb0eq (Teqtr (Tsucb1 quoteN_nat524287) (Tb0eq (Teqtr (Tsucb1 quoteN_nat262143) (Tb0eq (Teqtr (Tsucb1 quoteN_nat131071) (Tb0eq (Teqtr (Tsucb1 quoteN_nat65535) (Tb0eq (Teqtr (Tsucb1 quoteN_nat32767) (Tb0eq (Teqtr (Tsucb1 quoteN_nat16383) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8191) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4095) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2047) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1023) (Tb0eq (Teqtr (Tsucb1 quoteN_nat511) (Tb0eq (Teqtr (Tsucb1 quoteN_nat255) (Tb0eq (Teqtr (Tsucb1 quoteN_nat127) (Tb0eq (Teqtr (Tsucb1 quoteN_nat63) (Tb0eq (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F quote_word10 () #"paLT (Tb0 (Tb1 (Tb0 (Tb1 mz)))) word_mod64"
			'(gLt quoteN_nat18446744073709551605
				(Teqtr (Taddeq1 (Tsucb0 quoteN_nat5))
					(Teqtr (Taddb11 quoteN_nat5 quoteN_nat9223372036854775802)
						(Tb0eq
							(Teqtr
								(Tsuceq (Teqtr (Taddb10 quoteN_nat2 quoteN_nat4611686018427387901) (Tb1eq (Teqtr (Taddb01 quoteN_nat1 quoteN_nat2305843009213693950) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat1152921504606846975) (Tb1eq (Tadd01 quoteN_nat1152921504606846975))))))))
								(Teqtr (Tsucb1 quoteN_nat4611686018427387903) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2305843009213693951) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1152921504606846975) (Tb0eq (Teqtr (Tsucb1 quoteN_nat576460752303423487) (Tb0eq (Teqtr (Tsucb1 quoteN_nat288230376151711743) (Tb0eq (Teqtr (Tsucb1 quoteN_nat144115188075855871) (Tb0eq (Teqtr (Tsucb1 quoteN_nat72057594037927935) (Tb0eq (Teqtr (Tsucb1 quoteN_nat36028797018963967) (Tb0eq (Teqtr (Tsucb1 quoteN_nat18014398509481983) (Tb0eq (Teqtr (Tsucb1 quoteN_nat9007199254740991) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4503599627370495) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2251799813685247) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1125899906842623) (Tb0eq (Teqtr (Tsucb1 quoteN_nat562949953421311) (Tb0eq (Teqtr (Tsucb1 quoteN_nat281474976710655) (Tb0eq (Teqtr (Tsucb1 quoteN_nat140737488355327) (Tb0eq (Teqtr (Tsucb1 quoteN_nat70368744177663) (Tb0eq (Teqtr (Tsucb1 quoteN_nat35184372088831) (Tb0eq (Teqtr (Tsucb1 quoteN_nat17592186044415) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8796093022207) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4398046511103) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2199023255551) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1099511627775) (Tb0eq (Teqtr (Tsucb1 quoteN_nat549755813887) (Tb0eq (Teqtr (Tsucb1 quoteN_nat274877906943) (Tb0eq (Teqtr (Tsucb1 quoteN_nat137438953471) (Tb0eq (Teqtr (Tsucb1 quoteN_nat68719476735) (Tb0eq (Teqtr (Tsucb1 quoteN_nat34359738367) (Tb0eq (Teqtr (Tsucb1 quoteN_nat17179869183) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8589934591) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4294967295) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2147483647) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1073741823) (Tb0eq (Teqtr (Tsucb1 quoteN_nat536870911) (Tb0eq (Teqtr (Tsucb1 quoteN_nat268435455) (Tb0eq (Teqtr (Tsucb1 quoteN_nat134217727) (Tb0eq (Teqtr (Tsucb1 quoteN_nat67108863) (Tb0eq (Teqtr (Tsucb1 quoteN_nat33554431) (Tb0eq (Teqtr (Tsucb1 quoteN_nat16777215) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8388607) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4194303) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2097151) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1048575) (Tb0eq (Teqtr (Tsucb1 quoteN_nat524287) (Tb0eq (Teqtr (Tsucb1 quoteN_nat262143) (Tb0eq (Teqtr (Tsucb1 quoteN_nat131071) (Tb0eq (Teqtr (Tsucb1 quoteN_nat65535) (Tb0eq (Teqtr (Tsucb1 quoteN_nat32767) (Tb0eq (Teqtr (Tsucb1 quoteN_nat16383) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8191) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4095) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2047) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1023) (Tb0eq (Teqtr (Tsucb1 quoteN_nat511) (Tb0eq (Teqtr (Tsucb1 quoteN_nat255) (Tb0eq (Teqtr (Tsucb1 quoteN_nat127) (Tb0eq (Teqtr (Tsucb1 quoteN_nat63) (Tb0eq (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F quote_word12 () #"paLT (Tb0 (Tb0 (Tb1 (Tb1 mz)))) word_mod64"
			'(gLt quoteN_nat18446744073709551603
				(Teqtr (Taddeq1 (Tsucb0 quoteN_nat6))
					(Teqtr (Taddb11 quoteN_nat6 quoteN_nat9223372036854775801)
						(Tb0eq
							(Teqtr
								(Tsuceq (Teqtr (Taddb01 quoteN_nat3 quoteN_nat4611686018427387900) (Tb1eq (Teqtr (Taddb10 quoteN_nat1 quoteN_nat2305843009213693950) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat1152921504606846975) (Tb1eq (Tadd01 quoteN_nat1152921504606846975))))))))
								(Teqtr (Tsucb1 quoteN_nat4611686018427387903) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2305843009213693951) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1152921504606846975) (Tb0eq (Teqtr (Tsucb1 quoteN_nat576460752303423487) (Tb0eq (Teqtr (Tsucb1 quoteN_nat288230376151711743) (Tb0eq (Teqtr (Tsucb1 quoteN_nat144115188075855871) (Tb0eq (Teqtr (Tsucb1 quoteN_nat72057594037927935) (Tb0eq (Teqtr (Tsucb1 quoteN_nat36028797018963967) (Tb0eq (Teqtr (Tsucb1 quoteN_nat18014398509481983) (Tb0eq (Teqtr (Tsucb1 quoteN_nat9007199254740991) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4503599627370495) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2251799813685247) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1125899906842623) (Tb0eq (Teqtr (Tsucb1 quoteN_nat562949953421311) (Tb0eq (Teqtr (Tsucb1 quoteN_nat281474976710655) (Tb0eq (Teqtr (Tsucb1 quoteN_nat140737488355327) (Tb0eq (Teqtr (Tsucb1 quoteN_nat70368744177663) (Tb0eq (Teqtr (Tsucb1 quoteN_nat35184372088831) (Tb0eq (Teqtr (Tsucb1 quoteN_nat17592186044415) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8796093022207) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4398046511103) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2199023255551) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1099511627775) (Tb0eq (Teqtr (Tsucb1 quoteN_nat549755813887) (Tb0eq (Teqtr (Tsucb1 quoteN_nat274877906943) (Tb0eq (Teqtr (Tsucb1 quoteN_nat137438953471) (Tb0eq (Teqtr (Tsucb1 quoteN_nat68719476735) (Tb0eq (Teqtr (Tsucb1 quoteN_nat34359738367) (Tb0eq (Teqtr (Tsucb1 quoteN_nat17179869183) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8589934591) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4294967295) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2147483647) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1073741823) (Tb0eq (Teqtr (Tsucb1 quoteN_nat536870911) (Tb0eq (Teqtr (Tsucb1 quoteN_nat268435455) (Tb0eq (Teqtr (Tsucb1 quoteN_nat134217727) (Tb0eq (Teqtr (Tsucb1 quoteN_nat67108863) (Tb0eq (Teqtr (Tsucb1 quoteN_nat33554431) (Tb0eq (Teqtr (Tsucb1 quoteN_nat16777215) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8388607) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4194303) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2097151) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1048575) (Tb0eq (Teqtr (Tsucb1 quoteN_nat524287) (Tb0eq (Teqtr (Tsucb1 quoteN_nat262143) (Tb0eq (Teqtr (Tsucb1 quoteN_nat131071) (Tb0eq (Teqtr (Tsucb1 quoteN_nat65535) (Tb0eq (Teqtr (Tsucb1 quoteN_nat32767) (Tb0eq (Teqtr (Tsucb1 quoteN_nat16383) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8191) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4095) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2047) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1023) (Tb0eq (Teqtr (Tsucb1 quoteN_nat511) (Tb0eq (Teqtr (Tsucb1 quoteN_nat255) (Tb0eq (Teqtr (Tsucb1 quoteN_nat127) (Tb0eq (Teqtr (Tsucb1 quoteN_nat63) (Tb0eq (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F quote_word13 () #"paLT (Tb1 (Tb0 (Tb1 (Tb1 mz)))) word_mod64"
			'(gLt quoteN_nat18446744073709551602
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 quoteN_nat6) (Tb0eq (Tsucb0 quoteN_nat3))))
					(Teqtr (Taddb00 quoteN_nat7 quoteN_nat9223372036854775801)
						(Tb0eq
							(Teqtr (Taddb11 quoteN_nat3 quoteN_nat4611686018427387900)
								(Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 quoteN_nat1 quoteN_nat2305843009213693950) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat1152921504606846975) (Tb1eq (Tadd01 quoteN_nat1152921504606846975)))))) (Teqtr (Tsucb1 quoteN_nat2305843009213693951) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1152921504606846975) (Tb0eq (Teqtr (Tsucb1 quoteN_nat576460752303423487) (Tb0eq (Teqtr (Tsucb1 quoteN_nat288230376151711743) (Tb0eq (Teqtr (Tsucb1 quoteN_nat144115188075855871) (Tb0eq (Teqtr (Tsucb1 quoteN_nat72057594037927935) (Tb0eq (Teqtr (Tsucb1 quoteN_nat36028797018963967) (Tb0eq (Teqtr (Tsucb1 quoteN_nat18014398509481983) (Tb0eq (Teqtr (Tsucb1 quoteN_nat9007199254740991) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4503599627370495) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2251799813685247) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1125899906842623) (Tb0eq (Teqtr (Tsucb1 quoteN_nat562949953421311) (Tb0eq (Teqtr (Tsucb1 quoteN_nat281474976710655) (Tb0eq (Teqtr (Tsucb1 quoteN_nat140737488355327) (Tb0eq (Teqtr (Tsucb1 quoteN_nat70368744177663) (Tb0eq (Teqtr (Tsucb1 quoteN_nat35184372088831) (Tb0eq (Teqtr (Tsucb1 quoteN_nat17592186044415) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8796093022207) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4398046511103) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2199023255551) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1099511627775) (Tb0eq (Teqtr (Tsucb1 quoteN_nat549755813887) (Tb0eq (Teqtr (Tsucb1 quoteN_nat274877906943) (Tb0eq (Teqtr (Tsucb1 quoteN_nat137438953471) (Tb0eq (Teqtr (Tsucb1 quoteN_nat68719476735) (Tb0eq (Teqtr (Tsucb1 quoteN_nat34359738367) (Tb0eq (Teqtr (Tsucb1 quoteN_nat17179869183) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8589934591) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4294967295) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2147483647) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1073741823) (Tb0eq (Teqtr (Tsucb1 quoteN_nat536870911) (Tb0eq (Teqtr (Tsucb1 quoteN_nat268435455) (Tb0eq (Teqtr (Tsucb1 quoteN_nat134217727) (Tb0eq (Teqtr (Tsucb1 quoteN_nat67108863) (Tb0eq (Teqtr (Tsucb1 quoteN_nat33554431) (Tb0eq (Teqtr (Tsucb1 quoteN_nat16777215) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8388607) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4194303) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2097151) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1048575) (Tb0eq (Teqtr (Tsucb1 quoteN_nat524287) (Tb0eq (Teqtr (Tsucb1 quoteN_nat262143) (Tb0eq (Teqtr (Tsucb1 quoteN_nat131071) (Tb0eq (Teqtr (Tsucb1 quoteN_nat65535) (Tb0eq (Teqtr (Tsucb1 quoteN_nat32767) (Tb0eq (Teqtr (Tsucb1 quoteN_nat16383) (Tb0eq (Teqtr (Tsucb1 quoteN_nat8191) (Tb0eq (Teqtr (Tsucb1 quoteN_nat4095) (Tb0eq (Teqtr (Tsucb1 quoteN_nat2047) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1023) (Tb0eq (Teqtr (Tsucb1 quoteN_nat511) (Tb0eq (Teqtr (Tsucb1 quoteN_nat255) (Tb0eq (Teqtr (Tsucb1 quoteN_nat127) (Tb0eq (Teqtr (Tsucb1 quoteN_nat63) (Tb0eq (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F quote_lt12w13 () #"paLT (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'(gLt pZeroNat (Teqtr (Taddeq1 (Tsucb0 quoteN_nat6)) (Tadd0 quoteN_nat13))))
		(theorem F quote_lt5w12 () #"paLT (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(gLt quoteN_nat6
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 quoteN_nat2) (Tb0eq (Tsucb0 quoteN_nat1))))
					(Teqtr (Taddb00 quoteN_nat3 quoteN_nat3)
						(Tb0eq
							(Teqtr (Taddb11 quoteN_nat1 quoteN_nat1)
								(Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 quoteN_nat1)))))))))
		(theorem F quote_lt5w10 () #"paLT (Tb1 (Tb0 (Tb1 mz))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(gLt quoteN_nat4
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 quoteN_nat2) (Tb0eq (Tsucb0 quoteN_nat1))))
					(Teqtr (Taddb00 quoteN_nat3 quoteN_nat2)
						(Tb0eq
							(Teqtr (Taddb10 quoteN_nat1 quoteN_nat1)
								(Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))
		(theorem F quote_add0w12 () #"pAdd mz (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(Tadd01 quoteN_nat12))
		(theorem F quote_add0w13 () #"pAdd mz (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'(Tadd01 quoteN_nat13))
		(theorem F quote_add0w5 () #"pAdd mz (Tb1 (Tb0 (Tb1 mz))) = (Tb1 (Tb0 (Tb1 mz)))"
			'(Tadd01 quoteN_nat5))
		(theorem F quote_add5w5 ()
			#"pAdd (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb1 mz))) = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(Teqtr (Taddb11 quoteN_nat2 quoteN_nat2)
				(Tb0eq
					(Teqtr
						(Tsuceq
							(Teqtr (Taddb00 quoteN_nat1 quoteN_nat1)
								(Tb0eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))
						(Tsucb0 quoteN_nat2)))))
		(theorem F quote_swapSeq () #"bytes_seq quote_swapData (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(lit_seqLen
				(Teqtr (Taddb11 quoteN_nat2 quoteN_nat2)
					(Tb0eq
						(Teqtr
							(Tsuceq
								(Teqtr (Taddb00 quoteN_nat1 quoteN_nat1) (Tb0eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))
							(Tsucb0 quoteN_nat2))))
				(bytes_catSeq
					(lit_seqLen
						(Teqtr (Taddb01 quoteN_nat1 quoteN_nat1)
							(Tb1eq
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))
						(bytes_catSeq
							(lit_seqLen
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC quoteN_nat116 (gLt quoteN_nat139 (Teqtr (Taddeq1 (Tsucb0 quoteN_nat58)) (Teqtr (Taddb11 quoteN_nat58 quoteN_nat69) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 quoteN_nat29 quoteN_nat34) (Tb1eq (Teqtr (Taddb10 quoteN_nat14 quoteN_nat17) (Tb1eq (Teqtr (Taddb01 quoteN_nat7 quoteN_nat8) (Tb1eq (Teqtr (Taddb10 quoteN_nat3 quoteN_nat4) (Tb1eq (Teqtr (Taddb10 quoteN_nat1 quoteN_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat1) (Tb1eq (Tadd01 quoteN_nat1)))))))))))))) (Teqtr (Tsucb1 quoteN_nat63) (Tb0eq (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC quoteN_nat97 (gLt quoteN_nat158 (Teqtr (Taddeq1 (Teqtr (Tsucb1 quoteN_nat48) (Tb0eq (Tsucb0 quoteN_nat24)))) (Teqtr (Taddb00 quoteN_nat49 quoteN_nat79) (Tb0eq (Teqtr (Taddb11 quoteN_nat24 quoteN_nat39) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 quoteN_nat12 quoteN_nat19) (Tb1eq (Teqtr (Taddb01 quoteN_nat6 quoteN_nat9) (Tb1eq (Teqtr (Taddb01 quoteN_nat3 quoteN_nat4) (Tb1eq (Teqtr (Taddb10 quoteN_nat1 quoteN_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat1) (Tb1eq (Tadd01 quoteN_nat1)))))))))))) (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))
							(lit_seqLen (Teqtr (Taddb10 pZeroNat quoteN_nat1) (Tb1eq (Tadd01 quoteN_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC quoteN_nat105 (gLt quoteN_nat150 (Teqtr (Taddeq1 (Teqtr (Tsucb1 quoteN_nat52) (Tb0eq (Tsucb0 quoteN_nat26)))) (Teqtr (Taddb00 quoteN_nat53 quoteN_nat75) (Tb0eq (Teqtr (Taddb11 quoteN_nat26 quoteN_nat37) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 quoteN_nat13 quoteN_nat18) (Tb1eq (Teqtr (Taddb10 quoteN_nat6 quoteN_nat9) (Tb1eq (Teqtr (Taddb01 quoteN_nat3 quoteN_nat4) (Tb1eq (Teqtr (Taddb10 quoteN_nat1 quoteN_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat1) (Tb1eq (Tadd01 quoteN_nat1)))))))))))) (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC quoteN_nat108 (gLt quoteN_nat147 (Teqtr (Taddeq1 (Tsucb0 quoteN_nat54)) (Teqtr (Taddb11 quoteN_nat54 quoteN_nat73) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 quoteN_nat27 quoteN_nat36) (Tb1eq (Teqtr (Taddb10 quoteN_nat13 quoteN_nat18) (Tb1eq (Teqtr (Taddb10 quoteN_nat6 quoteN_nat9) (Tb1eq (Teqtr (Taddb01 quoteN_nat3 quoteN_nat4) (Tb1eq (Teqtr (Taddb10 quoteN_nat1 quoteN_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat1) (Tb1eq (Tadd01 quoteN_nat1)))))))))))))) (Teqtr (Tsucb1 quoteN_nat63) (Tb0eq (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC quoteN_nat10 (gLt quoteN_nat245 (Teqtr (Taddeq1 (Tsucb0 quoteN_nat5)) (Teqtr (Taddb11 quoteN_nat5 quoteN_nat122) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 quoteN_nat2 quoteN_nat61) (Tb1eq (Teqtr (Taddb01 quoteN_nat1 quoteN_nat30) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat15) (Tb1eq (Tadd01 quoteN_nat15)))))))) (Teqtr (Tsucb1 quoteN_nat63) (Tb0eq (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))))
					(lit_seqLen
						(Teqtr (Taddb01 quoteN_nat1 quoteN_nat1)
							(Tb1eq
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))
						(bytes_catSeq
							(lit_seqLen
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC quoteN_nat104 (gLt quoteN_nat151 (Teqtr (Taddeq1 (Tsucb0 quoteN_nat52)) (Teqtr (Taddb11 quoteN_nat52 quoteN_nat75) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 quoteN_nat26 quoteN_nat37) (Tb1eq (Teqtr (Taddb01 quoteN_nat13 quoteN_nat18) (Tb1eq (Teqtr (Taddb10 quoteN_nat6 quoteN_nat9) (Tb1eq (Teqtr (Taddb01 quoteN_nat3 quoteN_nat4) (Tb1eq (Teqtr (Taddb10 quoteN_nat1 quoteN_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat1) (Tb1eq (Tadd01 quoteN_nat1)))))))))))))) (Teqtr (Tsucb1 quoteN_nat63) (Tb0eq (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC quoteN_nat101 (gLt quoteN_nat154 (Teqtr (Taddeq1 (Teqtr (Tsucb1 quoteN_nat50) (Tb0eq (Tsucb0 quoteN_nat25)))) (Teqtr (Taddb00 quoteN_nat51 quoteN_nat77) (Tb0eq (Teqtr (Taddb11 quoteN_nat25 quoteN_nat38) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 quoteN_nat12 quoteN_nat19) (Tb1eq (Teqtr (Taddb01 quoteN_nat6 quoteN_nat9) (Tb1eq (Teqtr (Taddb01 quoteN_nat3 quoteN_nat4) (Tb1eq (Teqtr (Taddb10 quoteN_nat1 quoteN_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat1) (Tb1eq (Tadd01 quoteN_nat1)))))))))))) (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))
							(lit_seqLen (Teqtr (Taddb10 pZeroNat quoteN_nat1) (Tb1eq (Tadd01 quoteN_nat1)))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC quoteN_nat97 (gLt quoteN_nat158 (Teqtr (Taddeq1 (Teqtr (Tsucb1 quoteN_nat48) (Tb0eq (Tsucb0 quoteN_nat24)))) (Teqtr (Taddb00 quoteN_nat49 quoteN_nat79) (Tb0eq (Teqtr (Taddb11 quoteN_nat24 quoteN_nat39) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 quoteN_nat12 quoteN_nat19) (Tb1eq (Teqtr (Taddb01 quoteN_nat6 quoteN_nat9) (Tb1eq (Teqtr (Taddb01 quoteN_nat3 quoteN_nat4) (Tb1eq (Teqtr (Taddb10 quoteN_nat1 quoteN_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat1) (Tb1eq (Tadd01 quoteN_nat1)))))))))))) (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC quoteN_nat100 (gLt quoteN_nat155 (Teqtr (Taddeq1 (Tsucb0 quoteN_nat50)) (Teqtr (Taddb11 quoteN_nat50 quoteN_nat77) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 quoteN_nat25 quoteN_nat38) (Tb1eq (Teqtr (Taddb10 quoteN_nat12 quoteN_nat19) (Tb1eq (Teqtr (Taddb01 quoteN_nat6 quoteN_nat9) (Tb1eq (Teqtr (Taddb01 quoteN_nat3 quoteN_nat4) (Tb1eq (Teqtr (Taddb10 quoteN_nat1 quoteN_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat1) (Tb1eq (Tadd01 quoteN_nat1)))))))))))))) (Teqtr (Tsucb1 quoteN_nat63) (Tb0eq (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC quoteN_nat32 (gLt quoteN_nat223 (Teqtr (Taddeq1 (Tsucb0 quoteN_nat16)) (Teqtr (Taddb11 quoteN_nat16 quoteN_nat111) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 quoteN_nat8 quoteN_nat55) (Tb1eq (Teqtr (Taddb01 quoteN_nat4 quoteN_nat27) (Tb1eq (Teqtr (Taddb01 quoteN_nat2 quoteN_nat13) (Tb1eq (Teqtr (Taddb01 quoteN_nat1 quoteN_nat6) (Tb1eq (Teqtr (Taddb10 pZeroNat quoteN_nat3) (Tb1eq (Tadd01 quoteN_nat3)))))))))))) (Teqtr (Tsucb1 quoteN_nat63) (Tb0eq (Teqtr (Tsucb1 quoteN_nat31) (Tb0eq (Teqtr (Tsucb1 quoteN_nat15) (Tb0eq (Teqtr (Tsucb1 quoteN_nat7) (Tb0eq (Teqtr (Tsucb1 quoteN_nat3) (Tb0eq (Teqtr (Tsucb1 quoteN_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))))))
