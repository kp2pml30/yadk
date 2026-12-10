# Transpiled from widths.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (r111 widths)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (r111 power) F) power:))
	(export F)
	(begin
		(define F (unit "widths.mm1"))
		(import-unit F power:F)
		(theorem F gd0 ((X class) (h #"pNat X")) #"pNat (Tb0 X)"
			'(pAddNat h h))
		(theorem F gd1 ((X class) (h #"pNat X")) #"pNat (Tb1 X)"
			'(pSuccNat (gd0 h)))
		(def F u1 () class #"Tb1 mz")
		(theorem F tu1 () #"pNat u1"
			'(gd1 pZeroNat))
		(def F u2 () class #"Tb0 u1")
		(theorem F tu2 () #"pNat u2"
			'(gd0 tu1))
		(def F word_mod1 () class #"u2")
		(theorem F pub word_mod1Nat () #"pNat word_mod1"
			'tu2)
		(def F u4 () class #"Tb0 u2")
		(theorem F tu4 () #"pNat u4"
			'(gd0 tu2))
		(def F u8 () class #"Tb0 u4")
		(theorem F tu8 () #"pNat u8"
			'(gd0 tu4))
		(def F u10 () class #"Tb0 u8")
		(theorem F tu10 () #"pNat u10"
			'(gd0 tu8))
		(def F u20 () class #"Tb0 u10")
		(theorem F tu20 () #"pNat u20"
			'(gd0 tu10))
		(def F u40 () class #"Tb0 u20")
		(theorem F tu40 () #"pNat u40"
			'(gd0 tu20))
		(def F u80 () class #"Tb0 u40")
		(theorem F tu80 () #"pNat u80"
			'(gd0 tu40))
		(def F u100 () class #"Tb0 u80")
		(theorem F tu100 () #"pNat u100"
			'(gd0 tu80))
		(def F word_mod8 () class #"u100")
		(theorem F pub word_mod8Nat () #"pNat word_mod8"
			'tu100)
		(def F u200 () class #"Tb0 u100")
		(theorem F tu200 () #"pNat u200"
			'(gd0 tu100))
		(def F u400 () class #"Tb0 u200")
		(theorem F tu400 () #"pNat u400"
			'(gd0 tu200))
		(def F u800 () class #"Tb0 u400")
		(theorem F tu800 () #"pNat u800"
			'(gd0 tu400))
		(def F u1000 () class #"Tb0 u800")
		(theorem F tu1000 () #"pNat u1000"
			'(gd0 tu800))
		(def F u2000 () class #"Tb0 u1000")
		(theorem F tu2000 () #"pNat u2000"
			'(gd0 tu1000))
		(def F u4000 () class #"Tb0 u2000")
		(theorem F tu4000 () #"pNat u4000"
			'(gd0 tu2000))
		(def F u8000 () class #"Tb0 u4000")
		(theorem F tu8000 () #"pNat u8000"
			'(gd0 tu4000))
		(def F u10000 () class #"Tb0 u8000")
		(theorem F tu10000 () #"pNat u10000"
			'(gd0 tu8000))
		(def F u20000 () class #"Tb0 u10000")
		(theorem F tu20000 () #"pNat u20000"
			'(gd0 tu10000))
		(def F u40000 () class #"Tb0 u20000")
		(theorem F tu40000 () #"pNat u40000"
			'(gd0 tu20000))
		(def F u80000 () class #"Tb0 u40000")
		(theorem F tu80000 () #"pNat u80000"
			'(gd0 tu40000))
		(def F u100000 () class #"Tb0 u80000")
		(theorem F tu100000 () #"pNat u100000"
			'(gd0 tu80000))
		(def F u200000 () class #"Tb0 u100000")
		(theorem F tu200000 () #"pNat u200000"
			'(gd0 tu100000))
		(def F u400000 () class #"Tb0 u200000")
		(theorem F tu400000 () #"pNat u400000"
			'(gd0 tu200000))
		(def F u800000 () class #"Tb0 u400000")
		(theorem F tu800000 () #"pNat u800000"
			'(gd0 tu400000))
		(def F u1000000 () class #"Tb0 u800000")
		(theorem F tu1000000 () #"pNat u1000000"
			'(gd0 tu800000))
		(def F u2000000 () class #"Tb0 u1000000")
		(theorem F tu2000000 () #"pNat u2000000"
			'(gd0 tu1000000))
		(def F u4000000 () class #"Tb0 u2000000")
		(theorem F tu4000000 () #"pNat u4000000"
			'(gd0 tu2000000))
		(def F u8000000 () class #"Tb0 u4000000")
		(theorem F tu8000000 () #"pNat u8000000"
			'(gd0 tu4000000))
		(def F u10000000 () class #"Tb0 u8000000")
		(theorem F tu10000000 () #"pNat u10000000"
			'(gd0 tu8000000))
		(def F u20000000 () class #"Tb0 u10000000")
		(theorem F tu20000000 () #"pNat u20000000"
			'(gd0 tu10000000))
		(def F u40000000 () class #"Tb0 u20000000")
		(theorem F tu40000000 () #"pNat u40000000"
			'(gd0 tu20000000))
		(def F u80000000 () class #"Tb0 u40000000")
		(theorem F tu80000000 () #"pNat u80000000"
			'(gd0 tu40000000))
		(def F u100000000 () class #"Tb0 u80000000")
		(theorem F tu100000000 () #"pNat u100000000"
			'(gd0 tu80000000))
		(def F u200000000 () class #"Tb0 u100000000")
		(theorem F tu200000000 () #"pNat u200000000"
			'(gd0 tu100000000))
		(def F u400000000 () class #"Tb0 u200000000")
		(theorem F tu400000000 () #"pNat u400000000"
			'(gd0 tu200000000))
		(def F u800000000 () class #"Tb0 u400000000")
		(theorem F tu800000000 () #"pNat u800000000"
			'(gd0 tu400000000))
		(def F u1000000000 () class #"Tb0 u800000000")
		(theorem F tu1000000000 () #"pNat u1000000000"
			'(gd0 tu800000000))
		(def F u2000000000 () class #"Tb0 u1000000000")
		(theorem F tu2000000000 () #"pNat u2000000000"
			'(gd0 tu1000000000))
		(def F u4000000000 () class #"Tb0 u2000000000")
		(theorem F tu4000000000 () #"pNat u4000000000"
			'(gd0 tu2000000000))
		(def F u8000000000 () class #"Tb0 u4000000000")
		(theorem F tu8000000000 () #"pNat u8000000000"
			'(gd0 tu4000000000))
		(def F u10000000000 () class #"Tb0 u8000000000")
		(theorem F tu10000000000 () #"pNat u10000000000"
			'(gd0 tu8000000000))
		(def F u20000000000 () class #"Tb0 u10000000000")
		(theorem F tu20000000000 () #"pNat u20000000000"
			'(gd0 tu10000000000))
		(def F u40000000000 () class #"Tb0 u20000000000")
		(theorem F tu40000000000 () #"pNat u40000000000"
			'(gd0 tu20000000000))
		(def F u80000000000 () class #"Tb0 u40000000000")
		(theorem F tu80000000000 () #"pNat u80000000000"
			'(gd0 tu40000000000))
		(def F u100000000000 () class #"Tb0 u80000000000")
		(theorem F tu100000000000 () #"pNat u100000000000"
			'(gd0 tu80000000000))
		(def F u200000000000 () class #"Tb0 u100000000000")
		(theorem F tu200000000000 () #"pNat u200000000000"
			'(gd0 tu100000000000))
		(def F u400000000000 () class #"Tb0 u200000000000")
		(theorem F tu400000000000 () #"pNat u400000000000"
			'(gd0 tu200000000000))
		(def F u800000000000 () class #"Tb0 u400000000000")
		(theorem F tu800000000000 () #"pNat u800000000000"
			'(gd0 tu400000000000))
		(def F u1000000000000 () class #"Tb0 u800000000000")
		(theorem F tu1000000000000 () #"pNat u1000000000000"
			'(gd0 tu800000000000))
		(def F u2000000000000 () class #"Tb0 u1000000000000")
		(theorem F tu2000000000000 () #"pNat u2000000000000"
			'(gd0 tu1000000000000))
		(def F u4000000000000 () class #"Tb0 u2000000000000")
		(theorem F tu4000000000000 () #"pNat u4000000000000"
			'(gd0 tu2000000000000))
		(def F u8000000000000 () class #"Tb0 u4000000000000")
		(theorem F tu8000000000000 () #"pNat u8000000000000"
			'(gd0 tu4000000000000))
		(def F u10000000000000 () class #"Tb0 u8000000000000")
		(theorem F tu10000000000000 () #"pNat u10000000000000"
			'(gd0 tu8000000000000))
		(def F u20000000000000 () class #"Tb0 u10000000000000")
		(theorem F tu20000000000000 () #"pNat u20000000000000"
			'(gd0 tu10000000000000))
		(def F u40000000000000 () class #"Tb0 u20000000000000")
		(theorem F tu40000000000000 () #"pNat u40000000000000"
			'(gd0 tu20000000000000))
		(def F u80000000000000 () class #"Tb0 u40000000000000")
		(theorem F tu80000000000000 () #"pNat u80000000000000"
			'(gd0 tu40000000000000))
		(def F u100000000000000 () class #"Tb0 u80000000000000")
		(theorem F tu100000000000000 () #"pNat u100000000000000"
			'(gd0 tu80000000000000))
		(def F u200000000000000 () class #"Tb0 u100000000000000")
		(theorem F tu200000000000000 () #"pNat u200000000000000"
			'(gd0 tu100000000000000))
		(def F u400000000000000 () class #"Tb0 u200000000000000")
		(theorem F tu400000000000000 () #"pNat u400000000000000"
			'(gd0 tu200000000000000))
		(def F u800000000000000 () class #"Tb0 u400000000000000")
		(theorem F tu800000000000000 () #"pNat u800000000000000"
			'(gd0 tu400000000000000))
		(def F u1000000000000000 () class #"Tb0 u800000000000000")
		(theorem F tu1000000000000000 () #"pNat u1000000000000000"
			'(gd0 tu800000000000000))
		(def F u2000000000000000 () class #"Tb0 u1000000000000000")
		(theorem F tu2000000000000000 () #"pNat u2000000000000000"
			'(gd0 tu1000000000000000))
		(def F u4000000000000000 () class #"Tb0 u2000000000000000")
		(theorem F tu4000000000000000 () #"pNat u4000000000000000"
			'(gd0 tu2000000000000000))
		(def F u8000000000000000 () class #"Tb0 u4000000000000000")
		(theorem F tu8000000000000000 () #"pNat u8000000000000000"
			'(gd0 tu4000000000000000))
		(def F u10000000000000000 () class #"Tb0 u8000000000000000")
		(theorem F tu10000000000000000 () #"pNat u10000000000000000"
			'(gd0 tu8000000000000000))
		(def F word_mod64 () class #"u10000000000000000")
		(theorem F pub word_mod64Nat () #"pNat word_mod64"
			'tu10000000000000000)
		(theorem F pub word_bound0w1 () #"paLT (mz) (word_mod1)"
			'(gLt tu1
				(Teqtr (Taddeq1 (Teqcom Tb10))
					(Teqtr (Taddb11 pZeroNat pZeroNat)
						(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))
		(theorem F pub word_bound1w1 () #"paLT (ms mz) (word_mod1)"
			'(gLt pZeroNat
				(Teqtr
					(Taddeq1 (Teqtr (Tsuceq (Teqcom Tb10)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))
					(Tadd0 tu2))))
		(def F local u3 () class #"Tb1 u1")
		(theorem F tu3 () #"pNat u3"
			'(gd1 tu1))
		(def F local u7 () class #"Tb1 u3")
		(theorem F tu7 () #"pNat u7"
			'(gd1 tu3))
		(def F local uf () class #"Tb1 u7")
		(theorem F tuf () #"pNat uf"
			'(gd1 tu7))
		(def F local u1f () class #"Tb1 uf")
		(theorem F tu1f () #"pNat u1f"
			'(gd1 tuf))
		(def F local u3f () class #"Tb1 u1f")
		(theorem F tu3f () #"pNat u3f"
			'(gd1 tu1f))
		(def F local u7e () class #"Tb0 u3f")
		(theorem F tu7e () #"pNat u7e"
			'(gd0 tu3f))
		(def F local ufd () class #"Tb1 u7e")
		(theorem F tufd () #"pNat ufd"
			'(gd1 tu7e))
		(theorem F pub word_bound2w8 () #"paLT (word_mod1) (word_mod8)"
			'(gLt tufd
				(Teqtr (Taddeq1 (Tsucb0 tu1))
					(Teqtr (Taddb11 tu1 tu7e)
						(Tb0eq
							(Teqtr (Tsuceq (Teqtr (Taddb10 pZeroNat tu3f) (Tb1eq (Tadd01 tu3f))))
								(Teqtr (Tsucb1 tu3f)
									(Tb0eq
										(Teqtr (Tsucb1 tu1f)
											(Tb0eq
												(Teqtr (Tsucb1 tuf)
													(Tb0eq
														(Teqtr (Tsucb1 tu7)
															(Tb0eq
																(Teqtr (Tsucb1 tu3)
																	(Tb0eq
																		(Teqtr (Tsucb1 tu1)
																			(Tb0eq
																				(Teqtr (Tsucb1 pZeroNat)
																					(Tb0eq (Teqcom Tb10)))))))))))))))))))))
		(def F local u7f () class #"Tb1 u3f")
		(theorem F tu7f () #"pNat u7f"
			'(gd1 tu3f))
		(def F local uff () class #"Tb1 u7f")
		(theorem F tuff () #"pNat uff"
			'(gd1 tu7f))
		(def F local u1ff () class #"Tb1 uff")
		(theorem F tu1ff () #"pNat u1ff"
			'(gd1 tuff))
		(def F local u3ff () class #"Tb1 u1ff")
		(theorem F tu3ff () #"pNat u3ff"
			'(gd1 tu1ff))
		(def F local u7ff () class #"Tb1 u3ff")
		(theorem F tu7ff () #"pNat u7ff"
			'(gd1 tu3ff))
		(def F local ufff () class #"Tb1 u7ff")
		(theorem F tufff () #"pNat ufff"
			'(gd1 tu7ff))
		(def F local u1fff () class #"Tb1 ufff")
		(theorem F tu1fff () #"pNat u1fff"
			'(gd1 tufff))
		(def F local u3fff () class #"Tb1 u1fff")
		(theorem F tu3fff () #"pNat u3fff"
			'(gd1 tu1fff))
		(def F local u7fff () class #"Tb1 u3fff")
		(theorem F tu7fff () #"pNat u7fff"
			'(gd1 tu3fff))
		(def F local uffff () class #"Tb1 u7fff")
		(theorem F tuffff () #"pNat uffff"
			'(gd1 tu7fff))
		(def F local u1ffff () class #"Tb1 uffff")
		(theorem F tu1ffff () #"pNat u1ffff"
			'(gd1 tuffff))
		(def F local u3ffff () class #"Tb1 u1ffff")
		(theorem F tu3ffff () #"pNat u3ffff"
			'(gd1 tu1ffff))
		(def F local u7ffff () class #"Tb1 u3ffff")
		(theorem F tu7ffff () #"pNat u7ffff"
			'(gd1 tu3ffff))
		(def F local ufffff () class #"Tb1 u7ffff")
		(theorem F tufffff () #"pNat ufffff"
			'(gd1 tu7ffff))
		(def F local u1fffff () class #"Tb1 ufffff")
		(theorem F tu1fffff () #"pNat u1fffff"
			'(gd1 tufffff))
		(def F local u3fffff () class #"Tb1 u1fffff")
		(theorem F tu3fffff () #"pNat u3fffff"
			'(gd1 tu1fffff))
		(def F local u7fffff () class #"Tb1 u3fffff")
		(theorem F tu7fffff () #"pNat u7fffff"
			'(gd1 tu3fffff))
		(def F local uffffff () class #"Tb1 u7fffff")
		(theorem F tuffffff () #"pNat uffffff"
			'(gd1 tu7fffff))
		(def F local u1ffffff () class #"Tb1 uffffff")
		(theorem F tu1ffffff () #"pNat u1ffffff"
			'(gd1 tuffffff))
		(def F local u3ffffff () class #"Tb1 u1ffffff")
		(theorem F tu3ffffff () #"pNat u3ffffff"
			'(gd1 tu1ffffff))
		(def F local u7ffffff () class #"Tb1 u3ffffff")
		(theorem F tu7ffffff () #"pNat u7ffffff"
			'(gd1 tu3ffffff))
		(def F local ufffffff () class #"Tb1 u7ffffff")
		(theorem F tufffffff () #"pNat ufffffff"
			'(gd1 tu7ffffff))
		(def F local u1fffffff () class #"Tb1 ufffffff")
		(theorem F tu1fffffff () #"pNat u1fffffff"
			'(gd1 tufffffff))
		(def F local u3fffffff () class #"Tb1 u1fffffff")
		(theorem F tu3fffffff () #"pNat u3fffffff"
			'(gd1 tu1fffffff))
		(def F local u7fffffff () class #"Tb1 u3fffffff")
		(theorem F tu7fffffff () #"pNat u7fffffff"
			'(gd1 tu3fffffff))
		(def F local uffffffff () class #"Tb1 u7fffffff")
		(theorem F tuffffffff () #"pNat uffffffff"
			'(gd1 tu7fffffff))
		(def F local u1ffffffff () class #"Tb1 uffffffff")
		(theorem F tu1ffffffff () #"pNat u1ffffffff"
			'(gd1 tuffffffff))
		(def F local u3ffffffff () class #"Tb1 u1ffffffff")
		(theorem F tu3ffffffff () #"pNat u3ffffffff"
			'(gd1 tu1ffffffff))
		(def F local u7ffffffff () class #"Tb1 u3ffffffff")
		(theorem F tu7ffffffff () #"pNat u7ffffffff"
			'(gd1 tu3ffffffff))
		(def F local ufffffffff () class #"Tb1 u7ffffffff")
		(theorem F tufffffffff () #"pNat ufffffffff"
			'(gd1 tu7ffffffff))
		(def F local u1fffffffff () class #"Tb1 ufffffffff")
		(theorem F tu1fffffffff () #"pNat u1fffffffff"
			'(gd1 tufffffffff))
		(def F local u3fffffffff () class #"Tb1 u1fffffffff")
		(theorem F tu3fffffffff () #"pNat u3fffffffff"
			'(gd1 tu1fffffffff))
		(def F local u7fffffffff () class #"Tb1 u3fffffffff")
		(theorem F tu7fffffffff () #"pNat u7fffffffff"
			'(gd1 tu3fffffffff))
		(def F local uffffffffff () class #"Tb1 u7fffffffff")
		(theorem F tuffffffffff () #"pNat uffffffffff"
			'(gd1 tu7fffffffff))
		(def F local u1ffffffffff () class #"Tb1 uffffffffff")
		(theorem F tu1ffffffffff () #"pNat u1ffffffffff"
			'(gd1 tuffffffffff))
		(def F local u3ffffffffff () class #"Tb1 u1ffffffffff")
		(theorem F tu3ffffffffff () #"pNat u3ffffffffff"
			'(gd1 tu1ffffffffff))
		(def F local u7ffffffffff () class #"Tb1 u3ffffffffff")
		(theorem F tu7ffffffffff () #"pNat u7ffffffffff"
			'(gd1 tu3ffffffffff))
		(def F local ufffffffffff () class #"Tb1 u7ffffffffff")
		(theorem F tufffffffffff () #"pNat ufffffffffff"
			'(gd1 tu7ffffffffff))
		(def F local u1fffffffffff () class #"Tb1 ufffffffffff")
		(theorem F tu1fffffffffff () #"pNat u1fffffffffff"
			'(gd1 tufffffffffff))
		(def F local u3fffffffffff () class #"Tb1 u1fffffffffff")
		(theorem F tu3fffffffffff () #"pNat u3fffffffffff"
			'(gd1 tu1fffffffffff))
		(def F local u7fffffffffff () class #"Tb1 u3fffffffffff")
		(theorem F tu7fffffffffff () #"pNat u7fffffffffff"
			'(gd1 tu3fffffffffff))
		(def F local uffffffffffff () class #"Tb1 u7fffffffffff")
		(theorem F tuffffffffffff () #"pNat uffffffffffff"
			'(gd1 tu7fffffffffff))
		(def F local u1ffffffffffff () class #"Tb1 uffffffffffff")
		(theorem F tu1ffffffffffff () #"pNat u1ffffffffffff"
			'(gd1 tuffffffffffff))
		(def F local u3ffffffffffff () class #"Tb1 u1ffffffffffff")
		(theorem F tu3ffffffffffff () #"pNat u3ffffffffffff"
			'(gd1 tu1ffffffffffff))
		(def F local u7ffffffffffff () class #"Tb1 u3ffffffffffff")
		(theorem F tu7ffffffffffff () #"pNat u7ffffffffffff"
			'(gd1 tu3ffffffffffff))
		(def F local ufffffffffffff () class #"Tb1 u7ffffffffffff")
		(theorem F tufffffffffffff () #"pNat ufffffffffffff"
			'(gd1 tu7ffffffffffff))
		(def F local u1fffffffffffff () class #"Tb1 ufffffffffffff")
		(theorem F tu1fffffffffffff () #"pNat u1fffffffffffff"
			'(gd1 tufffffffffffff))
		(def F local u3fffffffffffff () class #"Tb1 u1fffffffffffff")
		(theorem F tu3fffffffffffff () #"pNat u3fffffffffffff"
			'(gd1 tu1fffffffffffff))
		(def F local u7fffffffffffff () class #"Tb1 u3fffffffffffff")
		(theorem F tu7fffffffffffff () #"pNat u7fffffffffffff"
			'(gd1 tu3fffffffffffff))
		(def F local ufffffffffffffe () class #"Tb0 u7fffffffffffff")
		(theorem F tufffffffffffffe () #"pNat ufffffffffffffe"
			'(gd0 tu7fffffffffffff))
		(def F local u1fffffffffffffd () class #"Tb1 ufffffffffffffe")
		(theorem F tu1fffffffffffffd () #"pNat u1fffffffffffffd"
			'(gd1 tufffffffffffffe))
		(def F local u3fffffffffffffb () class #"Tb1 u1fffffffffffffd")
		(theorem F tu3fffffffffffffb () #"pNat u3fffffffffffffb"
			'(gd1 tu1fffffffffffffd))
		(def F local u7fffffffffffff7 () class #"Tb1 u3fffffffffffffb")
		(theorem F tu7fffffffffffff7 () #"pNat u7fffffffffffff7"
			'(gd1 tu3fffffffffffffb))
		(def F local ufffffffffffffef () class #"Tb1 u7fffffffffffff7")
		(theorem F tufffffffffffffef () #"pNat ufffffffffffffef"
			'(gd1 tu7fffffffffffff7))
		(def F local u1fffffffffffffdf () class #"Tb1 ufffffffffffffef")
		(theorem F tu1fffffffffffffdf () #"pNat u1fffffffffffffdf"
			'(gd1 tufffffffffffffef))
		(def F local u3fffffffffffffbf () class #"Tb1 u1fffffffffffffdf")
		(theorem F tu3fffffffffffffbf () #"pNat u3fffffffffffffbf"
			'(gd1 tu1fffffffffffffdf))
		(def F local u7fffffffffffff7f () class #"Tb1 u3fffffffffffffbf")
		(theorem F tu7fffffffffffff7f () #"pNat u7fffffffffffff7f"
			'(gd1 tu3fffffffffffffbf))
		(def F local uffffffffffffff () class #"Tb1 u7fffffffffffff")
		(theorem F tuffffffffffffff () #"pNat uffffffffffffff"
			'(gd1 tu7fffffffffffff))
		(def F local u1ffffffffffffff () class #"Tb1 uffffffffffffff")
		(theorem F tu1ffffffffffffff () #"pNat u1ffffffffffffff"
			'(gd1 tuffffffffffffff))
		(def F local u3ffffffffffffff () class #"Tb1 u1ffffffffffffff")
		(theorem F tu3ffffffffffffff () #"pNat u3ffffffffffffff"
			'(gd1 tu1ffffffffffffff))
		(def F local u7ffffffffffffff () class #"Tb1 u3ffffffffffffff")
		(theorem F tu7ffffffffffffff () #"pNat u7ffffffffffffff"
			'(gd1 tu3ffffffffffffff))
		(def F local ufffffffffffffff () class #"Tb1 u7ffffffffffffff")
		(theorem F tufffffffffffffff () #"pNat ufffffffffffffff"
			'(gd1 tu7ffffffffffffff))
		(def F local u1fffffffffffffff () class #"Tb1 ufffffffffffffff")
		(theorem F tu1fffffffffffffff () #"pNat u1fffffffffffffff"
			'(gd1 tufffffffffffffff))
		(def F local u3fffffffffffffff () class #"Tb1 u1fffffffffffffff")
		(theorem F tu3fffffffffffffff () #"pNat u3fffffffffffffff"
			'(gd1 tu1fffffffffffffff))
		(def F local ufffffffffffffeff () class #"Tb1 u7fffffffffffff7f")
		(theorem F tufffffffffffffeff () #"pNat ufffffffffffffeff"
			'(gd1 tu7fffffffffffff7f))
		(theorem F pub word_bound256w64 () #"paLT (word_mod8) (word_mod64)"
			'(gLt tufffffffffffffeff
				(Teqtr (Taddeq1 (Tsucb0 tu80))
					(Teqtr (Taddb11 tu80 tu7fffffffffffff7f)
						(Tb0eq
							(Teqtr
								(Tsuceq
									(Teqtr (Taddb01 tu40 tu3fffffffffffffbf)
										(Tb1eq
											(Teqtr (Taddb01 tu20 tu1fffffffffffffdf)
												(Tb1eq
													(Teqtr (Taddb01 tu10 tufffffffffffffef)
														(Tb1eq
															(Teqtr (Taddb01 tu8 tu7fffffffffffff7)
																(Tb1eq
																	(Teqtr (Taddb01 tu4 tu3fffffffffffffb)
																		(Tb1eq
																			(Teqtr
																				(Taddb01 tu2 tu1fffffffffffffd)
																				(Tb1eq
																					(Teqtr
																						(Taddb01 tu1
																							tufffffffffffffe)
																						(Tb1eq
																							(Teqtr
																								(Taddb10
																									pZeroNat
																									tu7fffffffffffff)
																								(Tb1eq
																									(Tadd01
																										tu7fffffffffffff))))))))))))))))))
								(Teqtr (Tsucb1 tu3fffffffffffffff)
									(Tb0eq
										(Teqtr (Tsucb1 tu1fffffffffffffff)
											(Tb0eq
												(Teqtr (Tsucb1 tufffffffffffffff)
													(Tb0eq
														(Teqtr (Tsucb1 tu7ffffffffffffff)
															(Tb0eq
																(Teqtr (Tsucb1 tu3ffffffffffffff)
																	(Tb0eq
																		(Teqtr (Tsucb1 tu1ffffffffffffff)
																			(Tb0eq
																				(Teqtr
																					(Tsucb1 tuffffffffffffff)
																					(Tb0eq
																						(Teqtr
																							(Tsucb1
																								tu7fffffffffffff)
																							(Tb0eq
																								(Teqtr
																									(Tsucb1
																										tu3fffffffffffff)
																									(Tb0eq
																										(Teqtr
																											(Tsucb1
																												tu1fffffffffffff)
																											(Tb0eq
																												(Teqtr
																													(Tsucb1
																														tufffffffffffff)
																													(Tb0eq
																														(Teqtr
																															(Tsucb1
																																tu7ffffffffffff)
																															(Tb0eq
																																(Teqtr
																																	(Tsucb1
																																		tu3ffffffffffff)
																																	(Tb0eq
																																		(Teqtr
																																			(Tsucb1
																																				tu1ffffffffffff)
																																			(Tb0eq
																																				(Teqtr
																																					(Tsucb1
																																						tuffffffffffff)
																																					(Tb0eq
																																						(Teqtr
																																							(Tsucb1
																																								tu7fffffffffff)
																																							(Tb0eq
																																								(Teqtr
																																									(Tsucb1
																																										tu3fffffffffff)
																																									(Tb0eq
																																										(Teqtr
																																											(Tsucb1
																																												tu1fffffffffff)
																																											(Tb0eq
																																												(Teqtr
																																													(Tsucb1
																																														tufffffffffff)
																																													(Tb0eq
																																														(Teqtr
																																															(Tsucb1
																																																tu7ffffffffff)
																																															(Tb0eq
																																																(Teqtr
																																																	(Tsucb1
																																																		tu3ffffffffff)
																																																	(Tb0eq
																																																		(Teqtr
																																																			(Tsucb1
																																																				tu1ffffffffff)
																																																			(Tb0eq
																																																				(Teqtr
																																																					(Tsucb1
																																																						tuffffffffff)
																																																					(Tb0eq
																																																						(Teqtr
																																																							(Tsucb1
																																																								tu7fffffffff)
																																																							(Tb0eq
																																																								(Teqtr
																																																									(Tsucb1
																																																										tu3fffffffff)
																																																									(Tb0eq
																																																										(Teqtr
																																																											(Tsucb1
																																																												tu1fffffffff)
																																																											(Tb0eq
																																																												(Teqtr
																																																													(Tsucb1
																																																														tufffffffff)
																																																													(Tb0eq
																																																														(Teqtr
																																																															(Tsucb1
																																																																tu7ffffffff)
																																																															(Tb0eq
																																																																(Teqtr
																																																																	(Tsucb1
																																																																		tu3ffffffff)
																																																																	(Tb0eq
																																																																		(Teqtr
																																																																			(Tsucb1
																																																																				tu1ffffffff)
																																																																			(Tb0eq
																																																																				(Teqtr
																																																																					(Tsucb1
																																																																						tuffffffff)
																																																																					(Tb0eq
																																																																						(Teqtr
																																																																							(Tsucb1
																																																																								tu7fffffff)
																																																																							(Tb0eq
																																																																								(Teqtr
																																																																									(Tsucb1
																																																																										tu3fffffff)
																																																																									(Tb0eq
																																																																										(Teqtr
																																																																											(Tsucb1
																																																																												tu1fffffff)
																																																																											(Tb0eq
																																																																												(Teqtr
																																																																													(Tsucb1
																																																																														tufffffff)
																																																																													(Tb0eq
																																																																														(Teqtr
																																																																															(Tsucb1
																																																																																tu7ffffff)
																																																																															(Tb0eq
																																																																																(Teqtr
																																																																																	(Tsucb1
																																																																																		tu3ffffff)
																																																																																	(Tb0eq
																																																																																		(Teqtr
																																																																																			(Tsucb1
																																																																																				tu1ffffff)
																																																																																			(Tb0eq
																																																																																				(Teqtr
																																																																																					(Tsucb1
																																																																																						tuffffff)
																																																																																					(Tb0eq
																																																																																						(Teqtr
																																																																																							(Tsucb1
																																																																																								tu7fffff)
																																																																																							(Tb0eq
																																																																																								(Teqtr
																																																																																									(Tsucb1
																																																																																										tu3fffff)
																																																																																									(Tb0eq
																																																																																										(Teqtr
																																																																																											(Tsucb1
																																																																																												tu1fffff)
																																																																																											(Tb0eq
																																																																																												(Teqtr
																																																																																													(Tsucb1
																																																																																														tufffff)
																																																																																													(Tb0eq
																																																																																														(Teqtr
																																																																																															(Tsucb1
																																																																																																tu7ffff)
																																																																																															(Tb0eq
																																																																																																(Teqtr
																																																																																																	(Tsucb1
																																																																																																		tu3ffff)
																																																																																																	(Tb0eq
																																																																																																		(Teqtr
																																																																																																			(Tsucb1
																																																																																																				tu1ffff)
																																																																																																			(Tb0eq
																																																																																																				(Teqtr
																																																																																																					(Tsucb1
																																																																																																						tuffff)
																																																																																																					(Tb0eq
																																																																																																						(Teqtr
																																																																																																							(Tsucb1
																																																																																																								tu7fff)
																																																																																																							(Tb0eq
																																																																																																								(Teqtr
																																																																																																									(Tsucb1
																																																																																																										tu3fff)
																																																																																																									(Tb0eq
																																																																																																										(Teqtr
																																																																																																											(Tsucb1
																																																																																																												tu1fff)
																																																																																																											(Tb0eq
																																																																																																												(Teqtr
																																																																																																													(Tsucb1
																																																																																																														tufff)
																																																																																																													(Tb0eq
																																																																																																														(Teqtr
																																																																																																															(Tsucb1
																																																																																																																tu7ff)
																																																																																																															(Tb0eq
																																																																																																																(Teqtr
																																																																																																																	(Tsucb1
																																																																																																																		tu3ff)
																																																																																																																	(Tb0eq
																																																																																																																		(Teqtr
																																																																																																																			(Tsucb1
																																																																																																																				tu1ff)
																																																																																																																			(Tb0eq
																																																																																																																				(Teqtr
																																																																																																																					(Tsucb1
																																																																																																																						tuff)
																																																																																																																					(Tb0eq
																																																																																																																						(Teqtr
																																																																																																																							(Tsucb1
																																																																																																																								tu7f)
																																																																																																																							(Tb0eq
																																																																																																																								(Teqtr
																																																																																																																									(Tsucb1
																																																																																																																										tu3f)
																																																																																																																									(Tb0eq
																																																																																																																										(Teqtr
																																																																																																																											(Tsucb1
																																																																																																																												tu1f)
																																																																																																																											(Tb0eq
																																																																																																																												(Teqtr
																																																																																																																													(Tsucb1
																																																																																																																														tuf)
																																																																																																																													(Tb0eq
																																																																																																																														(Teqtr
																																																																																																																															(Tsucb1
																																																																																																																																tu7)
																																																																																																																															(Tb0eq
																																																																																																																																(Teqtr
																																																																																																																																	(Tsucb1
																																																																																																																																		tu3)
																																																																																																																																	(Tb0eq
																																																																																																																																		(Teqtr
																																																																																																																																			(Tsucb1
																																																																																																																																				tu1)
																																																																																																																																			(Tb0eq
																																																																																																																																				(Teqtr
																																																																																																																																					(Tsucb1
																																																																																																																																						pZeroNat)
																																																																																																																																					(Tb0eq
																																																																																																																																						(Teqcom
																																																																																																																																							Tb10)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		(def F local u7fffffffffffffff () class #"Tb1 u3fffffffffffffff")
		(theorem F tu7fffffffffffffff () #"pNat u7fffffffffffffff"
			'(gd1 tu3fffffffffffffff))
		(def F local ufffffffffffffffe () class #"Tb0 u7fffffffffffffff")
		(theorem F tufffffffffffffffe () #"pNat ufffffffffffffffe"
			'(gd0 tu7fffffffffffffff))
		(theorem F pub word_bound1w64 () #"paLT (ms mz) (word_mod64)"
			'(gLt tufffffffffffffffe
				(Teqtr
					(Taddeq1 (Teqtr (Tsuceq (Teqcom Tb10)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))
					(Teqtr (Taddb00 tu1 tu7fffffffffffffff)
						(Tb0eq
							(Teqtr (Taddb11 pZeroNat tu3fffffffffffffff)
								(Tb0eq
									(Teqtr (Tsuceq (Tadd01 tu3fffffffffffffff))
										(Teqtr (Tsucb1 tu1fffffffffffffff)
											(Tb0eq
												(Teqtr (Tsucb1 tufffffffffffffff)
													(Tb0eq
														(Teqtr (Tsucb1 tu7ffffffffffffff)
															(Tb0eq
																(Teqtr (Tsucb1 tu3ffffffffffffff)
																	(Tb0eq
																		(Teqtr (Tsucb1 tu1ffffffffffffff)
																			(Tb0eq
																				(Teqtr
																					(Tsucb1 tuffffffffffffff)
																					(Tb0eq
																						(Teqtr
																							(Tsucb1
																								tu7fffffffffffff)
																							(Tb0eq
																								(Teqtr
																									(Tsucb1
																										tu3fffffffffffff)
																									(Tb0eq
																										(Teqtr
																											(Tsucb1
																												tu1fffffffffffff)
																											(Tb0eq
																												(Teqtr
																													(Tsucb1
																														tufffffffffffff)
																													(Tb0eq
																														(Teqtr
																															(Tsucb1
																																tu7ffffffffffff)
																															(Tb0eq
																																(Teqtr
																																	(Tsucb1
																																		tu3ffffffffffff)
																																	(Tb0eq
																																		(Teqtr
																																			(Tsucb1
																																				tu1ffffffffffff)
																																			(Tb0eq
																																				(Teqtr
																																					(Tsucb1
																																						tuffffffffffff)
																																					(Tb0eq
																																						(Teqtr
																																							(Tsucb1
																																								tu7fffffffffff)
																																							(Tb0eq
																																								(Teqtr
																																									(Tsucb1
																																										tu3fffffffffff)
																																									(Tb0eq
																																										(Teqtr
																																											(Tsucb1
																																												tu1fffffffffff)
																																											(Tb0eq
																																												(Teqtr
																																													(Tsucb1
																																														tufffffffffff)
																																													(Tb0eq
																																														(Teqtr
																																															(Tsucb1
																																																tu7ffffffffff)
																																															(Tb0eq
																																																(Teqtr
																																																	(Tsucb1
																																																		tu3ffffffffff)
																																																	(Tb0eq
																																																		(Teqtr
																																																			(Tsucb1
																																																				tu1ffffffffff)
																																																			(Tb0eq
																																																				(Teqtr
																																																					(Tsucb1
																																																						tuffffffffff)
																																																					(Tb0eq
																																																						(Teqtr
																																																							(Tsucb1
																																																								tu7fffffffff)
																																																							(Tb0eq
																																																								(Teqtr
																																																									(Tsucb1
																																																										tu3fffffffff)
																																																									(Tb0eq
																																																										(Teqtr
																																																											(Tsucb1
																																																												tu1fffffffff)
																																																											(Tb0eq
																																																												(Teqtr
																																																													(Tsucb1
																																																														tufffffffff)
																																																													(Tb0eq
																																																														(Teqtr
																																																															(Tsucb1
																																																																tu7ffffffff)
																																																															(Tb0eq
																																																																(Teqtr
																																																																	(Tsucb1
																																																																		tu3ffffffff)
																																																																	(Tb0eq
																																																																		(Teqtr
																																																																			(Tsucb1
																																																																				tu1ffffffff)
																																																																			(Tb0eq
																																																																				(Teqtr
																																																																					(Tsucb1
																																																																						tuffffffff)
																																																																					(Tb0eq
																																																																						(Teqtr
																																																																							(Tsucb1
																																																																								tu7fffffff)
																																																																							(Tb0eq
																																																																								(Teqtr
																																																																									(Tsucb1
																																																																										tu3fffffff)
																																																																									(Tb0eq
																																																																										(Teqtr
																																																																											(Tsucb1
																																																																												tu1fffffff)
																																																																											(Tb0eq
																																																																												(Teqtr
																																																																													(Tsucb1
																																																																														tufffffff)
																																																																													(Tb0eq
																																																																														(Teqtr
																																																																															(Tsucb1
																																																																																tu7ffffff)
																																																																															(Tb0eq
																																																																																(Teqtr
																																																																																	(Tsucb1
																																																																																		tu3ffffff)
																																																																																	(Tb0eq
																																																																																		(Teqtr
																																																																																			(Tsucb1
																																																																																				tu1ffffff)
																																																																																			(Tb0eq
																																																																																				(Teqtr
																																																																																					(Tsucb1
																																																																																						tuffffff)
																																																																																					(Tb0eq
																																																																																						(Teqtr
																																																																																							(Tsucb1
																																																																																								tu7fffff)
																																																																																							(Tb0eq
																																																																																								(Teqtr
																																																																																									(Tsucb1
																																																																																										tu3fffff)
																																																																																									(Tb0eq
																																																																																										(Teqtr
																																																																																											(Tsucb1
																																																																																												tu1fffff)
																																																																																											(Tb0eq
																																																																																												(Teqtr
																																																																																													(Tsucb1
																																																																																														tufffff)
																																																																																													(Tb0eq
																																																																																														(Teqtr
																																																																																															(Tsucb1
																																																																																																tu7ffff)
																																																																																															(Tb0eq
																																																																																																(Teqtr
																																																																																																	(Tsucb1
																																																																																																		tu3ffff)
																																																																																																	(Tb0eq
																																																																																																		(Teqtr
																																																																																																			(Tsucb1
																																																																																																				tu1ffff)
																																																																																																			(Tb0eq
																																																																																																				(Teqtr
																																																																																																					(Tsucb1
																																																																																																						tuffff)
																																																																																																					(Tb0eq
																																																																																																						(Teqtr
																																																																																																							(Tsucb1
																																																																																																								tu7fff)
																																																																																																							(Tb0eq
																																																																																																								(Teqtr
																																																																																																									(Tsucb1
																																																																																																										tu3fff)
																																																																																																									(Tb0eq
																																																																																																										(Teqtr
																																																																																																											(Tsucb1
																																																																																																												tu1fff)
																																																																																																											(Tb0eq
																																																																																																												(Teqtr
																																																																																																													(Tsucb1
																																																																																																														tufff)
																																																																																																													(Tb0eq
																																																																																																														(Teqtr
																																																																																																															(Tsucb1
																																																																																																																tu7ff)
																																																																																																															(Tb0eq
																																																																																																																(Teqtr
																																																																																																																	(Tsucb1
																																																																																																																		tu3ff)
																																																																																																																	(Tb0eq
																																																																																																																		(Teqtr
																																																																																																																			(Tsucb1
																																																																																																																				tu1ff)
																																																																																																																			(Tb0eq
																																																																																																																				(Teqtr
																																																																																																																					(Tsucb1
																																																																																																																						tuff)
																																																																																																																					(Tb0eq
																																																																																																																						(Teqtr
																																																																																																																							(Tsucb1
																																																																																																																								tu7f)
																																																																																																																							(Tb0eq
																																																																																																																								(Teqtr
																																																																																																																									(Tsucb1
																																																																																																																										tu3f)
																																																																																																																									(Tb0eq
																																																																																																																										(Teqtr
																																																																																																																											(Tsucb1
																																																																																																																												tu1f)
																																																																																																																											(Tb0eq
																																																																																																																												(Teqtr
																																																																																																																													(Tsucb1
																																																																																																																														tuf)
																																																																																																																													(Tb0eq
																																																																																																																														(Teqtr
																																																																																																																															(Tsucb1
																																																																																																																																tu7)
																																																																																																																															(Tb0eq
																																																																																																																																(Teqtr
																																																																																																																																	(Tsucb1
																																																																																																																																		tu3)
																																																																																																																																	(Tb0eq
																																																																																																																																		(Teqtr
																																																																																																																																			(Tsucb1
																																																																																																																																				tu1)
																																																																																																																																			(Tb0eq
																																																																																																																																				(Teqtr
																																																																																																																																					(Tsucb1
																																																																																																																																						pZeroNat)
																																																																																																																																					(Tb0eq
																																																																																																																																						(Teqcom
																																																																																																																																							Tb10)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
