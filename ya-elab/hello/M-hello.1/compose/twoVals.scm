# Transpiled from M-hello.1/compose/twoVals.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello M-hello.1 compose twoVals)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello M-hello.1 compose helloVals) F) M-hello.1/compose/helloVals:)
		(prefix (only (hello R3.3.1 hello lemmas) F) R3.3.1/hello/lemmas:)
		(only (hello M-hello.1 compose helloVals) cpV_ix cpV_ixE cpV_row)
		(only (hello R3.2.1 lower size) lwZ_lt))
	(export F cpV_si)
	(begin
		(define F (unit "M-hello.1/compose/twoVals.mm1"))
		(import-unit F M-hello.1/compose/helloVals:F)
		(import-unit F R3.3.1/hello/lemmas:F)
		(theorem F cpV_sLen () #"lw_len quote_swapBody = u2"
			'(Teqtr lwZ_lenSwap @ Teqtr (Tsuceq lw_s0) lw_s1))
		(theorem F cpV_sLt0 () #"paLT mz (lw_len quote_swapBody)"
			(list 'mpbir '(ordLtCongR cpV_sLen) (lwZ_lt 0 2)))
		(theorem F cpV_sLt1 () #"paLT u1 (lw_len quote_swapBody)"
			(list 'mpbir '(ordLtCongR cpV_sLen) (lwZ_lt 1 2)))
		(theorem F cpV_sOff0 () #"lw_offset quote_swapLets quote_swapBody mz = Tb1 (Tb0 (Tb1 mz))"
			(fresh
				'(Teqtr (anli @ cpV_wr0 quote_zeroIsSet quote_ref0Set quote_lit5Set quote_swapRestSet)
					(cpV_val quote_swapLetsOk lwL_wordSet quote_fiveSet quote_swapOff))))
		(theorem F cpV_sCount0 () #"lw_count quote_swapLets quote_swapBody mz = Tb1 (Tb0 (Tb1 mz))"
			(fresh
				'(Teqtr (anri @ cpV_wr0 quote_zeroIsSet quote_ref0Set quote_lit5Set quote_swapRestSet)
					(cpV_val quote_swapLetsOk lwL_wordSet quote_fiveSet quote_swapFive))))
		(theorem F cpV_sOff1 () #"lw_offset quote_swapLets quote_swapBody u1 = mz"
			(fresh
				'(Teqtr
					(anli @ cpV_wr1 quote_swapHeadSet quote_zeroIsSet quote_lit0Set quote_lit5Set
						quote_zeroIsSet) (cpV_val quote_swapLetsOk lwL_wordSet quote_zeroIsSet quote_swapZero))))
		(theorem F cpV_sCount1 () #"lw_count quote_swapLets quote_swapBody u1 = Tb1 (Tb0 (Tb1 mz))"
			(fresh
				'(Teqtr
					(anri @ cpV_wr1 quote_swapHeadSet quote_zeroIsSet quote_lit0Set quote_lit5Set
						quote_zeroIsSet) (cpV_val quote_swapLetsOk lwL_wordSet quote_fiveSet quote_swapFive))))
		(theorem F cpV_sBit () #"lw_bit quote_swapLets quote_swapExit = u1"
			(fresh '(cpV_val quote_swapLetsOk lwL_oneSet quote_oneIsSet quote_swapBit)))
		(define (cpV_si k)
			(let ((%m0 k))
				(cond ((equal? %m0 0) (cpV_row '(cpV_r0 pZeroNat cpV_sLt0) (cpV_ix 0 0) 0 184 1 0))
					((equal? %m0 1) (cpV_row '(cpV_r1 pZeroNat cpV_sLt0) (cpV_ix 0 1) 1 191 1 0))
					((equal? %m0 2) (cpV_row '(cpV_r2 pZeroNat cpV_sLt0 cpV_sOff0) (cpV_ix 0 2) 2 190 5 1))
					((equal? %m0 3) (cpV_row '(cpV_r3 pZeroNat cpV_sLt0 cpV_sCount0) (cpV_ix 0 3) 3 186 5 0))
					((equal? %m0 4) (cpV_row '(cpV_r4 pZeroNat cpV_sLt0) (cpV_ix 0 4) 4 5 0 0))
					((equal? %m0 5) (cpV_row '(cpV_r0 tu1 cpV_sLt1) (cpV_ix 1 0) 0 184 1 0))
					((equal? %m0 6) (cpV_row '(cpV_r1 tu1 cpV_sLt1) (cpV_ix 1 1) 1 191 1 0))
					((equal? %m0 7) (cpV_row '(cpV_r2 tu1 cpV_sLt1 cpV_sOff1) (cpV_ix 1 2) 2 190 0 1))
					((equal? %m0 8) (cpV_row '(cpV_r3 tu1 cpV_sLt1 cpV_sCount1) (cpV_ix 1 3) 3 186 5 0))
					((equal? %m0 9) (cpV_row '(cpV_r4 tu1 cpV_sLt1) (cpV_ix 1 4) 4 5 0 0))
					((equal? %m0 10) (cpV_row 'cpV_e0 (cpV_ixE 'cpV_sLen 2 0) 0 184 60 0))
					((equal? %m0 11) (cpV_row '(cpV_e1 cpV_sBit) (cpV_ixE 'cpV_sLen 2 1) 1 191 1 0))
					((equal? %m0 12) (cpV_row 'cpV_e2 (cpV_ixE 'cpV_sLen 2 2) 2 5 0 0))
					(else (error "match: no arm matches" %m0)))))
		# two instruction table of R3.2.1's lowering, at each index below lw_N = 13
		(theorem F cpS_N () #"lw_N quote_swapBody = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			(list 'Teqtr '(lwI_idxEq cpV_sLen mEqId) (cpV_ix 2 3)))
		(theorem F cpS_T0 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) mz = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_si 0))))
		(theorem F cpS_V0 () #"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) mz = (Tb1 mz)"
			(list 'anri (list 'anli (cpV_si 0))))
		(theorem F cpS_F0 () #"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) mz = mz"
			(list 'anri (cpV_si 0)))
		(theorem F cpS_T1 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) (Tb1 mz) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_si 1))))
		(theorem F cpS_V1 () #"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) (Tb1 mz) = (Tb1 mz)"
			(list 'anri (list 'anli (cpV_si 1))))
		(theorem F cpS_F1 () #"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) (Tb1 mz) = mz"
			(list 'anri (cpV_si 1)))
		(theorem F cpS_T2 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb1 mz)) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_si 2))))
		(theorem F cpS_V2 ()
			#"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb1 mz)) = (Tb1 (Tb0 (Tb1 mz)))"
			(list 'anri (list 'anli (cpV_si 2))))
		(theorem F cpS_F2 ()
			#"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(list 'anri (cpV_si 2)))
		(theorem F cpS_T3 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb1 mz)) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_si 3))))
		(theorem F cpS_V3 ()
			#"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb1 mz)) = (Tb1 (Tb0 (Tb1 mz)))"
			(list 'anri (list 'anli (cpV_si 3))))
		(theorem F cpS_F3 () #"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb1 mz)) = mz"
			(list 'anri (cpV_si 3)))
		(theorem F cpS_T4 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 (Tb0 (Tb1 mz)))"
			(list 'anli (list 'anli (cpV_si 4))))
		(theorem F cpS_V4 ()
			#"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb0 (Tb1 mz))) = mz"
			(list 'anri (list 'anli (cpV_si 4))))
		(theorem F cpS_F4 ()
			#"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb0 (Tb1 mz))) = mz"
			(list 'anri (cpV_si 4)))
		(theorem F cpS_T5 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb0 (Tb1 mz))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_si 5))))
		(theorem F cpS_V5 ()
			#"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb0 (Tb1 mz))) = (Tb1 mz)"
			(list 'anri (list 'anli (cpV_si 5))))
		(theorem F cpS_F5 ()
			#"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb0 (Tb1 mz))) = mz"
			(list 'anri (cpV_si 5)))
		(theorem F cpS_T6 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_si 6))))
		(theorem F cpS_V6 ()
			#"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(list 'anri (list 'anli (cpV_si 6))))
		(theorem F cpS_F6 ()
			#"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb1 (Tb1 mz))) = mz"
			(list 'anri (cpV_si 6)))
		(theorem F cpS_T7 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb1 (Tb1 mz))) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_si 7))))
		(theorem F cpS_V7 ()
			#"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb1 (Tb1 mz))) = mz"
			(list 'anri (list 'anli (cpV_si 7))))
		(theorem F cpS_F7 ()
			#"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb1 (Tb1 mz))) = (Tb1 mz)"
			(list 'anri (cpV_si 7)))
		(theorem F cpS_T8 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_si 8))))
		(theorem F cpS_V8 ()
			#"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 (Tb0 (Tb1 mz)))"
			(list 'anri (list 'anli (cpV_si 8))))
		(theorem F cpS_F8 ()
			#"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = mz"
			(list 'anri (cpV_si 8)))
		(theorem F cpS_T9 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 (Tb0 (Tb1 mz)))"
			(list 'anli (list 'anli (cpV_si 9))))
		(theorem F cpS_V9 ()
			#"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = mz"
			(list 'anri (list 'anli (cpV_si 9))))
		(theorem F cpS_F9 ()
			#"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = mz"
			(list 'anri (cpV_si 9)))
		(theorem F cpS_T10 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_si 10))))
		(theorem F cpS_V10 ()
			#"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			(list 'anri (list 'anli (cpV_si 10))))
		(theorem F cpS_F10 ()
			#"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = mz"
			(list 'anri (cpV_si 10)))
		(theorem F cpS_T11 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_si 11))))
		(theorem F cpS_V11 ()
			#"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			(list 'anri (list 'anli (cpV_si 11))))
		(theorem F cpS_F11 ()
			#"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = mz"
			(list 'anri (cpV_si 11)))
		(theorem F cpS_T12 ()
			#"x_at (lw_T quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (Tb1 (Tb0 (Tb1 mz)))"
			(list 'anli (list 'anli (cpV_si 12))))
		(theorem F cpS_V12 ()
			#"x_at (lw_V quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = mz"
			(list 'anri (list 'anli (cpV_si 12))))
		(theorem F cpS_F12 ()
			#"x_at (lw_F quote_swapLets quote_swapBody quote_swapExit) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = mz"
			(list 'anri (cpV_si 12)))))
