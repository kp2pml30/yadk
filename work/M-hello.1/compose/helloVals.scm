# Transpiled once from M-hello.1/compose/helloVals.mm1 at f3f4c4f670f9; this is the source
(define-library (M-hello.1 compose helloVals)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (M-hello.1 compose result) F) M-hello.1/compose/result:)
		(prefix (only (M-hello.1 stage R3.3.1 hello lemmas) F) M-hello.1/stage/R3.3.1/hello/lemmas:)
		(only (R3.2.1 lower size) lwZ_add lwZ_lt lwZ_mul lwZ_nat))
	(export F cpV_or cpV_ix cpV_ixE cpV_row cpV_rowEq cpV_hi)
	(begin
		(define F (unit "M-hello.1/compose/helloVals"))
		(import-unit F M-hello.1/compose/result:F)
		(import-unit F M-hello.1/stage/R3.3.1/hello/lemmas:F)
		# Reading R3.2.1's lowered tables on concrete blocks
		(define (cpV_or path x)
			(if (null? path) x (cpV_or (cdr path) (list 'ax_mp x (if (= (car path) 0) 'orl 'orr)))))
		(define (cpV_ix j q) (list 'Teqtr (list 'Taddeq1 (lwZ_mul j 5)) (lwZ_add (* 5 j) q)))
		(define (cpV_ixE len k q) (list 'Teqtr (list 'lwI_idxEq len 'mEqId) (cpV_ix k q)))
		(define (cpV_row ins ix q tag v f)
			(list 'cpV_at ins (lwZ_nat q) (lwZ_nat tag) (lwZ_nat v) (lwZ_nat f) ix))
		(define cpV_rowEq '(iani (iani mEqId mEqId) (iani mEqId mEqId)))
		(theorem F cpV_val
			((G X T A class) (bound v set) (ok #"quote_letsOk G") (st #"quote_isSet T") (sa #"quote_isSet A")
				(h #"quote_val G X T v <-> v = A"))
			#"lw_val G X T = A"
			'(ax_mp tru @ !! opsUse v (La1i sa) @ mEqTrd
				(Lsyl (ax_mp st @ ax_mp ok lwL_valThe) (Lsyl (bi2i h) anr)) anr))
		(theorem F cpV_rw
			((P wff) (G L J H Xo Yo R class) (j l set) (hj #"P -> j = J") (hr #"P -> lw_rest L j l")
				(hl #"P -> l = quote_cons (quote_write1 H Xo Yo) R") (sh #"quote_isSet H")
				(sx #"quote_isSet Xo") (sy #"quote_isSet Yo") (sr #"quote_isSet R"))
			#"P -> lw_offset G L J = lw_val G Xo quote_tyWord /\ lw_count G L J = lw_val G Yo quote_tyWord"
			(mm1-proof
				(let*
					((zop
							'(Lsyl (bi2i quote_pairOp)
								(mEqTrd (Lsyl hl an4l) (sylc quote_pairEq (opsSym an3lr) (opsSym anllr)))))
						(weq
							'(mEqTrd an3lr
								(sylc quote_pairEq (La1i mEqId) (sylc quote_pairEq (La1i mEqId) (sylc quote_pairEq (opsSym anlr) (opsSym anr))))))
						(hFx '(exp (a1d (Lsyl lwL_lwvalCong (mEqTrd anr (Lsyl anlr anl))))))
						(hFy '(exp (exp (Lsyl lwL_lwvalCong (mEqTrd anr (Lsyl anr anll))))))
						(ej '(opsSym (Lsyl hj an4l))))
					(refine
						`(!! opsUse w (La1i (ax_mp sy (ax_mp sx (ax_mp sh quote_writeSet))))
							(!! opsUse r (La1i sr)
								(!! opsUse x (La1i sx) (!! opsUse y (La1i sy) (iand (mEqTrd (Lsyl lw_offsetCong ,ej) (Lmpd ,weq (Lmpd ,zop (Lmpd (Lsyl hr an4l) (Lmpd (La1i sh) (Lsyl (!! lwL_selIs aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 ,hFx) Lid)))))) (mEqTrd (Lsyl lw_countCong ,ej) (Lmpd ,weq (Lmpd ,zop (Lmpd (Lsyl hr an4l) (Lmpd (La1i sh) (Lsyl (!! lwL_selIs aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 ,hFy) Lid)))))))))))))))
		# Offset and count of the first statement
		(theorem F cpV_wr0
			((G H Xo Yo R class) (sh #"quote_isSet H") (sx #"quote_isSet Xo") (sy #"quote_isSet Yo")
				(sr #"quote_isSet R"))
			#"lw_offset G (quote_cons (quote_write1 H Xo Yo) R) mz = lw_val G Xo quote_tyWord /\ lw_count G (quote_cons (quote_write1 H Xo Yo) R) mz = lw_val G Yo quote_tyWord"
			'(ax_mp tru @ !! opsUseZero e @ !! opsUse l
				(La1i @ ax_mp sr @ ax_mp (ax_mp sy @ ax_mp sx @ ax_mp sh quote_writeSet) quote_pairIsSet)
				@ cpV_rw (Lsyl mZeroBridge anlr) (sylc lw_restZero anlr anr) anr sh sx sy sr))
		# Offset and count of the second statement
		(theorem F cpV_wr1
			((G W H Xo Yo R class) (sw #"quote_isSet W") (sh #"quote_isSet H") (sx #"quote_isSet Xo")
				(sy #"quote_isSet Yo") (sr #"quote_isSet R"))
			#"lw_offset G (quote_cons W (quote_cons (quote_write1 H Xo Yo) R)) u1 = lw_val G Xo quote_tyWord /\ lw_count G (quote_cons W (quote_cons (quote_write1 H Xo Yo) R)) u1 = lw_val G Yo quote_tyWord"
			(mm1-proof
				(let*
					((s1 '(ax_mp sr (ax_mp (ax_mp sy (ax_mp sx (ax_mp sh quote_writeSet))) quote_pairIsSet))))
					(let*
						((s0 `(ax_mp ,s1 (ax_mp sw quote_pairIsSet)))
							(zop
								'(Lsyl (bi2i quote_pairOp) (mEqTrd an3lr (sylc quote_pairEq (opsSym anllr) (opsSym anlr)))))
							(rest0 '(sylc lw_restZero an4lr an3lr))
							(ej
								'(mEqTrd (Lsyl mSuccBridge anr) (mEqTrd (Lsyl Tsuceq (Lsyl mZeroBridge an4lr)) (La1i lw_s0)))))
						(refine
							`(ax_mp tru
								(!! opsUseZero e (!! opsUse l0 (La1i ,s0) (!! opsUse w0 (La1i sw) (!! opsUse l1 (La1i ,s1) (!! opsUse j1 (La1i (! successorExists e j1)) (cpV_rw ,ej (Lmpd ,zop (sylc lw_restStep ,rest0 anr)) anlr sh sx sy sr))))))))))))
		(theorem F cpV_at
			((G L X J Q T V F K class) (ins #"lw_ins G L X J Q T V F") (nq #"pNat Q") (nt #"pNat T")
				(nv #"pNat V") (nf #"pNat F") (e #"lw_idx J Q = K"))
			#"(x_at (lw_T G L X) K = T /\ x_at (lw_V G L X) K = V) /\ x_at (lw_F G L X) K = F"
			(let*
				((tab '(ax_mp nf (ax_mp nv (ax_mp (quote_natIsSet nt) (ax_mp nq (ax_mp ins lwT_tab))))))
					(ek '(x_atCong (Teqcom e))))
				`(iani (iani (Teqtr ,ek (anli (anli ,tab))) (Teqtr ,ek (anri (anli ,tab))))
					(Teqtr ,ek (anri ,tab)))))
		# The rows of write segment `J < lw_len L` and of the exit segment
		(theorem F cpV_r0 ((G L X J class) (nj #"pNat J") (lt #"paLT J (lw_len L)"))
			#"lw_ins G L X J mz x_movRax u1 mz"
			(cpV_or '(0) (list 'iani '(iani nj lt) (cpV_or '(0 0 0) cpV_rowEq))))
		(theorem F cpV_r1 ((G L X J class) (nj #"pNat J") (lt #"paLT J (lw_len L)"))
			#"lw_ins G L X J u1 x_movRdi u1 mz"
			(cpV_or '(0) (list 'iani '(iani nj lt) (cpV_or '(1 0 0) cpV_rowEq))))
		(theorem F cpV_r2
			((G L X J A class) (nj #"pNat J") (lt #"paLT J (lw_len L)") (eo #"lw_offset G L J = A"))
			#"lw_ins G L X J u2 x_movRsi A u1"
			(cpV_or '(0)
				(list 'iani '(iani nj lt)
					(cpV_or '(0 1 0) '(iani (iani mEqId mEqId) (iani (Teqcom eo) mEqId))))))
		(theorem F cpV_r3
			((G L X J A class) (nj #"pNat J") (lt #"paLT J (lw_len L)") (ec #"lw_count G L J = A"))
			#"lw_ins G L X J (Tb1 u1) x_movRdx A mz"
			(cpV_or '(0)
				(list 'iani '(iani nj lt)
					(cpV_or '(1 1 0) '(iani (iani mEqId mEqId) (iani (Teqcom ec) mEqId))))))
		(theorem F cpV_r4 ((G L X J class) (nj #"pNat J") (lt #"paLT J (lw_len L)"))
			#"lw_ins G L X J u4 x_syscall mz mz"
			(cpV_or '(0) (list 'iani '(iani nj lt) (cpV_or '(1) cpV_rowEq))))
		(theorem F cpV_e0 ((G L X class)) #"lw_ins G L X (lw_len L) mz x_movRax x_exitNr mz"
			(cpV_or '(1) (list 'iani 'mEqId (cpV_or '(0 0) cpV_rowEq))))
		(theorem F cpV_e1 ((G L X A class) (eb #"lw_bit G X = A")) #"lw_ins G L X (lw_len L) u1 x_movRdi A mz"
			(cpV_or '(1)
				(list 'iani 'mEqId (cpV_or '(1 0) '(iani (iani mEqId mEqId) (iani (Teqcom eb) mEqId))))))
		(theorem F cpV_e2 ((G L X class)) #"lw_ins G L X (lw_len L) u2 x_syscall mz mz"
			(cpV_or '(1) (list 'iani 'mEqId (cpV_or '(1) cpV_rowEq))))
		(theorem F cpV_hLen () #"lw_len quote_helloBody = Tb1 mz"
			'(Teqtr lwZ_lenHello (Teqcom Tb10)))
		(theorem F cpV_hLt () #"paLT mz (lw_len quote_helloBody)"
			(list 'mpbir '(ordLtCongR cpV_hLen) (lwZ_lt 0 1)))
		(theorem F cpV_hOff () #"lw_offset quote_helloLets quote_helloBody mz = mz"
			'(Teqtr (anli @ cpV_wr0 quote_zeroIsSet quote_ref0Set quote_ref1Set quote_zeroIsSet)
				(!! cpV_val aux1 quote_helloLetsOk lwL_wordSet quote_zeroIsSet quote_helloOff)))
		(theorem F cpV_hCount () #"lw_count quote_helloLets quote_helloBody mz = Tb0 (Tb0 (Tb1 (Tb1 mz)))"
			'(Teqtr (anri @ cpV_wr0 quote_zeroIsSet quote_ref0Set quote_ref1Set quote_zeroIsSet)
				(!! cpV_val aux1 quote_helloLetsOk lwL_wordSet quote_twelveSet quote_helloLen)))
		(theorem F cpV_hBit () #"lw_bit quote_helloLets quote_helloExit = mz"
			'(!! cpV_val aux1 quote_helloLetsOk lwL_oneSet quote_zeroIsSet quote_helloOk))
		(define (cpV_hi k)
			(let ((%m0 k))
				(cond ((equal? %m0 0) (cpV_row '(cpV_r0 pZeroNat cpV_hLt) (cpV_ix 0 0) 0 184 1 0))
					((equal? %m0 1) (cpV_row '(cpV_r1 pZeroNat cpV_hLt) (cpV_ix 0 1) 1 191 1 0))
					((equal? %m0 2) (cpV_row '(cpV_r2 pZeroNat cpV_hLt cpV_hOff) (cpV_ix 0 2) 2 190 0 1))
					((equal? %m0 3) (cpV_row '(cpV_r3 pZeroNat cpV_hLt cpV_hCount) (cpV_ix 0 3) 3 186 12 0))
					((equal? %m0 4) (cpV_row '(cpV_r4 pZeroNat cpV_hLt) (cpV_ix 0 4) 4 5 0 0))
					((equal? %m0 5) (cpV_row 'cpV_e0 (cpV_ixE 'cpV_hLen 1 0) 0 184 60 0))
					((equal? %m0 6) (cpV_row '(cpV_e1 cpV_hBit) (cpV_ixE 'cpV_hLen 1 1) 1 191 0 0))
					((equal? %m0 7) (cpV_row 'cpV_e2 (cpV_ixE 'cpV_hLen 1 2) 2 5 0 0))
					(else (error "match: no arm matches" %m0)))))
		# hello instruction table of R3.2.1's lowering, at each index below lw_N = 8
		(theorem F cpH_N () #"lw_N quote_helloBody = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(list 'Teqtr '(lwI_idxEq cpV_hLen mEqId) (cpV_ix 1 3)))
		(theorem F cpH_T0 ()
			#"x_at (lw_T quote_helloLets quote_helloBody quote_helloExit) mz = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_hi 0))))
		(theorem F cpH_V0 () #"x_at (lw_V quote_helloLets quote_helloBody quote_helloExit) mz = (Tb1 mz)"
			(list 'anri (list 'anli (cpV_hi 0))))
		(theorem F cpH_F0 () #"x_at (lw_F quote_helloLets quote_helloBody quote_helloExit) mz = mz"
			(list 'anri (cpV_hi 0)))
		(theorem F cpH_T1 ()
			#"x_at (lw_T quote_helloLets quote_helloBody quote_helloExit) (Tb1 mz) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_hi 1))))
		(theorem F cpH_V1 ()
			#"x_at (lw_V quote_helloLets quote_helloBody quote_helloExit) (Tb1 mz) = (Tb1 mz)"
			(list 'anri (list 'anli (cpV_hi 1))))
		(theorem F cpH_F1 () #"x_at (lw_F quote_helloLets quote_helloBody quote_helloExit) (Tb1 mz) = mz"
			(list 'anri (cpV_hi 1)))
		(theorem F cpH_T2 ()
			#"x_at (lw_T quote_helloLets quote_helloBody quote_helloExit) (Tb0 (Tb1 mz)) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_hi 2))))
		(theorem F cpH_V2 ()
			#"x_at (lw_V quote_helloLets quote_helloBody quote_helloExit) (Tb0 (Tb1 mz)) = mz"
			(list 'anri (list 'anli (cpV_hi 2))))
		(theorem F cpH_F2 ()
			#"x_at (lw_F quote_helloLets quote_helloBody quote_helloExit) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(list 'anri (cpV_hi 2)))
		(theorem F cpH_T3 ()
			#"x_at (lw_T quote_helloLets quote_helloBody quote_helloExit) (Tb1 (Tb1 mz)) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_hi 3))))
		(theorem F cpH_V3 ()
			#"x_at (lw_V quote_helloLets quote_helloBody quote_helloExit) (Tb1 (Tb1 mz)) = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(list 'anri (list 'anli (cpV_hi 3))))
		(theorem F cpH_F3 ()
			#"x_at (lw_F quote_helloLets quote_helloBody quote_helloExit) (Tb1 (Tb1 mz)) = mz"
			(list 'anri (cpV_hi 3)))
		(theorem F cpH_T4 ()
			#"x_at (lw_T quote_helloLets quote_helloBody quote_helloExit) (Tb0 (Tb0 (Tb1 mz))) = (Tb1 (Tb0 (Tb1 mz)))"
			(list 'anli (list 'anli (cpV_hi 4))))
		(theorem F cpH_V4 ()
			#"x_at (lw_V quote_helloLets quote_helloBody quote_helloExit) (Tb0 (Tb0 (Tb1 mz))) = mz"
			(list 'anri (list 'anli (cpV_hi 4))))
		(theorem F cpH_F4 ()
			#"x_at (lw_F quote_helloLets quote_helloBody quote_helloExit) (Tb0 (Tb0 (Tb1 mz))) = mz"
			(list 'anri (cpV_hi 4)))
		(theorem F cpH_T5 ()
			#"x_at (lw_T quote_helloLets quote_helloBody quote_helloExit) (Tb1 (Tb0 (Tb1 mz))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_hi 5))))
		(theorem F cpH_V5 ()
			#"x_at (lw_V quote_helloLets quote_helloBody quote_helloExit) (Tb1 (Tb0 (Tb1 mz))) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			(list 'anri (list 'anli (cpV_hi 5))))
		(theorem F cpH_F5 ()
			#"x_at (lw_F quote_helloLets quote_helloBody quote_helloExit) (Tb1 (Tb0 (Tb1 mz))) = mz"
			(list 'anri (cpV_hi 5)))
		(theorem F cpH_T6 ()
			#"x_at (lw_T quote_helloLets quote_helloBody quote_helloExit) (Tb0 (Tb1 (Tb1 mz))) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			(list 'anli (list 'anli (cpV_hi 6))))
		(theorem F cpH_V6 ()
			#"x_at (lw_V quote_helloLets quote_helloBody quote_helloExit) (Tb0 (Tb1 (Tb1 mz))) = mz"
			(list 'anri (list 'anli (cpV_hi 6))))
		(theorem F cpH_F6 ()
			#"x_at (lw_F quote_helloLets quote_helloBody quote_helloExit) (Tb0 (Tb1 (Tb1 mz))) = mz"
			(list 'anri (cpV_hi 6)))
		(theorem F cpH_T7 ()
			#"x_at (lw_T quote_helloLets quote_helloBody quote_helloExit) (Tb1 (Tb1 (Tb1 mz))) = (Tb1 (Tb0 (Tb1 mz)))"
			(list 'anli (list 'anli (cpV_hi 7))))
		(theorem F cpH_V7 ()
			#"x_at (lw_V quote_helloLets quote_helloBody quote_helloExit) (Tb1 (Tb1 (Tb1 mz))) = mz"
			(list 'anri (list 'anli (cpV_hi 7))))
		(theorem F cpH_F7 ()
			#"x_at (lw_F quote_helloLets quote_helloBody quote_helloExit) (Tb1 (Tb1 (Tb1 mz))) = mz"
			(list 'anri (cpV_hi 7)))
		(theorem F cpH_bit () #"lw_bit quote_helloLets quote_helloExit = mz"
			'cpV_hBit)
		(theorem F cpH_count () #"lw_count quote_helloLets quote_helloBody mz = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'cpV_hCount)))
