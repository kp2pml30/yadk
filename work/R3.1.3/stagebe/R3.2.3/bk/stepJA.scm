# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/stepJA.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk stepJA)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk table) F) R3.1.3/stagebe/R3.2.3/bk/table:)
		(only (R3.2.3 a64 sem) bkM-lt bkM-mul bkM-nat bkM-suc)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkA bkE bkS_nApp))
	(export F)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/stepJA"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/table:F)
		# Jump phase arithmetic, helper prefix `bkP4_`
		(theorem F bkP4_ltAddR ((A B C class)) #"pNat A -> pNat C -> paLT A B -> paLT (pAdd A C) (pAdd B C)"
			(let* ((h (lambda (i) (bkA 3 i))))
				(bkE 3
					`(mpbid (Lsyl word_ltCongL (Daddcom ,(h 2) ,(h 1)))
						(mpbid (Lsyl ordLtCongR (Daddcom ,(h 2) (sylc bkS_nltNat ,(h 1) ,(h 3))))
							(bkS_Tsyl3 wrW_ltAddL ,(h 1) ,(h 2) ,(h 3)))))))
		(theorem F bkP4_leLt ((A B C class)) #"pNat A -> (paLT A B \/ A = B) -> paLT B C -> paLT A C"
			(let* ((h (lambda (i) (bkA 3 i))))
				(bkE 3
					`(Lmpd ,(h 2)
						(eord (exp (bkS_Tsyl3 ordTrans (Lsyl ,(h 1) anl) anr (Lsyl ,(h 3) anl)))
							(exp (mpbird (Lsyl word_ltCongL anr) (Lsyl ,(h 3) anl))))))))
		(theorem F bkP4_fltLe ((A B C class))
			#"pNat A -> pNat B -> pNat C -> paLT A B -> ~ paLT C B -> paLT A C"
			(let* ((h (lambda (i) (bkA 5 i))))
				(bkE 5
					`(Lmpd (sylc bkS_Ttri ,(h 3) ,(h 2))
						(eord
							(eord (exp (mpbid (Lsyl ordLtCongR anr) (Lsyl ,(h 4) anl)))
								(exp (bkS_Tsyl3 ordTrans (Lsyl ,(h 1) anl) (Lsyl ,(h 4) anl) anr)))
							(exp (sylc absurd (Lsyl ,(h 5) anl) anr)))))))
		(theorem F bkP4_m2 ((A class)) #"pNat A -> pMul u2 A = pAdd A A"
			(list 'mEqTrd '(Dmulcom (La1i tu2) Lid)
				(list 'mEqTrd (list 'La1i (list 'Tmuleq2 (list 'Teqcom (bkM-suc 1))))
					'(mEqTrd (DmulS2 Lid (La1i tu1))
						(Lsyl Taddeq1 (mEqTrd (La1i (Tmuleq2 Tb10)) (Dmul12 Lid)))))))
		(theorem F bkP4_m4 ((N class)) #"pNat N -> pMul u2 (pAdd N N) = pMul u4 N"
			'(mEqTrd (Dmuladd (La1i tu2) Lid Lid) (opsSym (Daddmul (La1i tu2) (La1i tu2) Lid))))
		(theorem F bkP4_lt2 ((A B class)) #"pNat A -> paLT A B -> paLT (pMul u2 A) (pMul u2 B)"
			(let* ((h (lambda (i) (bkA 2 i))))
				(let* ((nB (list 'sylc 'bkS_nltNat (h 1) (h 2))))
					(bkE 2
						`(mpbird (Lsyl word_ltCongL (Lsyl bkP4_m2 ,(h 1)))
							(mpbird (Lsyl ordLtCongR (Lsyl bkP4_m2 ,nB))
								(bkS_Tsyl3 ordTrans (sylc pAddNat ,(h 1) ,(h 1)) (bkS_Tsyl3 wrW_ltAddL ,(h 1) ,(h 1) ,(h 2)) (bkS_Tsyl3 bkP4_ltAddR ,(h 1) ,nB ,(h 2)))))))))
		(theorem F bkP4_jq1 ((N class)) #"pNat N -> paLT u1 (pAdd (pMul u4 N) u2)"
			(let* ((n4 '(La1i (ax_mp tu4 bkMe_mulNat))))
				`(mpbid (Lsyl ordLtCongR (Daddcom (La1i tu2) ,n4))
					(bkS_Tsyl3 wrW_ltAddR (La1i tu1) ,n4 (La1i ,(bkM-lt 1 2))))))
		(theorem F bkP4_jqD ((I N class))
			#"pNat I -> pNat N -> paLT I N -> paLT (pAdd (pMul u2 (pAdd N I)) u2) (pAdd (pMul u4 N) u2)"
			(let* ((h (lambda (i) (bkA 3 i))))
				(bkE 3
					`(bkS_Tsyl3 bkP4_ltAddR (La1i bkL_m2Nat) (La1i tu2)
						(mpbid (Lsyl ordLtCongR (Lsyl bkP4_m4 ,(h 2)))
							(sylc bkP4_lt2 (sylc pAddNat ,(h 2) ,(h 1))
								(bkS_Tsyl3 wrW_ltAddL ,(h 1) ,(h 2) ,(h 3))))))))
		(theorem F bkP4_jqB ((I N class))
			#"pNat I -> pNat N -> paLT I N -> paLT (pAdd (pMul u2 I) u2) (pAdd (pMul u4 N) u2)"
			(let* ((h (lambda (i) (bkA 3 i))))
				(bkE 3
					`(bkS_Tsyl3 ordTrans (La1i (ax_mp bkL_m2Nat bkS_TaddNat))
						(bkS_Tsyl3 bkP4_ltAddR (La1i bkL_m2Nat) (La1i tu2)
							(sylc bkP4_lt2 ,(h 1) (bkS_Tsyl3 wrW_ltAddR ,(h 1) ,(h 1) ,(h 3))))
						(bkS_Tsyl3 bkP4_jqD ,(h 1) ,(h 2) ,(h 3))))))
		# `X + 1 < X + 2`
		(theorem F bkP4_lt12 ((X class)) #"pNat X -> paLT (pAdd X u1) (pAdd X u2)"
			`(bkS_Tsyl3 wrW_ltAddL (La1i tu1) Lid (La1i ,(bkM-lt 1 2))))
		(theorem F bkP4_jqA ((I N class))
			#"pNat I -> pNat N -> paLT I N -> paLT (pAdd (pMul u2 I) u1) (pAdd (pMul u4 N) u2)"
			(let* ((h (lambda (i) (bkA 3 i))))
				(bkE 3
					`(bkS_Tsyl3 ordTrans (La1i (ax_mp bkL_m2Nat bkS_TaddNat))
						(La1i (ax_mp bkL_m2Nat bkP4_lt12)) (bkS_Tsyl3 bkP4_jqB ,(h 1) ,(h 2) ,(h 3))))))
		(theorem F bkP4_jsE ((N class)) #"pNat N -> pAdd (pMul u2 (pAdd N N)) u1 = pAdd (pMul u4 N) u1"
			'(Lsyl Taddeq1 bkP4_m4))
		(theorem F bkP4_jqC ((I N class))
			#"pNat I -> pNat N -> (paLT I N \/ I = N) -> paLT (pAdd (pMul u2 (pAdd N I)) u1) (pAdd (pMul u4 N) u2)"
			(let* ((h (lambda (i) (bkA 3 i))))
				(bkE 3
					`(Lmpd ,(h 3)
						(eord
							(exp
								(bkS_Tsyl3 ordTrans (La1i (ax_mp bkL_m2Nat bkS_TaddNat)) (La1i (ax_mp bkL_m2Nat bkP4_lt12)) (bkS_Tsyl3 bkP4_jqD (Lsyl ,(h 1) anl) (Lsyl ,(h 2) anl) anr)))
							(exp
								(mpbird (Lsyl word_ltCongL (mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq2 (Lsyl Taddeq2 anr))) (Lsyl bkP4_jsE (Lsyl ,(h 2) anl)))) (La1i (ax_mp (ax_mp tu4 bkMe_mulNat) bkP4_lt12)))))))))
		(theorem F bkP4_jsA ((X class)) #"pNat X -> pAdd (pAdd X u1) u1 = pAdd X u2"
			'(Daddass Lid (La1i tu1) (La1i tu1)))
		(theorem F bkP4_jsB ((I class)) #"pNat I -> pAdd (pAdd (pMul u2 I) u2) u1 = pAdd (pMul u2 (ms I)) u1"
			'(Lsyl Taddeq1 (opsSym (DmulS2 (La1i tu2) Lid))))
		(theorem F bkP4_jsC ((N I class))
			#"pNat N -> pNat I -> pAdd (pAdd (pMul u2 (pAdd N I)) u2) u1 = pAdd (pMul u2 (pAdd N (ms I))) u1"
			(let* ((h (lambda (i) (bkA 2 i))))
				(bkE 2
					`(Lsyl Taddeq1
						(mEqTrd (opsSym (DmulS2 (La1i tu2) (sylc pAddNat ,(h 1) ,(h 2))))
							(Tmuleq2d (opsSym (DaddS2 ,(h 1) ,(h 2)))))))))
		(theorem F bkP4_jsN ((N class)) #"pNat N -> pAdd (pMul u2 (pAdd N mz)) u1 = pAdd (pMul u2 N) u1"
			'(Lsyl Taddeq1 (Tmuleq2d (Dadd02 Lid))))
		(theorem F bkP4_js0 () #"pAdd mz u1 = pAdd (pMul u2 mz) u1"
			(fresh (list 'Taddeq1 (list 'Teqcom (bkM-mul 2 0)))))
		(theorem F bkP4_jcell ((E N I class))
			#"pNat E -> pNat N -> pNat I -> paLT I N -> ~ paLT bk_fs (pAdd E N) -> paLT (pAdd E I) bk_fs /\ paLT I bk_fs"
			(let* ((h (lambda (i) (bkA 5 i))))
				(let*
					((LT
							(bkS_nApp 'bkP4_fltLe
								(list (list 'sylc 'pAddNat (h 1) (h 3)) (list 'sylc 'pAddNat (h 1) (h 2)) (list 'La1i (bkM-nat 64)) (list 'bkS_Tsyl3 'wrW_ltAddL (h 3) (h 1) (h 4)) (h 5)))))
					(bkE 5
						`(iand ,LT
							(bkS_Tsyl3 bkP4_leLt ,(h 3) (sylc bkL_addLe ,(h 3) ,(h 1))
								(mpbid (Lsyl word_ltCongL (Daddcom ,(h 1) ,(h 3))) ,LT)))))))))
