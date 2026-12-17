# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/ltBits.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk ltBits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk ltPred) F) R3.1.3/stagebe/R3.2.3/bk/ltPred:)
		(prefix (only (R3.1.3 stagebe R3.2.3 x xsLib) F) R3.1.3/stagebe/R3.2.3/x/xsLib:)
		(only (R3.2.3 a64 sem) bkM-lt bkM-ne)
		(only (R3.1.3 stagebe R3.2.3 x xsLib) xs-pw))
	(export F)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/ltBits"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/ltPred:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/x/xsLib:F)
		(theorem F bkU_pw63 () #"a64_pow2 bk_sh63 = bk_half64"
			(mm1-proof (begin (mm1-set-timeout 60000) (refine (list 'xs_pwV 'tu8000000000000000 (xs-pw 63))))))
		(theorem F bkU_topW ((G wff) (H X B class) (top #"G -> bk_topBit H X B")) #"G -> x_word B"
			`(Lmpd top @ eord (exp @ mpbird (Lsyl hWordCong anrl) (La1i (iani pZeroNat word_m64Positive)))
				(exp @ mpbird (Lsyl hWordCong anrl) (La1i (iani tu1 ,(bkM-lt 1 18446744073709551616))))))
		# JRCXZ reads only the modular difference, never an arithmetic flag.
		(theorem F bkU_guard
			((G wff) (A B C class) (a #"G -> x_word A") (b #"G -> x_word B") (d #"G -> bk_ltDiff A B C"))
			#"G -> (C = mz <-> A = B)"
			(let*
				((na '(Lsyl anl a)) (nb '(Lsyl anl b)) (nc '(Lsyl anll d)) (lc '(Lsyl anlr d))
					(ca '(sylc bkM_wrapId (Lsyl anl a) (Lsyl anr a)))
					(cb '(sylc bkM_wrapId (Lsyl anl b) (Lsyl anr b))))
				(define (cancel nn e)
					(list 'Lmpd e (list 'Lmpd (list 'anwll nb) (list 'sylc 'word_cancel (list 'anwll nc) nn))))
				`(ibid
					(exp
						(opsSym
							(mEqTrd (opsSym (anwl ,cb))
								(mEqTrd (Lsyl bkM_wrapCong (opsSym (mEqTrd (Lsyl Taddeq2 anr) (Dadd02 (anwl ,nb))))) (mEqTrd (anwl (Lsyl anr d)) (anwl ,ca))))))
					(exp
						(Lmpd (anwl (bkU_subC a b (Lsyl anl d) (Lsyl anr d)))
							(eord
								(exp ,(cancel '(La1i pZeroNat) `(mEqTrd anr (mEqTrd (anwl anr) (opsSym (Dadd02 (anwll ,nb)))))))
								(exp (sylc absurd (La1i (ordIrrefl word_mod64Nat)) (mpbid (Lsyl word_ltCongL ,(cancel '(La1i word_mod64Nat) '(mEqTrd anr (Lsyl Taddeq1 (anwl anr))))) (anwll ,lc))))))))))
		(theorem F bkU_topIff ((G wff) (H X B class) (t #"G -> bk_topBit H X B"))
			#"G -> (paLT X H <-> B = mz)"
			`(ibid (exp @ bkU_topLo (anwl t) anr)
				(exp @ Lmpd (anwl t) @ eord (La1i anr)
					(exp @ sylc absurd (La1i ,(bkM-ne 0 1)) (mEqTrd (opsSym (anwl anr)) anrl)))))
		(theorem F bkU_select
			((G wff) (X Y A B C D class) (wx #"G -> x_word X") (wy #"G -> x_word Y")
				(x #"G -> bk_topBit bk_half64 X B") (y #"G -> bk_topBit bk_half64 Y A")
				(p #"G -> bk_ltCandidate X Y D") (diff #"G -> bk_ltDiff B A C"))
			#"G -> bk_ltSelect X Y A C D"
			(let* ((guard '(bkU_guard (bkU_topW x) (bkU_topW y) diff)))
				`(iand
					(exp
						(Lmpd
							(bitrd (anwl (bkU_topIff x))
								(bitrd (Lsyl Teqeq1 (mpbid (anwl ,guard) anr)) (Lsyl bicom (anwl (bkU_topIff y)))))
							(anwl p)))
					(exp
						(bkU_different (anwl (Lsyl anl wx)) (anwl (Lsyl anl wy)) (La1i tu8000000000000000)
							(anwl x) (anwl y) (mpbid (noteqd (anwl ,guard)) anr))))))
		(theorem F bkU_hiDiff
			((G wff) (X Y D Q T class) (wx #"G -> x_word X") (wy #"G -> x_word Y") (d #"G -> bk_ltDiff X Y D")
				(q #"G -> bk_quot63 D Q T"))
			#"G -> bk_ltCandidate X Y Q"
			(mm1-proof
				(let*
					((nx '(Lsyl anl wx)) (ny '(Lsyl anl wy)) (nh '(La1i tu8000000000000000))
						(nd '(Lsyl anll d)) (sum '(bkU_subC wx wy (Lsyl anl d) (Lsyl anr d)))
						(dq '(bkU_qTop (Lsyl anl d) q)))
					(letrec
						((arm
								(lambda (up nc nu nv lu lv x y) (mm1-lazy (tac-bind (mm1-call up nh) (lambda (%v6) (tac-bind (mm1-call up nd) (lambda (%v7) (tac-bind (mm1-call up '(Lsyl anlr d)) (lambda (%v8) (tac-bind (mm1-call up sum) (lambda (%v9) (tac-bind (mm1-call up dq) (lambda (%v10) (tac-return (list 'bkU_same nc nu nv %v6 %v7 '(La1i word_mod64Nat) '(La1i bkU_half) lu lv %v8 x y %v9 %v10))))))))))))))))
						(letrec ((up2 (lambda (p) (list 'anwll p))))
							(letrec ((up4 (lambda (p) (list 'anwll (list 'anwll p)))))
								(letrec ((low (lambda (n) (list 'opsSym (list 'Dadd01 (up2 n)))))) (letrec ((small (lambda (n k e w) (list 'bkU_cancelL (up4 nh) k (up4 nh) (list 'mpbird (list 'Lsyl 'word_ltCongL e) (up4 (list 'Lsyl 'anr w))))))) (let ((k '(Lsyl indNatCv (Lsyl anrl anl)))) (let ((j '(Lsyl indNatCv anrl))) (tac-bind (tac-bind (arm up4 (up4 nh) k j (small nx k '(Lsyl anrr anl) 'wx) (small ny j 'anrr 'wy) '(opsSym (Lsyl anrr anl)) '(opsSym anrr)) (lambda (%u11) (tac-bind (arm up2 '(La1i pZeroNat) (up2 nx) (up2 ny) 'anr '(mpbid (Lsyl anr anl) anr) (low nx) (low ny)) (lambda (%u12) (tac-return `(exp (Lmpd (sylc word_compare (anwl ,nx) (anwl ,nh)) (eord (exp (!! opsUse k anr (!! opsUse j (bkM_nlt (anwl (anwll ,ny)) (anwl (anwll ,nh)) (mtd (anwl (bkU_leNot (anwll ,nx) anr)) (Lsyl bi2 (Lsyl anr anll)))) ,%u11))) (exp ,%u12))))))))) (lambda (%v13) (refine %v13)))))))))))))))
