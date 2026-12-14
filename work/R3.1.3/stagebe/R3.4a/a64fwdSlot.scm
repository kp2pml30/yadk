# Transpiled once from R3.1.3/stagebe/R3.4a/a64fwdSlot.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.4a a64fwdSlot)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk exec) F) R3.1.3/stagebe/R3.2.3/bk/exec:)
		(prefix (only (R3.1.3 stagebe R3.2.3 x xsLib) F) R3.1.3/stagebe/R3.2.3/x/xsLib:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.3 a64 sem) bkM-lt bkM-nat)
		(only (R3.1.3 stagebe R3.2.3 x xsLib) xs-range))
	(export F a64f-fetch a64f-code a64f-four)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.4a/a64fwdSlot"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/exec:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/x/xsLib:F)
		# Construct silent instructions rather than inverting a hypothesized step
		(theorem F pub a64f_movI ((M P R N S class)) #"a64_movI M P R N S -> a64_ins M P R N S M"
			'(Lsyl orl @ Lsyl (iand (La1i mEqId) Lid) @ Lsyl orl orl))
		(theorem F pub a64f_ld ((M P R N S class)) #"a64_ld M P R N S -> a64_ins M P R N S M"
			'(Lsyl orr @ Lsyl orl @ Lsyl (iand (La1i mEqId) Lid) @ Lsyl orl orl))
		(theorem F pub a64f_st ((M P R N S W class)) #"a64_st M P R N S W -> a64_ins M P R N S W"
			'(Lsyl orr (Lsyl orr orl)))
		(theorem F pub a64f_at
			((M P E J B class) (slot #"bk_slot M P E") (nj #"pNat J") (lj #"paLT J bk_ten")
				(b #"x_at E J = B"))
			#"a64_at M P J B"
			'(mpbi (aneq2i (Teqeq2 b)) (bkM_slotAt slot nj lj)))
		(theorem F pub a64f_nop
			((M P E J R class) (slot #"bk_slot M P E") (np #"pNat P") (nj #"pNat J") (lj #"paLT J bk_ten")
				(b #"x_at E J = bk_nopB"))
			#"a64_ins M (pAdd P J) R (pAdd (pAdd P J) u1) R M"
			'(orl
				(iani mEqId
					(orr
						(orr
							(orr
								(orr (iani (mpbi (bkM_atShift np nj) (a64f_at slot nj lj b)) (iani mEqId mEqId)))))))))
		(define (a64f-fetch k) (list 'ax_mp (list 'bkM_slotAt 'slot (bkM-nat k) (bkM-lt k 10)) 'anl))
		(define (a64f-code k) (list 'ax_mp (list 'bkM_slotAt 'slot (bkM-nat k) (bkM-lt k 10)) 'anr))
		(define (a64f-four k)
			(foldl (xs-range (+ k 1) (+ k 4)) (a64f-fetch k) (lambda (a i) (list 'iani a (a64f-fetch i)))))
		(theorem F pub a64f_immFetch ((M P E class) (slot #"bk_slot M P E")) #"x_fetchImm M P"
			`(iani ,(a64f-four 2) ,(a64f-four 6)))
		(theorem F pub a64f_immValue ((M P G V class) (slot #"bk_slot M P (bk_eMovI G V)") (nv #"pNat V"))
			#"x_imm M P = V"
			(fresh
				`(mEqTr
					(ax_mp tru @ x_digitEq (La1i ,(a64f-code 2)) @ x_digitEq (La1i ,(a64f-code 3)) @ x_digitEq
						(La1i ,(a64f-code 4)) @ x_digitEq (La1i ,(a64f-code 5)) @ x_digitEq
						(La1i ,(a64f-code 6)) @ x_digitEq (La1i ,(a64f-code 7)) @ x_digitEq
						(La1i ,(a64f-code 8)) (La1i ,(a64f-code 9))) (bkMe_movIImm nv))))
		(theorem F pub a64f_sys
			((M P R B class) (slot #"bk_slot M P bk_eSys") (np #"pNat P") (a #"x_reg R x_rax = x_exitNr")
				(d #"x_reg R x_rdi = B") (b #"B = mz \/ B = u1"))
			#"x_exitStep M P R B"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"a64_at M P mz x_escape")
								(lambda (%v1) (mm1-have 'h %v1 `(a64f_at slot pZeroNat ,(bkM-lt 0 10) (bkMe_e2At0 ,(bkM-nat 15))))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"a64_at M P u1 x_syscall") (lambda (%v2) (mm1-have 'j %v2 `(a64f_at slot tu1 ,(bkM-lt 1 10) (bkMe_e2At1 ,(bkM-nat 5)))))) mm1-refine-value)
								(lambda (%_) (tac-bind (fresh '(iani (iani (iani (iani (mpbi (ax_mp tru (bkM_fetchD (La1i mEqId) (La1i (Tadd02 np)))) (ax_mp h anl)) (ax_mp j anl)) (iani (mEqTr (Teqcom (x_byteCong (Tadd02 np))) (ax_mp h anr)) (Teqcom (ax_mp j anr)))) a) (iani d b))) mm1-refine-value))))))))))
