# Copied from R3.4b/a64fwdControl.scm; this is the source
(define-library (backend amd64 forward a64fwdControl)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 forward a64fwdRegs) F) backend/amd64/forward/a64fwdRegs:)
		(prefix (only (backend amd64 forward a64fwdRegs) xic-tab) a64fwdRegs:)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend amd64 block xsLib) xs-dbody xs-ex)
		(only (backend amd64 forward base a64fwdSlot) a64f-code a64f-fetch)
		(only (backend amd64 forward a64fwdRegs) n1f-oct))
	(export F)
	(begin
		(define F (unit "backend/amd64/forward/a64fwdControl"))
		(import-unit F backend/amd64/forward/a64fwdRegs:F)
		(theorem F n1f_branchI ((M P R N class)) #"a64_jrcxz M P R N R -> a64_ins M P R N R M"
			'(Lsyl orl @ Lsyl (iand (La1i mEqId) Lid) @ Lsyl orr @ Lsyl orr orl))
		(theorem F n1f_jumpI ((M P R N class)) #"a64_jmpRcx M P R N R -> a64_ins M P R N R M"
			'(Lsyl orl @ Lsyl (iand (La1i mEqId) Lid) @ Lsyl orr @ Lsyl orr @ Lsyl orr orl))
		(theorem F pub n1f_jump ((M P R class) (slot #"bk_slot M P bk_eJmp"))
			#"a64_ins M P R (x_reg R x_rcx) R M"
			`(n1f_jumpI
				(iani (iani ,(n1f-oct 0 'bkMe_e2At0 (bkM-nat 255)) ,(n1f-oct 1 'bkMe_e2At1 (bkM-nat 225)))
					(iani mEqId mEqId))))
		(theorem F pub n1f_fall
			((M P R B class) (slot #"bk_slot M P (bk_eJrcxz B)") (nz #"~ x_reg R x_rcx = mz"))
			#"a64_ins M P R (pAdd P u2) R M"
			`(n1f_branchI
				(iani (iani ,(n1f-oct 0 'bkMe_e2At0 (bkM-nat 227)) ,(a64f-fetch 1))
					(iani mEqId (orr (iani nz mEqId))))))
		(theorem F pub n1f_take
			((M P R B class) (slot #"bk_slot M P (bk_eJrcxz B)") (np #"pNat P") (nb #"pNat B")
				(lb #"paLT B u80") (end #"paLT (pAdd (pAdd P u2) B) word_mod64") (z #"x_reg R x_rcx = mz"))
			#"a64_ins M P R (pAdd (pAdd P u2) B) R M"
			`(n1f_branchI
				(iani (iani ,(n1f-oct 0 'bkMe_e2At0 (bkM-nat 227)) ,(a64f-fetch 1))
					(iani mEqId
						(orl
							(iani z
								(mpbir (ax_mp tru (bkM_rel8D sem_ceqidd (La1i (Teqtr ,(a64f-code 1) (bkMe_e2At1 nb))))) (mpbir (bkM_rel8Fwd np nb lb end) mEqId))))))))
		(theorem F n1f_idxBytes
			((M P O class)
				(slot #"bk_slot M P (bk_e4 x_rexW O u4 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1))))))))")
				(op #"pNat O"))
			#"a64_idxOp M P O"
			`(iani (iani ,(n1f-oct 0 'bkMe_e4At0 (bkM-nat 72)) ,(n1f-oct 1 'bkMe_e4At1 'op))
				(iani ,(n1f-oct 2 'bkMe_e4At2 'tu4) ,(n1f-oct 3 'bkMe_e4At3 (bkM-nat 202)))))
		(theorem F pub n1f_ldx ((M P R V class) (slot #"bk_slot M P bk_eLdx") (rd #"a64_rd M (a64_idx R) V"))
			#"a64_ins M P R (pAdd P u4) (x_put R x_rax V) M"
			(mm1-proof
				(let ((v '(ax_mp (bk_rdWord rd) anl)))
					(tac-bind (tac-bind (xs-dbody 'a64_ldx) (lambda (%v1) (tac-return (mm1-nth 2 %v1))))
						(lambda (ex)
							(mm1-with-dummies (aux1)
								(tac-bind (xs-ex a64fwdRegs:xic-tab ex '(V) (list (list 'xi_natSet v)) (list 'iani '(iani mEqId rd) (list 'x_putMove 'pZeroNat v))) (lambda (%u2) (tac-return `(orr (orl (iani mEqId (orl (orr (iani (n1f_idxBytes slot ,(bkM-nat 139)) ,%u2)))))))))))))))
		(theorem F pub n1f_stx
			((M P R A N T class) (slot #"bk_slot M P bk_eStx") (s #"bytes_seq M N")
				(v #"x_word (x_reg R x_rax)") (a #"a64_idx R = x_addr A") (na #"pNat A") (nt #"pNat T")
				(len #"pAdd (pAdd A u8) T = N"))
			#"a64_ins M P R (pAdd P u4) R (seq_write M A (wr_le64 (x_reg R x_rax)) u8)"
			`(orr
				(orr
					(orr
						(iani (n1f_idxBytes slot ,(bkM-nat 137))
							(iani (iani mEqId mEqId)
								(mpbir (ax_mp tru (bkM_wrD sem_ceqidd (La1i a) sem_ceqidd)) (a64f_store64 s v na nt len))))))))))
