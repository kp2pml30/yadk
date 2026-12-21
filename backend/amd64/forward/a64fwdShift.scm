# Copied from R3.4b/a64fwdShift.scm; this is the source
(define-library (backend amd64 forward a64fwdShift)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 forward a64fwdControl) F) backend/amd64/forward/a64fwdControl:)
		(prefix (only (backend amd64 forward a64fwdRegs) xic-tab) a64fwdRegs:)
		(only (model amd64 mem sem) bkM-lt bkM-nat)
		(only (backend amd64 block xiLib) xic-w)
		(only (backend amd64 block xsLib) xs-dbody xs-sub)
		(only (backend amd64 forward base a64fwdSlot) a64f-code a64f-fetch)
		(only (backend amd64 forward a64fwdRegs) n1f-oct))
	(export F n1f-dex)
	(begin
		(define F (unit "backend/amd64/forward/a64fwdShift"))
		(import-unit F backend/amd64/forward/a64fwdControl:F)
		(theorem F n1f_exD
			((G wff) (bound x set) (A class) (P (wff x)) (Q wff) (s #"G -> ir_isSet A")
				(c #"x = A -> (P <-> Q)") (q #"G -> Q"))
			#"G -> E. x P"
			'(Lmpd s @ !! eximd x @ exp @ mpbird (Lsyl c anr) (anwl q)))
		(define (n1f-dex xic-tab e vs ss h)
			(mm1-lazy
				(if (mm1-null? vs) (tac-return h)
					(let* ((v (mm1-nth 1 e)) (X (mm1-nth 2 e)))
						(tac-bind (xic-w xic-tab X (list (list v 'Lid)))
							(lambda (%v3)
								(tac-bind (n1f-dex xic-tab (xs-sub X v (car vs)) (cdr vs) (cdr ss) h) (lambda (%v4) (tac-return (list 'n1f_exD (car ss) %v3 %v4))))))))))
		(theorem F n1f_shiftI ((M P R N S class)) #"a64_shr M P R N S -> a64_ins M P R N S M"
			'(Lsyl orr @ Lsyl orl @ Lsyl (iand (La1i mEqId) Lid) orr))
		(def F n1f_div ((X D Q T class)) wff #"(pNat Q /\ (pNat T /\ paLT T D)) /\ X = pAdd (pMul Q D) T")
		(theorem F n1f_arithV ((R J V class) (j #"pNat J") (lt #"paLT J u10"))
			#"pNat V -> a64_arith R (n1f_bank R J V) J V"
			(mm1-proof
				(let* ((nf (bkM-nat 16)))
					(refine
						`(iand
							(iand (ax_mp j bankValue)
								(mpbird (Lsyl hWordCong (mEqTrd (Lmpd (La1i (n1f_dstNe lt)) (Lsyl (ax_mp ,nf bkK_movO) (ax_mp j x_putMove))) (La1i (bankValue ,nf pZeroNat)))) (La1i (iani pZeroNat word_m64Positive))))
							(La1i (!! ax_gen k (exp (mEqTrd (Lsyl x_putFrame anl) (Lsyl x_putFrame anr))))))))))
		(theorem F n1f_shrQT
			((M P R K Q T class) (slot #"bk_slot M P (bk_eShr K)") (nk #"pNat K") (lk #"paLT K u40"))
			#"n1f_div (x_reg R x_rcx) (a64_pow2 K) Q T -> a64_ins M P R (pAdd P u4) (n1f_bank R x_rcx Q) M"
			(mm1-proof
				(tac-bind
					(tac-bind (tac-bind (xs-dbody 'a64_shr) (lambda (%v5) (tac-return (mm1-nth 2 %v5))))
						(lambda (%v6) (tac-return (mm1-nth 2 %v6))))
					(lambda (body)
						(let ((code (list 'Teqtr (a64f-code 3) '(bkMe_e4At3 nk))))
							(let ((e (list 'bkM_pow2D (list 'La1i code))))
								(let ((div (list 'iand (list 'iand 'anll (list 'iand '(Lsyl anl anlr) (list 'mpbird (list 'Lsyl 'ordLtCongR e) '(Lsyl anr anlr)))) (list 'iand (list 'mEqTrd 'anr (list 'opsSym (list 'Lsyl 'Taddeq1 (list 'Lsyl 'Tmuleq2 e)))) (list 'Lsyl (list 'n1f_arithV 'tu1 (bkM-lt 1 16)) 'anll))))) (let ((at (list 'iani (list 'iani (n1f-oct 0 'bkMe_e4At0 (bkM-nat 72)) (n1f-oct 1 'bkMe_e4At1 (bkM-nat 193))) (list 'iani (n1f-oct 2 'bkMe_e4At2 (bkM-nat 233)) (list 'iani (a64f-fetch 3) (list 'mpbir (list 'word_ltCongL code) 'lk)))))) (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (tac-bind (tac-bind (tac-bind (n1f-dex a64fwdRegs:xic-tab body '(Q T) '((Lsyl xi_natSet anll) (Lsyl xi_natSet (Lsyl anl anlr))) div) (lambda (%v7) (tac-return (list 'iand '(La1i mEqId) %v7)))) (lambda (%v8) (tac-return (list 'iand (list 'La1i at) %v8)))) (lambda (%v9) (tac-return (list 'Lsyl 'n1f_shiftI %v9)))))))))))))
		(theorem F n1f_divEx ((X D class) (bound q t set) (nx #"pNat X") (nd #"pNat D") (pos #"paLT mz D"))
			#"E. q E. t n1f_div X D q t"
			'(ax_mp (word_remTotal nd pos nx) @ Lsyl excom @ !! eximi t @ Lmpd anrr @ !! eximd q @ exp @
				iand (iand (Lsyl indNatCv anrl) (iand (Lsyl indNatCv anll) (Lsyl anl anlr))) (opsSym anrr)))
		(theorem F pub n1f_shr
			((M P R K class) (bound q set) (slot #"bk_slot M P (bk_eShr K)") (nk #"pNat K") (lk #"paLT K u40")
				(nx #"pNat (x_reg R x_rcx)") (nd #"pNat (a64_pow2 K)") (pos #"paLT mz (a64_pow2 K)"))
			#"E. q a64_ins M P R (pAdd P u4) (n1f_bank R x_rcx q) M"
			'(ax_mp (n1f_divEx nx nd pos) @ !! eximi q @ !! eex t (n1f_shrQT slot nk lk)))))
