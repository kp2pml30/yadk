# Transpiled once from R3.1.3/backend/isa.mm1 at 53d8059; this is the source
(define-library (backend amd64 layout isa)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 layout wr8) F) backend/amd64/layout/wr8:)
		(prefix (only (backend amd64 forward base a64fwdSlot) F) backend/amd64/forward/base/a64fwdSlot:)
		(only (logic zf logic) foldl)
		(only (backend amd64 block exec) bkx-at bkx-v)
		(only (backend amd64 block xsLib) xs-range))
	(export F p4-ops p4-len p4-slot)
	(begin
		(define F (unit "backend/amd64/layout/isa"))
		(import-unit F backend/amd64/layout/wr8:F)
		(import-unit F backend/amd64/forward/base/a64fwdSlot:F)
		# First instruction of each slot; the rest is ordinary NOP padding
		(def F p4_b6 () class #"Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u2)))))")
		(def F p4_b88 () class #"Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))")
		(def F p4_bc0 () class #"Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))")
		(def F p4_bc1 () class #"Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))")
		(def F p4_be1 () class #"Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))")
		(def F p4_eLoad8 () class #"bk_e4 x_escape p4_b6 u4 bk_ten")
		(def F p4_eStore8 () class #"bk_e3 p4_b88 u4 bk_ten")
		(def F p4_eZx8 () class #"bk_e3 x_escape p4_b6 p4_bc0")
		(def F p4_eShl32 () class #"bk_e4 x_rexW p4_bc1 p4_be1 u20")
		(def F p4_eLoad64 () class #"bk_e4 x_rexW bk_oLd u4 bk_ten")
		(def F p4_eStore64 () class #"bk_e4 x_rexW bk_oSt u4 bk_ten")
		(def F p4_op3 ((M P A B C class)) wff #"(a64_at M P mz A /\ a64_at M P u1 B) /\ a64_at M P u2 C")
		(def F p4_op4 ((M P A B C D class)) wff #"p4_op3 M P A B C /\ a64_at M P (Tb1 u1) D")
		(def F p4_opLoad8 ((M P class)) wff #"p4_op4 M P x_escape p4_b6 u4 bk_ten")
		(def F p4_opStore8 ((M P class)) wff #"p4_op3 M P p4_b88 u4 bk_ten")
		(def F p4_opZx8 ((M P class)) wff #"p4_op3 M P x_escape p4_b6 p4_bc0")
		(def F p4_opShl32 ((M P class)) wff #"p4_op4 M P x_rexW p4_bc1 p4_be1 u20")
		(def F p4_opLoad64 ((M P class)) wff #"p4_op4 M P x_rexW bk_oLd u4 bk_ten")
		(def F p4_opStore64 ((M P class)) wff #"p4_op4 M P x_rexW bk_oSt u4 bk_ten")
		(def F p4_idx ((R class)) class #"a64_wrap (pAdd (x_reg R x_rdx) (x_reg R x_rcx))")
		(def F p4_al ((R class)) class #"wr_lo (x_reg R x_rax)")
		(def F p4_shl32 ((R class)) class #"a64_wrap (pMul (x_reg R x_rcx) u100000000)")
		(def F p4_fxLoad8 ((M P R N S W class)) wff
			#"(N = pAdd P u4 /\ W = M) /\ (x_fetchAt M (p4_idx R) mz /\ x_movEffect R S x_rax (x_codeAt M (p4_idx R) mz))")
		(def F p4_fxStore8 ((M P R N S W class)) wff
			#"(N = pAdd P (Tb1 u1) /\ S = R) /\ p4_wr8 M (p4_idx R) (p4_al R) W")
		(def F p4_fxZx8 ((M P R N S W class)) wff
			#"(N = pAdd P (Tb1 u1) /\ W = M) /\ x_movEffect R S x_rax (p4_al R)")
		(def F p4_fxShl32 ((M P R N S W class)) wff
			#"(N = pAdd P u4 /\ W = M) /\ a64_arith R S x_rcx (p4_shl32 R)")
		(def F p4_fxLoad64 ((M P R N S W class) (dummy x set)) wff
			#"(N = pAdd P u4 /\ W = M) /\ E. x (a64_rd M (p4_idx R) x /\ x_movEffect R S x_rax x)")
		(def F p4_fxStore64 ((M P R N S W class)) wff
			#"(N = pAdd P u4 /\ S = R) /\ a64_wr M (p4_idx R) (x_reg R x_rax) W")
		(def F p4_new ((M P R N S W class)) wff
			#"(p4_opLoad8 M P /\ p4_fxLoad8 M P R N S W) \/ ((p4_opStore8 M P /\ p4_fxStore8 M P R N S W) \/ ((p4_opZx8 M P /\ p4_fxZx8 M P R N S W) \/ ((p4_opShl32 M P /\ p4_fxShl32 M P R N S W) \/ ((p4_opLoad64 M P /\ p4_fxLoad64 M P R N S W) \/ (p4_opStore64 M P /\ p4_fxStore64 M P R N S W)))))")
		(def F p4_ins ((M P R N S W class)) wff #"a64_ins M P R N S W \/ p4_new M P R N S W")
		(define p4-ops '((15 182 4 10) (136 4 10) (15 182 192) (72 193 225 32) (72 139 4 10) (72 137 4 10)))
		(define (p4-len xs) (if (mm1-null? xs) 0 (+ 1 (p4-len (cdr xs)))))
		(define (p4-slot xs)
			(let* ((n (p4-len xs)))
				(let*
					((ths
							(if (= n 3) '(bkMe_e3At0 bkMe_e3At1 bkMe_e3At2)
								'(bkMe_e4At0 bkMe_e4At1 bkMe_e4At2 bkMe_e4At3))))
					(foldl (xs-range 0 n) #false
						(lambda (acc i)
							(let* ((p (bkx-at 'Lid i (bkx-v (mm1-nth i ths) (mm1-nth i xs)))))
								(if (= i 0) p (list 'iand acc p))))))))
		(theorem F p4_slotLoad8 ((M P class)) #"bk_slot M P p4_eLoad8 -> p4_opLoad8 M P"
			(p4-slot (mm1-nth 0 p4-ops)))
		(theorem F p4_slotStore8 ((M P class)) #"bk_slot M P p4_eStore8 -> p4_opStore8 M P"
			(p4-slot (mm1-nth 1 p4-ops)))
		(theorem F p4_slotZx8 ((M P class)) #"bk_slot M P p4_eZx8 -> p4_opZx8 M P"
			(p4-slot (mm1-nth 2 p4-ops)))
		(theorem F p4_slotShl32 ((M P class)) #"bk_slot M P p4_eShl32 -> p4_opShl32 M P"
			(p4-slot (mm1-nth 3 p4-ops)))
		(theorem F p4_slotLoad64 ((M P class)) #"bk_slot M P p4_eLoad64 -> p4_opLoad64 M P"
			(p4-slot (mm1-nth 4 p4-ops)))
		(theorem F p4_slotStore64 ((M P class)) #"bk_slot M P p4_eStore64 -> p4_opStore64 M P"
			(p4-slot (mm1-nth 5 p4-ops)))))
