# Copied from R3.4a/a64fwdISA.scm; this is the source
(define-library (backend amd64 forward base a64fwdISA)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 forward base a64fwdSlot) F) backend/amd64/forward/base/a64fwdSlot:)
		(prefix (only (backend amd64 block xsLib) xic-tab) xsLib:)
		(only (model amd64 mem sem) bkM-lt bkM-nat)
		(only (backend amd64 block xiLib) xic-lemma)
		(only (backend amd64 block xsLib) xs-dbody xs-ex)
		(only (backend amd64 forward base a64fwdSlot) a64f-code a64f-four))
	(export F xic-tab a64f-ex a64f-oct)
	(begin
		(define F (unit "backend/amd64/forward/base/a64fwdISA"))
		# xsLib's table, the last in the import closure
		(define xic-tab xsLib:xic-tab)
		(import-unit F backend/amd64/forward/base/a64fwdSlot:F)
		(theorem F a64f_effJ ((R S A B V class)) #"A = B -> (x_movEffect R S A V <-> x_movEffect R S B V)"
			'(bkM_effD sem_ceqidd sem_ceqidd Lid sem_ceqidd))
		(theorem F a64f_effV ((R S A B J class)) #"A = B -> (x_movEffect R S J A <-> x_movEffect R S J B)"
			'(bkM_effD sem_ceqidd sem_ceqidd sem_ceqidd Lid))
		(theorem F a64f_wrV ((M A B C W class)) #"B = C -> (a64_wr M A B W <-> a64_wr M A C W)"
			'(bkM_wrD sem_ceqidd sem_ceqidd Lid))
		(theorem F a64f_rdV ((M A B C class)) #"B = C -> (a64_rd M A B <-> a64_rd M A C)"
			'(bkM_rdD sem_ceqidd sem_ceqidd Lid))
		(define xic-tab (xic-lemma xic-tab 'x_movEffect mm1-undef mm1-undef 'a64f_effJ 'a64f_effV))
		(define xic-tab (xic-lemma xic-tab 'a64_wr mm1-undef mm1-undef 'a64f_wrV mm1-undef))
		(define xic-tab (xic-lemma xic-tab 'a64_rd mm1-undef mm1-undef 'a64f_rdV))
		(define xic-tab (xic-lemma xic-tab 'x_reg mm1-undef 'x_atCong))
		(define (a64f-ex xic-tab f vals sets pf)
			(mm1-lazy (tac-bind (xs-dbody f) (lambda (%v2) (xs-ex xic-tab %v2 vals sets pf)))))
		(define (a64f-oct k b) (list 'a64f_at 'slot (bkM-nat k) (bkM-lt k 10) b))
		(theorem F pub a64f_move
			((M P R G V class) (slot #"bk_slot M P (bk_eMovI G V)") (g #"pNat G") (l #"paLT G u10")
				(nv #"pNat V"))
			#"a64_ins M P R (pAdd P bk_ten) (x_put R G V) M"
			(mm1-proof
				(let* ((hl '(bkMe_hiLo g l)))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
						(tac-bind
							(a64f-ex xic-tab 'a64_movI '((bk_hi G) (bk_lo G))
								'((xi_natSet bkMe_hiNat) (xi_natSet bkMe_loNat))
								`(iani (ax_mp ,hl anl) (iani (iani ,(a64f-oct 0 '(bkMe_movIAt0 (bkMe_rexNat pZeroNat bkMe_hiNat))) ,(a64f-oct 1 `(bkMe_movIAt1 (pAddNat ,(bkM-nat 184) bkMe_loNat)))) (iani (a64f_immFetch slot) (iani mEqId (mpbir (ax_mp tru (bkM_effD sem_ceqidd sem_ceqidd (La1i (ax_mp ,hl anr)) (La1i (a64f_immValue slot nv)))) (x_putMove g nv)))))))
							(lambda (%v3) (tac-return (list 'a64f_movI %v3))))))))
		(theorem F pub a64f_disp
			((M P O G A class) (slot #"bk_slot M P (bk_eAbs O G A)") (na #"pNat A") (la #"paLT A u80000000"))
			#"a64_d32 M P = A"
			`(Teqtr
				(ax_mp tru
					(x_digitEq (La1i ,(a64f-code 4)) @ x_digitEq (La1i ,(a64f-code 5)) @ x_digitEq
						(La1i ,(a64f-code 6)) (La1i ,(a64f-code 7))))
				(bkMe_absD32 (iani na (ordTrans na la ,(bkM-lt 2147483648 4294967296))))))
		(theorem F pub a64f_abs
			((M P O G A class) (slot #"bk_slot M P (bk_eAbs O G A)") (op #"pNat O") (g #"a64_low G")
				(na #"pNat A") (la #"paLT A u80000000"))
			#"a64_absOp M P O G"
			`(iani
				(iani (iani ,(a64f-oct 0 `(bkMe_absAt0 ,(bkM-nat 72))) ,(a64f-oct 1 '(bkMe_absAt1 op)))
					(iani ,(a64f-oct 2 '(bkMe_absAt2 (pAddNat (pMulNat tu8 (ax_mp g anl)) tu4)))
						,(a64f-oct 3 `(bkMe_absAt3 ,(bkM-nat 37)))))
				(iani ,(a64f-four 4) (mpbir (word_ltCongL (a64f_disp slot na la)) la))))
		(theorem F pub a64f_load
			((M P R G A V class) (slot #"bk_slot M P (bk_eLd G A)") (g #"a64_low G") (na #"pNat A")
				(la #"paLT A u80000000") (v #"pNat V") (rd #"a64_rd M A V"))
			#"a64_ins M P R (pAdd P u8) (x_put R G V) M"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(tac-bind
						(a64f-ex xic-tab 'a64_ld '(G V) '((xi_natSet (ax_mp g anl)) (xi_natSet v))
							`(iani (iani g (a64f_abs slot ,(bkM-nat 139) g na la))
								(iani (iani mEqId (mpbir (ax_mp tru (bkM_rdD sem_ceqidd (La1i (a64f_disp slot na la)) sem_ceqidd)) rd)) (x_putMove (ax_mp g anl) v))))
						(lambda (%v5) (tac-return (list 'a64f_ld %v5)))))))
		(theorem F pub a64f_store
			((M P R G A W class) (slot #"bk_slot M P (bk_eSt G A)") (g #"a64_low G") (na #"pNat A")
				(la #"paLT A u80000000") (wr #"a64_wr M A (x_reg R G) W"))
			#"a64_ins M P R (pAdd P u8) R W"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
					(tac-bind
						(a64f-ex xic-tab 'a64_st '(G) '((xi_natSet (ax_mp g anl)))
							`(iani (iani g (a64f_abs slot ,(bkM-nat 137) g na la))
								(iani (iani mEqId mEqId) (mpbir (ax_mp tru (bkM_wrD sem_ceqidd (La1i (a64f_disp slot na la)) sem_ceqidd)) wr))))
						(lambda (%v7) (tac-return (list 'a64f_st %v7)))))))))
