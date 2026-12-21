# Copied from R3.4b/a64fwdRegs.scm; this is the source
(define-library (backend amd64 forward a64fwdRegs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 forward base a64fwdCong) F) backend/amd64/forward/base/a64fwdCong:)
		(prefix (only (backend amd64 forward base a64fwdWrite) F) backend/amd64/forward/base/a64fwdWrite:)
		(prefix (only (backend amd64 forward base a64fwdBank) F) backend/amd64/forward/base/a64fwdBank:)
		(prefix (only (backend amd64 forward base a64fwdISA) xic-tab) a64fwdISA:)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend amd64 block xiLib) xic-lemma)
		(only (backend amd64 forward base a64fwdISA) a64f-ex a64f-oct))
	(export F xic-tab n1f-oct n1f-rr n1f-g n1f-h)
	(begin
		(define F (unit "backend/amd64/forward/a64fwdRegs"))
		# a64fwdISA's table, the last in the import closure (a64fwdBank's)
		(define xic-tab a64fwdISA:xic-tab)
		(import-unit F backend/amd64/forward/base/a64fwdCong:F)
		(import-unit F backend/amd64/forward/base/a64fwdWrite:F)
		(import-unit F backend/amd64/forward/base/a64fwdBank:F)
		# Choose zero for the unconstrained arithmetic flags, without requiring a particular old RFLAGS.
		(def F n1f_bank ((R J V class)) class #"x_put (x_put R x_flags mz) J V")
		(theorem F pub n1f_bankSet ((R J V class) (r #"ir_isSet R") (j #"pNat J") (v #"pNat V"))
			#"ir_isSet (n1f_bank R J V)"
			'(a64f_bankSet (a64f_bankSet r (xi_natSet tu10) (xi_natSet pZeroNat)) (xi_natSet j) (xi_natSet v)))
		(theorem F n1f_dstNe ((J class) (lt #"paLT J u10")) #"~ x_flags = J"
			'(mt (mpbird (Lsyl word_ltCongL Lid) (La1i lt)) (ordIrrefl tu10)))
		(theorem F n1f_arith ((R J V class) (j #"pNat J") (lt #"paLT J u10") (v #"pNat V"))
			#"a64_arith R (n1f_bank R J V) J V"
			(mm1-proof
				(let* ((jf '(n1f_dstNe lt)) (nf (bkM-nat 16)))
					(refine
						`(iani
							(iani (bankValue j v)
								(mpbir (hWordCong (Teqtr (bkK_movO ,nf (x_putMove j v) ,jf) (bankValue ,nf pZeroNat))) (iani pZeroNat word_m64Positive)))
							(!! ax_gen k (exp (mEqTrd (Lsyl x_putFrame anl) (Lsyl x_putFrame anr)))))))))
		(define xic-tab (xic-lemma xic-tab 'a64_arith mm1-undef 'a64f_arS mm1-undef mm1-undef))
		(define (n1f-oct k rule np) (a64f-oct k (list rule np)))
		(define (n1f-rr form op last)
			(mm1-lazy
				(let ((g '(bkMe_hiLo ng lg)))
					(let ((h '(bkMe_hiLo nh lh)))
						(let ((vals '((bk_hi G) (bk_lo G) (bk_hi H) (bk_lo H))))
							(let
								((sets '((xi_natSet bkMe_hiNat) (xi_natSet bkMe_loNat) (xi_natSet bkMe_hiNat) (xi_natSet bkMe_loNat))))
								(a64f-ex xic-tab form vals sets (list 'iani (list 'iani (list 'ax_mp g 'anl) (list 'ax_mp h 'anl)) (list 'iani (list 'iani (n1f-oct 0 'bkMe_e3At0 '(bkMe_rexNat bkMe_hiNat bkMe_hiNat)) (n1f-oct 1 'bkMe_e3At1 (bkM-nat op))) (list 'iani (n1f-oct 2 'bkMe_e3At2 '(bkMe_modrmNat bkMe_loNat bkMe_loNat)) (list 'iani 'mEqId last)))))))))))
		(define (n1f-g) '(La1i (ax_mp (bkMe_hiLo ng lg) anr)))
		(define (n1f-h) '(La1i (ax_mp (bkMe_hiLo nh lh) anr)))
		(theorem F pub n1f_movR
			((M P R G H class) (slot #"bk_slot M P (bk_eMovR G H)") (ng #"pNat G") (lg #"paLT G u10")
				(nh #"pNat H") (lh #"paLT H u10") (nv #"pNat (x_reg R G)"))
			#"a64_ins M P R (pAdd P (Tb1 u1)) (x_put R H (x_reg R G)) M"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22)
					(tac-bind
						(n1f-rr 'a64_movR 137
							`(mpbir
								(ax_mp tru (bkM_effD sem_ceqidd sem_ceqidd ,(n1f-h) (Lsyl x_atCong ,(n1f-g))))
								(x_putMove nh nv)))
						(lambda (%u1) (tac-return `(orl (iani mEqId (orl (orr ,%u1))))))))))
		(theorem F pub n1f_add
			((M P R G H class) (slot #"bk_slot M P (bk_eAdd G H)") (ng #"pNat G") (lg #"paLT G u10")
				(nh #"pNat H") (lh #"paLT H u10"))
			#"a64_ins M P R (pAdd P (Tb1 u1)) (n1f_bank R H (a64_wrap (pAdd (x_reg R H) (x_reg R G)))) M"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30)
					(tac-bind
						(n1f-rr 'a64_add 1
							`(mpbir
								(ax_mp tru (bkM_arithD sem_ceqidd sem_ceqidd ,(n1f-h) (Lsyl bkM_wrapCong (Taddeqd (Lsyl x_atCong ,(n1f-h)) (Lsyl x_atCong ,(n1f-g))))))
								(n1f_arith nh lh pTheNat)))
						(lambda (%u3) (tac-return `(orl (iani mEqId (orr (orl (orl ,%u3)))))))))))
		(theorem F pub n1f_subValue
			((M P R G H V class) (slot #"bk_slot M P (bk_eSub G H)") (ng #"pNat G") (lg #"paLT G u10")
				(nh #"pNat H") (lh #"paLT H u10") (wv #"x_word V")
				(sum #"a64_wrap (pAdd (x_reg R G) V) = a64_wrap (x_reg R H)"))
			#"a64_ins M P R (pAdd P (Tb1 u1)) (n1f_bank R H V) M"
			(mm1-proof
				(let* ((out `(mEqTrd (Lsyl x_atCong ,(n1f-h)) (La1i (bankValue nh (ax_mp wv anl))))))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45 aux46 aux47 aux48)
						(tac-bind
							(n1f-rr 'a64_sub 41
								`(iani (mpbir (ax_mp tru (bkM_arithD sem_ceqidd sem_ceqidd ,(n1f-h) ,out)) (n1f_arith nh lh (ax_mp wv anl))) (iani (mpbir (hWordCong (ax_mp tru ,out)) wv) (ax_mp tru (mEqTrd (Lsyl bkM_wrapCong (Taddeqd (Lsyl x_atCong ,(n1f-g)) ,out)) (mEqTrd (La1i sum) (opsSym (Lsyl bkM_wrapCong (Lsyl x_atCong ,(n1f-h))))))))))
							(lambda (%u5) (tac-return `(orl (iani mEqId (orr (orl (orr ,%u5))))))))))))))
