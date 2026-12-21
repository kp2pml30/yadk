# Copied from R3.4b/a64fwdDiff.scm; this is the source
(define-library (backend amd64 forward a64fwdDiff)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 forward a64fwdShift) F) backend/amd64/forward/a64fwdShift:)
		(prefix (only (backend amd64 forward a64fwdRegs) xic-tab) a64fwdRegs:)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend amd64 block xsLib) xs-dbody)
		(only (backend amd64 forward a64fwdRegs) n1f-g n1f-h n1f-oct)
		(only (backend amd64 forward a64fwdShift) n1f-dex))
	(export F)
	(begin
		(define F (unit "backend/amd64/forward/a64fwdDiff"))
		(import-unit F backend/amd64/forward/a64fwdShift:F)
		(theorem F n1f_subQ
			((M P R G H V class) (slot #"bk_slot M P (bk_eSub G H)") (ng #"pNat G") (lg #"paLT G u10")
				(nh #"pNat H") (lh #"paLT H u10"))
			#"(x_word V /\ a64_wrap (pAdd (x_reg R G) V) = a64_wrap (x_reg R H)) -> a64_ins M P R (pAdd P (Tb1 u1)) (n1f_bank R H V) M"
			(mm1-proof
				(let*
					((out `(mEqTrd (Lsyl x_atCong ,(n1f-h)) (Lsyl (ax_mp nh bankValue) anll)))
						(g '(bkMe_hiLo ng lg)) (h '(bkMe_hiLo nh lh)))
					(let
						((value
								(list 'iand (list 'mpbird (list 'bkM_arithD 'sem_ceqidd 'sem_ceqidd (n1f-h) out) '(Lsyl (n1f_arithV nh lh) anll)) (list 'iand (list 'mpbird (list 'Lsyl 'hWordCong out) 'anl) (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Taddeqd (list 'Lsyl 'x_atCong (n1f-g)) out)) (list 'mEqTrd 'anr (list 'opsSym (list 'Lsyl 'bkM_wrapCong (list 'Lsyl 'x_atCong (n1f-h))))))))))
						(let
							((rr (list 'iand (list 'La1i (list 'iani (list 'ax_mp g 'anl) (list 'ax_mp h 'anl))) (list 'iand (list 'La1i (list 'iani (n1f-oct 0 'bkMe_e3At0 '(bkMe_rexNat bkMe_hiNat bkMe_hiNat)) (n1f-oct 1 'bkMe_e3At1 (bkM-nat 41)))) (list 'iand (list 'La1i (n1f-oct 2 'bkMe_e3At2 '(bkMe_modrmNat bkMe_loNat bkMe_loNat))) (list 'iand '(La1i mEqId) value))))))
							(tac-bind
								(tac-bind (xs-dbody 'a64_sub) (lambda (%v1) (n1f-dex a64fwdRegs:xic-tab %v1 '((bk_hi G) (bk_lo G) (bk_hi H) (bk_lo H)) (map (lambda (t) (list 'La1i (list 'xi_natSet t))) '(bkMe_hiNat bkMe_loNat bkMe_hiNat bkMe_loNat)) rr)))
								(lambda (form) (with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44) (list 'Lsyl 'orl (list 'iand '(La1i mEqId) (list 'Lsyl 'orr (list 'Lsyl 'orl (list 'Lsyl 'orr form)))))))))))))
		(theorem F n1f_subEx ((X Y class) (bound v set) (x #"x_word X") (y #"x_word Y"))
			#"E. v (x_word v /\ a64_wrap (pAdd Y v) = a64_wrap X)"
			'(ax_mp tru @ !! opsUseNat a (La1i (ax_mp x anl)) @ !! opsUseNat b (La1i (ax_mp y anl)) @ Lmpd
				(sylc (word_subTotal word_mod64Nat)
					(iand (Lsyl anl anlr)
						(mpbird (Lsyl word_ltCongL (Lsyl anr anlr)) (La1i (ax_mp x anr))))
					(iand anrl (mpbird (Lsyl word_ltCongL anrr) (La1i (ax_mp y anr))))) @ !! eximd v @ exp
				@ iand
				(iand (Lsyl indNatCv (Lsyl anl (Lsyl anlr (Lsyl anl anr))))
					(Lsyl anr (Lsyl anlr (Lsyl anl anr))))
				(mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq1 (opsSym (Lsyl anrr anl))))
					(mEqTrd (Lsyl bkM_wrapEq (iand (Lsyl indNatCv (Lsyl anl (Lsyl anlr anr))) anrr))
						(mEqTrd (Lsyl anr (Lsyl anlr anl))
							(La1i (Teqcom (bkM_wrapId (ax_mp x anl) (ax_mp x anr)))))))))
		(theorem F pub n1f_sub
			((M P R G H class) (bound v set) (slot #"bk_slot M P (bk_eSub G H)") (ng #"pNat G")
				(lg #"paLT G u10") (nh #"pNat H") (lh #"paLT H u10") (x #"x_word (x_reg R H)")
				(y #"x_word (x_reg R G)"))
			#"E. v (x_word v /\ a64_ins M P R (pAdd P (Tb1 u1)) (n1f_bank R H v) M)"
			'(ax_mp (n1f_subEx x y) @ !! eximi v @ iand anl (n1f_subQ slot ng lg nh lh)))))
