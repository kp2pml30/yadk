# Powers of two: E's nat_pow2 against the old fold a64_pow2
(define-library (bootstrap sx-compiler decode nat pow)
	(import (owl toplevel)
		(core file)
		(bootstrap sx lib context)
		(prefix (only (bootstrap sx-compiler decode nat p4c) F) bootstrap/sx-compiler/decode/nat/p4c:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/decode/nat/pow"))
		(import-unit F bootstrap/sx-compiler/decode/nat/p4c:F)
		(theorem F sxa_pow2Cong ((I K class)) #"I = K -> a64_pow2 I = a64_pow2 K"
			'(Lsyl wrCode_theCong @ !! mAbsCond r @ aneqd (La1i biid) @ !! exeqd z @ !! exeqd n @ aneqd (aneqd (La1i biid) (Lsyl Teqeq2 Lid)) (La1i biid)))
		# xs_pwS and xs_pwV as implications: their hypotheses hold of K', V' = K, V under C, else mz, u1
		(define c '(wa (pNat V) (xs_pwF K V)))
		(define kc `(ws_if ,c K (mz)))
		(define vc `(ws_if ,c V (u1)))
		(define (both p0 p1) `(ax_mp tru (casesd (exp ,p0) (exp ,p1))))
		(define nvc (both '(mpbird (Lsyl bNatCong (Lsyl ws_ifT anr)) (Lsyl anl anr)) '(mpbird (Lsyl bNatCong (Lsyl ws_ifF anr)) (La1i tu1))))
		(define (pwc ek ev) `(bitrd (Lsyl xs_pwFC0 ,ek) (Lsyl xs_pwFC1 ,ev)))
		(define hvc (both `(mpbird ,(pwc '(Lsyl ws_ifT anr) '(Lsyl ws_ifT anr)) (Lsyl anr anr))
			`(mpbird ,(pwc '(Lsyl ws_ifF anr) '(Lsyl ws_ifF anr)) (La1i xs_pwZ))))
		(theorem F sxa_pwS ((K V class)) #"pNat V -> xs_pwF K V -> xs_pwF (ms K) (pAdd V V)"
			`(exp @ mpbid ,(pwc '(Lsyl Tsuceq (Lsyl ws_ifT Lid)) '(sylc pAddEq (Lsyl ws_ifT Lid) (Lsyl ws_ifT Lid)))
				(La1i (xs_pwS ,nvc ,hvc))))
		(theorem F sxa_pwV ((K V class)) #"pNat V -> xs_pwF K V -> a64_pow2 K = V"
			`(exp @ mEqTrd (Lsyl Teqcom (Lsyl sxa_pow2Cong (Lsyl ws_ifT Lid))) (mEqTrd (La1i (xs_pwV ,nvc ,hvc)) (Lsyl ws_ifT Lid))))
		(define (pw-psi) '(xs_pwF (natv (cv i)) (natv (nat_pow2 (cv i)))))
		(define (cpw) (pwc '(Lsyl natvEq Lid) '(Lsyl natvEq (Lsyl nat_pow2Eq Lid))))
		(theorem F pub sxa_pow2V ((K class)) #"sx_isNat K -> natv (nat_pow2 K) = a64_pow2 (natv K)"
			(lets ((hz `(ax_mp (ax_mp tru (mpbird ,(pwc '(La1i natv_Z) '(La1i sxa_p2Z)) (La1i xs_pwZ))) (ax_mp sx_Z_set (!! sx_abI i v ,(cpw)))))
					(nk (an 'l 'l)) (nz (an 'l 'r)) (npk `(Lsyl nat_predTy ,nk))
					(ih `(Lsyl (!! sx_abE i v ,(cpw)) anr))
					(st (mp* 'sxa_pwS `(Lsyl natvNat (Lsyl nat_pow2Ty ,npk)) ih))
					(now `(mpbird ,(pwc `(Lsyl Teqcom (sylc sxa_predV ,nk ,nz)) `(sylc sxa_p2P ,nk ,nz)) ,st))
					(hs `(exp @ exp @ Lsyl sx_elAt @ sylc (!! sx_abI i v ,(cpw)) (La1i ws_setSet) ,now))
					(at `(Lsyl (!! sx_abE i v ,(cpw)) (! sxa_incInd (cab i ,(pw-psi)) K j ,hz ,hs))))
				`(Lsyl Teqcom ,(mp* 'sxa_pwV `(Lsyl natvNat (Lsyl nat_pow2Ty Lid)) at))))
		(theorem F pub sxa_a64Pow2V ((K class)) #"sx_isNat K -> natv (c_a64_pow2 K) = a64_pow2 (natv K)" 'sxa_pow2V)))
