# Loads of 1 octet, for walk.scm: a unit with such a walk imports this one
(define-library (backend baseline proof octetloads)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-mul)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(prefix (only (backend baseline proof steps) F) backend/baseline/proof/steps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/octetloads"))
		(import-unit F backend/baseline/proof/steps:F)

		(define eight `(La1i ,(bkM-mul 8 1)))
		(theorem F pub blm_doesLoadOctet ((P L G M A X Y class) (hA "xSet A") (hX "xSet X") (hY "xSet Y"))
			#"yb_at G A (yb_bv u40) X -> mem_raw_loadRel M X u1 Y -> obl_does P L (mem_raw_load A u1) G M (yb_bv u8) Y"
			`(exp (mpbid ,(congr 'congr_obl_does same same same same same `(Lsyl congr_yb_bv ,eight) same) ,(mps `(obl_doesLoad hA ,(num 1) hX hY) 'anl 'anr))))
		(theorem F pub blm_octetBelow ((M Q X class)) #"mem_raw_loadRel M Q u1 X -> pNat X /\ paLT X u100"
			`(iand (Lsyl anl (Lsyl anr (Lsyl anl anr)))
				(mpbid (Lsyl ordLtCongR (mEqTrd (Lsyl congr_pow2 ,eight) (La1i blm_pow8))) (Lsyl anr (Lsyl anr (Lsyl anl anr))))))

		# -- The octet at Q stays behind a store of a word at R
		(define same-memory '(Lsyl ws_ifF anr))
		(theorem F pub blm_putKeepOctet ((M Q V B X class)) #"(pNat B /\ blm_beside B Q) -> mem_raw_loadRel M B u1 X -> mem_raw_loadRel (blm_put M Q V) B u1 X"
			`(exp (casesd (exp ,(mps 'abp_loadKeep '(Lsyl (Lsyl anl anl) anr) '(Lsyl anl anll) '(Lsyl anr anll) '(Lsyl blm_stored anr) 'anlr))
				(exp (mpbird ,(congr 'congr_mem_raw_loadRel same-memory same same same) anlr)))))
		(def F pub blm_octetIn ((X Y Q class)) wff #"((pNat X /\ pNat Y) /\ pNat Q) /\ (~ paLT Q X /\ ~ paLT Y (pAdd Q u1))")
		(theorem F blm_octetWithin1 ((B Q C E D G class))
			#"((pNat B /\ pNat C) /\ (pNat D /\ pNat G)) /\ ((pAdd C u1 = E /\ (~ paLT C D /\ ~ paLT G E)) /\ Q = pAdd B C) -> ~ paLT Q (pAdd B D) /\ ~ paLT (pAdd B G) (pAdd Q u1)" (proof (by lia :cert (((2 1) (1 -1)) ((1 1) (0 1) (3 1))))))
		(theorem F pub blm_octetWithin ((B Q C E D G class) (hC "pNat C") (hE "pAdd C u1 = E") (hD "pNat D") (hG "pNat G") (hL "~ paLT C D") (hH "~ paLT G E"))
			#"pNat B /\ Q = pAdd B C -> blm_octetIn (pAdd B D) (pAdd B G) Q"
			'(iand (iand (iand (Lmpd (La1i hD) (Lsyl pAddNat anl)) (Lmpd (La1i hG) (Lsyl pAddNat anl))) (Lsyl blm_withinNat (iand (iand anl (La1i hC)) anr)))
				(Lsyl blm_octetWithin1 (iand (iand (iand anl (La1i hC)) (La1i (iani hD hG))) (iand (La1i (iani hE (iani hL hH))) anr)))))
		(theorem F blm_octetFar1 ((X Y V W Q R class)) #"(((pNat X /\ pNat Y) /\ pNat Q) /\ ((pNat V /\ pNat W) /\ pNat R)) /\ (~ paLT X W /\ (~ paLT Q X /\ ~ paLT W (pAdd R u8))) -> ~ paLT Q (pAdd R u8)" (proof (by lia :cert ((2 1) (0 1) (1 1)))))
		(theorem F blm_octetFar2 ((X Y V W Q R class)) #"(((pNat X /\ pNat Y) /\ pNat Q) /\ ((pNat V /\ pNat W) /\ pNat R)) /\ (~ paLT V Y /\ (~ paLT R V /\ ~ paLT Y (pAdd Q u1))) -> ~ paLT R (pAdd Q u1)" (proof (by lia :cert ((2 1) (0 1) (1 1)))))
		(theorem F pub blm_octetFar ((X Y V W Q R class)) #"(blm_octetIn X Y Q /\ blm_in V W R) /\ blm_apart X Y V W -> pNat Q /\ blm_beside Q R"
			(let ((q (λ path (apply pth (cons 'anl (cons 'anl (cons 'anl path)))))) (r (λ path (apply pth (cons 'anl (cons 'anl (cons 'anr path)))))))
				`(iand ,(pth 'anl 'anl 'anl 'anr) (Lmpd anr (eord
					(exp (orld (Lsyl blm_octetFar1 (iand (iand ,(q 'anl) ,(r 'anl)) (iand anr (iand ,(q 'anr 'anl) ,(r 'anr 'anr)))))))
					(exp (orrd (Lsyl blm_octetFar2 (iand (iand ,(q 'anl) ,(r 'anl)) (iand anr (iand ,(r 'anr 'anl) ,(q 'anr 'anr))))))))))))
		# 2 offsets from the same base
		(theorem F blm_octetUp1 ((B Q R C D E class)) #"((pNat B /\ (pNat C /\ pNat D)) /\ (pAdd D u8 = E /\ ~ paLT C E)) /\ (Q = pAdd B C /\ R = pAdd B D) -> pNat Q /\ ~ paLT Q (pAdd R u8)" (proof (by lia :cert (#false ((2 1) (0 1) (1 -1) (3 1))))))
		(theorem F blm_octetDown1 ((B Q R C D E class)) #"((pNat B /\ (pNat C /\ pNat D)) /\ (pAdd C u1 = E /\ ~ paLT D E)) /\ (Q = pAdd B C /\ R = pAdd B D) -> pNat Q /\ ~ paLT R (pAdd Q u1)" (proof (by lia :cert (#false ((1 1) (0 1) (2 -1) (3 1))))))
		(define (off lemma or) `(Lmpd (Lsyl ,lemma (iand (iand (iand anl (La1i (iani hC hD))) (La1i (iani hE hL))) anr)) (exp (iand (Lsyl anl anr) (,or (Lsyl anr anr))))))
		(theorem F pub blm_octetOver ((B Q R C D E class) (hC "pNat C") (hD "pNat D") (hE "pAdd D u8 = E") (hL "~ paLT C E"))
			#"pNat B /\ (Q = pAdd B C /\ R = pAdd B D) -> pNat Q /\ blm_beside Q R" (off 'blm_octetUp1 'orld))
		(theorem F pub blm_octetUnder ((B Q R C D E class) (hC "pNat C") (hD "pNat D") (hE "pAdd C u1 = E") (hL "~ paLT D E"))
			#"pNat B /\ (Q = pAdd B C /\ R = pAdd B D) -> pNat Q /\ blm_beside Q R" (off 'blm_octetDown1 'orrd))
))
