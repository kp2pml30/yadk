# Where the octets of instructions lie in the code, 1 by 1
(define-library (backend amd64-baseline proof text)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth)
		(only (backend amd64-bootstrap proof sx lits) nat suc)
		(only (bootstrap sx lib context) tr mp*)
		(prefix (only (backend amd64-bootstrap proof sx omove) F) backend/amd64-bootstrap/proof/sx/omove:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/text"))
		(import-unit F backend/amd64-bootstrap/proof/sx/omove:F)
		(define same '(La1i mEqId))

		(def F abl_text ((V E L I K class)) wff #"sx_isList abs_byte L /\ (abs_win V I K L /\ pAdd (pAdd I K) (natv (list_len L)) = E)")
		(theorem F pub abl_textEq ((V E L M I K class)) #"L = M -> (abl_text V E L I K <-> abl_text V E M I K)"
			`(aneqd sx_indCong (aneqd abs_oxWinCg (Lsyl Teqeq1 (sylc pAddEq ,same (Lsyl natvEq list_lenEq))))))
		(theorem F pub abl_textCons ((V E A L I K K2 class))
			#"(pNat I /\ (pNat K /\ ms K = K2)) /\ abl_text V E (sx_Cons A L) I K -> abs_ob V (pAdd I K) (natv A) /\ abl_text V E L I K2"
			(let* ((nI (pth 'anl 'anl)) (nK (pth 'anl 'anr 'anl)) (eK (pth 'anl 'anr 'anr)) (ty (pth 'anr 'anl)) (win (pth 'anr 'anr 'anl))
					(parts `(Lsyl abs_wCons ,ty)) (tl (snd parts))
					(tn `(Lsyl anl (Lsyl abs_octSeq ,tl))) (hn `(Lsyl anl (Lsyl abs_byteE ,(fst parts))))
					(nl `(Lsyl natvNat (sylc list_lenTy ,tn (La1i sxt_NatSized)))))
				`(iand ,(mp* 'abs_winHd nK ty win) (iand ,tl (iand ,(mp* 'abs_winTl nK eK ty win)
					,(tr `(sylc pAddEq (sylc pAddEq ,same (Lsyl Teqcom ,eK)) ,same) `(sylc pAddEq (DaddS2 ,nI ,nK) ,same)
						`(DaddS1 (sylc pAddNat ,nI ,nK) ,nl) `(Lsyl Teqcom (DaddS2 (sylc pAddNat ,nI ,nK) ,nl))
						`(sylc pAddEq ,same (Lsyl Teqcom (sylc abs_wLen ,hn ,tn))) (pth 'anr 'anr 'anr)))))))
		(theorem F pub abl_textOn ((V E L I K class)) #"(pNat I /\ pNat K) /\ abl_text V E L I K -> abl_text V E L (pAdd I K) mz"
			`(iand ,(pth 'anr 'anl) (iand ,(mp* 'abs_winRe (pth 'anl 'anl) (pth 'anl 'anr) (pth 'anr 'anr 'anl))
				(mEqTrd (sylc pAddEq (Dadd02 (sylc pAddNat ,(pth 'anl 'anl) ,(pth 'anl 'anr))) ,same) ,(pth 'anr 'anr 'anr)))))
		(theorem F pub abl_putsRaw ((C J L T class))
			#"sx_isList abs_ins (ab_raw C J) /\ (ws_isSet L /\ ws_isSet T) -> (sx_isList abs_byte C /\ sx_isList abs_ins J) /\ ab_puts (ab_raw C J) L T = list_append C (ab_puts J L T)"
			(let ((inv '(Lsyl abs_oxInv anl)))
				`(iand (iand (mpbid (La1i (ax_mp sx_arg1Node sx_indCong)) (Lmpd (La1i sx_headNode) (Lsyl anr (Lsyl abs_insE ,(fst inv))))) ,(snd inv))
					(mEqTrd ,(mp* 'abs_oxPutsC (fst inv) (snd inv) (pth 'anr 'anl) (pth 'anr 'anr)) (La1i abs_oxEncR)))))
		(theorem F pub abl_textRaw ((V E A C R I K K2 class))
			#"(pNat I /\ (pNat K /\ ms K = K2)) /\ ((sx_isList abs_byte (sx_Cons A C) /\ ws_isSet R) /\ abl_text V E (list_append (sx_Cons A C) R) I K) -> abs_ob V (pAdd I K) (natv A) /\ ((sx_isList abs_byte C /\ ws_isSet R) /\ abl_text V E (list_append C R) I K2)"
			(let* ((ty (pth 'anr 'anl 'anl)) (sR (pth 'anr 'anl 'anr)) (parts `(Lsyl abs_wCons ,ty))
					(app `(Lsyl abs_appCons (iand (Lsyl (ax_mp abs_byteSized sx_isListSized) ,ty)
						(iand (Lsyl sx_indSet (Lsyl anl (Lsyl abs_byteE ,(fst parts)))) (iand (Lsyl sx_indSet ,(snd parts)) ,sR)))))
					(on `(Lsyl abl_textCons (iand anl (mpbid (Lsyl abl_textEq ,app) ,(pth 'anr 'anr))))))
				`(iand ,(fst on) (iand (iand ,(snd parts) ,sR) ,(snd on)))))
		(theorem F DaddS2b ((G wff) (A class) (h #"G -> pNat A")) #"G -> pAdd A u1 = ms A"
			(tr `(sylc pAddEq ,same (La1i Tb10)) `(DaddS2 h (La1i pZeroNat)) '(Lsyl Tsuceq (Dadd02 h))))
		(define l8 "(sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))")
		(define (shr8 x) (string-append "(nat_shr " x " " l8 ")"))
		(define (low8 x) (string-append "(natv (nat_low " x " " l8 "))"))
		(theorem F pub abl_quadObs ((V E N J L T I K class))
			(string-append
				"((pNat I /\\ pNat K) /\\ (sx_isList abs_ins (sx_Cons (sx_iQuad N) J) /\\ (ws_isSet L /\\ ws_isSet T))) /\\ abl_text V E (ab_puts (sx_Cons (sx_iQuad N) J) L T) I K -> "
				"((abs_ob V (pAdd I K) " (low8 "N") " /\\ abs_ob V (pAdd I (pAdd K u1)) " (low8 (shr8 "N")) ") /\\ (abs_ob V (pAdd I (pAdd K u2)) "
				(low8 (shr8 (shr8 "N"))) " /\\ abs_ob V (pAdd I (pAdd K (Tb1 u1))) " (low8 (shr8 (shr8 (shr8 "N"))))
				")) /\\ (sx_isList abs_ins J /\\ abl_text V E (ab_puts J L T) I (pAdd K u4))")
			(let* ((nI (pth 'anl 'anl 'anl)) (nK (pth 'anl 'anl 'anr)) (inv `(Lsyl abs_oxInv ,(pth 'anl 'anr 'anl)))
					(n (λ (k) `(La1i ,(nat k)))) (plus (λ (k) (if (= k 0) nK `(sylc pAddNat ,nK ,(n k)))))
					(puts (tr (mp* 'abs_oxPutsC (fst inv) (snd inv) (pth 'anl 'anr 'anr 'anl) (pth 'anl 'anr 'anr 'anr)) '(La1i abs_oxEncQ)))
					(on (λ (k t) `(Lsyl abl_textCons (iand (iand ,nI (iand ,(plus k)
						,(if (= k 0) `(Lsyl Teqcom (DaddS2b ,nK)) (tr `(Lsyl Teqcom (DaddS2 ,nK ,(n k))) `(sylc pAddEq ,same (La1i ,(suc k))))))) ,t))))
					(o0 (on 0 `(mpbid (Lsyl abl_textEq ,puts) anr))) (o1 (on 1 (snd o0))) (o2 (on 2 (snd o1))) (o3 (on 3 (snd o2))))
				`(iand (iand (iand ,(fst o0) ,(fst o1)) (iand ,(fst o2) ,(fst o3))) (iand ,(snd inv) ,(snd o3)))))
		(theorem F pub abl_quad4 ((V E N J L T I K class))
			#"((pNat I /\ pNat K) /\ (sx_isList abs_ins (sx_Cons (sx_iQuad N) J) /\ (ws_isSet L /\ ws_isSet T))) /\ ((sx_isNat N /\ paLT (natv N) u100000000) /\ abl_text V E (ab_puts (sx_Cons (sx_iQuad N) J) L T) I K) -> (cpu_four V (x_addr I) K /\ cpu_d4 V (x_addr I) K = natv N) /\ (sx_isList abs_ins J /\ abl_text V E (ab_puts J L T) I (pAdd K u4))"
			(let* ((all `(Lsyl abl_quadObs (iand anl ,(pth 'anr 'anr)))) (ob (λ path `(Lsyl ,(apply pth (cons 'anl path)) ,all)))
					(four (mp* 'abs_four (pth 'anl 'anl 'anl) (pth 'anl 'anl 'anr) (ob 'anl 'anl) (ob 'anl 'anr) (ob 'anr 'anl) (ob 'anr 'anr))))
				`(iand (iand ,(fst four) (mEqTrd ,(snd four) (sylc abs_oxQ ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anl 'anr)))) ,(snd all))))))
