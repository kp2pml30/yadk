# The states of the bottom and the process around an op, and what the bottom's types say of the backend's widths
(define-library (backend amd64-baseline proof opstate)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(prefix (only (backend amd64-bootstrap proof sx fop) F) backend/amd64-bootstrap/proof/sx/fop:)
		(prefix (only (backend amd64-bootstrap proof valzero) F) backend/amd64-bootstrap/proof/valzero:)
		(prefix (only (backend amd64-baseline proof toeqs) F) backend/amd64-baseline/proof/toeqs:)
		(prefix (only (backend amd64-baseline proof memop) F) backend/amd64-baseline/proof/memop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/opstate"))
		(import-unit F backend/amd64-bootstrap/proof/sx/fop:F)
		(import-unit F backend/amd64-bootstrap/proof/valzero:F)
		(import-unit F backend/amd64-baseline/proof/toeqs:F)
		(import-unit F backend/amd64-baseline/proof/memop:F)
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(nat k)))
		# apart, as a theorem has at most 55 bound variables
		(define F (congr-lemmas F '((yb_op 8 #t) (sxd_op 1 #f))))

		# what `by-op` closes an op with that the backend refuses
		(theorem F abl_fitsNot ((A class) (p wff)) #"A = sx_False /\ A = sx_True -> p" `(sylc absurd (La1i obq_neFT) ,(tr (sym 'anl) 'anr)))

		(def F abl_now ((N V Ls Q H M R K class)) wff #"(abl_known Ls Q R K H /\ abl_words Q R) /\ abl_mem N V M R K")
		(def F abl_cont ((N X V E Ls T Q H M class) (dummy r k set)) wff #"A. r A. k (abl_now N V Ls Q H M r k -> abl_does N X V E Ls T sx_Nil r k)")
		(theorem F abl_contIs ((N X V E Ls T Q H M class) (bound r k set))
			#"abl_cont N X V E Ls T Q H M <-> A. r A. k (abl_now N V Ls Q H M r k -> abl_does N X V E Ls T sx_Nil r k)" 'biid)
		(theorem F abl_contOf ((N X V E Ls T Q H M R K P J class))
			#"P = R /\ J = K -> ((abl_now N V Ls Q H M P J -> abl_does N X V E Ls T sx_Nil P J) <-> (abl_now N V Ls Q H M R K -> abl_does N X V E Ls T sx_Nil R K))" '(:steps (by congr)))
		(theorem F pub abl_contAt ((N X V E Ls T Q H M class) (r k set) (bound s m set)) #"abl_cont N X V E Ls T Q H M /\ abl_now N V Ls Q H M r k -> abl_does N X V E Ls T sx_Nil r k"
			`(Lmpd anr (Lsyl (!! opsUse s (La1i ws_setSet) (!! opsUse m (La1i ws_setSet)
				(mpbid (Lsyl abl_contOf (iand ,(at 2 1) anr)) (Lsyl (!! eal m) (Lsyl (!! eal s) (Lsyl (bi1i (!! abl_contIs s m)) ,(up 2))))))) anl)))
		(theorem F abl_contCg ((N X V E Ls T Q P H A W U O M class))
			#"(W = U /\ O = M) /\ Q = P -> (abl_cont N X V E Ls T Q (yb_set H A W) O <-> abl_cont N X V E Ls T P (yb_set H A U) M)" '(:steps (by congr)))
		(theorem F pub abl_contTo ((N X V E Ls T Q P H A W U O M class))
			#"abl_cont N X V E Ls T Q (yb_set H A W) O /\ ((W = U /\ O = M) /\ Q = P) -> abl_cont N X V E Ls T P (yb_set H A U) M"
			'(mpbid (Lsyl abl_contCg anr) anl))
		(def F abl_atOp ((N V Ls S A Z D H M F R K class)) wff
			(string-append #"((abl_regsOk S /\ abl_now N V Ls (sx_arg1 S) H M R K) /\ (sx_isNat A /\ paLT (natv A) u1000)) /\ "
				#"((sx_isList sxt_Bind D /\ abl_widths D H) /\ ab_fits_op F Z D = sx_True)"))

		# -- Words and widths

		(theorem F pub abl_bitsWord ((N X class) (bound d set)) #"yb_bits N X -> x_word X"
			(let* ((g (up 1)) (size (λ (g) (pth g 'anl))) (nN (λ (g) (pth (size g) 'anl 'anl))) (d '(Lsyl indNatCv (Lsyl anl anr))) (pow '(La1i word_powNat))
					# 2^64 is 2^N times 2^d
					(whole (tr (sym '(La1i abp_pow64)) (sym `(Lsyl abp_pwC (Lsyl anr anr))) (mp* 'word_powAdd (n 2) (nN g) d))))
				`(iand ,(pth 'anr 'anl) (Lmpd ,(mp* 'abp_cmpGe (n 64) (nN 'Lid) (pth 'anl 'anr)) (!! opsElim d (exp
					(mpbird (Lsyl ordLtCongR ,whole)
						(abp_ltLe ,(pth g 'anr 'anl) ,pow (sylc pMulNat ,pow ,pow) ,(pth g 'anr 'anr) ,(mp* 'abpT_mulGe pow pow `(Lsyl abpT_pwPos ,d))))))))))
		(theorem F pub abl_bvIs ((N class) (w set) (bound n set)) #"pNat N /\ yb_bv w = yb_bv N -> w = N"
			`(!! opsUse n (Lsyl abpD_natSet anl) ,(tr `(Lsyl anr (xInjD (xSetN pZeroNat) xSetS (xSetN pZeroNat) xSetS ,(tr '(Lsyl anr anl) (sym '(Lsyl congr_yb_bv anr))))) 'anr)))
		(theorem F abl_widthsIs ((E G class) (bound y t v n set))
			#"abl_widths E G <-> A. y A. t A. v A. n (yb_at G y t v /\ (sx_isNat n /\ natv n = y) -> paLT mz (natv (ab_width E n)) -> t = yb_bv (natv (ab_width E n))) /\ abl_typed G" 'biid)
		(theorem F abl_widthCg ((D A B S T class)) #"A = B /\ S = T -> ((paLT mz (natv (ab_width D A)) -> S = yb_bv (natv (ab_width D A))) <-> (paLT mz (natv (ab_width D B)) -> T = yb_bv (natv (ab_width D B))))"
			'(:steps (by congr)))
		(theorem F pub abl_widthAt ((D H Y T V class) (bound y t v n set))
			#"abl_widths D H /\ ((sx_isNat Y /\ (xSet T /\ xSet V)) /\ yb_at H (natv Y) T V) -> paLT mz (natv (ab_width D Y)) -> T = yb_bv (natv (ab_width D Y))"
			(let ((g (up 4)))
				`(!! opsUse n (Lsyl sx_indSet ,(pth 'anr 'anl 'anl)) (!! opsUse y (La1i sxd_natvSet) (!! opsUse t ,(pth (up 2) 'anr 'anl 'anr 'anl) (!! opsUse v ,(pth (up 3) 'anr 'anl 'anr 'anr)
					(mpbid (Lsyl abl_widthCg (iand ,(at 4 1) ,(at 4 3)))
						(Lmpd (iand (mpbird (Lsyl abl_atOf (iand (iand ,(at 4 2) ,(at 4 3)) ,(at 4 4))) ,(pth g 'anr 'anr))
								(iand (mpbird (Lsyl sx_indCong ,(at 4 1)) ,(pth g 'anr 'anl 'anl)) ,(tr `(Lsyl natvEq ,(at 4 1)) (sym (at 4 2)))))
							(Lsyl (!! eal n) (Lsyl (!! eal v) (Lsyl (!! eal t) (Lsyl (!! eal y) (Lsyl anl (Lsyl (bi1i (!! abl_widthsIs y t v n)) ,(pth g 'anl)))))))))))))))
		(theorem F pub abl_widthIs ((D H I Y class) (w a set))
			#"((sx_isNat I /\ sx_isNat Y) /\ (sx_isList sxt_Bind D /\ abl_widths D H)) /\ (ab_as I D Y = sx_True /\ yb_at H (natv Y) (yb_bv w) a) -> w = natv I"
			(let* ((nI (pth 'anl 'anl 'anl)) (nY (pth 'anl 'anl 'anr)) (as (mp* 'abs_asT nI (pth 'anl 'anr 'anl) nY (pth 'anr 'anl))) (is `(Lsyl natvEq ,(snd as))))
				`(Lsyl (!! abl_bvIs n) (iand (Lsyl natvNat ,nI) ,(tr `(Lmpd (mpbid (Lsyl ordLtCongR ,is) ,(pth as 'anl 'anl))
						(Lsyl (!! abl_widthAt y t v n) (iand ,(pth 'anl 'anr 'anr) (iand (iand ,nY (iand (La1i (xSetP (xSetN pZeroNat) xSetS)) (La1i xSetS))) ,(pth 'anr 'anr)))))
					(sym `(Lsyl congr_yb_bv ,is)))))))

		# -- Around the op

		(theorem F pub abl_readyHas ((N V Ls E D H M R K Y T W class))
			#"abl_ready N V Ls E D H M R K /\ ((sx_isNat Y /\ (xSet T /\ xSet W)) /\ yb_at H (natv Y) T W) -> abl_has Ls E R K Y W"
			`(Lsyl anr (Lsyl abl_knownAt (iand ,(pth 'anl 'anr 'anl 'anl) anr))))
		(theorem F pub abl_readyClear ((N V Ls E D H M R K class)) #"abl_ready N V Ls E D H M R K -> abl_clear E D" `(iand ,(pth 'anl 'anl 'anr) ,(pth 'anl 'anr)))
		(def F abl_inReg ((N X V E Ls T D U R K class) (dummy s set)) wff #"A. s (abl_spare D R s /\ x_reg s D = U -> abl_does N X V E Ls T sx_Nil s K)")
		(theorem F abl_inRegIs ((N X V E Ls T D U R K class) (bound s set))
			#"abl_inReg N X V E Ls T D U R K <-> A. s (abl_spare D R s /\ x_reg s D = U -> abl_does N X V E Ls T sx_Nil s K)" 'biid)
		(theorem F pub abl_inRegAt ((N X V E Ls T D U R K class) (bound s set))
			#"abl_inReg N X V E Ls T D U R K /\ (abl_spare D R s /\ x_reg s D = U) -> abl_does N X V E Ls T sx_Nil s K" '(Lmpd anr (Lsyl (!! eal s) (Lsyl (bi1i (!! abl_inRegIs s)) anl))))
		(theorem F pub abl_letStep((G wff) (N X V E Ls T S F A H M C U class) (r k set) (bound s m set)
				(ho "G -> bl_op S F = bl_let S F") (ha "G -> bl_after S A F = bl_take S A")
				(hr #"G -> (abl_regsOk S /\ abl_now N V Ls (sx_arg1 S) H M r k) /\ (sx_isNat A /\ paLT (natv A) u1000)")
				(hu #"G -> xSet C /\ x_word U")
				(hc "G -> abl_cont N X V E Ls T (sx_arg1 (bl_after S A F)) (yb_set H (natv A) (pr C U)) M")
				(hx #"G /\ (abl_ready N V Ls (abl_left S) (abl_next S) H M r m /\ abl_inReg N X V E Ls T (natv (abl_next S)) U r m) -> abl_does N X V E Ls T (bl_to (abl_left S) (abl_next S) F) r m"))
			"G -> abl_does N X V E Ls T (bl_op S F) r k"
			(let ((g (up 2)))
				`(mpbird (Lsyl abl_letOf ho) (!! abl_doLet m (Lsyl anl hr) (Lsyl hx (iand anl (iand anr (Lsyl (bi2i (!! abl_inRegIs s)) (!! ialda s
					(Lsyl (!! abl_contAt p q) (iand
						(Lsyl abl_contTo (iand (Lsyl hc ,g) (iand (iand ,same ,same) ,(tr `(Lsyl sxx_arg1Eq (Lsyl ha ,g)) `(Lsyl abl_takeIs (Lsyl ,(pth 'anl 'anl) (Lsyl hr ,g)))))))
						(Lsyl abl_letEnd (iand (Lsyl anr anl) (iand anr (iand (Lsyl anr (Lsyl hr ,g)) (Lsyl hu ,g))))))))))))))))
		(theorem F pub abl_setStep ((G wff) (N X V E Ls T S F A H M C U P class) (r k set)
				(ho "G -> bl_op S F = sx_Nil") (ha "G -> bl_after S A F = bl_set S A P")
				(hr #"G -> (abl_regsOk S /\ abl_now N V Ls (sx_arg1 S) H M r k) /\ (sx_isNat A /\ paLT (natv A) u1000)")
				(hu #"G -> xSet C /\ x_word U")
				(hp #"G -> (sx_isPlace P /\ ~ sx_head P = sym_pReg) /\ abl_held P Ls r k A U")
				(hc "G -> abl_cont N X V E Ls T (sx_arg1 (bl_after S A F)) (yb_set H (natv A) (pr C U)) M"))
			"G -> abl_does N X V E Ls T (bl_op S F) r k"
			(let ((state (pth 'hr 'anl 'anr)) (types `(iand (iand (Lsyl anl (Lsyl anr (Lsyl sx_isRegsInv ,(pth '(Lsyl (bi1i abl_regsParts) (Lsyl (Lsyl anl anl) hr)) 'anl 'anl)))) ,(pth 'hr 'anr 'anl)) (iand ,(pth 'hp 'anl 'anl) ,(pth 'hr 'anr 'anr)))))
				`(mpbird (Lsyl abl_letOf ho) (Lsyl (!! abl_contAt p q) (iand
					(Lsyl abl_contTo (iand hc (iand (iand ,same ,same) ,(tr '(Lsyl sxx_arg1Eq ha) '(La1i sx_arg1Node)))))
					(iand (iand
							(Lsyl abl_knownPut (iand (iand ,(pth state 'anl 'anl) ,types) (iand (Lsyl anl hu) (iand (Lsyl anr hu) (Lsyl anr hp)))))
							(Lsyl abl_wordsPut (iand (iand ,(pth state 'anl 'anr) ,types) (Lsyl absurd ,(pth 'hp 'anl 'anr)))))
						,(pth state 'anr)))))))
))
