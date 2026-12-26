# The code behind an op is that of the rest of the body, for which the induction speaks
(define-library (backend amd64-baseline proof letbody)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof opstate) F) backend/amd64-baseline/proof/opstate:)
		(prefix (only (backend amd64-baseline proof enter) F) backend/amd64-baseline/proof/enter:)
		(prefix (only (backend amd64-baseline proof forks) F) backend/amd64-baseline/proof/forks:)
		(prefix (only (backend amd64-baseline proof back) F) backend/amd64-baseline/proof/back:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/letbody"))
		(import-unit F backend/amd64-baseline/proof/opstate:F)
		(import-unit F backend/amd64-baseline/proof/enter:F)
		(import-unit F backend/amd64-baseline/proof/forks:F)
		(import-unit F backend/amd64-baseline/proof/back:F)
		(define same '(La1i mEqId))

		(def F abl_onBody ((N X V B Ls M G J class) (dummy i r k set)) wff "A. i A. r A. k (abl_atBody N V B Ls M G J i r k -> abl_go N X (x_addr i) r k)")
		(theorem F pub abl_onBodyIs ((N X V B Ls M G J class) (bound i r k set))
			"abl_onBody N X V B Ls M G J <-> A. i A. r A. k (abl_atBody N V B Ls M G J i r k -> abl_go N X (x_addr i) r k)" 'biid)
		(define (onward i r k) (string-append "(abl_atBody N V B Ls M G J " i " " r " " k " -> abl_go N X (x_addr " i ") " r " " k ")"))
		(theorem F abl_onBodyOf ((N X V B Ls M G J I R K I2 R2 K2 class))
			(string-append #"(I = I2 /\ R = R2) /\ K = K2 -> (" (onward "I" "R" "K") " <-> " (onward "I2" "R2" "K2") ")") '(:steps (by congr)))
		(theorem F abl_onBodyAt ((N X V B Ls M G J class) (i r k set) (bound x y z set))
			#"abl_onBody N X V B Ls M G J /\ abl_atBody N V B Ls M G J i r k -> abl_go N X (x_addr i) r k"
			`(Lmpd anr (!! opsUse x (La1i ws_setSet) (!! opsUse y (La1i ws_setSet) (!! opsUse z (La1i ws_setSet)
				(mpbid (Lsyl abl_onBodyOf (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))
					(Lsyl (!! eal z) (Lsyl (!! eal y) (Lsyl (!! eal x) (Lsyl (bi1i (!! abl_onBodyIs x y z)) ,(pth (up 3) 'anl)))))))))))
		(define onto #"abl_onBody N X V B Ls M G J /\ (abl_fits B J S D /\ abl_widths D G)")
		(theorem F pub abl_bodyComes ((N X V B Ls M G J S D class) (r k set))
			(string-append "((" onto #") /\ xSet Ls) /\ abl_now N V Ls (sx_arg1 S) G M r k -> abj_comes N X V Ls J S r k")
			(let* ((g (pth 'anl 'anl 'anl)) (fits (pth g 'anr 'anl)) (typed `(Lsyl abj_fitsE ,fits)) (now (λ path (apply pth (cons 'anlr path)))))
				`(!! abj_comesI i (Lsyl (!! abl_onBodyAt x y z) (iand ,(fst g)
					(Lsyl abj_atBodyI (iand
						(iand (Lsyl sx_indSet ,(pth `(Lsyl (bi1i abl_regsParts) ,(pth typed 'anr 'anr)) 'anl 'anl)) (Lsyl sx_indSet ,(pth typed 'anl 'anr)))
						(iand (iand ,(now 'anr) (iand ,(pth 'anr 'anl) (Lsyl abl_codeHere (iand (iand ,(pth 'anl 'anl 'anr) ,(pth 'anr 'anl)) ,(pth 'anr 'anr)))))
							(iand (iand ,fits ,(pth g 'anr 'anr)) (iand (Lsyl (bi2i abl_knownNames) ,(now 'anl 'anl)) ,(now 'anl 'anr)))))))))))
		(theorem F pub abl_contBody ((N X V B Ls M G J S D E class))
			(string-append "(" onto #") /\ abl_lies V Ls J S E -> abl_cont N X V E Ls sx_Nil (sx_arg1 S) G M")
			(let* ((g (up 2)) (set `(Lsyl sx_indSet ,(pth 'anr 'anl 'anl 'anr 'anl 'anl))) (place (pth 'anr 'anr 'anl))
					(here (tr (sym `(Dadd02 ,(fst place))) `(Lsyl abl_textNone (iand (iand ,set (iand ,(fst place) (La1i pZeroNat))) ,(pth 'anr 'anr 'anr))))))
				`(Lsyl (bi2i (!! abl_contIs r k)) (!! iald r (!! ialda k (!! abl_doesI i p
					(mpbird (Lsyl abl_goEq (iand ,(snd place) (iand ,same ,same))) (Lsyl abj_comesAt (iand
						(Lsyl abl_bodyComes (iand (iand ,(pth g 'anl) ,set) ,(pth 'anl 'anr)))
						(iand ,(fst place) (mpbird (Lsyl abl_liesC (iand ,same (iand ,same ,here))) ,(pth g 'anr))))))))))))

		# -- The widths

		(define goals `((abl_widthCons (B G N) ((sx_isList (sxt_Bind) (sx_Cons B G)) (ws_isSet N)) (ab_width (sx_Cons B G) N))))
		(generate F (λ (env mutation) (map (λ (r) (equation env r 'nat_eq)) goals)))
		(theorem F abl_widthNew ((A W D N class))
			#"((sx_isNat A /\ sx_isNat W) /\ sx_isList sxt_Bind D) /\ sx_isNat N -> ab_width (sx_Cons (sx_bind A W) D) N = ws_if (A = N) W (ab_width D N)"
			(tr `(sylc abl_widthCons (sylc sx_isList_Cons (Lsyl sx_isBind_el (sylc sx_isBind_bind ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr))) ,(pth 'anl 'anr)) (Lsyl sx_indSet anr))
					`(sxn_syl3 ws_ifEq (bitrd (Lsyl Teqeq1 (sylc nat_eqEq (La1i sx_arg1Node) ,same)) (sylc sxa_eqV ,(pth 'anl 'anl 'anl) anr))
						(La1i sx_arg2Node) ,same)))
		(theorem F abl_widthOf ((S T U W class)) #"S = T /\ U = W -> ((paLT mz (natv U) -> S = yb_bv (natv U)) <-> (paLT mz (natv W) -> T = yb_bv (natv W)))"
			'(:steps (by congr)))
		(theorem F abl_widthsLetS ((D H A W class) (t u set) (bound y s v n set))
			(string-append #"((sx_isList sxt_Bind D /\ abl_widths D H) /\ (sx_isNat A /\ sx_isNat W)) /\ (abp_narrow (pr t u) /\ (paLT mz (natv W) -> t = yb_bv (natv W))) -> "
				"abl_widths (sx_Cons (sx_bind A W) D) (yb_set H (natv A) (pr t u))")
			(let* ((g (up 2)) (nA (pth g 'anl 'anr 'anl)) (nN (pth 'anl 'anr 'anr 'anl)) (is-n (pth 'anl 'anr 'anr 'anr))
					(is (λ (branch cond) (tr `(Lsyl abl_widthNew (iand (iand (iand ,nA ,(pth g 'anl 'anr 'anr)) ,(pth g 'anl 'anl 'anl)) ,nN)) `(Lsyl ,branch ,cond)))))
				`(Lsyl (bi2i (!! abj_widthsIs y s v n)) (iand (!! iald y (!! iald s (!! iald v (!! ialda n (Lmpd (Lsyl abj_setNew ,(pth 'anr 'anl)) (eord
					(exp (mpbird (Lsyl abl_widthOf (iand ,(pth 'anr 'anr 'anl) ,(is 'ws_ifT (mp* 'natvInj nA nN (tr `(opsSym ,(pth 'anr 'anl)) `(opsSym ,is-n)))))) ,(pth g 'anr 'anr)))
					(exp (mpbird (Lsyl abl_widthOf (iand ,same ,(is 'ws_ifF `(mtd ,(pth 'anr 'anl) (exp ,(tr `(opsSym (Lsyl ,is-n anl)) '(Lsyl natvEq (opsSym anr))))))))
						(Lmpd (iand ,(pth 'anr 'anr) ,(pth 'anl 'anr 'anr))
							(Lsyl (!! eal n) (Lsyl (!! eal v) (Lsyl (!! eal s) (Lsyl (!! eal y) (Lsyl anl (Lsyl (bi1i (!! abj_widthsIs y s v n)) ,(pth g 'anl 'anl 'anr))))))))))))))))
						(Lsyl abj_typedSet (iand (Lsyl abj_typedBut (Lsyl anr (Lsyl (bi1i (!! abj_widthsIs y s v n)) ,(pth 'anl 'anl 'anr)))) ,(pth 'anr 'anl)))))))
		(theorem F abl_widthsLetCg ((E H A T T2 U U2 W class))
			(string-append #"T = T2 /\ U = U2 -> ((abp_narrow (pr T U) /\ (paLT mz (natv W) -> T = yb_bv (natv W)) -> abl_widths E (yb_set H A (pr T U))) <-> "
				#"(abp_narrow (pr T2 U2) /\ (paLT mz (natv W) -> T2 = yb_bv (natv W)) -> abl_widths E (yb_set H A (pr T2 U2))))")
			'(:steps (by congr)))
		(theorem F pub abl_widthsLet ((D H A W T U class))
			(string-append #"((sx_isList sxt_Bind D /\ abl_widths D H) /\ (sx_isNat A /\ sx_isNat W)) /\ (((xSet T /\ xSet U) /\ abp_narrow (pr T U)) /\ (paLT mz (natv W) -> T = yb_bv (natv W))) -> "
				"abl_widths (sx_Cons (sx_bind A W) D) (yb_set H (natv A) (pr T U))")
			`(Lmpd (iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr)) (!! opsUse t ,(pth 'anr 'anl 'anl 'anl) (!! opsUse u ,(pth 'anl 'anr 'anl 'anl 'anr)
				(mpbid (Lsyl abl_widthsLetCg (iand ,(at 2 1) ,(at 2 2))) (Lsyl (exp (!! abl_widthsLetS y s v n)) ,(pth (up 2) 'anl)))))))
))
