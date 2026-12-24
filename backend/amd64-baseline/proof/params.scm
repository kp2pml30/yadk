# The widths that a block knows of its parameters are those of its types
(define-library (backend amd64-baseline proof params)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend amd64-baseline proof tac)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend amd64-baseline proof bodies) F) backend/amd64-baseline/proof/bodies:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/params"))
		(import-unit F backend/amd64-baseline/proof/bodies:F)
		(import-unit F logic/word/lia:F)
		(define same '(La1i mEqId))
		(generate F (λ (env mutation)
			(map (λ (r) (apply equation (append (list env r) (remove (λ (f) (eq? f (car (cadddr r)))) '(nat_eq nat_inc ab_width ab_params)))))
				'((abj_widthCons (X W R Y) ((sx_isList (sxt_Bind) (sx_Cons (sx_bind X W) R)) (ws_isSet Y)) (ab_width (sx_Cons (sx_bind X W) R) Y))
					(abj_paramsCons (H T K) ((sx_isList (sxt_BTy) (sx_Cons H T)) (ws_isSet K)) (ab_params (sx_Cons H T) K))
					(abj_paramsFirst (H T K C) () (ab_params__1 (sx_Cons H T) K C))))))

		# -- The width of 1 type

		(define (width x) (string-append "ws_if (sx_head " x " = sym_bBv) (sx_arg1 " x ") sx_Z"))
		(define (of-width t w) (string-append "paLT mz (natv (" w ")) -> " t " = yb_bv (natv (" w "))"))
		(theorem F abj_ofEq ((T S V W class)) (string-append "T = S /\\ V = W -> ((" (of-width "T" "V") ") <-> (" (of-width "S" "W") "))") '(:steps (by congr)))
		(theorem F abj_ltMz ((A B class)) #"A = B -> (paLT mz A <-> paLT mz B)" '(:steps (by congr)))
		(theorem F abj_ofZ((T class)) (of-width "T" "sx_Z") '(ax_mp (mtbir (ax_mp natv_Z abj_ltMz) (ax_mp pZeroNat ordIrrefl)) absurd))
		(theorem F abj_tyCg ((X Y class)) (string-append "X = Y -> ((" (of-width "sxd_ty X" (width "X")) ") <-> (" (of-width "sxd_ty Y" (width "Y")) "))") '(:steps (by congr)))
		(theorem F abj_tyWidth ((X class) (bound a b set)) (string-append "sx_isBTy X -> (" (of-width "sxd_ty X" (width "X")) ")")
			(let* ((in '(!! sx_abI v w abj_tyCg))
					(no (λ (c) `(mpbird (Lsyl abj_ofEq (iand ,same (La1i (ax_mp (mtbir (ax_mp sx_headNode Teqeq1) ,(sx-sym-ne c 'bBv)) ws_ifF)))) (La1i abj_ofZ)))))
				`(Lsyl (!! sx_abE v w abj_tyCg) (!! sx_isBTyInd a b
					(sylc ,in (Lsyl sx_bBv_set sx_indSet) (mpbird (Lsyl abj_ofEq (iand sxd_tyBv (La1i (mEqTr (ax_mp sx_headNode ws_ifT) sx_arg1Node)))) (La1i ,same)))
					(exp (sylc ,in (La1i (ax_mp ws_setSet sx_bCodeOf_set)) ,(no 'bCodeOf)))
					(ax_mp (ax_mp tru ,(no 'Nil)) (ax_mp sx_Nil_set ,in))
					(exp (exp (exp (sylc ,in (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))) ,(no 'Cons)))))))))

		# -- The width of a parameter, by its position J from the name K on

		(define (body m k j) (string-append "(sx_isNat " k " /\\ pNat " j ") /\\ (natv N = pAdd (natv " k ") " j " /\\ pr " j " t e. sxd_ty " m ") -> "
			(of-width "t" (string-append "ab_width (ab_params " m " " k ") N"))))
		(def F local abj_known ((M N class) (t set) (dummy k j set)) wff (string-append "A. k A. j (" (body "M" "k" "j") ")"))
		(theorem F abj_knownCg ((N M L class) (t set)) #"M = L -> (abj_known M N t <-> abj_known L N t)" '(:steps (by congr)))
		(theorem F abj_bodyCg ((M N K L I J class) (t set)) (string-append "K = L /\\ I = J -> ((" (body "M" "K" "I") ") <-> (" (body "M" "L" "J") "))") '(:steps (by congr)))
		(theorem F abj_knownAt ((M N K I class) (t set)) (string-append "abj_known M N t /\\ (ws_isSet K /\\ xSet I) -> (" (body "M" "K" "I") ")")
			'(!! opsUse k (Lsyl anl anr) (!! opsUse j (Lsyl (Lsyl anr anr) anl)
				(mpbid (Lsyl abj_bodyCg (iand anlr anr)) (Lsyl (!! eal j) (Lsyl (!! eal k) (Lsyl anl (Lsyl anl anl))))))))
		(theorem F abj_atHere ((N K J class)) #"sx_isNat K /\ (natv N = pAdd (natv K) J /\ J = mz) -> natv N = natv K"
			(tr '(Lsyl anl anr) `(sylc pAddEq ,same (Lsyl anr anr)) '(Lsyl pAdd0 (Lsyl natvNat anl))))
		(theorem F abj_shift ((A B class)) #"pNat A /\ pNat B -> pAdd A (ms B) = pAdd (ms A) B" (proof (by lia)))
		(theorem F abj_natCg ((A B class)) #"A = B -> (pNat A <-> pNat B)" '(:steps (by congr)))
		(theorem F abj_atNext ((N K J class) (i set)) #"(sx_isNat K /\ pNat i) /\ (natv N = pAdd (natv K) J /\ J = ms i) -> natv N = pAdd (natv (nat_inc K)) i /\ ~ natv K = natv N"
			(let ((is (tr '(Lsyl anl anr) `(sylc pAddEq ,same (Lsyl anr anr)))) (nats '(iand (Lsyl natvNat (Lsyl anl anl)) (Lsyl anr anl))))
				`(iand ,(tr is `(Lsyl abj_shift ,nats) `(sylc pAddEq ,(sym '(Lsyl sxa_incV (Lsyl anl anl))) ,same))
					(mtbird (Lsyl Teqeq2 ,is) (Lsyl abg_noMore ,nats)))))
		(theorem F abj_bindsCg ((A B class)) #"A = B -> (sx_isList sxt_Bind A <-> sx_isList sxt_Bind B)" '(:steps (by congr)))
		(theorem F abj_widthAt ((H R K N class))
			(string-append #"(sx_isBTy H /\ sx_isList sxt_BTy R) /\ (sx_isNat K /\ ws_isSet N) -> ab_width (ab_params (sx_Cons H R) K) N = ws_if (nat_eq K N = sx_True) (" (width "H") #") (ab_width (ab_params R (nat_inc K)) N)")
			(let* ((ty '(sylc sx_isList_Cons (Lsyl sx_isBTy_el (Lsyl anl anl)) (Lsyl anr anl))) (is (tr (mp* 'abj_paramsCons ty '(Lsyl sx_indSet (Lsyl anl anr))) '(La1i abj_paramsFirst))))
				(tr `(sylc ab_widthEq ,is ,same) (mp* 'abj_widthCons `(mpbid (Lsyl abj_bindsCg ,is) (sylc ab_paramsTy ,ty (Lsyl anl anr))) '(Lsyl anr anr)))))
		(theorem F abj_knownAll ((M N class) (t set)) #"sx_isNat N -> sx_isList sxt_BTy M -> abj_known M N t"
			(let* ((tyk (pth 'anl 'anr 'anl 'anl)) (sum (pth 'anl 'anr 'anr 'anl)) (x `(Lsyl sx_isBTy_elE (Lsyl sx_elOf ,(at 5 1)))) (l (at 5 2)) (n (up 5))
					(w `(Lsyl abj_widthAt (iand (iand ,x ,l) (iand ,tyk (Lsyl sx_indSet ,n)))))
					(as (λ (t w p) `(mpbird (Lsyl abj_ofEq (iand ,t ,w)) ,p))) (same-n (mp* 'sxa_eqV tyk n)))
				(by-list 'abj_knownCg
					`(!! iald k (!! iald j (exp (Lsyl xNone (iand (La1i sxd_tyNil) ,(pth 'anr 'anr 'anr))))))
					`(!! iald k (!! iald j (exp (Lmpd
						(Lsyl (bi1i (!! sxd_consAt i)) (Lmpd ,(pth 'anr 'anr 'anr) (Lsyl xElR (sylc sxd_tyCons (Lsyl sx_isBTy_elE (Lsyl sx_elOf ,(at 4 1))) (Lsyl sx_isList__BTyMem ,(at 4 2))))))
						(eord
							(exp ,(let ((eq (mp* 'natvInj tyk n (sym `(Lsyl abj_atHere (iand ,tyk (iand ,sum (Lsyl anl anr))))))))
								(as '(Lsyl anr anr) (tr w `(Lsyl ws_ifT (mpbird ,same-n ,eq))) `(Lsyl (!! abj_tyWidth a b) ,x))))
							(!! opsElim i (exp ,(let* ((i-nat `(Lsyl (!! abp_msNat i n1 i2) (mpbid (Lsyl abj_natCg (Lsyl anl anr)) ,(pth 'anl 'anr 'anl 'anr))))
									(next `(Lsyl abj_atNext (iand (iand ,tyk ,i-nat) (iand ,sum (Lsyl anl anr))))))
								(as same (tr w `(Lsyl ws_ifF (mtbird ,same-n (mtd ,(snd next) (exp (Lsyl natvEq anr))))))
									`(Lmpd (iand (iand (Lsyl nat_incTy ,tyk) ,i-nat) (iand ,(fst next) (Lsyl anr anr)))
										(Lsyl abj_knownAt (iand ,(ih 'abj_knownCg 5) (iand (Lsyl sx_indSet (Lsyl nat_incTy ,tyk)) (La1i xSetS)))))))))))))))))
		(theorem F abj_typesC ((G I T J S X class)) #"I = J /\ T = S -> (yb_at G I T X <-> yb_at G J S X)" '(:steps (by congr)))
		(theorem F abj_typeOf ((G class) (i t set) (bound x set)) #"yb_at G i t x -> pr i t e. yb_types G"
			`(Lsyl (!! xRelI a b xSetS xSetS) (!! xPut a xSetS (!! xPut b xSetS (iand (iand anlr anr)
				(Lsyl (!! iex x) (mpbird (Lsyl abj_typesC (iand anlr anr)) (Lsyl anl anl))))))))
		(theorem F abj_first ((A class)) #"pNat A -> ms A = pAdd u1 A" (proof (by lia)))
		(theorem F pub abj_paramWidths ((S G class)) #"(sx_isList sxt_BTy S /\ yb_types G = sxd_from1 (sxd_ty S)) /\ abl_typed G -> abl_widths (ab_params S (sx_B1 sx_Z)) G"
			`(ax_mp (!! iald y (!! iald t (!! iald x (!! iald n (exp
				(Lmpd (Lsyl (bi1i (!! sxd_from1At i)) (Lmpd (Lsyl (!! abj_typeOf x) (Lsyl anl anr)) (Lsyl xElR (Lsyl anr anl))))
					(!! opsElim i (exp ,(let* ((n(pth 'anlr 'anr 'anl)) (is (tr (pth 'anlr 'anr 'anr) '(Lsyl anl anr))) (first (sxb-isnat 1))
							(i-nat `(Lsyl (!! abp_msNat i n1 i2) (mpbid (Lsyl abj_natCg ,is) (Lsyl natvNat ,n)))))
						`(Lmpd (iand (iand (La1i ,first) ,i-nat) (iand ,(tr is `(Lsyl abj_first ,i-nat) `(sylc pAddEq ,(sym (sxb-natv 1)) ,same)) (Lsyl anr anr)))
							(Lsyl abj_knownAt (iand (sylc abj_knownAll ,n (Lsyl anl (Lsyl anl anl))) (La1i (iani (ax_mp ,first sx_indSet) xSetS)))))))))))))) anim1))))
