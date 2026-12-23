# The parameters of a function: what `sk_params` takes the stack to have is what the pushed arguments give
(define-library (frontend sx baseline proof sim-params)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) open sym)
		(only (frontend sx baseline proof queue-calls) calls)
		(only (frontend sx baseline proof queue-loop) clash-nodes facts by)
		(only (frontend sx baseline proof sim-rel) closed anys rule-in spec by-number val-set)
		(only (frontend sx baseline proof sim-kont) above)
		(only (frontend sx baseline proof queue-run) exists)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-types) F) frontend/sx/baseline/proof/sim-types:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-params"))
		(import-unit F frontend/sx/baseline/proof/sim-types:F)
		(define V 'xSetS)
		(define any '(La1i xSetS))

		(define (set x) (list 'ws_isSet x))
		(define (sized x) (list 'sx_sized x))
		(define (params name vars q)
			(list name (append vars '(V)) (append (list (sized q)) (map set vars) (list (set 'V))) (list 'sk_params q 'V)))
		(define (arg-of q) (list 'sx_pArg q 'R))
		(generate F (λ (env mutation)
			(calls env '()
				(list
					(params 'sksParamsAny '() '(sx_pAny)) (params 'sksParamsNil '() '(sx_pNil)) (params 'sksParamsVar '(X) '(sx_pVar X))
					(params 'sksParamsCon '(X Q) '(sx_pCon X Q)) (params 'sksParamsArgAny '(R) (arg-of '(sx_pAny))) (params 'sksParamsArgNil '(R) (arg-of '(sx_pNil)))
					(params 'sksParamsArgVar '(X R) (arg-of '(sx_pVar X))) (params 'sksParamsArgCon '(X Q R) (arg-of '(sx_pCon X Q)))
					(params 'sksParamsArgArg '(X Q R) (arg-of '(sx_pArg X Q)))
					`(sksCountNil () (,(sized '(sx_pNil))) (sk_count (sx_pNil)))
					`(sksCountArg (Q R) (,(sized '(sx_pArg Q R)) ,(set 'Q) ,(set 'R)) (sk_count (sx_pArg Q R)))
					`(sksSizeNone () (,(sized '(sx_vNone))) (sk_size (sx_vNone)))
					`(sksSizeHas (X V) (,(sized '(sx_vHas X V)) ,(set 'X) ,(set 'V)) (sk_size (sx_vHas X V)))
					`(sksSizeAnon (V) (,(sized '(sx_vAnon V)) ,(set 'V)) (sk_size (sx_vAnon V)))))))

		# -- Numbers of the compiler as those of the source

		(define (count-ty p) `(Lsyl sk_countTy ,p))
		(theorem F sksCountS ((Q R class)) #"sx_isSPat Q /\ sx_isSPat R -> natv (sk_count (sx_pArg Q R)) = ms (natv (sk_count R))"
			`(mEqTrd (Lsyl natvEq (Lsyl sksCountArg (iand (iand (Lsyl sx_isSPatSized (sylc sx_isSPat_pArg anl anr)) (Lsyl sx_indSet anl)) (Lsyl sx_indSet anr))))
				(Lsyl sxa_incV ,(count-ty 'anr))))
		(theorem F sksCount0 () #"natv (sk_count sx_pNil) = mz" '(mEqTr (ax_mp (ax_mp (ax_mp sx_isSPat_pNil sx_isSPatSized) sksCountNil) natvEq) natv_Z))
		(theorem F sksSize0 () #"natv (sk_size sx_vNone) = mz" '(mEqTr (ax_mp (ax_mp (ax_mp sx_isSEnv_vNone sx_isSEnvSized) sksSizeNone) natvEq) natv_Z))
		(theorem F sksSizeH ((X V class)) #"sx_isNat X /\ sx_isSEnv V -> natv (sk_size (sx_vHas X V)) = ms (natv (sk_size V))"
			'(mEqTrd (Lsyl natvEq (Lsyl sksSizeHas (iand (iand (Lsyl sx_isSEnvSized (sylc sx_isSEnv_vHas anl anr)) (Lsyl sx_indSet anl)) (Lsyl sx_indSet anr))))
				(Lsyl sxa_incV (Lsyl sk_sizeTy anr))))
		(theorem F sksSizeA ((V class)) #"sx_isSEnv V -> natv (sk_size (sx_vAnon V)) = ms (natv (sk_size V))"
			'(mEqTrd (Lsyl natvEq (Lsyl sksSizeAnon (iand (Lsyl sx_isSEnvSized sx_isSEnv_vAnon) sx_indSet))) (Lsyl sxa_incV sk_sizeTy)))
		(theorem F sksSizeNat ((V class)) #"sx_isSEnv V -> pNat (natv (sk_size V))" '(Lsyl natvNat sk_sizeTy))
		(theorem F sksCountNat ((Q class)) #"sx_isSPat Q -> pNat (natv (sk_count Q))" '(Lsyl natvNat sk_countTy))
		(theorem F sksSizeSum ((S T C D N class)) #"(((pNat S /\ pNat C) /\ N = pAdd T C) /\ T = ms S) /\ D = ms C -> N = pAdd S D"
			(proof (by lia :cert ((0 1) (1 1) (2 -1)))))

		# -- Matches forwards

		(define rule-at '(!! smRuleAt q1 r1 v1 w1 g1 h1 k1 t1 x1))
		(theorem F sksBindAny ((v g set)) #"sxm_binds sxm_pAny v g g"
			`(ax_mp tru ,(rule-in rule-at '(((v1 g1) #false (((0 . 0) . v1) g1 . g1)) 1 2 3 4) 0 '() (anys '(v1 g1)) (λ (is mem g) #false))))
		(theorem F sksBindArg ((Q R W X J class) (g h set) (hq #"xSet Q") (hr #"xSet R") (hw #"xSet W") (hx #"xSet X") (hj #"xSet J"))
			#"sxm_binds Q W g J /\ sxm_binds R X J h -> sxm_binds (sxm_pArg Q R) (pr W X) g h"
			`(Lsyl (bi2i (!! smBindArg v1 w1 k1 hq hr (xSetP hw hx) ,V))
				(!! xPut v1 hw (!! xPut w1 hx (!! xPut k1 hj
					(iand (sylc xPairEq (opsSym ,(at 3 1)) (opsSym ,(at 3 2)))
						(iand (mpbird (Lsyl smBindC (iand (iand ,refl ,(at 3 1)) (iand ,refl anr))) (Lsyl anl ,(up 3)))
							(mpbird (Lsyl smBindC (iand (iand ,refl ,(at 3 2)) (iand anr ,refl))) (Lsyl anr ,(up 3))))))))))
		(theorem F sksBindVar ((X class) (v g set) (hx #"xSet X")) #"sxm_binds (sxm_pVar X) v g (yb_set g X v)"
			`(ax_mp tru (!! opsUse j (La1i (smSetSet ,V (xSetP hx ,V)))
				(mpbid (Lsyl smBindC (iand (iand ,refl ,refl) (iand ,refl anr))) (Lsyl (bi2i (smBindVar hx ,V ,V)) anr)))))

		# -- Pushed arguments are what the drop takes away

		(def F local sksUnpush ((K class) (dummy l s r set)) wff #"A. l A. s A. r (skd_push K l s r -> skd_drop K r s)")
		(theorem F sksUnpushC ((J K class)) #"J = K -> (sksUnpush J <-> sksUnpush K)" (proof (by congr)))
		(theorem F sksUnpushAtC ((K L S R M T Q class)) #"(L = M /\ S = T) /\ R = Q -> ((skd_push K L S R -> skd_drop K R S) <-> (skd_push K M T Q -> skd_drop K Q T))"
			(proof (by congr)))
		(theorem F sksUnpushE ((K L S R class) (bound l2 s2 r2 set) (hl #"xSet L") (hs #"xSet S") (hr #"xSet R")) #"sksUnpush K -> skd_push K L S R -> skd_drop K R S"
			(spec '(l2 s2 r2) 'sksUnpushAtC '((La1i hl) (La1i hs) (La1i hr)) 'Lid))
		(theorem F sksUnpushZ ((bound l s r set)) #"sksUnpush mz"
			`(!! ax_gen l @ !! ax_gen s @ !! ax_gen r @ mpbird (Lsyl congr_skd_drop (iand ,refl (iand ,refl (Lsyl anr sksPush0)))) (La1i (sksDrop0I ,V))))
		(theorem F sksUnpushS ((bound l s r v m l2 s2 r2 set) (k set)) #"pNat k /\ sksUnpush k -> sksUnpush (ms k)"
			`(!! iald l @ !! iald s @ !! iald r @ exp ,(open '(Lsyl (!! sksPushS1 v m) anr) (list '(v m)
				`(Lsyl (sksDropMore ,(val-set V) ,V ,V)
					(iand (Lsyl (Lsyl anl anl) anl) (Lmpd ,(snd 'anr) (Lsyl (!! sksUnpushE l2 s2 r2 ,V (xSetP ,(val-set V) ,V) ,V) (Lsyl (Lsyl anr anl) anl)))))))))
		(theorem F sksUnpushAll ((K class) (bound l s r v m l2 s2 r2 set)) #"pNat K -> sksUnpush K"
			(by-number 'sksUnpushC '(!! sksUnpushZ l s r) '(exp (!! sksUnpushS l s r v m l2 s2 r2))))
		(theorem F sksUnpush1 ((K L S R class) (bound l s r v m l2 s2 r2 set) (hl #"xSet L") (hs #"xSet S") (hr #"xSet R")) #"pNat K /\ skd_push K L S R -> skd_drop K R S"
			'(Lmpd anr (Lsyl (!! sksUnpushE l2 s2 r2 hl hs hr) (Lsyl (!! sksUnpushAll l s r v m l2 s2 r2) anl))))
		(theorem F sksUnpushed ((K L S R class) (hl #"xSet L") (hs #"xSet S") (hr #"xSet R")) #"pNat K /\ skd_push K L S R -> skd_drop K R S"
			(named '(sksUnpush1 hl hs hr)))

		# -- The parameters X, from V with H on S by the arguments L

		(define (pushed x v h l s)
			(string-append "(((sx_isSEnv " v " /\\ sk_params " x " " v " = sx_Some g) /\\ sks_env " v " " h " " s ") /\\ skd_push (natv (sk_count " x ")) " l " " s " z)"))
		(define (bound-to x v h l)
			(string-append "((sxm_binds (srd_pat " x ") " l " " h " k /\\ sks_env g k z) /\\ natv (sk_size g) = pAdd (natv (sk_size " v ")) (natv (sk_count " x ")))"))
		(define (params-of x v h l s) (string-append "(" (pushed x v h l s) " -> E. k " (bound-to x v h l) ")"))
		(def F local sksPar ((X class) (g z set) (dummy v h l s k set)) wff (string-append "A. v A. h A. l A. s " (params-of "X" "v" "h" "l" "s")))
		(theorem F sksParC ((g z set) (X Y class)) #"X = Y -> (sksPar X g z <-> sksPar Y g z)" (proof (by congr)))
		(theorem F sksParAtC ((g z set) (X V H L S W I M T class) (bound k set))
			(string-append "((V = W /\\ H = I) /\\ L = M) /\\ S = T -> (" (params-of "X" "V" "H" "L" "S") " <-> " (params-of "X" "W" "I" "M" "T") ")") (proof (by congr)))
		(theorem F sksParE ((g z set) (X V H L S class) (bound v2 h2 l2 s2 k set) (hv #"xSet V") (hh #"xSet H") (hl #"xSet L") (hs #"xSet S"))
			(string-append "sksPar X g z -> " (params-of "X" "V" "H" "L" "S"))
			(spec '(v2 h2 l2 s2) '(!! sksParAtC k) '((La1i hv) (La1i hh) (La1i hl) (La1i hs)) 'Lid))
		(theorem F sksParI ((X class) (g z set) (bound v h l s k set)) (string-append "A. v A. h A. l A. s " (params-of "X" "v" "h" "l" "s") " -> sksPar X g z") 'Lid)
		(define (intros p) `(Lsyl (!! sksParI v h l s k) (!! iald v @ !! iald h @ !! iald l @ !! iald s @ exp ,p)))
		(define given '((ty anl anl anl) (is anl anl anr) (env anl anr) (push anr)))
		# a part of what is given, P its proof
		(define (of name p) (apply pth (cons p (cdr (assq name given)))))
		(define (none thm sets) (intros (clash-nodes 'Some 'None (tr2 (of 'is 'anr) `(Lsyl ,thm ,(apply facts (append sets (list any))))))))
		(define (sized-of p) `(Lsyl sx_isSPatSized ,p))
		(theorem F sksParAny ((g z set)) #"sksPar sx_pAny g z" `(ax_mp tru ,(none 'sksParamsAny (list (sized-of '(La1i sx_isSPat_pAny))))))
		(theorem F sksParVar ((a g z set)) #"sx_isNat a -> sksPar (sx_pVar a) g z"
			(none 'sksParamsVar (list (sized-of '(Lsyl sx_isSPat_pVar anl)) any)))
		(theorem F sksParCon ((a b g z set)) #"sx_isNat a /\ sx_isSPat b -> sksPar (sx_pCon a b) g z"
			(none 'sksParamsCon (list (sized-of '(sylc sx_isSPat_pCon (Lsyl anl anl) (Lsyl anr anl))) any any)))
		(theorem F sksParNil ((g z set)) #"sksPar sx_pNil g z"
			`(ax_mp tru ,(intros
				(note `(Lsyl sksPush0 (mpbid (Lsyl congr_skd_push (iand (La1i sksCount0) (iand ,refl (iand ,refl ,refl)))) ,(of 'push 'anr)))
					(note `(Lsyl sx_Some_inj1 ,(tr2 `(Lsyl sksParamsNil (iand ,(sized-of '(La1i sx_isSPat_pNil)) ,any)) (of 'is '(Lsyl anr anl))))
						`(!! xPut k ,V (iand
							(iand (mpbird (Lsyl smBindC (iand (iand (La1i srd_patNil) (Lsyl (Lsyl anl anr) ,(up 2))) (iand ,refl anr)))
									(La1i (ax_mp (iani mEqId mEqId) (bi2i (smBindNil ,(num 0) ,V)))))
								(mpbid (Lsyl congr_sks_env (iand (Lsyl anr anl) (iand (opsSym anr) (Lsyl (Lsyl anr anr) ,(up 2))))) (Lsyl ,(of 'env 'anr) ,(up 3))))
							(mEqTrd (Lsyl natvEq (Lsyl sk_sizeEq (opsSym (Lsyl anr anl))))
								(opsSym (mEqTrd (sylc pAddEq ,refl (La1i sksCount0)) (Lsyl pAdd0 (Lsyl sksSizeNat (Lsyl ,(of 'ty 'anr) ,(up 3))))))))))))))
		(theorem F sksParamsArgC ((A B R V class)) #"A = B -> sk_params (sx_pArg A R) V = sk_params (sx_pArg B R) V" (proof (by congr)))
		(theorem F sksArgC ((A B R class)) #"A = B -> sx_pArg A R = sx_pArg B R" (proof (by congr)))
		(theorem F sksPatArgC ((A B R class)) #"A = B -> srd_pat (sx_pArg A R) = srd_pat (sx_pArg B R)" (proof (by congr)))
		(theorem F sksParArg ((a b g z set)) #"(sx_isSPat a /\ sx_isSPat b) /\ sksPar b g z -> sksPar (sx_pArg a b) g z"
			(let* ((base (λ (d) (up (+ d 1)))) (ta (λ (d) `(Lsyl (Lsyl anl anl) ,(base d)))) (tb (λ (d) `(Lsyl (Lsyl anr anl) ,(base d)))) (ih (λ (d) `(Lsyl anr ,(base d))))
					(got (λ (name d) `(Lsyl ,(of name 'anr) ,(up d)))) (pushes (λ (d) `(Lsyl anr ,(up d))))
					# in the context with the push and with what `a` is: IS its equation, OUT -> the value of `sk_params`
					(value (λ (is thm sets) (tr2 `(mEqTrd (Lsyl sksParamsArgC (opsSym ,is)) ,(got 'is 2))
							`(Lsyl ,thm ,(apply facts (append (list (sized-of `(mpbid (Lsyl congr_sx_isSPat (Lsyl sksArgC ,is)) (sylc sx_isSPat_pArg ,(ta 2) ,(tb 2))))) sets (list any any)))))))
					(bad (λ (is thm sets) (clash-nodes 'Some 'None (value is thm sets))))
					(arg (λ (is thm sets env-set to-set env-ty env-size env-is pat bind)
						(map-ex '(k)
							`(Lmpd (iand (iand (iand ,env-ty (opsSym ,(value is thm sets))) ,env-is) ,(snd (pushes 1)))
								(Lsyl (!! sksParE v2 h2 l2 s2 k ,env-set ,to-set ,V (xSetP ,(val-set V) ,V)) ,(ih 2)))
							`(iand (iand (mpbird (Lsyl smBindC (iand (iand (Lsyl (mEqTrd (Lsyl sksPatArgC ,is) ,pat) anl) (Lsyl ,(fst (pushes 1)) anl)) (iand ,refl ,refl)))
										(Lsyl (sksBindArg ,(if (eq? thm 'sksParamsArgAny) (pS (num 0) (num 0)) `(xSetP ,(num 1) sxd_natvSet)) srd_patSet ,V ,V ,to-set) (iand (La1i ,bind) ,(pth 'anr 'anl 'anl))))
									,(pth 'anr 'anl 'anr))
								(Lsyl sksSizeSum (iand (iand (iand (iand (Lsyl sksSizeNat ,(got 'ty 3)) (Lsyl sksCountNat ,(tb 3))) ,(snd 'anr)) (Lsyl ,env-size anl))
									(Lsyl sksCountS (iand ,(ta 3) ,(tb 3))))))))))
				(intros (open `(Lsyl (!! sksPushS u m sxd_natvSet ,V ,V ,V) (mpbid (Lsyl congr_skd_push (iand (Lsyl sksCountS (Lsyl anl anl)) (iand ,refl (iand ,refl ,refl)))) ,(of 'push 'anr)))
					(list '(u m)
						(open `(Lsyl (!! sksSPat c d m1 m2) ,(ta 1))
							(list '() (arg 'anr 'sksParamsArgAny '() '(ax_mp xSetS sx_vAnon_set) V `(Lsyl sx_isSEnv_vAnon ,(got 'ty 2))
								`(Lsyl sksSizeA ,(got 'ty 2)) `(Lsyl (sksEnvAnonI ,(val-set V)) ,(got 'env 2))
								`(mEqTrd (sylc srd_patArg (La1i sx_isSPat_pAny) ,(tb 2)) (Lsyl congr_sxm_pArg (iand (La1i srd_patAny) ,refl))) 'sksBindAny))
							(list '() (bad 'anr 'sksParamsArgNil '()))
							(list '(c) (arg '(Lsyl anr anr) 'sksParamsArgVar (list any) (closed 'sx_vHas_set V V) `(smSetSet ,V (xSetP sxd_natvSet ,V))
								`(sylc sx_isSEnv_vHas (Lsyl anl anr) ,(got 'ty 2)) `(Lsyl sksSizeH (iand (Lsyl anl anr) ,(got 'ty 2))) `(Lsyl sksEnvHasI ,(got 'env 2))
								`(mEqTrd (sylc srd_patArg (Lsyl sx_isSPat_pVar (Lsyl anl anr)) ,(tb 2)) (Lsyl congr_sxm_pArg (iand (Lsyl srd_patVar (Lsyl anl anr)) ,refl)))
								'(sksBindVar sxd_natvSet)))
							(list '(c d) (bad '(Lsyl anr anr) 'sksParamsArgCon (list any any)))
							(list '(c d) (bad '(Lsyl anr anr) 'sksParamsArgArg (list any any)))))))))
		(theorem F sksParAll ((X class) (g z set)) #"sx_isSPat X -> sksPar X g z"
			(let ((in (λ (set p) `(sylc (!! sx_abI q v sksParC) (La1i ,set) ,p))))
				`(Lsyl (!! sx_abE q v sksParC) (!! sx_isSPatInd a b (ax_mp tru ,(in 'sx_pAny_set '(La1i sksParAny))) (ax_mp tru ,(in 'sx_pNil_set '(La1i sksParNil)))
					,(in (closed 'sx_pVar_set V) 'sksParVar) (exp (exp ,(in (closed 'sx_pCon_set V V) '(Lsyl sksParCon anl))))
					(exp (exp (exp ,(in (closed 'sx_pArg_set V V) '(Lsyl sksParArg (iand (iand (Lsyl (Lsyl anl anl) anl) (Lsyl anr anl)) (Lsyl (!! sx_abE q v sksParC) (Lsyl sx_elOf anr))))))))))))
		(theorem F sksParams ((X V H L S class) (g z set) (bound k set) (hv #"xSet V") (hh #"xSet H") (hl #"xSet L") (hs #"xSet S"))
			(string-append "sx_isSPat X /\\ " (pushed "X" "V" "H" "L" "S") " -> E. k " (bound-to "X" "V" "H" "L"))
			'(Lmpd anr (Lsyl (!! sksParE v2 h2 l2 s2 k hv hh hl hs) (Lsyl sksParAll anl))))

		# -- The frame of a function at its start: the return block to U with W below it, and the parameters

		(theorem F sksEnvFrame ((E S class) (he #"xSet E") (hs #"xSet S")) #"sks_env (sx_vAnon sx_vNone) mz (pr E S)"
			`(ax_mp tru ,(wits `((v1 sx_vNone_set) (g1 ,(num 0)) (s1 hs))
				`(mpbid (Lsyl congr_sks_env (iand (Lsyl sx_vAnon_eq ,(at 3 1)) (iand ,(at 3 2) (sylc xPairEq ,refl ,(at 3 3)))))
					(Lsyl (sksEnvAnonI he) (mpbird (Lsyl congr_sks_env (iand ,(at 3 1) (iand ,(at 3 2) ,refl))) (La1i sksEnvNoneI)))))))
		(theorem F sksSize1 () #"natv (sk_size (sx_vAnon sx_vNone)) = natv (sx_B1 sx_Z)"
			(let ((ty 'sx_isSEnv_vNone))
				`(mEqTr (mEqTr (ax_mp ,ty sksSizeA) (mEqTr (ax_mp sksSize0 Tsuceq) (Teqcom Tb10)))
					(ax_mp (mEqTr (ax_mp sx_isNat_Z natv_B1) (ax_mp natv_Z Tb1eq)) Teqcom))))
		(theorem F sksCallee ((Q A X U W L C class) (g z set) (bound k x2 k2 l2 set) (hu #"xSet U") (hw #"xSet W") (hl #"xSet L") (hc #"xSet C"))
			(string-append "((sx_isSPat X /\\ sk_params X (sx_vAnon sx_vNone) = sx_Some g) /\\ skd_push (natv (sk_count X)) L (pr (skd_ret U) W) z) /\\ "
				(above "C" "U" "W" "sks_kont Q A k2 x2 W C")
				" -> E. k ((sxm_binds (srd_pat X) L mz k /\\ sks_env g k z) /\\ sks_kont Q A (sx_kRet (sx_B1 sx_Z)) g z C)")
			(let ((stack `(xSetP (xSetP ,(num 0) hu) hw)) (push '(Lsyl anr anl)) (given '(Lsyl anl anl)))
				(map-ex '(k) `(Lsyl (!! sksParams k (ax_mp sx_vNone_set sx_vAnon_set) ,(num 0) hl ,stack)
						(iand (Lsyl anl ,given) (iand (iand (iand (La1i (ax_mp sx_isSEnv_vNone sx_isSEnv_vAnon)) (Lsyl anr ,given)) (La1i (sksEnvFrame (xSetP ,(num 0) hu) hw))) ,push)))
					`(iand (Lsyl anl anr) (Lsyl (sksRetI (ax_mp sx_Z_set sx_B1_set) ,V ,V hc)
						,(exists '(d u w) '(!! sksFrameWC x2 k2 l2) '((La1i sxd_natvSet) (La1i hu) (La1i hw))
							`(iand (iand (mEqTrd ,(snd 'anr) (sylc pAddEq (La1i sksSize1) ,refl))
									(Lsyl (sksUnpushed hl ,stack ,V) (iand (Lsyl sksCountNat (Lsyl (Lsyl anl ,given) anl)) (Lsyl ,push anl))))
								(Lsyl anr anl))))))))))
