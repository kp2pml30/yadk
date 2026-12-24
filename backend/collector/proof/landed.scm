# The output at the first block of the program is related to the program at its start
(define-library (backend collector proof landed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym)
		(prefix (only (backend collector proof mapped) F) backend/collector/proof/mapped:)
		(prefix (only (backend collector proof walk) F) backend/collector/proof/walk:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/landed"))
		(import-unit F backend/collector/proof/mapped:F)
		(import-unit F backend/collector/proof/walk:F)
		(define str string-append)
		(define Z (num 0))
		(define bv64 (pS Z (num 64)))
		(define void-set `(abp_setSet ,Z (xSetP ,Z ,(pS (num 7) Z Z Z Z))))
		(define nowhere-set `(abp_setSet ,Z (xSetP ,Z ,Z)))
		(define (sole p) `(Lsyl (obl_soleAt ,V ,V) ,p))

		# -- The empty store is a ghost of itself

		(theorem F cgp_emptyIs ((o k r b s d set)) "yo_has obl_void o k r b s d -> o = mz /\\ s = mz"
			(let ((next (λ (rest c more p) (snd `(xInjD ,V ,rest ,c ,more ,p)))) (is `(obl_soleAt ,V ,(pS V V V V V))))
				`(iand ,(fst is) ,(fst `(xInjD ,V ,V ,Z ,Z
					,(next (pS V V) Z (pS Z Z) (next (pS V V V) Z (pS Z Z Z) (next (pS V V V V) (num 7) (pS Z Z Z Z) (snd is)))))))))
		(theorem F cgp_noSlots ((A class) (s t set)) "s = mz /\\ t = mz -> cgf_slots A s t"
			(named `(iand ,(all '(i x) '(exp (Lsyl xNone (iand anll anr)))) ,(all '(i y) '(exp (Lsyl xNone (iand anlr anr)))))))
		(theorem F cgp_hasCg ((H class) (o v k r b s t d set)) "o = v /\\ s = t -> (yo_has H o k r b s d <-> yo_has H v k r b t d)" '(:steps (by congr)))
		(define both "pr o v e. obl_nowhere /\\ yo_has obl_void ")
		# in the context (NOWHERE /\ HAS) /\ x = y
		(define same-name `(mEqTrd ,(fst (sole (pth 'anl 'anl))) ,(sym (snd (sole (pth 'anl 'anl))))))
		(define none (snd '(Lsyl cgp_emptyIs anlr)))
		(theorem F cgp_voidTo ((A class) (o v k r b s d set) (bound t set)) (str both "o k r b s d -> E. t (cgf_slots A s t /\\ yo_has obl_void v k r b t d)")
			`(!! xPut t ,V (iand (Lsyl cgp_noSlots (iand ,none (mEqTrd anr ,none))) (mpbid (Lsyl cgp_hasCg (iand ,same-name ,(sym 'anr))) anlr))))
		(theorem F cgp_voidFrom ((A class) (o v k r b t d set) (bound s set)) (str both "v k r b t d -> E. s (cgf_slots A s t /\\ yo_has obl_void o k r b s d)")
			`(!! xPut s ,V (iand (Lsyl cgp_noSlots (iand (mEqTrd anr ,none) ,none)) (mpbid (Lsyl cgp_hasCg (iand ,(sym same-name) ,(sym 'anr))) anlr))))
		(theorem F cgp_voidNames () "cgf_names obl_nowhere"
			(named `(ax_mp tru (iand (mpbird (La1i (obl_setAt ,Z ,Z)) (orld (iand ,same ,same))) (iand
				,(all '(o v w) `(exp (exp (mEqTrd ,(snd (sole 'anlr)) ,(sym (snd (sole 'anr)))))))
				,(all '(o p v) `(exp (exp (mEqTrd ,(fst (sole 'anlr)) ,(sym (fst (sole 'anr))))))))))))
		(theorem F cgp_voidHeap () "cgf_heap obl_nowhere obl_void obl_void"
			(let ((stored (λ (p) `(Lsyl (!! cgp_voidHas e1) ,p))))
				(named `(ax_mp tru (iand (La1i cgp_voidNames) (iand
					,(all '(o v) `(exp (iand ,(stored (fst (sole 'anr))) ,(stored (snd (sole 'anr))))))
					(iand ,(all '(v e1) `(exp (!! xPut o ,Z (mpbird (La1i (obl_setAt ,V ,V)) (orld (iand anr ,(fst (sole 'anlr))))))))
						,(all '(o v k r b d) `(exp (iand ,(all '(s) '(exp (Lsyl (!! cgp_voidTo t1) (iand anlr anr)))) ,(all '(t1) '(exp (Lsyl (!! cgp_voidFrom s) (iand anlr anr))))))))))))))
		(theorem F cgp_ltCg ((A B C D class)) "A = B /\\ C = D -> (paLT A C <-> paLT B D)" '(:steps (by congr)))
		(theorem F cgp_voidBounded () "cgf_bounded obl_void"
			(named `(ax_mp tru (!! xPut p1 ,(num 1) (iand (mpbird (Lsyl obl_natC anr) (La1i ,(bkM-nat 1)))
				,(all '(o e) `(exp (mpbird (Lsyl cgp_ltCg (iand ,(fst (sole 'anr)) anlr)) (La1i ,(bkM-lt 0 1))))))))))
		(theorem F cgp_noEnv ((A class)) "cgf_env A mz mz"
			(named `(ax_mp tru (iand ,(all '(a v) '(exp (Lsyl obl_inNone anr))) ,(all '(a w) '(exp (Lsyl obl_inNone anr)))))))
		(theorem F cgp_ghost ((e k b z set)) "b = yo_state obl_void mz mz k /\\ z = yo_state obl_void e mz k -> cgf_states obl_nowhere e b z"
			(named `(orrd ,(put-names '() `((h1 ,void-set) (m1 ,Z) (g1 ,Z) (k1 ,V) (i1 ,void-set) (n1 ,V) (t1 ,Z)) (λ (lf eq)
				(lf '(and (cgf_near A E h1 m1 g1 i1 n1 t1) (and (= B (yo_state h1 m1 g1 k1)) (= Y (yo_state i1 n1 t1 k1))))
					'(iand (iand (La1i (iani cgp_voidHeap cgp_voidBounded)) (iand (La1i (ax_mp tru obl_splitNone)) (La1i (iani cgp_noEnv (ax_mp abpD_envMz anl))))) Lid)))))))

		# -- The state

		(define F (congr-lemmas F '((cgc_low 3 #t) (cgc_addrs 2 #t) (cgc_sound 1 #t) (cgm_extra 8 #t))))
		(theorem F congr_cgf_states ((A1 A2 B1 B2 class) (a3 a4 b3 b4 set)) "A1 = B1 /\\ (A2 = B2 /\\ (a3 = b3 /\\ a4 = b4)) -> (cgf_states A1 A2 a3 a4 <-> cgf_states B1 B2 b3 b4)"
			'(:steps (by congr)))
		(theorem F congr_cgm_states ((A1 A2 A3 A4 B1 B2 B3 B4 class) (a5 a6 b5 b6 set))
			"A1 = B1 /\\ (A2 = B2 /\\ (A3 = B3 /\\ (A4 = B4 /\\ (a5 = b5 /\\ a6 = b6)))) -> (cgm_states A1 A2 A3 A4 a5 a6 <-> cgm_states B1 B2 B3 B4 b5 b6)"
			'(:steps (by congr)))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define arena-env "(sxd_from1 (cgr_w P (cgr_w Q mz)))")
		(define wp (pS bv64 'hP))
		(define wq (pS bv64 'hQ))
		(define env-set `(ax_mp ,(cons-set wp (cons-set wq Z)) sxd_from1Set))
		(define ms0 '(ax_mp tru cgr_ms0))
		(define p-at `(cgr_from ,Z ,wp ,ms0 (cgr_first ,wp)))
		(define q-at `(cgr_from ,(num 1) ,wq (ax_mp tru cgr_ms1) (cgr_next ,Z ,wq ,ms0 (cgr_first ,wq))))
		(define facts (str "((obl_inBody t e mz /\\ cg_fits (sx_arg2 Y) t = sx_True) /\\ ((obl_store m w obl_void L obl_nowhere P Q /\\ abp_ybEnv " arena-env ") /\\ cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) obl_nowhere obl_void P Q))"))
		(define here (str "a = yb_state m " arena-env " (sxd_term (cg_term Y t e))"))
		(theorem F cgp_stateIs ((R Y L P Q class) (w a z m set) (bound e t set) (hP "xSet P") (hQ "xSet Q"))
			(str facts " /\\ (" here " /\\ z = yo_state obl_void w mz (yod_term t)) -> cgm_states R Y L w a z")
			(named `(orrd ,(ex '(e t) (put-names '() `((m1 ,V) (t1 ,env-set) (i1 ,void-set) (n1 ,V) (g1 ,Z) (v1 ,nowhere-set) (p1 hP) (q1 hQ)) (λ (lf eq)
				(lf '(and (and (and (obl_inBody S E g1) FITS) (and (and (obl_store m1 n1 i1 L v1 p1 q1) (obl_env L v1 g1 t1 p1 q1)) (cgm_extra W L C H v1 i1 p1 q1)))
						(and (= A (yb_state m1 t1 K)) (= B (yo_state i1 n1 g1 J))))
					`(iand (iand ,(pth 'anl 'anl) (iand (iand ,(pth 'anl 'anr 'anl 'anl) (iand (iand ,(pth 'anl 'anr 'anl 'anr) (La1i obl_namesNone)) (La1i (iani ,p-at ,q-at))))
						,(pth 'anl 'anr 'anr))) anr))))))))
		(theorem F cgp_relI ((R Y L class) (a b o w z set)) "cgf_states o w b z /\\ cgm_states R Y L w a z -> pr a b e. cgm_rel R Y L"
			(named `(Lsyl (!! xRelI a1 b1 ,V ,V) (!! xPut a1 ,V (!! xPut b1 ,V (iand (iand anlr anr)
				,(put-names '((a1 . anlr) (b1 . anr)) `((o1 ,V) (w1 ,V) (z1 ,V)) (λ (lf eq) (lf '(and (cgf_states o1 w1 b1 z1) (cgm_states R Y L w1 a1 z1)) 'anll)))))))))
		(theorem F cgp_statesIn ((R Y L P Q class) (w a b k m set) (bound e t set) (hP "xSet P") (hQ "xSet Q"))
			(str facts " /\\ (" here " /\\ (b = yo_state obl_void mz mz k /\\ k = yod_term t)) -> pr a b e. cgm_rel R Y L")
			(named `(!! opsUse z2 (La1i ,(pS void-set V Z V)) ,(with-names `((o1 ,nowhere-set)) (λ (lf eq)
				`(Lsyl cgp_relI ,(lf '(and (cgf_states o1 W B J) (cgm_states R Y L W A J))
					`(iand (Lsyl cgp_ghost (iand ,(pth 'anl 'anr 'anr 'anl) anr))
						(Lsyl (!! cgp_stateIs e t hP hQ) (iand (Lsyl anl anl)
							(iand ,(pth 'anl 'anr 'anl) (mEqTrd anr ,(congr 'congr_yo_state same same same (pth 'anl 'anr 'anr 'anr))))))))))))))

		# -- The block

		(define lowered-set '(xSetP (ax_mp sxd_trSet sxd_from1Set) sxd_trSet))
		(define one '(ax_mp sx_isNat_Z sx_isNat_B1))
		(define nil-types '(Teqtr (ax_mp yod_tyNil sxd_from1Eq) sxd_from1Z))
		(theorem F cgp_matchedAt ((X Y Z class) (bound i w s t set))
			"cgm_matched X Y Z -> pr i w e. yod_prog X -> E. s E. t ((obl_typedBlock s t /\\ cg_fits (sx_arg2 Y) t = sx_True) /\\ (w = obl_blockOf s t /\\ pr (ms i) (cgm_lowered Y s t) e. Z))"
			(inst '(i w)))
		(theorem F cgp_firstAt ((X Y Z class) (k set) (bound s t set))
			"cgm_matched X Y Z -> pr mz (pr mz k) e. yod_prog X -> E. s E. t ((obl_typedBlock s t /\\ cg_fits (sx_arg2 Y) t = sx_True) /\\ (pr mz k = obl_blockOf s t /\\ pr (ms mz) (cgm_lowered Y s t) e. Z))"
			(named (of-names `((i ,Z) (w ,(pS Z V)))
				'(imp M (imp (wcel (pr i w) X) (ex s (ex t (and T (and (= w (obl_blockOf s t)) (wcel (pr (ms i) L) Z))))))) '(!! cgp_matchedAt i w s t))))
		(theorem F cgp_argTypes ((P Q class) (hP "xSet P") (hQ "xSet Q"))
			(str "yb_types " arena-env " = sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) mz))")
			`(ax_mp tru (Lsyl cgr_typesFrom (Lsyl (cgr_typesCons ,bv64 hP) (Lsyl (cgr_typesCons ,bv64 hQ) (La1i cgr_typesNil))))))
		# in the context sx_isList__OTy s /\ mz = sxd_from1 (yod_ty s)
		(define first "sx_isList__OTy s /\\ mz = sxd_from1 (yod_ty s)")
		(theorem F cgp_noParams ((s set)) (str first " -> s = sx_Nil")
			`(Lsyl obl_from1Inj (iand (iand anl (La1i sx_isList__OTy_Nil)) (mEqTrd ,(sym 'anr) (La1i (ax_mp ,nil-types Teqcom))))))
		(theorem F cgp_firstTypes ((P Q class) (s set) (hP "xSet P") (hQ "xSet Q")) (str first " -> sxd_from1 (sxd_ty (obl_sig s)) = yb_types " arena-env)
			`(mEqTrd (Lsyl obl_sigFront anl) (mEqTrd (Lsyl sxd_from1Eq (sylc sxd_consEq ,same (sylc sxd_consEq ,same
					(mEqTrd (Lsyl congr_sxd_ty (Lsyl ol_typesEq cgp_noParams)) (La1i (Teqtr (ax_mp (ax_mp sx_isList_Nil obq_typesNil) congr_sxd_ty) sxd_tyNil))))))
				(La1i (ax_mp (cgp_argTypes hP hQ) Teqcom)))))
		(theorem F cgp_paramsTy ((s set)) "sx_isList__OTy s -> sx_isList sxt_OBind (ol_params s (sx_B1 sx_Z))" `(sylc ol_paramsTy sx_isList__OTyInst (La1i ,one)))
		(theorem F cgp_firstBody ((e s t set)) (str "((sx_isOTerm t /\\ ol_fits t = sx_True) /\\ (" first ")) /\\ e = ol_params s (sx_B1 sx_Z) -> obl_inBody t e mz")
			`(mpbird ,(congr 'congr_obl_inBody same 'anr same) (Lsyl (iand anl (Lsyl
				(iand (Lsyl cgp_paramsTy anl) (iand (Lsyl obl_paramsKnown (iand anl (mEqTrd (La1i obl_typesNone) anr))) (La1i obl_fitsNone))) anr)) anl)))
		(theorem F pub cgp_landed ((X Y Z R L D P Q class) (m b set) (hP "xSet P") (hQ "xSet Q")) (str "cgm_matched X Y Z -> b ec. yo_start (yod_prog X) -> "
				"cgp_arena m L (natv (sx_arg1 R)) (natv (sx_arg2 R)) P Q -> cgr_ok Z D (cgm_rel R Y L) u1 m " arena-env " b")
			(let* ((block (λ (d) (at d 2))) (typed (λ (d) (pth (block d) 'anl 'anl)))
					(same-block (λ (d) `(xInjD ,Z ,V (ax_mp sxd_trSet sxd_from1Set) sxd_trSet ,(pth (block d) 'anr 'anl))))
					(first (λ (d) `(iand ,(pth (typed d) 'anl 'anl) ,(fst (same-block d))))) (state (pS V env-set 'sxd_trSet)))
				(named `(exp (exp (Lmpd (Lsyl (!! obl_startOf k) anlr) (!! opsElim k (exp
					(Lmpd ,(mps '(!! cgp_firstAt s t) (pth (up 1) 'anl 'anl) (fst 'anr)) ,(elim '(s t)
						`(Lmpd ,(snd (up 2)) (!! opsElim w (exp (!! opsUse e (Lsyl sx_indSet (Lsyl cgp_paramsTy ,(pth (typed 3) 'anl 'anl)))
							,(mps '(cgr_enter sxd_trSet)
								`(sylc xElL (sylc xPairEq (La1i ,ms0) (sylc xPairEq (Lsyl (cgp_firstTypes hP hQ) ,(first 4))
									(Lsyl congr_sxd_term ,(mps 'cg_termEq same same (sym 'anr))))) ,(pth (block 4) 'anr 'anr))
								`(exp (Lsyl (obl_runEnd ,state) (!! opsUse a (La1i ,state) (sylc xElL (Lsyl xEq1 anr) (Lsyl (!! cgp_statesIn e t hP hQ)
									(iand (iand
											(iand (Lsyl cgp_firstBody (iand (iand (iand ,(pth (typed 6) 'anl 'anr) ,(snd (typed 6))) ,(first 6)) ,(at 6 4))) ,(pth (block 6) 'anl 'anr))
											(iand (iand ,(fst (at 6 3)) anlr) ,(snd (at 6 3))))
										(iand anr (iand ,(snd (at 6 1)) ,(snd (same-block 6)))))))))))))))))))))))))
		))
