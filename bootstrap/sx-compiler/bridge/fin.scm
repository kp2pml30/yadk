# The fuel loop `r34-iter` and its users `r34-fin`, `r34-blocks` decoded: a stopped loop from `r34_z0` is `r34_fin`
(define-library (bootstrap sx-compiler bridge fin)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx rec cases) rec-case)
		(prefix (only (bootstrap sx-compiler bridge next) F) bootstrap/sx-compiler/bridge/next:)
		(prefix (only (bootstrap sx-compiler bridge nat) F) bootstrap/sx-compiler/bridge/nat:)
		(prefix (only (bootstrap sx-compiler rec r34) F) bootstrap/sx-compiler/rec/r34:)
		(prefix (only (bootstrap sx-compiler rec pred) F) bootstrap/sx-compiler/rec/pred:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/fin"))
		(import-unit F bootstrap/sx-compiler/bridge/next:F)
		(import-unit F bootstrap/sx-compiler/bridge/nat:F)
		(import-unit F bootstrap/sx-compiler/rec/r34:F)
		(import-unit F bootstrap/sx-compiler/rec/pred:F)
		(define (app thm . hs) (fold (λ (acc h) `(Lmpd ,h ,acc)) `(La1i ,thm) hs))
		# the projection taking STEPS in order
		(define (at-l l) (if (null? (cdr l)) (car l) `(Lsyl ,(at-l (cdr l)) ,(car l))))
		(define (at . l) (at-l l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define set '(La1i ws_setSet))
		(define (rcase name args hyps) (λ (env m) (list (rec-case env name (quote c_r34_iter) args hyps))))
		(generate F (rcase 'sxc_r34_iterDone '(M F U) '((ws_isSet M) (ws_isSet F) (ws_isSet U) (sx_isNat F) (wceq (c_r34_done M U) (sx_True)))))
		(generate F (rcase 'sxc_r34_iterZero '(M (sx_Z) U) '((ws_isSet M) (ws_isSet U) (wn (wceq (c_r34_done M U) (sx_True))))))
		(generate F (rcase 'sxc_r34_iterStep '(M F U)
			'((ws_isSet M) (ws_isSet F) (ws_isSet U) (sx_isNat F) (wn (wceq (c_r34_done M U) (sx_True))) (wn (wceq (sx_head F) (sym_Z))))))
		# the loop's states, its stop test, its state decoder as a relation
		(def F local sxf_W ((M class) (dummy v set)) class #"{v | sx_isc_Module M /\ sx_isc_State v}")
		(def F local sxf_D ((M class) (dummy v set)) class #"{v | c_r34_done M v = sx_True}")
		(def F local sxf_Dc ((dummy a b set)) class #"relationClass a b (b = rec_st (sxb_st sxb_codeG a))")
		(theorem F sxf_WAt ((M class) (u set)) #"u ec. sxf_W M <-> sx_isc_Module M /\ sx_isc_State u"
			'(!! mBeta v (aneq2d (Lsyl sx_indCong (bi2i mSetEq)))))
		(theorem F sxf_WI ((M X class)) #"ws_isSet X -> sx_isc_Module M -> sx_isc_State X -> X e. sxf_W M"
			'(exp @ exp @ sylc (!! sx_abI v z1 (aneq2d sx_indCong)) anll (iand anlr anr)))
		(theorem F sxf_DAt ((M class) (u set)) #"u ec. sxf_D M <-> c_r34_done M u = sx_True"
			'(!! mBeta v (Lsyl Teqeq1 (sylc c_r34_doneEq (La1i mEqId) (bi2i mSetEq)))))
		(theorem F sxf_DI ((M X class)) #"ws_isSet X -> c_r34_done M X = sx_True -> X e. sxf_D M"
			'(!! sx_abI v z1 (Lsyl Teqeq1 (sylc c_r34_doneEq (La1i mEqId) Lid))))
		(theorem F sxf_DcAt ((u w set)) #"iterEdge u w sxf_Dc <-> w = rec_st (sxb_st sxb_codeG u)"
			'(!! relationAt a b @ exp @ Teqeqd (Lsyl (bi2i mSetEq) anr) (Lsyl rec_stEq (Lsyl sxc_stCg (Lsyl (bi2i mSetEq) anl)))))
		(theorem F sxf_DcApp ((u set)) #"rec_app sxf_Dc u = rec_st (sxb_st sxb_codeG u)"
			'(ax_mp (!! rec_stSet y1) @ !! eex y1 @
				mEqTrd (sylc (! rec_appVal _ u y1 w1) (Lsyl (bi2i sxf_DcAt) Lid)
					(!! iald w1 @ exp @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl (bi1i sxf_DcAt) anr) (Lsyl Teqcom anl))) Lid))
		(theorem F sxf_DcSt ((X class)) #"sx_isc_State X -> rec_app sxf_Dc X = sxb_st sxb_codeG X"
			'(mEqTrd (Lsyl (!! eex a1 @ mEqTrd (Lsyl rec_appEqA Teqcom) (mEqTrd (La1i sxf_DcApp) (Lsyl rec_stEq sxc_stCg))) sx_indSet)
				(Lsyl rec_stId sxb_stSet)))
		# the premises of `sxb_r34FinD` at the loop
		(define wM '(Lsyl anl (bi1i sxf_WAt)))
		(define wS '(Lsyl anr (bi1i sxf_WAt)))
		(define nd '(mtbird (bicomd (La1i sxf_DAt)) Lid))
		(theorem F sxf_hd ((M class) (f u set))
			#"sx_isNat f -> u ec. sxf_W M -> u ec. sxf_D M -> rec_app c_r34_iter__rc_G (ws_pr M (ws_pr f u)) = u"
			`(exp @ exp ,(app 'sxc_r34_iterDone `(Lsyl sx_indSet (Lsyl ,wM anlr)) set set 'anll '(Lsyl (bi1i sxf_DAt) anr))))
		(theorem F sxf_hz ((M class) (u set))
			#"u ec. sxf_W M -> ~ u ec. sxf_D M -> rec_app c_r34_iter__rc_G (ws_pr M (ws_pr sx_Z u)) = u"
			`(exp ,(app 'sxc_r34_iterZero `(Lsyl sx_indSet (Lsyl ,wM anl)) set `(Lsyl ,nd anr))))
		(theorem F sxf_hs ((M class) (f u set))
			#"sx_isNat f -> ~ f = sx_Z -> u ec. sxf_W M -> ~ u ec. sxf_D M -> rec_app c_r34_iter__rc_G (ws_pr M (ws_pr f u)) = rec_app c_r34_iter__rc_G (ws_pr M (ws_pr (nat_pred f) (c_r34_next M u)))"
			`(exp @ exp @ exp ,(app 'sxc_r34_iterStep `(Lsyl sx_indSet (Lsyl ,wM anlr)) set set '(Lsyl anl anll) `(Lsyl ,nd anr)
				'(sylc sxc_headNz (Lsyl anl anll) (Lsyl anr anll)))))
		(theorem F sxf_hp ((f set)) #"sx_isNat f -> ~ f = sx_Z -> sx_isNat (nat_pred f) /\ paLT (natv (nat_pred f)) (natv f)"
			'(exp (iand (Lsyl nat_predTy anl) (Lsyl anr (sylc rec_natPredDec Lid (La1i mEqId))))))
		(theorem F sxf_hW ((M class) (u set)) #"u ec. sxf_W M -> ~ u ec. sxf_D M -> c_r34_next M u e. sxf_W M"
			`(exp (Lsyl ,(app 'sxf_WI `(sylc c_r34_nextSet (Lsyl sx_indSet ,wM) ,set) wM `(sylc c_r34_nextTy ,wM ,wS)) anl)))
		(theorem F sxf_hb ((M class) (u set))
			#"u ec. sxf_W M -> ~ u ec. sxf_D M -> rec_app sxf_Dc (c_r34_next M u) = r34_next (sxb_mod M) (rec_app sxf_Dc u)"
			(let ((core `(sylc sxn_next ,wM ,wS)))
				`(exp (Lsyl (mEqTrd (Lsyl sxf_DcSt (Lsyl anl ,core))
					(mEqTrd (Lsyl anr ,core) (Lsyl r34t_nextEq ,(sym `(Lsyl sxf_DcSt ,wS))))) anl))))
		(theorem F sxf_hD ((M class) (bound u set))
			#"u ec. sxf_W M -> u ec. sxf_D M -> r34_done (sxb_mod M) (rec_app sxf_Dc u)"
			(lets ((hM `(Lsyl ,wM anl)) (hS `(Lsyl ,wS anl))
					(uT `(Lsyl (bi2i (!! mBeta x (Lsyl sx_indCong (bi2i mSetEq)))) ,hS))
					(E1 `(Lmpd ,uT (Lsyl eal (Lsyl (!! sxc_r34_doneG u) ,hM))))
					(dn `(mpbird (Lsyl Teqeq1 (sylc sxc_dnGAt ,hM ,hS)) (Lsyl (bi1i sxf_DAt) anr))))
				`(exp (mpbid (Lsyl sxb_doneEq (mEqTrd (Lsyl sxc_stGAt ,hS) ,(sym `(Lsyl sxf_DcSt ,hS)))) (mpbid ,E1 ,dn)))))
		# at sets for the start state and its decoding
		(theorem F sxf_iterS ((M F class) (q set) (bound r set))
			#"sx_isc_Module M -> sx_isNat F -> sx_isc_State q -> r = sxb_st sxb_codeG q -> r = r34_z0 -> c_r34_done M (c_r34_iter M F q) = sx_True -> sxb_st sxb_codeG (c_r34_iter M F q) = r34_fin (sxb_mod M)"
			(lets ((hM (at 'anl 'anl 'anl 'anl 'anl)) (hF (at 'anl 'anl 'anl 'anl 'anr)) (hS (at 'anl 'anl 'anl 'anr))
					(hR (at 'anl 'anl 'anr)) (hZ (at 'anl 'anr))
					(hX (app (quote c_r34_iterTy) hM hF hS))
					(xS `(Lsyl sx_indSet ,hX))
					(fd `(! sxb_r34FinD c_r34_iter__rc_G M sxf_Dc (sxf_W M) (sxf_D M) F (sxb_mod M) q r f2 u2 y2 w2 z2 e2 t2 n2 k2 x2
						(c_r34_next M u2) (nat_pred f2) (! sxf_hd M f2 u2) (! sxf_hz M u2) (! sxf_hs M f2 u2) (! sxf_hp f2)
						(! sxf_hW M u2) (! sxf_hb M u2) (! sxf_hD M u2))))
				`(exp @ exp @ exp @ exp @ exp @ mEqTrd ,(sym `(Lsyl sxf_DcSt ,hX))
					,(app fd hF `(Lsyl (bi2i sxf_WAt) (iand ,hM ,hS)) `(mEqTrd ,hR ,(sym `(Lsyl sxf_DcSt ,hS))) hZ
						(app 'sxf_WI xS hM hX) (app 'sxf_DI xS 'anr)))))
		(theorem F pub sxc_r34_iterD ((M F U class))
			#"sx_isc_Module M -> sx_isNat F -> sx_isc_State U -> sxb_st sxb_codeG U = r34_z0 -> c_r34_done M (c_r34_iter M F U) = sx_True -> sxb_st sxb_codeG (c_r34_iter M F U) = r34_fin (sxb_mod M)"
			(lets ((qU (at 'anl 'anr))
					(hM (at 'anl 'anl 'anl 'anl 'anl 'anl)) (hF (at 'anl 'anl 'anl 'anl 'anl 'anr))
					(hU (at 'anl 'anl 'anl 'anl 'anr)) (hZ (at 'anl 'anl 'anl 'anr)) (hD (at 'anl 'anl 'anr))
					(iE (app 'c_r34_iterEq refl refl qU))
					(hS `(mpbird (Lsyl sx_indCong ,qU) ,hU)))
				`(exp @ exp @ exp @ exp @
					!! opsUse q (Lsyl sx_indSet ,(at 'anl 'anl 'anr)) @
					!! opsUse r (Lsyl sxb_stSet (mpbird (Lsyl sx_indCong anr) ,(at 'anl 'anl 'anl 'anr))) @
					mEqTrd (Lsyl sxc_stCg ,(sym iE))
						,(app '(! sxf_iterS M F q r) hM hF hS 'anr
							`(mEqTrd anr (mEqTrd (Lsyl sxc_stCg ,qU) ,hZ))
							`(mpbird (Lsyl Teqeq1 ,(app 'c_r34_doneEq refl iE)) ,hD)))))
		# `r34-fin` in the form of `sxtop_hFin`: a returned state is typed and decodes to `r34_fin`
		(theorem F pub sxc_r34_finG ((M V class))
			#"sx_isc_Module M -> c_r34_fin M = sx_Some V -> V e. sxt_c_State /\ sxb_ap sxc_stG V = r34_fin (sxb_mod M)"
			(lets ((hM (at 'anl 'anl)) (hF (at 'anl 'anr))
					(uV `(Lsyl sx_Some_inj1 (mEqTrd ,(sym '(Lsyl ws_ifT anr)) ,hF)))
					(fT `(Lsyl c_r34_fuelTy ,hM))
					(uT (app 'c_r34_iterTy hM fT '(La1i c_r34_z0Ty)))
					(vT `(mpbid (Lsyl sx_indCong ,uV) ,uT))
					(uD (app 'sxc_r34_iterD hM fT '(La1i c_r34_z0Ty) '(La1i sxc_r34_z0) 'anr))
					(sn `(mEqTrd ,(sym '(La1i sx_headNode)) (mEqTrd (Lsyl sx_headEq (mEqTrd ,(sym '(Lsyl ws_ifF anr)) ,hF)) (La1i sx_headNode)))))
				`(exp @ casesda
					(iand (Lsyl sx_isc_State_el ,vT) (mEqTrd (Lsyl sxc_stGAt ,vT) (mEqTrd (Lsyl sxc_stCg ,(sym uV)) ,uD)))
					(Lmpd ,(sym sn) (Lsyl absurd (La1i ,(sx-sym-ne 'Some 'None)))))))
		# `r34-blocks` at a returned state: the entry and the state's blocks
		(theorem F pub sxc_r34_blocksD ((M V class))
			#"sx_isc_Module M -> c_r34_fin M = sx_Some V -> c_r34_blocks M = sx_Some (sx_pair (c_r34_entry M) (sxb_ap sxc_bfG V))"
			(lets ((vT '(Lsyl sx_isc_State_elE (Lsyl anl (sylc sxc_r34_finG anl anr))))
					(hd '(mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))))
				`(exp (mEqTrd (Lsyl ws_ifT ,hd)
					(Lsyl sx_Some_eq (sylc sx_pair_eq ,refl
						(mEqTrd (Lsyl c_r34_BEq (mEqTrd (Lsyl sxx_arg1Eq anr) (La1i sx_arg1Node))) ,(sym `(Lsyl sxc_bfGAt ,vT)))))))))))
