# Transpiled once from R2.2-zf.3/sound/blocks.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.3 sound blocks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.3 sound branch) F) R2.2-zf.3/sound/branch:)
		(only (R2.2-zf.3 control ctrl) ws-body ws-lps ws-open)
		(only (R2.2-zf.3 core cong) ws-cw)
		(only (R2.2-zf.3 validation validation) ws-ccw ws-proj))
	(export F)
	(begin
		(define F (unit "R2.2-zf.3/sound/blocks"))
		(import-unit F R2.2-zf.3/sound/branch:F)
		(theorem F ws_bkStyCong ((M Root S T class)) #"S = T -> (ws_sty M Root S <-> ws_sty M Root T)"
			(mm1-proof (tac-bind (ws-cw '(ws_sty M Root S) 'S) (lambda (%v1) (fresh %v1)))))
		(theorem F ws_bkStkCongA ((A B K class)) #"A = B -> (ws_stk A K <-> ws_stk B K)"
			(mm1-proof (tac-bind (ws-cw '(ws_stk A K) 'A) (lambda (%v2) (fresh %v2)))))
		(theorem F ws_bkStkCong ((A K K2 class)) #"K = K2 -> (ws_stk A K <-> ws_stk A K2)"
			(mm1-proof (tac-bind (ws-cw '(ws_stk A K) 'K) (lambda (%v3) (fresh %v3)))))
		(theorem F ws_bkCtypeCong ((F L R G C C2 A Z class))
			#"C = C2 -> (ws_ctype F L R G C A Z <-> ws_ctype F L R G C2 A Z)"
			(mm1-proof (tac-bind (ws-cw '(ws_ctype F L R G C A Z) 'C) (lambda (%v4) (fresh %v4)))))
		(theorem F ws_bkDerCong ((F L R G C D A Z P C2 A2 P2 class))
			#"C = C2 -> A = A2 -> P = P2 -> (ws_der F L R (ws_jdg G C D A Z P) <-> ws_der F L R (ws_jdg G C2 D A2 Z P2))"
			(mm1-proof
				(tac-bind (ws-ccw '(ws_der F L R (ws_jdg G C D A Z P)) '(C A P) '(C2 A2 P2) 3)
					(lambda (%v5) (fresh %v5)))))
		(theorem F ws_bkSetEq ((A B class)) #"A = B -> ws_isSet A -> ws_isSet B"
			(fresh '(!! eximd a @ exp @ mEqTrd anr anl)))
		(theorem F ws_bkDerSet ((F L R J class)) #"ws_der F L R J -> ws_isSet J"
			(fresh
				'(!! eex t @ Lsyl
					(!! eex i @ !! eex r @ sylc ws_bkSetEq anr (La1i (ws_fstSet (! ws_setSet r)))) anr)))
		(theorem F ws_bkDerEx ((F L R G C D A Z P class) (bound h set))
			#"ws_der F L R (ws_jdg G C D A Z P) -> E. h ws_der F L R (ws_jdg G C D A Z h)"
			(fresh
				'(Lmpd
					(Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR
						ws_bkDerSet) @ !! eximd h @ exp @ mpbid
					(Lmpd (Lsyl Teqcom anr) @ sylc ws_bkDerCong (La1i mEqId) (La1i mEqId)) anl)))
		(theorem F ws_bkRunSet ((C K V L F U Mem C2 K2 L2 class))
			#"ws_isSet (ws_run C K V L F U Mem) -> ws_isSet C2 -> ws_isSet K2 -> ws_isSet L2 -> ws_isSet (ws_run C2 K2 V L2 F U Mem)"
			'(exp @ exp @ exp @ sylc ws_prSet (La1i @ ws_natSet pZeroNat) @ sylc ws_prSet anllr @ sylc
				ws_prSet anlr @ sylc ws_prSet
				(Lsyl ws_prSetL @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR an3l) @ sylc ws_prSet anr @
				sylc ws_prSet
				(Lsyl ws_prSetL @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl
					ws_prSetR an3l)
				(Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl
					ws_prSetR an3l)))
		(theorem F ws_bkLe ((A B K class))
			#"ws_tys A -> ws_tys B -> ws_stk (ws_app A B) K -> ws_le (ws_len A) (ws_len K)"
			'(exp @ exp @ word_ltI (Lsyl seq_nat @ Lsyl ws_tysSeq anlr) @ mEqTrd
				(DaddS1 (Lsyl seq_nat @ Lsyl ws_tysSeq anll) (Lsyl seq_nat @ Lsyl ws_tysSeq anlr))
				(Tsuceqd @ Lsyl Teqcom @ mEqTrd (Lsyl ws_stkLen anr)
					(Lsyl ws_lenOf @ sylc ws_appSeq (Lsyl ws_tysSeq anll) (Lsyl ws_tysSeq anlr)))))
		# The successors of `block`, `loop` and `if` with enough operands
		(theorem F ws_bkBlockC ((O Ps Rs Body Bc K V L F U Mem class))
			#"ws_le (ws_len Ps) (ws_len K) -> ws_cBlock (ws_run (ws_cons (ws_inst O (ws_pr (ws_pr Ps Rs) Body)) Bc) K V L F U Mem) = ws_run Body (seq_take K (ws_len Ps)) V (ws_cons (ws_label mz (ws_len Rs) Body (seq_drop K (ws_len Ps)) Bc) L) F U Mem"
			`(mEqTrd (Lsyl ws_ifT (bi2i (ws_leCong ,ws-lps (ws_lenEq ws_getStack))))
				(La1i ,(ws-open 'mEqId ws-body 'ws_getStack))))
		(theorem F ws_bkLoopC ((O Ps Rs Body Bc K V L F U Mem class))
			#"ws_le (ws_len Ps) (ws_len K) -> ws_cLoop (ws_run (ws_cons (ws_inst O (ws_pr (ws_pr Ps Rs) Body)) Bc) K V L F U Mem) = ws_run Body (seq_take K (ws_len Ps)) V (ws_cons (ws_label (ms (ws_len Ps)) (ws_len Rs) Body (seq_drop K (ws_len Ps)) Bc) L) F U Mem"
			`(mEqTrd (Lsyl ws_ifT (bi2i (ws_leCong ,ws-lps (ws_lenEq ws_getStack))))
				(La1i ,(ws-open `(Tsuceq ,ws-lps) ws-body 'ws_getStack))))
		(theorem F ws_bkIfC ((O Ps Rs Fl Bc K V L F U Mem class))
			#"~ K = bytes_empty -> ws_le (ws_len Ps) (ws_len (ws_pop K)) -> ws_cIf (ws_run (ws_cons (ws_inst O (ws_pr (ws_pr Ps Rs) Fl)) Bc) K V L F U Mem) = ws_run (ws_if (ws_at K mz = mz) (ws_snd Fl) (ws_fst Fl)) (seq_take (ws_pop K) (ws_len Ps)) V (ws_cons (ws_label mz (ws_len Rs) (ws_if (ws_at K mz = mz) (ws_snd Fl) (ws_fst Fl)) (seq_drop (ws_pop K) (ws_len Ps)) Bc) L) F U Mem"
			`(exp @ mEqTrd (Lsyl ws_ifF @ mtbird (La1i (Teqeq1 ws_getStack)) anl) @ mEqTrd
				(Lsyl ws_ifT @ Lsyl (bi2i (ws_leCong ,ws-lps (ws_lenEq (ws_popEq ws_getStack)))) anr)
				(La1i
					,(ws-open 'mEqId
						`(ws_ifEq (Teqeq1 (ws_atEq ws_getStack mEqId)) (ws_sndEq ,ws-body) (ws_fstEq ,ws-body))
						'(ws_popEq ws_getStack)))))
		# Pushing a label of kind `Kd` (branch type `T`) over the operands `Kb` and entering its body
		(theorem F ws_bkEnter
			((H wff) (M Root L R G Z W Ls Fs Mem C0 K0 Kb K Bc Ps Rs Body Kd T P Q U0 class)
				(hs #"H -> ws_isSet (ws_run C0 K0 W Ls Fs U0 Mem)")
				(hg #"H -> ws_guest M Root L R G Z W Ls Fs Mem") (hp #"H -> ws_tys Ps") (hr #"H -> ws_tys Rs")
				(hk #"H -> ws_stk (ws_app (ws_rev Ps) K) Kb") (hkt #"H -> ws_tys K") (ht #"H -> ws_tys T")
				(hkd #"H -> ws_isSet Kd")
				(hn #"H -> (Kd = mz /\ T = ws_rev Rs) \/ (Kd = ms (ws_len T) /\ T = ws_rev Ps)")
				(hb #"H -> ws_der (ws_funcs M) L R (ws_jdg (seq_cons T G) Body mz (ws_rev Ps) (ws_rev Rs) P)")
				(hq #"H -> ws_der (ws_funcs M) L R (ws_jdg G Bc mz (ws_app (ws_rev Rs) K) Z Q)"))
			#"H -> ws_sty M Root (ws_run Body (seq_take Kb (ws_len Ps)) W (ws_cons (ws_label Kd (ws_len Rs) Body (seq_drop Kb (ws_len Ps)) Bc) Ls) Fs U0 Mem)"
			(fresh
				(let*
					((sp '(Lmpd hk (sylc ws_stkSplit (Lsyl ws_tysRev hp) hkt))) (lr '(Lsyl ws_lenRev hp))
						(stT `(mpbid (Lsyl ws_bkStkCong (sylc ws_takeEq (La1i mEqId) ,lr)) (Lsyl anll ,sp)))
						(stD `(mpbid (Lsyl ws_bkStkCong (sylc ws_dropEq (La1i mEqId) ,lr)) (Lsyl anlr ,sp)))
						(bs '(Lsyl ws_prSetL (Lsyl ws_prSetR (Lsyl ws_bkDerSet hb))))
						(xs
							`(sylc ws_prSet hkd
								(sylc ws_prSet (Lsyl ws_natSet (Lsyl seq_nat (Lsyl ws_tysSeq hr))) (sylc ws_prSet ,bs (sylc ws_prSet (Lsyl ws_stkSet ,stD) (Lsyl ws_prSetL (Lsyl ws_prSetR (Lsyl ws_bkDerSet hq))))))))
						(rs
							`(Lmpd
								(sylc ws_prSet ,xs (Lsyl ws_prSetL (Lsyl ws_prSetR (Lsyl ws_prSetR (Lsyl ws_prSetR (Lsyl ws_prSetR hs))))))
								(Lmpd (Lsyl ws_stkSet ,stT) (sylc ws_bkRunSet hs ,bs))))
						(kd
							'(Lmpd hn
								(eord (exp (orld (iand (mEqTrd (La1i (ws_lKindOf mEqId)) (Lsyl anl anr)) (Lsyl anr anr)))) (exp (orrd (iand (mEqTrd (La1i (ws_lKindOf mEqId)) (Lsyl anl anr)) (Lsyl ws_bkDerEx (mpbid (Lmpd (La1i mEqId) (sylc ws_bkDerCong (La1i (Teqcom (ws_lBodyOf mEqId))) (Lsyl Teqcom (Lsyl anr anr)))) (Lsyl hb anl)))))))))
						(lok
							`(iand
								(iand (iand (iand (iand ht (Lsyl ws_tysRev hr)) (mEqTrd (La1i (ws_lNOf mEqId)) (Lsyl Teqcom (Lsyl ws_lenRev hr)))) ,kd) (mpbird (La1i (ws_bkStkCong (ws_lOuterOf mEqId))) ,stD))
								(mpbird (La1i (ws_bkCtypeCong (ws_lAfterOf mEqId))) (Lsyl ws_ctypeDer hq))))
						(gs
							`(iand
								(iand (iand (Lsyl anl (Lsyl anl (Lsyl anl hg))) (Lmpd ,lok (sylc ws_lctxPush (Lsyl ,(ws-proj 4 6) hg) ,xs))) (Lsyl anlr hg))
								(Lsyl anr hg))))
					`(Lmpd ,stT (Lmpd (Lsyl ws_ctypeDer hb) (sylc ws_styGuest ,rs ,gs))))))
		(theorem F pub ws_pBlock ((M B Root L R G Z W Ls Fs Mem Kr K Bc Ps Rs Body H Q U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tBlock (ws_pr (ws_pr Ps Rs) Body)) Bc) Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_tys Ps -> ws_tys Rs -> ws_stk (ws_app (ws_rev Ps) K) Kr -> ws_tys K -> ws_der (ws_funcs M) L R (ws_jdg (seq_cons (ws_rev Rs) G) Body mz (ws_rev Ps) (ws_rev Rs) H) -> ws_der (ws_funcs M) L R (ws_jdg G Bc mz (ws_app (ws_rev Rs) K) Z Q) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst ws_tBlock (ws_pr (ws_pr Ps Rs) Body)) Bc) Kr W Ls Fs U0 Mem))"
			(let*
				((le
						`(mpbid (sylc ws_leCong (Lsyl ws_lenRev ,(ws-proj 3 8)) (La1i mEqId))
							(Lmpd ,(ws-proj 5 8) (sylc ws_bkLe (Lsyl ws_tysRev ,(ws-proj 3 8)) ,(ws-proj 6 8))))))
				`(exp
					(exp
						(exp
							(exp
								(exp (exp (exp (mpbird (Lsyl ws_bkStyCong (mEqTrd (La1i (ws_doBlock ws_runLive ws_getCode)) (Lsyl ws_bkBlockC ,le))) (ws_bkEnter ,(ws-proj 1 8) ,(ws-proj 2 8) ,(ws-proj 3 8) ,(ws-proj 4 8) ,(ws-proj 5 8) ,(ws-proj 6 8) (Lsyl ws_tysRev ,(ws-proj 4 8)) (La1i (ws_natSet pZeroNat)) (La1i (orl (iani mEqId mEqId))) ,(ws-proj 7 8) ,(ws-proj 8 8))))))))))))
		(theorem F pub ws_pLoop ((M B Root L R G Z W Ls Fs Mem Kr K Bc Ps Rs Body H Q U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tLoop (ws_pr (ws_pr Ps Rs) Body)) Bc) Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_tys Ps -> ws_tys Rs -> ws_stk (ws_app (ws_rev Ps) K) Kr -> ws_tys K -> ws_der (ws_funcs M) L R (ws_jdg (seq_cons (ws_rev Ps) G) Body mz (ws_rev Ps) (ws_rev Rs) H) -> ws_der (ws_funcs M) L R (ws_jdg G Bc mz (ws_app (ws_rev Rs) K) Z Q) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst ws_tLoop (ws_pr (ws_pr Ps Rs) Body)) Bc) Kr W Ls Fs U0 Mem))"
			(let*
				((p3 (ws-proj 3 8))
					(le
						`(mpbid (sylc ws_leCong (Lsyl ws_lenRev ,p3) (La1i mEqId))
							(Lmpd ,(ws-proj 5 8) (sylc ws_bkLe (Lsyl ws_tysRev ,p3) ,(ws-proj 6 8))))))
				`(exp
					(exp
						(exp
							(exp
								(exp (exp (exp (mpbird (Lsyl ws_bkStyCong (mEqTrd (La1i (ws_doLoop ws_runLive ws_getCode)) (Lsyl ws_bkLoopC ,le))) (ws_bkEnter ,(ws-proj 1 8) ,(ws-proj 2 8) ,p3 ,(ws-proj 4 8) ,(ws-proj 5 8) ,(ws-proj 6 8) (Lsyl ws_tysRev ,p3) (Lsyl ws_natSet (Lsyl pSuccNat (Lsyl seq_nat (Lsyl ws_tysSeq ,p3)))) (orrd (iand (Tsuceqd (Lsyl Teqcom (Lsyl ws_lenRev ,p3))) (La1i mEqId))) ,(ws-proj 7 8) ,(ws-proj 8 8))))))))))))
		(theorem F pub ws_pIf ((M B Root L R G Z W Ls Fs Mem Kr K Bc Ps Rs Fl H J Q U0 class))
			#"ws_isSet (ws_run (ws_cons (ws_inst ws_tIf (ws_pr (ws_pr Ps Rs) Fl)) Bc) Kr W Ls Fs U0 Mem) -> ws_guest M Root L R G Z W Ls Fs Mem -> ws_tys Ps -> ws_tys Rs -> ws_stk (ws_app (seq_cons mz (ws_rev Ps)) K) Kr -> ws_tys K -> ws_der (ws_funcs M) L R (ws_jdg (seq_cons (ws_rev Rs) G) (ws_fst Fl) mz (ws_rev Ps) (ws_rev Rs) H) -> ws_der (ws_funcs M) L R (ws_jdg (seq_cons (ws_rev Rs) G) (ws_snd Fl) mz (ws_rev Ps) (ws_rev Rs) J) -> ws_der (ws_funcs M) L R (ws_jdg G Bc mz (ws_app (ws_rev Rs) K) Z Q) -> ws_sty M Root (ws_next M B (ws_run (ws_cons (ws_inst ws_tIf (ws_pr (ws_pr Ps Rs) Fl)) Bc) Kr W Ls Fs U0 Mem))"
			(let*
				((p3 (ws-proj 3 9)) (p6 (ws-proj 6 9))
					(ap
						`(Lmpd (Lsyl ws_tysSeq ,p6)
							(sylc ws_appCons (La1i (ws_natSet pZeroNat)) (Lsyl ws_tysRev ,p3))))
					(un
						`(Lmpd (sylc ws_tysApp (Lsyl ws_tysRev ,p3) ,p6)
							(sylc ws_stkUncons (mpbid (Lsyl ws_bkStkCongA ,ap) ,(ws-proj 5 9))
								(La1i (ws_natSet pZeroNat)))))
					(ne
						`(mtbird (Lsyl Teqeq1 (Lsyl anll ,un))
							(Lsyl ws_consNe (Lsyl ws_vtSet (Lsyl anlr ,un))))) (kp `(Lsyl anr ,un))
					(le
						`(mpbid (sylc ws_leCong (Lsyl ws_lenRev ,p3) (La1i mEqId))
							(Lmpd ,kp (sylc ws_bkLe (Lsyl ws_tysRev ,p3) ,p6))))
					(bd
						`(casesd
							(exp
								(mpbird (Lmpd (Lsyl ws_ifT anr) (sylc ws_bkDerCong (Lsyl ws_ifT anr) (La1i mEqId))) (Lsyl ,(ws-proj 8 9) anl)))
							(exp
								(mpbird (Lmpd (Lsyl ws_ifF anr) (sylc ws_bkDerCong (Lsyl ws_ifF anr) (La1i mEqId))) (Lsyl ,(ws-proj 7 9) anl))))))
				`(exp
					(exp
						(exp
							(exp
								(exp (exp (exp (exp (mpbird (Lsyl ws_bkStyCong (mEqTrd (La1i (ws_doIf ws_runLive ws_getCode)) (sylc ws_bkIfC ,ne ,le))) (ws_bkEnter ,(ws-proj 1 9) ,(ws-proj 2 9) ,p3 ,(ws-proj 4 9) ,kp ,p6 (Lsyl ws_tysRev ,(ws-proj 4 9)) (La1i (ws_natSet pZeroNat)) (La1i (orl (iani mEqId mEqId))) ,bd ,(ws-proj 9 9)))))))))))))))
