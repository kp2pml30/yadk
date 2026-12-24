# A silent step of the dialect: the machine of the meaning runs in silence to a state that is related again
(define-library (frontend lisp push sim)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(prefix (only (frontend lisp push forms) F) frontend/lisp/push/forms:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/sim"))
		(import-unit F frontend/lisp/push/forms:F)
		# the meaning goes from Y to a state related to T
		(def F local lpkMeets ((Q P M Y T class) (dummy z set)) wff #"E. z (lpuTo Q Y z /\ pr T z e. lpm_states P M)")
		(theorem F lpkBothC ((Q P M Y T U class) (z set)) #"z = U -> (lpuTo Q Y z /\ pr T z e. lpm_states P M <-> lpuTo Q Y U /\ pr T U e. lpm_states P M)"
			(proof (by congr)))
		(theorem F lpkMeet ((Q P M Y T U class) (hu #"xSet U")) #"lpuTo Q Y U /\ pr T U e. lpm_states P M -> lpkMeets Q P M Y T"
			'(!! xPut z1 hu (mpbird (Lsyl lpkBothC anr) anl)))
		(theorem F lpkRunC ((P M class) (t y d j set) (D J class)) #"d = D /\ j = J -> (t = ll_run d j /\ lpm_does P M d j y <-> t = ll_run D J /\ lpm_does P M D J y)"
			(proof (by congr)))
		(theorem F lpkRun ((P M D J class) (t y set) (hd #"xSet D") (hj #"xSet J")) #"t = ll_run D J /\ lpm_does P M D J y -> pr t y e. lpm_states P M"
			'(Lsyl lpjOfRun (!! xPut d1 hd (!! xPut j1 hj (mpbird (Lsyl lpkRunC (iand (Lsyl anr anl) anr)) (Lsyl anl anl))))))
		(theorem F lpkPairC ((P M Y class) (t y set)) #"y = Y -> (pr t y e. lpm_states P M <-> pr t Y e. lpm_states P M)" (proof (by congr)))
		(theorem F lpkDoesC ((P M D J Y class) (t y set)) #"y = Y -> (t = ll_run D J /\ lpm_does P M D J y <-> t = ll_run D J /\ lpm_does P M D J Y)"
			(proof (by congr)))
		(theorem F lpkRunTo ((P M D J Y class) (t set) (hd #"xSet D") (hj #"xSet J") (hy #"xSet Y"))
			#"t = ll_run D J /\ lpm_does P M D J Y -> pr t Y e. lpm_states P M"
			'(!! opsUse y1 (La1i hy) (mpbid (Lsyl lpkPairC anr) (Lsyl (lpkRun hd hj) (mpbird (Lsyl lpkDoesC anr) anl)))))
		(theorem F lpkHere ((Q S class) (hs #"xSet S")) #"lpuTo Q S S"
			'(ax_mp tru (!! opsUse s1 (La1i hs) (mpbid (Lsyl lpuToC (iand anr anr)) (La1i (ax_mp mEqId lpuNone))))))
		(define here (λ (set) `(La1i (lpkHere ,(tset set)))))
		(define resumed (λ (d v) `(smSetSet xSetS ,(tset `(0 (3 . 0) . ,v)))))

		# -- A value for a frame
		(theorem F lpkInRun ((P D F J class) (b v i t set) (hj #"xSet J"))
			#"lpg_only P /\ (lpm_goesOn P b D F J /\ (ll_enters P b (ll_resume D v) i /\ t = ll_run (ll_resume D v) i)) -> t = ll_run (ll_resume D v) J"
			(tr (snd (snd 'anr))
				`(sylc xPairEq ,refl (sylc xPairEq ,refl (Lsyl (lpaBody hj) (iand anl (iand ,(fst 'anr) ,(fst (snd 'anr)))))))))
		(define goes " /\\ (lpr_value M v w /\\ (ll_enters P b (ll_resume d v) i /\\ t = ll_run (ll_resume d v) i)))")
		(theorem F lpkArg ((Q P M class) (d b u k f j e s h l c v w i t set))
			(str "lpg_only P /\\ (((lpm_goesOn P b d f j /\\ ((lpm_names M d s u1 u2 f u h /\\ lpm_waits M d l k c) /\\ lpg_spine P M e s u1 u2 f (pr l mz) j)) /\\ lpm_cont P M u k)"
				goes " -> lpkMeets Q P M (lm_rt (lm_one w) (pr (lm_kArg e h) c)) t")
			`(Lsyl (lpkMeet ,(tset '(0 e h (3 . w) . c)))
				(iand (Lsyl lpuRtArg (iand ,(here '(1 (2 w 0 . 0) (2 e . h) . c)) ,refl))
					(Lsyl (lpkRunTo ,(resumed 'd 'v) xSetS ,(tset '(0 e h (3 . w) . c)))
						(iand (Lsyl (lpkInRun xSetS) (iand anl (iand ,(fst (fst (fst 'anr))) ,(snd (snd 'anr)))))
							(Lsyl lpaArg (iand ,(fst 'anr) ,(fst (snd 'anr)))))))))))
