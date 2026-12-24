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
		(def F local lpkMeets ((Q O P M Y T class) (dummy z set)) wff #"E. z (lpuTo Q O Y z /\ pr T z e. lpm_states P M)")
		(theorem F lpkBothC ((Q O P M Y T U class) (z set)) #"z = U -> (lpuTo Q O Y z /\ pr T z e. lpm_states P M <-> lpuTo Q O Y U /\ pr T U e. lpm_states P M)"
			(proof (by congr)))
		(theorem F lpkMeet ((Q O P M Y T U class) (hu #"xSet U")) #"lpuTo Q O Y U /\ pr T U e. lpm_states P M -> lpkMeets Q O P M Y T"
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
		(theorem F lpkHere ((Q O S class) (hs #"xSet S")) #"lpuTo Q O S S"
			'(ax_mp tru (!! opsUse s1 (La1i hs) (mpbid (Lsyl lpuToC (iand anr anr)) (La1i (ax_mp mEqId lpuNone))))))
		(define here (λ (set) `(La1i (lpkHere ,(tset set)))))
		(define resumed (λ (d v) `(smSetSet xSetS ,(tset `(0 (3 . 0) . ,v)))))

		# -- A value for a frame
		(theorem F lpkInRun ((P D F J class) (b v i t set) (hj #"xSet J"))
			#"lpg_only P /\ (lpm_goesOn P b D F J /\ (ll_enters P b (ll_resume D v) i /\ t = ll_run (ll_resume D v) i)) -> t = ll_run (ll_resume D v) J"
			(tr (snd (snd 'anr))
				`(sylc xPairEq ,refl (sylc xPairEq ,refl (Lsyl (lpaBody hj) (iand anl (iand ,(fst 'anr) ,(fst (snd 'anr)))))))))
		(define goes " /\\ (lpr_value M v w /\\ (ll_enters P b (ll_resume d v) i /\\ t = ll_run (ll_resume d v) i)))")
		(theorem F lpkArg ((Q O P M class) (d b u k f j e s h l c v w i t set))
			(str "lpg_only P /\\ (((lpm_goesOn P b d f j /\\ ((lpm_names M d s u1 u2 f u h /\\ lpm_waits M d l k c) /\\ lpg_spine P M e s u1 u2 f (pr l mz) j)) /\\ lpm_cont P M u k)"
				goes " -> lpkMeets Q O P M (lm_rt (lm_one w) (pr (lm_kArg e h) c)) t")
			`(Lsyl (lpkMeet ,(tset '(0 e h (3 . w) . c)))
				(iand (Lsyl lpuRtArg (iand ,(here '(1 (2 w 0 . 0) (2 e . h) . c)) ,refl))
					(Lsyl (lpkRunTo ,(resumed 'd 'v) xSetS ,(tset '(0 e h (3 . w) . c)))
						(iand (Lsyl (lpkInRun xSetS) (iand anl (iand ,(fst (fst (fst 'anr))) ,(snd (snd 'anr)))))
							(Lsyl lpaArg (iand ,(fst 'anr) ,(fst (snd 'anr)))))))))

		# -- A value that is lost
		(theorem F lpkSeq ((Q O P M class) (d b u k j e s h v w i t set))
			(str "lpg_only P /\\ (((lpm_goesOn P b d (Tb1 u1) j /\\ (lpm_names M d s u1 u2 (Tb1 u1) u h /\\ lpg_expr P M e s u1 u2 (Tb1 u1) j)) /\\ lpm_cont P M u k)"
				goes " -> lpkMeets Q O P M (lm_rt (lm_one w) (pr (lm_kSeq e h) k)) t")
			`(Lsyl (lpkMeet ,(tset '(0 e h . k)))
				(iand (Lsyl lpuRtSeq (iand ,(here '(1 (2 w 0 . 0) (5 e . h) . k)) ,refl))
					(Lsyl (lpkRunTo ,(resumed 'd 'v) xSetS ,(tset '(0 e h . k)))
						(iand (Lsyl (lpkInRun xSetS) (iand anl (iand ,(fst (fst (fst 'anr))) ,(snd (snd 'anr)))))
							(Lsyl lpaSeq (iand ,(fst 'anr) ,refl)))))))

		# -- A value for the arms of an `if`
		(define (choice d z f j k v y)
			(str "t = ll_run " d " (lpg_choose " z " " f " " j " " k ") /\\ (lpoIs " d " " z " ll_value " v " /\\ A. w lpm_chosen P M (yb_set " d " " f " (pr (yb_bv u1) w)) " v " " j " " k " " y ")"))
		(theorem F lpkChooseC ((P M D Z F J K V Y class) (t d z f j k v y set) (bound w set))
			(str "((d = D /\\ (z = Z /\\ f = F)) /\\ (j = J /\\ (k = K /\\ v = V))) /\\ y = Y -> (" (choice "d" "z" "f" "j" "k" "v" "y") " <-> " (choice "D" "Z" "F" "J" "K" "V" "Y") ")")
			(proof (by congr)))
		(theorem F lpkChoose ((P M D Z F Y class) (t j k v set) (bound w set) (hd #"xSet D") (hz #"xSet Z") (hf #"xSet F") (hy #"xSet Y"))
			(str (choice "D" "Z" "F" "j" "k" "v" "Y") " -> pr t Y e. lpm_states P M")
			(with-dummies (b1)
				`(!! opsUse y1 (La1i hy) (mpbid (Lsyl lpkPairC anr) (Lsyl lpjOfChoose
					(!! xPut d1 hd (!! xPut z1 hz (!! xPut f1 hf (!! xPut j1 xSetS (!! xPut k1 xSetS (!! xPut v1 xSetS
						(mpbird (!! Lsyl lpkChooseC (iand (iand (iand ,(at 7 2) (iand ,(at 7 3) ,(at 7 4))) (iand ,(at 7 5) (iand ,(at 7 6) ,(at 7 7)))) ,(at 7 1)))
							,(up 7)))))))))))))
		(theorem F lpkFirstIs ((D F class) (v set)) #"lpm_fresh D F /\ yb_at D mz ll_value v -> lpoIs D mz ll_value v"
			`(!! opsUse n1 (La1i ,(tset 0)) (mpbid (Lsyl lpoIsC (iand ,refl (iand anr (iand ,refl ,refl))))
				(Lsyl (!! lpoIsSole z9 ,(tset '(3 . 0))) (iand ,(fst (up 1))
					(mpbird (Lsyl lptAtC (iand ,refl (iand anr (iand ,refl ,refl)))) ,(snd (up 1))))))))
		(theorem F lpkIf ((Q O P M class) (d b u k j m a e s h v w i t set) (bound z set))
			(str "lpg_only P /\\ (((lpm_goesOn P b d (Tb1 u1) (lpg_choose mz (Tb1 u1) j m) /\\ (lpm_names M d s u1 u2 (Tb1 u1) u h /\\ (lpg_expr P M a s u1 u2 u4 j /\\ lpg_expr P M e s u1 u2 u4 m))) /\\ lpm_cont P M u k)"
				goes " -> lpkMeets Q O P M (lm_rt (lm_one w) (pr (lm_kIf a e h) k)) t")
			(let* ((held (fst 'anr)) (value (fst (snd 'anr)))
					(code (tset '(5 3 (15 5 . 0) 7 3 m . j)))
					(arm (λ (step to rule v-is side)
							`(Lsyl (lpkMeet ,(tset to))
								(iand (Lsyl ,step (iand ,(here '(1 (2 w 0 . 0) (1 a e . h) . k)) anr))
									(Lsyl (lpkChoose ,(resumed 'd 'v) ,(tset 0) ,(tset 3) ,(tset to))
										(iand ,(down `(Lsyl (lpkInRun ,code) (iand anl (iand ,(fst (fst held)) ,(snd (snd 'anr))))))
											(iand (Lsyl lpkFirstIs (iand
														(Lsyl lpfNamesFresh (Lsyl lpaNames (iand ,(down (fst (snd (fst held)))) ,(down (snd `(Lsyl lpaGoesIn ,(fst (fst held))))))))
														(La1i (lpnHere ,(tset 0) ,(tset '((3 . 0) . v))))))
												(!! iald z (Lsyl lpaIf (iand ,(down held) (,side (iand ,v-is ,refl)))))))))))))
				(cases* '(La1i em)
					(arm 'lpuFalse '(0 e h . k) 0 `(Lsyl lpr_valueOfFalse (iand anr ,(down value))) 'orld)
					(arm 'lpuTrue '(0 a h . k) 0 `(mtand anr (Lsyl lpr_valueFalse (iand anr ,(down (down value))))) 'orrd))))

		# -- A value for a continuation
		(theorem F lpkMeetsC ((Q O P M Y Z T class)) #"Y = Z -> (lpkMeets Q O P M Y T <-> lpkMeets Q O P M Z T)" (proof (by congr)))
		(theorem F lpkRtC ((W C K class)) #"C = K -> lm_rt W C = lm_rt W K" (proof (by congr)))
		(theorem F lpkContC ((P M U V K class)) #"U = V -> (lpm_cont P M U K <-> lpm_cont P M V K)" (proof (by congr)))
		# a frame, of 1 of the 3 kinds
		(def F local lpkFrames ((P M U K class)) wff #"lpcOutArg P M U K \/ lpcOutIf P M U K \/ lpcOutSeq P M U K")
		(theorem F lpkRt ((Q O P M class) (x e t v w u k set))
			#"(lpg_only P /\ lpkFrames P M u k) /\ (lpr_value M v w /\ (x = lm_rt (lm_one v) u /\ ll_go Q O P x e t)) -> e = mz /\ lpkMeets Q O P M (lm_rt (lm_one w) k) t"
			(let ((case (λ (lemma)
						(let ((out `(Lsyl lptGoesOut (iand (iand ,(tr (down (fst (snd 'anr))) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(fst (snd 'anr)))))
										,(fst (fst `(Lsyl lpaGoesIn ,(fst (fst (fst 'anr))))))) ,(down (snd (snd 'anr)))))))
							`(iand ,(fst out)
								,(open (snd out)
									(list '(i1)
										`(mpbird (Lsyl lpkMeetsC (Lsyl lpkRtC ,(snd (snd (at 2 1)))))
											(Lsyl ,lemma (iand ,(downs 2 (fst 'anl)) (iand ,(fst (at 2 1)) (iand ,(downs 2 (fst 'anr)) anr))))))))))))
				(open (snd 'anl)
					(list '(b0 d0 a1 a2 a3 a4 a5 a6 a7 a8 a9) (case 'lpkArg))
					(list '(b0 d0 a1 a2 a3 a4 a5 a6 a7 a8) (case '(!! lpkIf z1)))
					(list '(b0 d0 a1 a2 a3 a4 a5 a6) (case 'lpkSeq)))))))
