# Tables of constructors made of names and numbers: what they give, and that they give no number twice
(define-library (frontend sx link table)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (frontend sx link value) F) frontend/sx/link/value:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:))
	(export F)
	(begin
		(define F (unit "frontend/sx/link/table"))
		(import-unit F frontend/sx/link/value:F)
		(import-unit F model/yair/bottom/example:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(def F slk_none ((dummy s set)) class #"sxb_fn s (pr s mz)")
		(def F slk_name ((S N C class) (dummy s set)) class #"sxb_fn s (ws_if (s = S) N (sxb_ap C s))")

		# -- A pair with `mz` is no number: it does not have the member `mz`
		(theorem F slkInC ((z set) (X Y class)) #"X = Y -> (X = mz \/ z ec. X <-> Y = mz \/ z ec. Y)" '(:steps (by congr)))
		(theorem F slkZeroIn ((z set) (K class)) #"z = mz -> pNat K -> K = mz \/ z ec. K"
			`(!! interpIndD x y slkInC slkInC slkInC slkInC (La1i (orl mEqId))
				(exp (orrd (Lsyl (bi2i mSuccBit) ,(cases* 'anr `(orrd (Lsyl (bi1i mSetEq) ,(to (up 3) 'anr))) '(orld (Lsyl (bi1i mMember) anr))))))))
		(theorem F slkMemC ((z set) (X Y class)) #"X = Y -> (z ec. X <-> z ec. Y)" '(:steps (by congr)))
		(theorem F slkNoNat0 ((a z set)) #"z = mz -> ~ pNat (pr a mz)"
			(let ((none (λ (in) `(sylc absurd (La1i mNoBits) (mpbid (Lsyl slkMemC ,(up 3)) (Lsyl (bi2i mMember) ,in))))))
				`(inotda (Lmpd (sylc slkZeroIn anl anr)
					(eord (exp (sylc absurd (La1i (xPairNe xSetS)) anr))
						(exp ,(cases* '(Lsyl (bi1i (!! xMemC y1)) anr) (none `(mpbird (Lsyl (!! xSingleC y1) anr) ,refl)) (none `(mpbird (Lsyl (!! xDoubleC y1) anr) (orld ,refl))))))))))
		(define (wits xs body) (foldr (λ (x b) `(!! opsUse ,(car x) (La1i ,(cadr x)) ,b)) body xs))
		(theorem F slkNoNat ((A class) (ha #"xSet A")) #"~ pNat (pr A mz)"
			`(ax_mp tru ,(wits `((a ha) (z ,(num-set 0))) `(mpbid (noteqd (Lsyl bNatCong (Lsyl xEq1 ,(at 2 1)))) (Lsyl slkNoNat0 anr)))))

		# -- What a table gives
		(define S '(ax_mp ws_setSet Lid))
		(theorem F slkNoneC ((X Y class)) #"X = Y -> pr X mz = pr Y mz" 'xEq1)
		(theorem F slkFreshAt ((s set)) #"sxb_ap slk_none s = pr s mz"
			`(ax_mp (ax_mp (xSetP xSetS ,(num-set 0)) Lid) (ax_mp ws_setSet (!! sxb_apFn y slkNoneC))))
		(theorem F slkNameC ((S N C X Y class)) #"X = Y -> ws_if (X = S) N (sxb_ap C X) = ws_if (Y = S) N (sxb_ap C Y)"
			`(sxx_ifCd (Lsyl Teqeq1 Lid) (La1i mEqId) (sylc sxb_apEq (La1i mEqId) anl)))
		(theorem F slkNameHere ((S N C class) (hs #"ws_isSet S") (hn #"ws_isSet N")) #"sxb_ap (slk_name S N C) S = N"
			`(mEqTr (ax_mp (ax_mp hn (ax_mp (ax_mp (ax_mp mEqId ws_ifT) Teqcom) sxx_setEq)) (ax_mp hs (!! sxb_apFn y slkNameC))) (ax_mp mEqId ws_ifT)))
		(theorem F slkNamePast ((S N C X class) (hx #"ws_isSet X") (hc #"ws_isSet (sxb_ap C X)") (n #"~ X = S")) #"sxb_ap (slk_name S N C) X = sxb_ap C X"
			'(mEqTr (ax_mp (ax_mp hc (ax_mp (ax_mp (ax_mp n ws_ifF) Teqcom) sxx_setEq)) (ax_mp hx (!! sxb_apFn y slkNameC))) (ax_mp n ws_ifF)))

		# -- `C` is a table that gives no number below K
		(def F local slk_over ((K C class) (dummy s set)) wff #"slk_names C /\ A. s ~ (pNat (sxb_ap C s) /\ paLT (sxb_ap C s) K)")
		(theorem F slkOverIs ((K C class) (bound s set)) #"slk_over K C <-> slk_names C /\ A. s ~ (pNat (sxb_ap C s) /\ paLT (sxb_ap C s) K)" '(ibii Lid Lid))
		(theorem F slkOverAt ((K C class) (s set) (h #"slk_over K C")) #"~ (pNat (sxb_ap C s) /\ paLT (sxb_ap C s) K)"
			`(ax_mp tru (!! opsUse s1 (La1i (! xSetS s)) (mpbid (noteqd (aneqd (Lsyl bNatCong (sylc sxb_apEq ,refl anr)) (Lsyl word_ltCongL (sylc sxb_apEq ,refl anr))))
				(La1i (ax_mp h (Lsyl (!! eal s1) (Lsyl anr (bi1i (!! slkOverIs s1))))))))))
		(theorem F slkNoneSame ((s t set)) #"sxb_ap slk_none s = sxb_ap slk_none t -> s = t"
			`(Lsyl anl (xInjD xSetS ,(num-set 0) xSetS ,(num-set 0) (mEqTrd (La1i (ax_mp slkFreshAt Teqcom)) (mEqTrd Lid (La1i slkFreshAt))))))
		(theorem F slk_overNone ((K class)) #"slk_over K slk_none"
			`(ax_mp
				(ax_mp (!! ax_gen s (mt anl (mpbir (ax_mp (ax_mp slkFreshAt bNatCong) noteq) (slkNoNat xSetS))))
					(ax_mp (ax_mp
							(!! ax_gen s (ax_mp (!! ax_gen t slkNoneSame) (ax_mp (ax_mp (ax_mp (xSetP xSetS ,(num-set 0)) Lid) (ax_mp (ax_mp slkFreshAt Teqcom) sxx_setEq)) ian)))
							(bi2i (!! slkNamesAt s t))) ian))
				(bi2i (!! slkOverIs s))))
		(theorem F slkOverNames ((K C class) (h #"slk_over K C")) #"slk_names C" (with-dummies (d1) '(ax_mp h anl)))
		(theorem F slkApSet ((C class) (s set) (h #"slk_names C")) #"ws_isSet (sxb_ap C s)" '(ax_mp (ax_mp ws_setSet (ax_mp h ian)) slkNamesSet))
		(theorem F slkNameAt ((S N C class) (s set) (hn #"ws_isSet N") (h #"slk_names C")) #"sxb_ap (slk_name S N C) s = ws_if (s = S) N (sxb_ap C s)"
			'(ax_mp (ax_mp (slkApSet h) (ax_mp hn sxx_ifSet)) (ax_mp ws_setSet (!! sxb_apFn y slkNameC))))
		(theorem F slkNotNew ((N K C class) (s set) (hn #"pNat N") (e #"ms N = K") (h #"slk_over K C")) #"~ sxb_ap C s = N"
			'(mt (iand (mpbird bNatCong (La1i hn)) (mpbird word_ltCongL (La1i (mpbi (ax_mp e ordLtCongR) (ax_mp hn ordLtSuccSelf))))) (slkOverAt h)))
		(define if-at '(slkNameAt (ax_mp hn ws_natSet) (slkOverNames h)))
		(define here `(mEqTrd (La1i ,if-at) (Lsyl ws_ifT Lid)))
		(define past `(mEqTrd (La1i ,if-at) (Lsyl ws_ifF Lid)))
		(define names-of '(slkOverNames h))
		(theorem F slkNameSame ((S N K C class) (bound s t set) (hn #"pNat N") (e #"ms N = K") (h #"slk_over K C"))
			#"sxb_ap (slk_name S N C) s = sxb_ap (slk_name S N C) t -> s = t"
			(let ((new (λ (p) `(sylc absurd (La1i (slkNotNew hn e h)) ,p))) (v (λ (r p) `(Lsyl ,r ,p))))
				(cases* '(La1i em)
					(cases* '(La1i em) (to (at 2 1) 'anr)
						(new (tr2 `(mEqTrd ,(up 2) ,(v past 'anr)) (v here (at 2 1)))))
					(cases* '(La1i em)
						(new (tr2 (tr (sym (up 2)) (v past (at 2 1))) (v here 'anr)))
						`(Lsyl (!! slkNamesInj s t ,names-of) ,(to (tr (sym (v past (at 2 1))) (up 2)) (sym (v past 'anr))))))))
		(theorem F slk_overName ((S N K C class) (hn #"pNat N") (e #"ms N = K") (h #"slk_over K C")) #"slk_over N (slk_name S N C)"
			`(ax_mp
				(ax_mp
					(!! ax_gen s
						(ax_mp tru
							(inotda
								,(cases* '(La1i em)
									`(sylc absurd (La1i (ax_mp hn ordIrrefl)) (mpbid (Lsyl word_ltCongL (Lsyl ,here anr)) (Lsyl anr (Lsyl anr anl))))
									`(sylc absurd (La1i (slkOverAt h))
										(iand (mpbid (Lsyl bNatCong (Lsyl ,past anr)) (Lsyl anl (Lsyl anr anl)))
											(mpbid (La1i (ax_mp e ordLtCongR))
												(Lmpd (La1i (ax_mp hn ordLtSuccSelf))
													(Lmpd (mpbid (Lsyl word_ltCongL (Lsyl ,past anr)) (Lsyl anr (Lsyl anr anl)))
														(Lsyl ordTrans (mpbid (Lsyl bNatCong (Lsyl ,past anr)) (Lsyl anl (Lsyl anr anl)))))))))))))
					(ax_mp (ax_mp
							(!! ax_gen s (ax_mp (!! ax_gen t (!! slkNameSame s t hn e h))
								(ax_mp (ax_mp (ax_mp (slkApSet ,names-of) (ax_mp (ax_mp hn ws_natSet) sxx_ifSet)) (ax_mp (ax_mp ,if-at Teqcom) sxx_setEq)) ian)))
							(bi2i (!! slkNamesAt s t))) ian))
				(bi2i (!! slkOverIs s))))))
