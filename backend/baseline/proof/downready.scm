# What holds in front of each op of a body: the widths, the rows and the lowering know of the names what the typing says. The rest of the body shows its lowered term from there
(define-library (backend baseline proof downready)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat sxb-natv)
		(backend object proof tac)
		(only (backend baseline proof made) from text)
		(only (backend baseline proof terms) str)
		(prefix (only (backend baseline proof downknown) F) backend/baseline/proof/downknown:)
		(prefix (only (backend baseline proof downitems) F) backend/baseline/proof/downitems:)
		(prefix (only (backend baseline proof downpairs) F) backend/baseline/proof/downpairs:)
		(prefix (only (bootstrap sx-compiler decode bridge) F) bootstrap/sx-compiler/decode/bridge:)
		(prefix (only (backend object proof forms) F) backend/object/proof/forms:))
	(export F low up-is word shows after)
	(begin
		(define F (unit "backend/baseline/proof/downready"))
		(import-unit F backend/baseline/proof/downknown:F)
		(import-unit F backend/baseline/proof/downitems:F)
		(import-unit F backend/baseline/proof/downpairs:F)
		(import-unit F bootstrap/sx-compiler/decode/bridge:F)
		(import-unit F backend/object/proof/forms:F)

		# --A name of the program: in the lowered term, and as the rows ask for it
		(define (low x) (str "(sx_isNat " x #" /\ blz_isName (natv " x "))"))
		(define (up-is x) (str "(blt_isName (ol_x " x #") /\ natv (ol_x " x ") = pAdd u2 (natv " x "))"))
		(theorem F blq_upIs ((X class)) (str (low "X") " -> " (up-is "X")) '(iand blq_low (Lsyl blq_xVal anl)))
		(theorem F blq_newLia ((N class)) (str #"pNat N /\ paLT N " (text 4093) " -> paLT N " (text 4094)) (proof (by lia)))
		(theorem F blq_isNew ((N class)) "blz_isName N -> blr_isNew N" '(iand (iand anl anrl) (Lsyl blq_newLia (iand anl anrr))))
		(theorem F blq_farLia ((N class)) (str #"pNat N /\ paLT N " (text 4093) " -> ~ " (text 4096) " = N") (proof (by lia)))
		(theorem F blq_farIs ((N class)) "blz_isName N -> ~ blc_names = N" '(Lsyl blq_farLia (iand anl anrr)))
		# the names that the lowering has for itself, and the number 64
		(theorem F blq_zeroIsC ((N class)) "N = mz -> (bls_isName N <-> bls_isName mz)" (proof (by congr)))
		(theorem F blq_zeroOwn () "bls_isName mz" `(iani pZeroNat ,(bkM-lt 0 4096)))
		(theorem F blq_zeroIs () #"T. -> blt_isName sx_Z /\ natv sx_Z = mz"
			`(iand (iand (La1i sx_isNat_Z) (mpbird (Lsyl blq_zeroIsC (La1i natv_Z)) (La1i blq_zeroOwn))) (La1i natv_Z)))
		(define word (str "(" (sxb-lit 64) ")"))
		(theorem F blq_wordIs () (str "T. -> sx_isNat " word #" /\ natv " word " = u40") `(iand (La1i ,(sxb-isnat 64)) ,(sxb-natv 64)))
		(theorem F blq_wordWide () "blt_isWidth u40" `(ax_mp (iani ,(bkM-nat 64) (iani ,(bkM-lt 0 64) (ordIrrefl ,(bkM-nat 64)))) ble_widthIs))

		# --What the items show from there, by `blq_ready`
		(define (shows h r t j) (str "blu_shows Rr En (blz_is mz " h " " r " " t " " j ")"))
		(define (after k y e) (shows (str "(pr " k " " y ")") "R" (str "(pr (ol_term T " e ") G)") "J"))
		(define (shown-text k y e) (str "(blq_ready N S D V " k " " y " " e " -> " (after k y e) ")"))
		(def F blq_shown ((Rr En N S D V R T G J class) (dummy k y e set)) wff (str "A. k A. y A. e " (shown-text "k" "y" "e")))
		(theorem F blq_shownC ((Rr En N S D V R T G J K Y E class) (k y e set)) (str #"k = K /\ (y = Y /\ e = E) -> (" (shown-text "k" "y" "e") " <-> " (shown-text "K" "Y" "E") ")") (proof (by congr)))
		(theorem F blq_shownAt ((Rr En N S D V R T G J K Y E class) (bound k y e set) (hK "xSet K") (hY "xSet Y"))
			(str #"blq_shown Rr En N S D V R T G J /\ blq_ready N S D V K Y E -> " (after "K" "Y" "E"))
			(named `(!! opsUse k (La1i hK) (!! opsUse y (La1i hY) (!! opsUse e (Lsyl sx_indSet ,(from 2 'anr 'anr 'anl 'anl)) (Lmpd ,(from 3 'anr)
				(mpbid (Lsyl blq_shownC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl (!! eal e) (Lsyl (!! eal y) (Lsyl (!! eal k) ,(from 3 'anl)))))))))))

		# --Behind a let of X with the width W, of which P and U are known, by Q in the lowering
		(theorem F blq_namesSet ((N Y X Z class) (hN "xSet N")) #"pr blc_names N e. Y /\ blz_isName X -> pr blc_names N e. yb_set Y X Z"
			`(Lsyl (bi2i (obl_setAt ,(num 4096) hN)) (orrd (iand (Lsyl blq_farIs anr) anl))))
		(theorem F blq_readySet ((N S D V K Y E X W P U Q class) (hN "xSet N") (hP "xSet P") (hU "xSet U"))
			(str #"(blq_ready N S D V K Y E /\ " (low "X") #") /\ blq_knownAt Q P U -> blq_ready N S (yb_set D (pAdd u2 (natv X)) W) (yb_set V (natv X) (pr P U)) (yb_set K (natv (ol_x X)) W)
				(yb_set Y (natv X) (pr P U)) (sx_Cons (sx_kBind X Q) E)")
			(named `(iand (iand (Lsyl blq_keepsLet (iand ,(from 0 'anl 'anl 'anl 'anl) ,(from 0 'anl 'anr 'anl))) (Lsyl (!! blq_knowsSet y1 z1) ,(from 0 'anl 'anl 'anl 'anr)))
				(iand (Lsyl (blq_toldSet hP hU) (iand (iand ,(from 0 'anl 'anl 'anr 'anl) ,(from 0 'anl 'anr 'anl)) anr))
					(iand (iand ,(from 0 'anl 'anl 'anr 'anr 'anl 'anl) (Lsyl (blq_namesSet hN) (iand ,(from 0 'anl 'anl 'anr 'anr 'anl 'anr) ,(from 0 'anl 'anr 'anr))))
						(Lsyl blq_seesSet (iand ,(from 0 'anl 'anl 'anr 'anr 'anr) (Lsyl blq_isRow ,(from 0 'anl 'anr 'anr)))))))))
		(theorem F blq_next ((Rr En N S D V R T G J K Y E X W P U Q class) (hN "xSet N") (hP "xSet P") (hU "xSet U") (hK "xSet K") (hY "xSet Y") (hW "xSet W"))
			(str #"((blq_ready N S D V K Y E /\ blq_shown Rr En N S (yb_set D (pAdd u2 (natv X)) W) (yb_set V (natv X) (pr P U)) R T G J) /\ " (low "X") #") /\ blq_knownAt Q P U -> "
				(after "(yb_set K (natv (ol_x X)) W)" "(yb_set Y (natv X) (pr P U))" "(sx_Cons (sx_kBind X Q) E)"))
			`(Lsyl (blq_shownAt (abp_setSet hK (xSetP sxd_natvSet hW)) (abp_setSet hY (xSetP sxd_natvSet (xSetP hP hU))))
				(iand ,(from 0 'anl 'anl 'anr) (Lsyl (blq_readySet hN hP hU) (iand (iand ,(from 0 'anl 'anl 'anl) ,(from 0 'anl 'anr)) anr)))))

		# --A name that the lowering has for itself changes nothing of it
		(theorem F blq_readyZero ((N S D V K Y E W class)) "blq_ready N S D V K Y E -> blq_ready N S D V (yb_set K (natv sx_Z) W) Y E"
			(named '(iand (iand (Lsyl (!! blq_keepsZero y1 w1) (iand anll (La1i natv_Z))) anlr) anr)))

		# --The term, by another that it is equal to
		(theorem F blq_termC ((Rr En H R T U G J class)) (str "T = U -> (" (shows "H" "R" "(pr T G)" "J") " <-> " (shows "H" "R" "(pr U G)" "J") ")") (proof (by congr)))
	))
