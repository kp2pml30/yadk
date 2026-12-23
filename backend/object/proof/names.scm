# The environment of the program in that of the output
(define-library (backend object proof names)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof low) F) backend/object/proof/low:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/names"))
		(import-unit F backend/object/proof/low:F)
		(define V 'xSetS)

		(def F obl_entry ((M K W class)) wff #"yb_bits u40 W /\ pr K W e. M")
		(define F (congr-lemmas F '((obl_entry 3 #t))))
		(def F obl_val ((L A V W class) (dummy n x s b o w set)) wff
			#"((E. n E. x (V = pr (yb_bv n) x /\ W = pr (yb_bv n) x) \/ E. s E. b E. w ((sx_isList__OTy s /\ obl_entry L (pr (sxd_from1 (yod_ty s)) b) w) /\ (V = pr (yb_code (sxd_from1 (yod_ty s))) b /\ W = pr (yb_code (sxd_from1 (sxd_ty (obl_sig s)))) w))) \/ E. o E. w (obl_entry A o w /\ (V = pr yo_any (yo_ofObj o) /\ W = pr (yb_bv u40) w))) \/ E. s E. b E. w (obl_entry L (pr s b) w /\ (V = pr yo_any (yo_ofCode s b) /\ W = pr (yb_bv u40) w))")

		# the types of 2 pairs that are equal to those of a form of obl_val, whose sets are given
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		(define (types-by p q t x u y low)
			`(mpbird (Lsyl congr_obl_low (iand ,(fst `(xInjD ,V ,V ,t ,x ,p)) ,(fst `(xInjD ,V ,V ,u ,y ,q)))) ,low))
		(define bv (pS (num 0) V))
		(define (code s) (pS (num 1) s))
		(define any-ty (pS (num 2) (num 0)))
		(define word (pS (num 0) (num 64)))
		(theorem F pub obl_valLow ((L A class) (t x u y set)) #"obl_val L A (pr t x) (pr u y) -> obl_low t u"
			`(eor (eor (eor
				(!! eex n (!! eex z ,(types-by 'anl 'anr bv V bv V `(La1i (obl_lowBvI ,V)))))
				(!! eex s (!! eex b (!! eex w ,(types-by 'anrl 'anrr (code from-set) V (code from-set) V '(Lsyl obl_lowCodeI anll))))))
				(!! eex o (!! eex w ,(types-by 'anrl 'anrr any-ty (pS (num 1) V) word V '(La1i obl_lowAnyI)))))
				(!! eex s (!! eex b (!! eex w ,(types-by 'anrl 'anrr any-ty (pS (num 0) V V) word V '(La1i obl_lowAnyI)))))))

		(def F obl_names ((L A G N class) (dummy x v w set)) wff
			#"A. x A. v (pr x v e. G -> E. w (obl_val L A v w /\ pr (ms (ms x)) w e. N))")
		(define F (congr-lemmas F '((obl_val 4 #t) (obl_names 4 #t))))
		(theorem F congr_ms ((A1 B1 class)) #"A1 = B1 -> ms A1 = ms B1" 'Tsuceq)
		(theorem F pub obl_namesAt((L A G N X V class) (bound w set) (hX #"xSet X") (hV #"xSet V"))
			#"obl_names L A G N -> pr X V e. G -> E. w (obl_val L A V w /\ pr (ms (ms X)) w e. N)"
			(of-names '((x hX) (v hV))
				'(imp (obl_names L A G N) (imp (wcel (pr x v) G) (ex w (and (obl_val L A v w) (wcel (pr (ms (ms x)) w) N)))))
				'(Lsyl (!! eal v) (!! eal x))))
		(theorem F pub obl_setAt ((G X U A W class) (hA #"xSet A") (hW #"xSet W"))
			#"pr A W e. yb_set G X U <-> (A = X /\ W = U) \/ (~ A = X /\ pr A W e. G)"
			'(ibii
				(Lsyl (!! eex a1 @ !! eex w1 @ mpbid (Lsyl abpD_setBC anl) anr) (!! xRelE a1 w1 hA hW))
				(Lsyl (!! xRelI a1 w1 hA hW) @ !! xPut a1 hA @ !! xPut w1 hW @
					iand (iand (Lsyl anr anl) anr) (mpbird (Lsyl abpD_setBC (iand (Lsyl anr anl) anr)) (Lsyl anl anl)))))
		(theorem F obl_ms2 ((x y set)) #"ms (ms x) = ms (ms y) -> x = y"
			'(ax_mp tru @ !! opsUse u (La1i obl_msSet) @ !! opsUse v (La1i obl_msSet) @ exp @ Lsyl (bi1i obl_msInj) @
				mEqTrd (opsSym anllr) (mEqTrd (Lsyl (bi1i obl_msInj) (mEqTrd (Lsyl Tsuceq anllr) (mEqTrd anr (Lsyl Tsuceq (opsSym anlr))))) anlr)))
		(theorem F obl_ms2Set ((x set)) #"xSet (ms (ms x))"
			'(ax_mp tru @ !! opsUse u (La1i obl_msSet) @ mpbid (!! exeqd z (Teqeqd (La1i mEqId) (Lsyl Tsuceq anr))) (La1i obl_msSet)))
		# a name of the program, with its value: Z is what the rest needs of the name in the output
		(define (keep names not-it)
			`(Lmpd (Lmpd ,(snd 'anr) (Lsyl (!! eal z) (Lsyl (!! eal y) ,names)))
				(!! eximd w1 (anim2d (exp (mpbird (La1i (obl_setAt obl_ms2Set ,V)) (orrd (iand (Lsyl ,not-it anl) anr))))))))
		(theorem F obl_names1 ((L A G N class) (x v w set))
			#"obl_names L A G N /\ obl_val L A v w -> obl_names L A (yb_set G x v) (yb_set N (ms (ms x)) w)"
			`(!! iald y @ !! iald z @ exp @ Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) anr) (eord
				(exp ,(put-names '() `((w1 ,V)) (λ (lf eq)
					(lf '(and (obl_val L A z w1) (wcel (pr (ms (ms y)) w1) (yb_set N (ms (ms x)) w)))
						`(iand (mpbird (Lsyl congr_obl_val (iand ,same (iand ,same (iand anrr ,same)))) (Lsyl anr (Lsyl anl anl)))
							(mpbird (La1i (obl_setAt obl_ms2Set ,V)) (orld (iand (Lsyl Tsuceq (Lsyl Tsuceq anrl)) ,same))))))))
				(exp ,(keep '(Lsyl anl (Lsyl anl anl)) '(mtd anrl (La1i obl_ms2)))))))
		(theorem F pub obl_namesSet ((L A G N X V W class) (hX #"xSet X") (hV #"xSet V") (hW #"xSet W"))
			#"obl_names L A G N /\ obl_val L A V W -> obl_names L A (yb_set G X V) (yb_set N (ms (ms X)) W)"
			(of-names '((x hX) (v hV) (w hW))
				'(imp (and (obl_names L A G N) (obl_val L A v w)) (obl_names L A (yb_set G x v) (yb_set N (ms (ms x)) w))) 'obl_names1))
		(def F obl_own ((G Y class) (dummy x v set)) wff #"A. x A. v (pr x v e. G -> ~ ms (ms x) = Y)")
		(theorem F pub obl_namesTmp ((L A G N Y W class) (hY #"xSet Y") (hW #"xSet W"))
			#"obl_names L A G N /\ obl_own G Y -> obl_names L A G (yb_set N Y W)"
			`(!! iald y @ !! iald z @ exp @ Lmpd (Lmpd anr (Lsyl (!! eal z) (Lsyl (!! eal y) anll)))
				(!! eximd w1 (anim2d (exp (mpbird (La1i (obl_setAt obl_ms2Set ,V))
					(orrd (iand (Lsyl (Lmpd anr (Lsyl (!! eal z) (Lsyl (!! eal y) anlr))) anl) anr))))))))))
