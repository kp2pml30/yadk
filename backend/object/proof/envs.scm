# The environment of the output while it does 1 step of the program
(define-library (backend object proof envs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof names) F) backend/object/proof/names:)
		(prefix (only (backend object proof run) F) backend/object/proof/run:)
		(prefix (only (logic word lia) F) logic/word/lia:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/envs"))
		(import-unit F backend/object/proof/names:F)
		(import-unit F backend/object/proof/run:F)
		(import-unit F logic/word/lia:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))

		# --Values. A type is given by its tag and the set of the rest
		(theorem F obl_pairNe ((A B C D X Y class) (ha #"xSet A") (hb #"xSet B") (hc #"xSet C") (hd #"xSet D") (hx #"xSet X") (hy #"xSet Y") (h #"~ A = C"))
			#"~ pr (pr A B) X = pr (pr C D) Y"
			'(mt (Lsyl anl (xInjD ha hb hc hd (Lsyl anl (xInjD (xSetP ha hb) hx (xSetP hc hd) hy Lid)))) h))
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		# the 4 forms of obl_val, each with its names, tag, the sets of the rest of the type and of the content, and the equation
		(define forms `(((n z) 0 ,V ,V anl) ((t b v) 1 ,from-set ,V anrl) ((o v) 2 ,(num 0) ,(pS (num 1) V) anrl) ((t b v) 2 ,(num 0) ,(pS (num 0) V V) anrl)))
		# the word V is the one asked for, with P and the equation of the value
		(define (word-is t p) (put-names '() `((w ,V)) (λ (lf eq) (lf `(and ,t (= W (pr (yb_bv (u40)) w))) `(iand ,p anrr)))))
		# TAG, TY and X are of the value of the program; HERE is a list of (FORM . PROOF), the other forms are none of it
		(define (by-form tag ty x here)
			(let ((ps (zip (λ (f i)
							(let ((p (assv i here)))
								(foldr (λ (n p) `(!! eex ,n ,p))
									(if p (cdr p)
										`(sylc absurd (La1i (obl_pairNe ,(num tag) ,ty ,(num (list-ref f 1)) ,(list-ref f 2) ,x ,(list-ref f 3) ,(ne tag (list-ref f 1)))) ,(list-ref f 4)))
									(car f))))
						forms (iota 0 1 4))))
				(fold (λ (l r) (list 'eor l r)) (car ps) (cdr ps))))
		(theorem F pub obl_valWord ((L A N X W class) (hN #"xSet N") (hX #"xSet X")) #"obl_val L A (pr (yb_bv N) X) W -> W = pr (yb_bv N) X"
			(by-form 0 'hN 'hX '((0 . (mEqTrd anr (opsSym anl))))))
		(define any-ty (pS (num 2) (num 0)))
		# object or code: the content X is of the tag K, the other of the 2 forms has the tag K2
		(define (not-this k rest k2 rest2)
			`(sylc absurd (La1i (mt (Lsyl anl (xInjD ,(num k) ,rest ,(num k2) ,rest2 (Lsyl anr (xInjD ,any-ty ,(pS (num k) rest) ,any-ty ,(pS (num k2) rest2) Lid)))) ,(ne k k2))) anrl))
		(theorem F pub obl_valObj ((L A O W class) (bound w set) (hO #"xSet O"))
			#"obl_val L A (pr yo_any (yo_ofObj O)) W -> E. w (obl_entry A O w /\ W = pr (yb_bv u40) w)"
			(by-form 2 (num 0) (pS (num 1) 'hO)
				`((2 . ,(word-is '(obl_entry A O w)
						`(mpbird ,(congr 'congr_obl_entry same `(Lsyl anr (xInjD ,(num 1) hO ,(num 1) ,V (Lsyl anr (xInjD ,any-ty ,(pS (num 1) 'hO) ,any-ty ,(pS (num 1) V) anrl)))) same) anl)))
					(3 . ,(not-this 1 'hO 0 (pS V V))))))
		(theorem F pub obl_valOfCode ((L A S B W class) (bound w set) (hS #"xSet S") (hB #"xSet B"))
			#"obl_val L A (pr yo_any (yo_ofCode S B)) W -> E. w (obl_entry L (pr S B) w /\ W = pr (yb_bv u40) w)"
			(by-form 2 (num 0) (pS (num 0) 'hS 'hB)
				`((2 . ,(not-this 0 (pS 'hS 'hB) 1 V))
					(3 . ,(word-is '(obl_entry L (pr S B) w)
						`(mpbird
							,(congr 'congr_obl_entry same `(Lsyl anr (xInjD ,(num 0) ,(pS 'hS 'hB) ,(num 0) ,(pS V V)
								(Lsyl anr (xInjD ,any-ty ,(pS (num 0) 'hS 'hB) ,any-ty ,(pS (num 0) V V) anrl)))) same)
							anl))))))
		(theorem F pub obl_valCode ((L A S B W class) (bound s w set) (hS #"xSet S") (hB #"xSet B"))
			#"obl_val L A (pr (yb_code S) B) W -> E. s E. w (((sx_isList__OTy s /\ obl_entry L (pr S B) w) /\ S = sxd_from1 (yod_ty s)) /\ W = pr (yb_code (sxd_from1 (sxd_ty (obl_sig s)))) w)"
			(let ((inj `(xInjD ,(pS (num 1) 'hS) hB ,(pS (num 1) from-set) ,V anrl)))
				(by-form 1 'hS 'hB
					`((1 . ,(put-names '() `((s ,V) (w ,V)) (λ (lf eq)
						(lf '(and (and (and (sx_isList__OTy s) (obl_entry L (pr S B) w)) (= S (sxd_from1 (yod_ty s)))) (= W (pr (yb_code (sxd_from1 (sxd_ty (obl_sig s)))) w)))
							`(iand (iand (iand (Lsyl anl anl) (mpbird ,(congr 'congr_obl_entry same `(Lsyl congr_pr (iand (Lsyl anr (xInjD ,(num 1) hS ,(num 1) ,from-set ,(fst inj))) ,(snd inj))) same) (Lsyl anr anl)))
								(Lsyl anr (xInjD ,(num 1) hS ,(num 1) ,from-set ,(fst inj)))) anrr)))))))))
		(theorem F obl_anyForm ((L A X W class) (bound w set) (hX #"xSet X")) #"obl_val L A (pr yo_any X) W -> E. w (yb_bits u40 w /\ W = pr (yb_bv u40) w)"
			(let ((it (word-is '(yb_bits (u40) w) '(Lsyl anl anl)))) (by-form 2 (num 0) 'hX `((2 . ,it) (3 . ,it)))))
		(theorem F pub obl_valAny ((L A X W class) (bound w set) (hX #"xSet X"))
			#"obl_val L A (pr yo_any X) W -> E. w ((yb_bits u40 w /\ obl_val L A (pr yo_any X) (pr (yb_bv u40) w)) /\ W = pr (yb_bv u40) w)"
			`(Lmpd (obl_anyForm hX) (!! eximd w (exp (iand (iand anrl (mpbid ,(congr 'congr_obl_val same same same 'anrr) anl)) anrr)))))

		# --The names of the output's own
		(theorem F obl_msInjC ((A B class) (hA #"xSet A") (hB #"xSet B")) #"ms A = ms B -> A = B"
			(of-names '((a hA) (b hB)) '(imp (= (ms a) (ms b)) (= a b)) '(bi1i obl_msInj)))
		(theorem F obl_msNeC ((A class) (hA #"xSet A")) #"~ ms A = mz" (of-names '((a hA)) '(not (= (ms a) (mz))) 'obl_msNe))
		(theorem F obl_one () #"T. -> ms mz = u1" (proof (by lia)))
		(theorem F obl_two () #"T. -> ms u1 = u2" (proof (by lia)))
		(theorem F obl_ne1 ((x set)) #"~ u1 = ms (ms x)"
			`(mt (Lsyl (obl_msInjC ,(num 0) obl_msSet) (mEqTrd (La1i (ax_mp tru obl_one)) Lid)) (mt Teqcom obl_msNe)))
		(theorem F obl_ne2 ((x set)) #"~ x = mz -> ~ u2 = ms (ms x)"
			`(mtd Lid (La1i (Lsyl Teqcom (Lsyl (obl_msInjC ,(num 0) ,V) (mEqTrd (La1i (ax_mp tru obl_one))
				(Lsyl (obl_msInjC ,(num 1) obl_msSet) (mEqTrd (La1i (ax_mp tru obl_two)) Lid))))))))
		(theorem F obl_ownTmp ((G class)) #"T. -> obl_own G mz" '(!! iald x @ !! iald v @ La1i (La1i (obl_msNeC obl_msSet))))

		# --The environment
		(def F obl_env ((L A G T P Q class)) wff
			#"(abp_ybEnv T /\ obl_names L A G T) /\ (yb_at T u1 (yb_bv u40) P /\ yb_at T u2 (yb_bv u40) Q)")
		(define F (congr-lemmas F '((obl_env 6 #t))))
		(define word (pS (num 0) (num 64)))
		# the entry of Y, a name that is not the one set by EQ to a value of the set VAL
		(define (keep set-x val y eq hp ne at) `(mpbird ,(mps `(obl_setThere ,set-x ,val ,(num y) (xSetP ,word ,hp)) eq ne) ,at))
		(theorem F pub obl_envTmp ((L A G P Q U X class) (t t2 set) (hU #"xSet U") (hX #"xSet X") (hP #"xSet P") (hQ #"xSet Q"))
			#"obl_env L A G t P Q -> t2 = yb_set t mz (pr U X) /\ pNat X -> obl_env L A G t2 P Q /\ yb_at t2 mz U X"
			(let ((val '(xSetP hU hX)))
				`(exp (iand
					(iand
						(iand ,(mps `(obl_setEnv ,(num 0) hU hX) 'anrl 'anrr '(Lsyl anl anll))
							(mpbird ,(congr 'congr_obl_names same same same 'anrl)
								(Lsyl (obl_namesTmp ,(num 0) ,val) (iand (Lsyl anr anll) (La1i (ax_mp tru obl_ownTmp))))))
						(iand ,(keep (num 0) val 1 'anrl 'hP `(La1i ,(ne 1 0)) '(Lsyl anl anlr)) ,(keep (num 0) val 2 'anrl 'hQ `(La1i ,(ne 2 0)) '(Lsyl anr anlr))))
					(Lsyl (obl_setHere ,(num 0) ,val) anrl)))))
		(theorem F pub obl_envSet ((L A G P Q V U Y class) (t t2 x set) (hV #"xSet V") (hU #"xSet U") (hY #"xSet Y") (hP #"xSet P") (hQ #"xSet Q"))
			#"obl_env L A G t P Q /\ ~ x = mz -> t2 = yb_set t (ms (ms x)) (pr U Y) /\ (pNat Y /\ obl_val L A V (pr U Y)) -> obl_env L A (yb_set G x V) t2 P Q"
			(let ((val '(xSetP hU hY)) (env (λ (p) `(Lsyl ,p anll))))
				`(exp (iand
					(iand ,(mps '(obl_setEnv obl_ms2Set hU hY) 'anrl '(Lsyl anl anrr) (env '(Lsyl anl anl)))
						(mpbird ,(congr 'congr_obl_names same same same 'anrl)
							(Lsyl (obl_namesSet ,V hV ,val) (iand ,(env '(Lsyl anr anl)) (Lsyl anr anrr)))))
					(iand ,(keep 'obl_ms2Set val 1 'anrl 'hP '(La1i obl_ne1) (env '(Lsyl anl anr)))
						,(keep 'obl_ms2Set val 2 'anrl 'hQ '(Lsyl obl_ne2 anlr) (env '(Lsyl anr anr))))))))

		# --Operands: a name of the program has a value in the output, of the form that FORM gives
		(define (operand names form set)
			`(exp (Lmpd ,(mps `(!! obl_namesAt v ,V ,set) '(Lsyl anr (Lsyl anl anl)) 'anr) (!! opsElim v (exp
				(Lmpd (Lsyl ,form anrl) ,(foldr (λ (x p) `(!! eximd ,x ,p))
					`(exp (iand anrl (sylc xElL (Lsyl xEq2 anrr) (Lsyl anrr anl)))) names)))))))
		(theorem F pub obl_envWord ((L A G P Q N X class) (t a set) (hN #"xSet N") (hX #"xSet X"))
			#"obl_env L A G t P Q -> yb_at G a (yb_bv N) X -> yb_at t (ms (ms a)) (yb_bv N) X"
			`(exp (Lmpd ,(mps `(!! obl_namesAt v ,V (xSetP ,(pS (num 0) 'hN) hX)) '(Lsyl anr (Lsyl anl anl)) 'anr) (!! opsElim v (exp
				(sylc xElL (Lsyl xEq2 (Lsyl (obl_valWord hN hX) anrl)) anrr))))))
		(theorem F pub obl_envObj ((L A G P Q O class) (t a set) (bound w set) (hO #"xSet O"))
			#"obl_env L A G t P Q -> yb_at G a yo_any (yo_ofObj O) -> E. w (obl_entry A O w /\ yb_at t (ms (ms a)) (yb_bv u40) w)"
			(operand '(w) '(!! obl_valObj w hO) `(xSetP ,any-ty ,(pS (num 1) 'hO))))
		(theorem F pub obl_envAny ((L A G P Q X class) (t a set) (bound w set) (hX #"xSet X"))
			#"obl_env L A G t P Q -> yb_at G a yo_any X -> E. w ((yb_bits u40 w /\ obl_val L A (pr yo_any X) (pr (yb_bv u40) w)) /\ yb_at t (ms (ms a)) (yb_bv u40) w)"
			(operand '(w) '(!! obl_valAny w hX) `(xSetP ,any-ty hX)))
		(theorem F pub obl_envOfCode ((L A G P Q S B class) (t a set) (bound w set) (hS #"xSet S") (hB #"xSet B"))
			#"obl_env L A G t P Q -> yb_at G a yo_any (yo_ofCode S B) -> E. w (obl_entry L (pr S B) w /\ yb_at t (ms (ms a)) (yb_bv u40) w)"
			(operand '(w) '(!! obl_valOfCode w hS hB) `(xSetP ,any-ty ,(pS (num 0) 'hS 'hB))))
		(theorem F pub obl_envCode ((L A G P Q S B class) (t a set) (bound s w set) (hS #"xSet S") (hB #"xSet B"))
			#"obl_env L A G t P Q -> yb_at G a (yb_code S) B -> E. s E. w (((sx_isList__OTy s /\ obl_entry L (pr S B) w) /\ S = sxd_from1 (yod_ty s)) /\ yb_at t (ms (ms a)) (yb_code (sxd_from1 (sxd_ty (obl_sig s)))) w)"
			(operand '(s w) '(!! obl_valCode s w hS hB) `(xSetP ,(pS (num 1) 'hS) hB)))))
