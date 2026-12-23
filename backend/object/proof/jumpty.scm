# The types of the arguments of a jump
(define-library (backend object proof jumpty)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof jump) F) backend/object/proof/jump:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/jumpty"))
		(import-unit F backend/object/proof/jump:F)
		(define V 'xSetS)
		(define VV (pS V V))
		(define word (pS (num 0) (num 64)))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		(theorem F pub obl_sigFront ((S class))
			#"sx_isList__OTy S -> sxd_from1 (sxd_ty (obl_sig S)) = obl_front (yb_bv u40) (yb_bv u40) (sxd_ty (ol_types S))"
			(let* ((low '(Lsyl sx_isList__BTyMem (Lsyl ol_typesTy sx_isList__OTyInst)))
					(front (λ (ty rest) `(mEqTrd (sylc sxd_tyCons (La1i obl_isTy64) ,ty) (sylc sxd_consEq (La1i obl_ty64) ,rest)))))
				`(Lsyl sxd_from1Eq ,(front `(sylc sx_isList__BTy_Cons (La1i obl_isTy64) ,low) (front low same)))))

		(theorem F obl_typesC ((E I T I2 T2 class) (bound x set)) #"I = I2 /\ T = T2 -> (E. x yb_at E I T x <-> E. x yb_at E I2 T2 x)"
			`(!! exeqd x (Lsyl congr_yb_at (iand ,same (iand anl (iand anr ,same))))))
		(theorem F obl_typesAt((E class) (i t set) (bound x set)) #"pr i t e. yb_types E <-> E. x yb_at E i t x"
			`(ibii
				(Lsyl (!! eex i1 @ !! eex t1 @ mpbid (Lsyl (!! obl_typesC x) anl) anr) (!! xRelE i1 t1 ,V ,V))
				(Lsyl (!! xRelI i1 t1 ,V ,V) @ !! xPut i1 ,V @ !! xPut t1 ,V @ iand (iand anlr anr)
					(mpbird (Lsyl (!! obl_typesC x) (iand anlr anr)) anll))))
		(theorem F obl_typedAt ((G M D class) (bound j t a k set))
			#"yb_types (yb_args G (sxd_from1 M)) = sxd_from1 D -> (pr j t e. D <-> E. a E. k (pr j k e. M /\ pr k (pr t a) e. G))"
			`(!! opsUse i (La1i obl_msSet) @ bitrd (bicomd (Lsyl obl_fromUp anr)) @ bitrd (bicomd (Lsyl obl_elR anl)) @
				bitrd (La1i (!! obl_typesAt a)) @ !! exeqd a @ bitrd (La1i (!! obl_argsAt k ,V ,VV)) @ !! exeqd k @ aneq1d (Lsyl obl_fromUp anr)))

		# The value of a name in the output has the lowered type of that in the program
		(theorem F obl_out ((L A G N class) (bound k t a u y set))
			#"obl_names L A G N /\ pr k (pr t a) e. G -> E. u E. y (obl_low t u /\ pr (ms (ms k)) (pr u y) e. N)"
			`(!! opsUse v (La1i ,VV) @ Lmpd (Lmpd (sylc xElL (Lsyl xEq2 (opsSym anr)) (Lsyl anr anl)) (Lsyl (!! eal v) (Lsyl (!! eal k) anll))) @ !! opsElim w @ exp @
				Lmpd (Lsyl (!! obl_valPair t1 x1 u y) anrl) @ !! opsElim t1 @ !! opsElim x1 @ !! eximd u @ !! eximd y @ exp @ iand
					(mpbid (Lsyl congr_obl_low (iand (Lsyl anl (xInjD ,V ,V ,V ,V (mEqTrd (opsSym (Lsyl anl anrl)) (Lsyl anr anll)))) ,same)) anrr)
					(sylc xElL (Lsyl xEq2 (Lsyl anr anrl)) (Lsyl anrr anl))))

		(theorem F obl_hasArg ((L A G N M class) (bound j k t a u y set))
			#"obl_names L A G N /\ (yb_argsOk G (sxd_from1 M) /\ pr j k e. M) -> E. t E. a E. u E. y ((obl_low t u /\ pr (ms (ms k)) (pr u y) e. N) /\ pr k (pr t a) e. G)"
			`(!! opsUse i (La1i obl_msSet) @ Lmpd ,(mps '(!! obl_okHas i k v) (pth 'anl 'anr 'anl) '(mpbird (Lsyl obl_fromUp anr) (Lsyl anrr anl))) @ !! opsElim v @ exp @
				Lmpd (Lmpd anr (Lsyl (!! eal v) (Lsyl (!! eal k) ,(pth 'anl 'anl 'anl)))) @ !! opsElim w @ exp @
				Lmpd (Lsyl (!! obl_valPair t a u y) anrl) @ !! eximd t @ !! eximd a @ !! eximd u @ !! eximd y @ exp @ iand
					(iand anrr (sylc xElL (Lsyl xEq2 (Lsyl anr anrl)) (Lsyl anrr anl))) (sylc xElL (Lsyl xEq2 (Lsyl anl anrl)) (Lsyl anr anll))))

		(define given
			(string-append "((obl_names L A G N /\\ obl_up M M2) /\\ (yb_argsOk G (sxd_from1 M) /\\ abp_ybMap N)) /\\ "
				"((yb_at N p (yb_bv u40) a1 /\\ yb_at N q (yb_bv u40) a2) /\\ (obl_lows D Z /\\ yb_types (yb_args G (sxd_from1 M)) = sxd_from1 D))"))
		# parts of what is given, at H
		(define (names-of-g h) (pth h 'anl 'anl 'anl))
		(define (up-of h) (pth h 'anl 'anl 'anr))
		(define (ok-of h) (pth h 'anl 'anr 'anl))
		(define (map-of h) (pth h 'anl 'anr 'anr))
		(define (at-p h) (pth h 'anr 'anl 'anl))
		(define (at-q h) (pth h 'anr 'anl 'anr))
		(define (lows-of h) (pth h 'anr 'anr 'anl))
		(define (types-of h) (pth h 'anr 'anr 'anr))
		(define (out k) (if (= k 0) 'Lid (up k)))
		# 2 values of 1 name of the output: the types T and W are equal
		(define (one-type map p q) `(Lsyl anl (xInjD ,V ,V ,V ,V ,(mps `(abpD_mapAt ,V ,VV ,VV) map p q))))
		(define (one-word map p q) `(Lsyl anl (xInjD ,V ,V ,word ,V ,(mps `(abpD_mapAt ,V ,VV ,(pS word V)) map p q))))
		(define to-name (λ (eq p) `(sylc xElL (Lsyl xEq1 ,eq) ,p)))
		(theorem F obl_typesTo ((L A G N M M2 D Z class) (p q a1 a2 set) (bound i w set))
			(string-append "(" given ") /\\ pr i w e. yb_types (yb_args N (obl_front p q M2)) -> pr i w e. obl_front (yb_bv u40) (yb_bv u40) Z")
			(let ((own (λ (side at)
						`(exp @ Lsyl (!! obl_frontI j) @ orld @ ,side @ iand anrl
							,(one-word (map-of (pth (up 3) 'anl)) '(Lsyl anrr anl) (to-name '(opsSym anrr) (at (pth (up 3) 'anl))))))))
				`(Lmpd (Lsyl (bi1i (!! obl_typesAt x)) anr) @ !! opsElim x @ exp @
					Lmpd (Lsyl (bi1i (!! obl_argsAt z ,V ,VV)) anr) @ !! opsElim z @ exp @
					Lmpd (Lsyl (bi1i (!! obl_frontAt j)) anrl) @ eord (eord ,(own 'orld at-p) ,(own 'orrd at-q)) @ !! opsElim j @ exp @
					Lmpd (mpbid (Lsyl (!! eal z) (Lsyl (!! eal j) ,(up-of (pth (up 3) 'anl)))) anrr) @ !! opsElim k @ exp @
					Lmpd (Lsyl (!! obl_hasArg j k t a u y) (iand ,(names-of-g (pth (up 4) 'anl)) (iand ,(ok-of (pth (up 4) 'anl)) anrl))) @
					!! opsElim t @ !! opsElim a @ !! opsElim u @ !! opsElim y @ exp @
					Lmpd (Lmpd (mpbird (Lsyl (!! obl_typedAt j t a k) ,(types-of (pth (up 5) 'anl))) (Lsyl (!! iex a) (Lsyl (!! iex k) (iand (Lsyl anrl anl) anrr))))
						(Lsyl (!! eal t) (Lsyl (!! eal j) ,(fst (lows-of (pth (up 5) 'anl)))))) @ !! opsElim u2 @ exp @
					Lsyl (!! obl_frontI j) @ orrd @ Lsyl (!! iex j) @ iand (Lsyl anl ,(at 6 3)) @
						sylc xElL (Lsyl xEq2 (opsSym (mEqTrd
							,(one-type (map-of (pth (up 6) 'anl)) (snd (at 6 2)) (to-name `(opsSym ,(snd (at 6 4))) '(Lsyl anlr (Lsyl anr anl))))
							(Lsyl obl_lowFun (iand (Lsyl anl (Lsyl anl (Lsyl anr anl))) anrl))))) anrr)))
		(theorem F obl_typesI ((E T class) (i w x z set)) #"pr i z e. T /\ pr z (pr w x) e. E -> pr i w e. yb_types (yb_args E T)"
			`(Lsyl (bi2i (!! obl_typesAt x1)) ,(put-names '() `((x1 ,V)) (λ (lf eq)
				(lf '(yb_at (yb_args E T) i w x1) `(Lsyl (bi2i (!! obl_argsAt z1 ,V ,VV)) ,(put-names '() `((z1 ,V)) (λ (lf eq)
					(lf '(and (wcel (pr i z1) T) (wcel (pr z1 (pr w x)) E)) 'Lid)))))))))
		(theorem F obl_typesFrom ((L A G N M M2 D Z class) (p q a1 a2 set) (bound i w set))
			(string-append "(" given ") /\\ pr i w e. obl_front (yb_bv u40) (yb_bv u40) Z -> pr i w e. yb_types (yb_args N (obl_front p q M2))")
			(let ((own (λ (side at)
						`(exp @ Lsyl obl_typesI @ iand (Lsyl (!! obl_frontI j) @ orld @ ,side @ iand anrl ,same)
							(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anrr))) ,(at (pth (up 1) 'anl)))))))
				`(Lmpd (Lsyl (bi1i (!! obl_frontAt j)) anr) @ eord (eord ,(own 'orld at-p) ,(own 'orrd at-q)) @ !! opsElim j @ exp @
					Lmpd (Lmpd anrr (Lsyl (!! eal w) (Lsyl (!! eal j) ,(snd (lows-of (pth (up 1) 'anl)))))) @ !! opsElim t @ exp @
					Lmpd (mpbid (Lsyl (!! obl_typedAt j t a k) ,(types-of (pth (up 2) 'anl))) anrr) @ !! opsElim a @ !! opsElim k @ exp @
					Lmpd (Lsyl (!! obl_out k t a u y) (iand ,(names-of-g (pth (up 3) 'anl)) anrr)) @ !! opsElim u @ !! opsElim y @ exp @
					!! opsUse z (La1i obl_ms2Set) @ Lsyl obl_typesI @ iand
						(Lsyl (!! obl_frontI j) @ orrd @ Lsyl (!! iex j) @ iand ,(fst (at 5 1))
							(mpbird (Lsyl (!! eal z) (Lsyl (!! eal j) ,(up-of (pth (up 5) 'anl)))) (Lsyl (!! iex k) (iand ,(fst (at 5 3)) anr))))
						(sylc xElL (sylc xPairEq (opsSym anr) (Lsyl xEq1 (Lsyl obl_lowFun (iand ,(fst (at 5 4)) ,(fst (at 5 2)))))) ,(snd (at 5 4))))))
		(theorem F obl_argsTypes1 ((L A G N M M2 D Z class) (p q a1 a2 set))
			(string-append given " -> yb_types (yb_args N (obl_front p q M2)) = obl_front (yb_bv u40) (yb_bv u40) Z")
			(named '(Lsyl (!! obl_relEq a b c d) (!! iald i @ !! iald w @ ibid (exp (!! obl_typesTo i w)) (exp (!! obl_typesFrom i w))))))
		(define F (congr-lemmas F '((sxd_cons 2 #f) (obl_front 3 #f))))
		(theorem F obl_argsTypes2((L A G N M M2 D Z P Q X Y class) (hP #"xSet P") (hQ #"xSet Q") (hX #"xSet X") (hY #"xSet Y"))
			#"((obl_names L A G N /\ obl_up M M2) /\ (yb_argsOk G (sxd_from1 M) /\ abp_ybMap N)) /\ ((yb_at N P (yb_bv u40) X /\ yb_at N Q (yb_bv u40) Y) /\ (obl_lows D Z /\ yb_types (yb_args G (sxd_from1 M)) = sxd_from1 D)) -> yb_types (yb_args N (obl_front P Q M2)) = obl_front (yb_bv u40) (yb_bv u40) Z"
			(of-names '((p hP) (q hQ) (a1 hX) (a2 hY))
				'(imp (and (and (and (obl_names L A G N) (obl_up M M2)) (and (yb_argsOk G (sxd_from1 M)) (abp_ybMap N)))
						(and (and (yb_at N p (yb_bv u40) a1) (yb_at N q (yb_bv u40) a2)) (and (obl_lows D Z) (= (yb_types (yb_args G (sxd_from1 M))) (sxd_from1 D)))))
					(= (yb_types (yb_args N (obl_front p q M2))) (obl_front (yb_bv u40) (yb_bv u40) Z))) 'obl_argsTypes1))
		(theorem F pub obl_argsTypes ((L A G N M M2 P Q S X Y class) (hP #"xSet P") (hQ #"xSet Q") (hX #"xSet X") (hY #"xSet Y"))
			#"((obl_names L A G N /\ obl_up M M2) /\ (yb_argsOk G (sxd_from1 M) /\ abp_ybMap N)) /\ ((yb_at N P (yb_bv u40) X /\ yb_at N Q (yb_bv u40) Y) /\ (sx_isList__OTy S /\ yb_types (yb_args G (sxd_from1 M)) = sxd_from1 (yod_ty S))) -> yb_types (yb_args N (obl_front P Q M2)) = sxd_from1 (sxd_ty (obl_sig S))"
			'(mEqTrd (Lsyl (obl_argsTypes2 hP hQ hX hY) (iand anl (iand (Lsyl anl anr)
					(iand (Lsyl obl_typesLow (Lsyl sx_isList__OTyInst (Lsyl anl anrr))) (Lsyl anr anrr)))))
				(opsSym (Lsyl obl_sigFront (Lsyl anl (Lsyl anr anr))))))))
