# A jump of the output is as good as that of the program: its arguments have values, and the types that the block takes
(define-library (backend object proof jump)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof args) F) backend/object/proof/args:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/jump"))
		(import-unit F backend/object/proof/args:F)
		(define V 'xSetS)

		# Maps stay maps
		(theorem F obl_mapAt ((M class) (bound i v u set)) #"abp_ybMap M -> pr i v e. M -> pr i u e. M -> v = u" '(Lsyl (!! eal u) (Lsyl (!! eal v) (!! eal i))))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (is-map p) `(!! iald i @ !! iald v @ !! iald u @ exp @ exp ,p))
		(theorem F obl_mapCons ((P M class)) #"abp_ybMap M -> abp_ybMap (sxd_cons P M)"
			(is-map `(Lmpd (Lsyl (bi1i (!! sxd_consAt j)) anlr) @ eord
				(exp @ mEqTrd anrr @ opsSym @ mpbid (Lsyl obl_consZero anrl) anlr)
				(!! opsElim j @ exp ,(mps '(!! obl_mapAt j v u) (pth 'anl 'anl 'anl) 'anrr '(mpbid (Lsyl obl_consUp anrl) anlr))))))
		(theorem F obl_mapFrom1 ((M class)) #"abp_ybMap M -> abp_ybMap (sxd_from1 M)"
			(is-map `(Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anlr) @
				!! opsElim j @ exp ,(mps '(!! obl_mapAt j v u) (pth 'anl 'anl 'anl) 'anrr '(mpbid (Lsyl obl_fromUp anrl) anlr)))))
		(theorem F obl_mapOf1 ((M class)) #"abp_ybMap (sxd_from1 M) -> abp_ybMap M"
			(is-map `(!! opsUse k (La1i obl_msSet) ,(mps '(!! obl_mapAt k v u) (pth 'anl 'anl 'anl) '(mpbird (Lsyl obl_fromUp anr) (Lsyl anr anll)) '(mpbird (Lsyl obl_fromUp anr) anlr)))))
		(theorem F obl_mapUp ((M M2 class)) #"abp_ybMap M /\ obl_up M M2 -> abp_ybMap M2"
			(let ((name-of (λ (y g p) `(mpbid (Lsyl (!! eal ,y) (Lsyl (!! eal i) ,(pth g 'anl 'anl 'anr))) ,p))))
				(is-map `(Lmpd ,(name-of 'v 'Lid 'anlr) @ !! opsElim x @ exp @ Lmpd ,(name-of 'u 'anl '(Lsyl anr anl)) @ !! opsElim z @ exp @
					mEqTrd (Lsyl anrr anl) @ mEqTrd (Lsyl Tsuceq (Lsyl Tsuceq ,(mps '(!! obl_mapAt i x z) (pth 'anl 'anl 'anl 'anl 'anl) '(Lsyl anrl anl) 'anrl))) (opsSym anrr)))))

		(theorem F obl_okHas ((G A class) (bound i x v set)) #"yb_argsOk G A -> pr i x e. A -> E. v pr x v e. G"
			(named '(Lsyl (!! eal x) (Lsyl (!! eal i) anl))))
		(theorem F obl_okMap ((G A class)) #"yb_argsOk G A -> abp_ybMap A"
			(named `(!! iald i @ !! iald v @ !! iald u @ Lsyl (!! eal u) (Lsyl (!! eal v) (Lsyl (!! eal i) anr)))))
		(theorem F obl_argsHave ((L A G N M P Q M2 V W class) (bound i y x set) (hV #"xSet V") (hW #"xSet W"))
			#"(((obl_names L A G N /\ obl_up M M2) /\ yb_argsOk G (sxd_from1 M)) /\ (pr P V e. N /\ pr Q W e. N)) /\ pr i y e. obl_front P Q M2 -> E. x pr y x e. N"
			(let ((own (λ (set val) `(exp @ !! xPut x ,set @ sylc xElL (sylc xPairEq (opsSym (Lsyl anrr anl)) (opsSym anr)) (Lsyl ,val (Lsyl anr (Lsyl anl (Lsyl anl anl)))))))
					(g (pth 'anl 'anl 'anl)))
				`(Lmpd (Lsyl (bi1i (!! obl_frontAt j)) anr) @ eord (eord ,(own 'hV 'anl) ,(own 'hW 'anr)) @ !! opsElim j @ exp @
					Lmpd (mpbid (Lsyl (!! eal y) (Lsyl (!! eal j) ,(pth 'anl 'anl 'anl 'anl 'anr))) anrr) @ !! opsElim z @ exp @
					!! opsUse k (La1i obl_msSet) @
					Lmpd ,(mps '(!! obl_okHas k z v) (pth g 'anl 'anl 'anr) '(mpbird (Lsyl obl_fromUp anr) (Lsyl anrl anl))) @ !! opsElim v @ exp @
					Lmpd (Lmpd anr (Lsyl (!! eal v) (Lsyl (!! eal z) ,(pth g 'anl 'anl 'anl 'anl 'anl)))) @ !! eximd x @ syl5 anr @ exp @
						sylc xElL (Lsyl xEq1 (opsSym ,(pth 'anl 'anl 'anl 'anr 'anr))) anr)))
		(theorem F pub obl_argsOk ((L A G N M P Q M2 V W class) (hV #"xSet V") (hW #"xSet W"))
			#"((obl_names L A G N /\ obl_up M M2) /\ yb_argsOk G (sxd_from1 M)) /\ (pr P V e. N /\ pr Q W e. N) -> yb_argsOk N (obl_front P Q M2)"
			`(iand (!! iald i @ !! iald x @ exp (!! obl_argsHave i x v hV hW))
				(!! iald i @ !! iald x @ !! iald y @ Lsyl (!! obl_mapAt i x y)
					(Lsyl obl_mapFrom1 (Lsyl obl_mapCons (Lsyl obl_mapCons (Lsyl obl_mapUp (iand (Lsyl obl_mapOf1 (Lsyl obl_okMap anlr)) (Lsyl anr anll)))))))))

		# The type of a value and of that for it in the output are a pair of obl_low
		(theorem F obl_valPair ((L A V W class) (bound t x u y set))
			#"obl_val L A V W -> E. t E. x E. u E. y ((V = pr t x /\ W = pr u y) /\ obl_low t u)"
			(let* ((from-set '(ax_mp sxd_trSet sxd_from1Set))
					(bv (pS (num 0) 'xSetS)) (word (pS (num 0) (num 64))) (any-ty (pS (num 2) (num 0))) (code (pS (num 1) from-set))
					(at (λ (t x u y v-is w-is low)
						(put-names '() `((t ,t) (x ,x) (u ,u) (y ,y)) (λ (lf eq)
							(lf `(and (and (= V (pr t x)) (= W (pr u y))) (obl_low t u)) `(iand (iand ,v-is ,w-is) ,low)))))))
				`(eor (eor (eor
					(!! eex n (!! eex z ,(at bv V bv V 'anl 'anr `(La1i (obl_lowBvI ,V)))))
					(!! eex s (!! eex b (!! eex w ,(at code V code V 'anrl 'anrr '(Lsyl obl_lowCodeI anll))))))
					(!! eex o (!! eex w ,(at any-ty (pS (num 1) V) word V 'anrl 'anrr '(La1i obl_lowAnyI)))))
					(!! eex s (!! eex b (!! eex w ,(at any-ty (pS (num 0) V V) word V 'anrl 'anrr '(La1i obl_lowAnyI))))))))))
