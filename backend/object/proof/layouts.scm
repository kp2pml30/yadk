# A layout of the output
(define-library (backend object proof layouts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof blocks) F) backend/object/proof/blocks:)
		(prefix (only (bootstrap sx-compiler decode nat lcase) F) bootstrap/sx-compiler/decode/nat/lcase:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/layouts"))
		(import-unit F backend/object/proof/blocks:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/lcase:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		(theorem F congr_list_len ((A1 B1 class)) #"A1 = B1 -> list_len A1 = list_len B1" 'list_lenEq)
		# The positions of the blocks are below their number, no position has 2, and there is a map of these to themselves
		(def F local obl_layOnly ((L class) (dummy b w set)) wff #"A. b A. w (pr b w e. L -> w = b)")
		(def F local obl_layHas ((L N class) (dummy b set)) wff #"A. b (pNat b /\ paLT b N -> pr b b e. L)")
		(theorem F obl_layIs ((L class) (bound b w set)) #"obl_layOnly L -> pr b w e. L -> w = b" '(Lsyl (!! eal w) (!! eal b)))
		(theorem F obl_layIn ((L N class) (bound b set)) #"obl_layHas L N -> pNat b /\ paLT b N -> pr b b e. L" '(!! eal b))
		(def F local obl_lay ((X class) (dummy i v w l set)) wff (string-append
			"(A. i A. v (pr i v e. sxd_prog X -> pNat i /\\ paLT i (natv (list_len X))) /\\ A. i A. v A. w (pr i v e. sxd_prog X -> pr i w e. sxd_prog X -> v = w)) /\\ "
			"E. l (obl_layOnly l /\\ obl_layHas l (natv (list_len X)))"))
		(define F (congr-lemmas F '((obl_layHas 2 #t) (obl_lay 1 #t))))
		(theorem F obl_layFirst ((I N M class)) #"pNat N -> I = mz /\ M = ms N -> paLT I M" (proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F obl_layNext ((I K N M class)) #"pNat N /\ pNat K -> (I = ms K /\ M = ms N) /\ paLT K N -> paLT I M" (proof (by lia :cert ((0 1) (2 1) (1 -1)))))
		(theorem F obl_layLess ((K N M class)) #"pNat N /\ pNat K -> paLT (ms K) M /\ M = ms N -> paLT K N" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F obl_laySame ((K N M class)) #"pNat N /\ pNat K -> ms K = M /\ M = ms N -> K = N" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F obl_layNone ((K M class)) #"pNat K -> M = mz -> ~ paLT K M" '(exp (mtbird (Lsyl ordLtCongR anr) (Lsyl ordZeroLeast anl))))
		(theorem F obl_layLast ((B N M class)) #"pNat B /\ pNat N -> paLT B M /\ M = ms N -> ~ B = N -> paLT B N"
			(let ((nats '(iand (Lsyl anr anll) (Lsyl anl anll))))
				`(exp (exp (Lmpd ,(mps 'ordSuccBound '(Lsyl anl anll) '(Lsyl anl anlr)) (eord
					(exp (sylc absurd anlr ,(mps 'obl_laySame `(Lsyl ,nats anl) '(iand anr (Lsyl anr (Lsyl anlr anl))))))
					(exp ,(mps 'obl_layLess `(Lsyl ,nats anl) '(iand anr (Lsyl anr (Lsyl anlr anl)))))))))))
		(theorem F obl_layBelow ((B N M class)) #"pNat B /\ pNat N -> paLT B N /\ paLT N M -> paLT B M" (proof (by lia :cert ((0 1) (1 1)))))

		(theorem F obl_blocksSized () #"sxx_allSized sxt_BBlock" '(!! ax_gen x (Lsyl sx_isBBlockSized (Lsyl sx_isBBlock_elE (Lsyl sx_elOf Lid)))))
		(theorem F obl_layFin ((y set) (bound n set)) #"pNat y -> finiteNat y" '(!! eex n @ mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl))
		(theorem F obl_lenNil () #"natv (list_len sx_Nil) = mz" '(mEqTr (ax_mp (ax_mp (ax_mp sx_isList_Nil (ax_mp obl_blocksSized sx_isListSized)) sxa_lenN) natvEq) natv_Z))
		(theorem F obl_lenNat ((L class)) #"sx_isList sxt_BBlock L -> pNat (natv (list_len L))" '(Lsyl natvNat (sylc list_lenTy Lid (La1i obl_blocksSized))))
		(theorem F obl_lenCons ((H L class)) #"sx_isBBlock H /\ sx_isList sxt_BBlock L -> natv (list_len (sx_Cons H L)) = ms (natv (list_len L))"
			`(mEqTrd (Lsyl natvEq ,(mps 'sxa_lenC '(Lsyl sx_indSet anl) '(Lsyl sx_indSet anr)
					'(sylc sx_isListSized (La1i obl_blocksSized) (sylc sx_isList_Cons (Lsyl sx_isBBlock_el anl) anr))))
				(Lsyl sxa_incV (sylc list_lenTy anr (La1i obl_blocksSized)))))
		(theorem F obl_layNil () #"obl_lay sx_Nil"
			(named `(ax_mp tru (iand
				(iand (!! iald i1 (!! iald v1 (exp (Lsyl xNone (iand (La1i sxd_progNil) anr)))))
					(!! iald i1 (!! iald v1 (!! iald w1 (exp (Lsyl xNone (iand (La1i sxd_progNil) anr)))))))
				(!! xPut l1 ,(num 0)(iand (!! iald b1 (!! iald w1 (exp (Lsyl xNone (iand anlr anr)))))
					(!! iald b1 (exp (sylc absurd ,(mps 'obl_layNone '(Lsyl anl anr) '(La1i obl_lenNil)) (Lsyl anr anr))))))))))
		(theorem F obl_layCons ((h l set)) #"(sx_isBBlock h /\ sx_isList sxt_BBlock l) /\ obl_lay l -> obl_lay (sx_Cons h l)"
			(let* ((len (λ (g) `(Lsyl obl_lenCons ,(pth g 'anl)))) (n-nat (λ (g) `(Lsyl obl_lenNat ,(pth g 'anl 'anr))))
					(prog (λ (g m) `(mpbid (Lsyl obl_elR (sylc sxd_progCons ,(pth g 'anl 'anl) ,(pth g 'anl 'anr))) ,m)))
					(below (λ (g) (pth g 'anr 'anl 'anl))) (only (λ (g) (pth g 'anr 'anl 'anr))))
				(named `(iand (iand
						(!! iald i1 (!! iald v1 (exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j1)) ,(prog (up 1) 'anr)) (eord
							(exp (iand (mpbird (Lsyl abp_natC anrl) (La1i pZeroNat)) ,(mps 'obl_layFirst (n-nat (up 2)) `(iand anrl ,(len (up 2))))))
							(!! opsElim j1 (exp (Lmpd (Lmpd anrr (Lsyl (!! eal v1) (Lsyl (!! eal j1) ,(below (up 2))))) (exp (iand
								(mpbird (Lsyl abp_natC (Lsyl anrl anl)) (Lsyl pSuccNat (Lsyl anl anr)))
								,(mps 'obl_layNext `(iand ,(n-nat (up 3)) (Lsyl anl anr)) `(iand (iand (Lsyl anrl anl) ,(len (up 3))) (Lsyl anr anr)))))))))))))
						(!! iald i1 (!! iald v1 (!! iald w1 (exp (exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j1)) ,(prog (up 2) 'anlr)) (eord
							(exp (mEqTrd anrr (opsSym (mpbid (Lsyl obl_consZero anrl) ,(prog (up 3) 'anlr)))))
							(!! opsElim j1 (exp (Lmpd (mpbid (Lsyl obl_consUp anrl) ,(prog (up 3) 'anlr)) (Lmpd anrr
								(Lsyl (!! eal w1) (Lsyl (!! eal v1) (Lsyl (!! eal j1) ,(only (up 3)))))))))))))))))
					(Lmpd ,(pth 'anr 'anr) (!! opsElim m1 (exp (!! xPut l1 (abp_setSet ,V (xSetP sxd_natvSet sxd_natvSet)) (iand
						(!! iald b1 (!! iald w1 (exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) (mpbid (Lsyl obl_elR anlr) anr)) (eord
							(exp (mEqTrd anrr (opsSym anrl)))
							(exp (Lmpd anrr (Lsyl (!! obl_layIs b1 w1) ,(fst (at 4 1))))))))))
						(!! iald b1 (exp (mpbird (Lsyl obl_elR anlr) (Lsyl (bi2i (obl_setAt ,V ,V)) (casesd
							(exp (orld (iand anr anr)))
							(exp (orrd (iand anr (Lmpd (iand ,(fst (at 4 3)) ,(mps 'obl_layLast `(iand ,(fst (at 4 3)) ,(n-nat (up 4))) `(iand ,(snd (at 4 3)) ,(len (up 4))) 'anr))
								(Lsyl (!! obl_layIn b1) ,(snd (at 4 1)))))))))))))))))))))
		(theorem F obl_layAll ((X class)) #"sx_isList sxt_BBlock X -> obl_lay X"
			'(Lsyl (!! sx_abE u v congr_obl_lay) (!! sx_isListInd h l
				(ax_mp obl_layNil (ax_mp sx_Nil_set (!! sx_abI u v congr_obl_lay)))
				(exp (exp (sylc (!! sx_abI u v congr_obl_lay) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
					(Lsyl obl_layCons (iand (iand (Lsyl sx_isBBlock_elE (Lsyl sx_elOf anll)) anlr) (Lsyl (!! sx_abE u v congr_obl_lay) (Lsyl sx_elOf anr))))))))))

		(theorem F obl_layLt ((A B M class)) #"A = B -> (paLT A M <-> paLT B M)" '(:steps (by congr)))
		(theorem F obl_layWord ((b l set) (bound w set)) #"pr b b e. l /\ word_below word_mod64 b -> E. w (pr b w e. l /\ word_below word_mod64 w)"
			`(!! xPut w ,V (iand (sylc xElL (Lsyl xEq2 (opsSym anr)) anll)
				(mpbird (aneqd (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) (Lsyl obl_layLt anr)) anlr))))
		(theorem F pub obl_hasLayout((X class) (bound l set)) #"sx_isList sxt_BBlock X /\ paLT (natv (list_len X)) word_mod64 -> E. l yb_layout (sxd_prog X) l"
			(let* ((lay (λ (d) `(Lsyl obl_layAll ,(pth (up d) 'anl))))
					(same (λ (d b w i) `(Lmpd ,(at d i) (Lsyl (!! obl_layIs ,b ,w) ,(fst (at d 1)))))) (b-is-c `(mEqTrd (opsSym ,(same 5 'b1 'w1 2)) ,(same 5 'c1 'w1 3))))
				(named `(Lmpd (Lsyl anr (Lsyl obl_layAll anl)) (!! eximd l (exp (iand (iand
					(!! iald b1 (!! iald d1 (exp (Lmpd (Lmpd anr (Lsyl (!! eal d1) (Lsyl (!! eal b1) ,(pth (lay 2) 'anl 'anl)))) (exp
						(Lsyl (!! obl_layWord w1) (iand (Lmpd anr (Lsyl (!! obl_layIn b1) ,(snd (at 3 1)))) (iand (Lsyl (!! obl_layFin n1)(Lsyl anl anr))
							,(mps 'obl_layBelow `(iand (Lsyl anl anr) (Lsyl obl_lenNat ,(pth (up 3) 'anl))) `(iand (Lsyl anr anr) ,(pth (up 3) 'anr)))))))))))
					(!! iald b1 (!! iald c1 (!! iald d1 (exp (exp (mEqTrd ,(same 3 'b1 'c1 2) (opsSym ,(same 3 'b1 'd1 3)))))))))
					(!! iald b1 (!! iald c1 (!! iald w1 (!! iald d1 (!! iald e1 (exp (exp (exp (exp (Lmpd (sylc xElL (Lsyl xEq1 (opsSym ,b-is-c)) anr) (Lmpd anlr
						(Lsyl (!! eal e1) (Lsyl (!! eal d1) (Lsyl (!! eal b1) ,(pth (lay 5) 'anl 'anr))))))))))))))))))))))
		))
