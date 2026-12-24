# A layout of the output whose words are from 1 to below C
(define-library (backend collector proof lowlay)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps)
		(prefix (only (backend object proof layouts) F) backend/object/proof/layouts:)
		(prefix (only (backend object proof simjump) F) backend/object/proof/simjump:)
		(prefix (only (model yair bottom low) F) model/yair/bottom/low:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/lowlay"))
		(import-unit F backend/object/proof/layouts:F)
		(import-unit F backend/object/proof/simjump:F)
		(import-unit F model/yair/bottom/low:F)
		(define suc '(obl_msSetC sxd_natvSet))

		# The numbers below N, each to the next one
		(def F local cgp_lay ((L N class) (dummy b w set)) wff
			#"A. b A. w (pr b w e. L -> w = ms b /\ (pNat b /\ paLT b N)) /\ A. b (pNat b /\ paLT b N -> pr b (ms b) e. L)")
		(theorem F cgp_layIs ((L N class) (bound b w set)) #"cgp_lay L N -> pr b w e. L -> w = ms b /\ (pNat b /\ paLT b N)" '(Lsyl (!! eal w) (Lsyl (!! eal b) anl)))
		(theorem F cgp_layIn ((L N class) (bound b set)) #"cgp_lay L N -> pNat b /\ paLT b N -> pr b (ms b) e. L" (named '(Lsyl (!! eal b) anr)))
		(def F local cgp_lays ((X class) (dummy l set)) wff "E. l cgp_lay l (natv (list_len X))")
		(define F (congr-lemmas F '((cgp_lays 1 #t))))
		(theorem F cgp_layLast ((B N M class)) #"pNat N -> B = N /\ M = ms N -> paLT B M" (proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F cgp_layMore ((B N M class)) #"pNat B /\ pNat N -> paLT B N /\ M = ms N -> paLT B M" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F cgp_layNil () "cgp_lays sx_Nil"
			(named `(ax_mp tru (!! xPut l1 ,(num 0) (iand
				(!! iald b1 (!! iald w1 (exp (Lsyl xNone (iand anlr anr)))))
				(!! iald b1 (exp (sylc absurd ,(mps 'obl_layNone '(Lsyl anl anr) '(La1i obl_lenNil)) (Lsyl anr anr)))))))))
		(theorem F cgp_layCons ((h l set)) #"(sx_isBBlock h /\ sx_isList sxt_BBlock l) /\ cgp_lays l -> cgp_lays (sx_Cons h l)"
			(let* ((len `(Lsyl obl_lenCons ,(pth (up 4) 'anl))) (n-nat `(Lsyl obl_lenNat ,(pth (up 4) 'anl 'anr))) (b-nat (fst (at 4 3)))
					(old `(Lmpd anrr (Lsyl (!! cgp_layIs b1 w1) ,(at 4 1)))))
				(named `(Lmpd anr (!! opsElim m1 (exp (!! xPut l1 (abp_setSet ,V (xSetP sxd_natvSet ,suc)) (iand
					(!! iald b1 (!! iald w1 (exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) (mpbid (Lsyl obl_elR anlr) anr)) (eord
						(exp (iand (mEqTrd anrr (opsSym (Lsyl Tsuceq anrl))) (iand (mpbird (Lsyl abp_natC anrl) ,n-nat) ,(mps 'cgp_layLast n-nat `(iand anrl ,len)))))
						(exp (iand ,(fst old) (iand ,(pth old 'anr 'anl)
							,(mps 'cgp_layMore `(iand ,(pth old 'anr 'anl) ,n-nat) `(iand ,(pth old 'anr 'anr) ,len))))))))))
					(!! iald b1 (exp (mpbird (Lsyl obl_elR anlr) (Lsyl (bi2i (obl_setAt ,V (obl_msSetC ,V))) (casesd
						(exp (orld (iand anr (Lsyl Tsuceq anr))))
						(exp (orrd (iand anr (Lmpd (iand ,b-nat ,(mps 'obl_layLast `(iand ,b-nat ,n-nat) `(iand ,(snd (at 4 3)) ,len) 'anr))
							(Lsyl (!! cgp_layIn b1) ,(at 4 1)))))))))))))))))))
		(theorem F cgp_layAll ((X class)) "sx_isList sxt_BBlock X -> cgp_lays X"
			'(Lsyl (!! sx_abE u v congr_cgp_lays) (!! sx_isListInd h l
				(ax_mp cgp_layNil (ax_mp sx_Nil_set (!! sx_abI u v congr_cgp_lays)))
				(exp (exp (sylc (!! sx_abI u v congr_cgp_lays) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
					(Lsyl cgp_layCons (iand (iand (Lsyl sx_isBBlock_elE (Lsyl sx_elOf anll)) anlr) (Lsyl (!! sx_abE u v congr_cgp_lays) (Lsyl sx_elOf anr))))))))))

		(theorem F cgp_layBelow ((W B N C class)) #"(pNat B /\ pNat N) /\ pNat C -> (W = ms B /\ paLT B N) /\ paLT N C -> paLT W C"
			(proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(theorem F cgp_layWord ((W B N C M class)) #"((pNat B /\ pNat N) /\ (pNat C /\ pNat M)) -> ((W = ms B /\ paLT B N) /\ paLT N C) /\ paLT C M -> paLT W M"
			(proof (by lia :cert ((0 1) (1 1) (2 1) (3 1)))))
		(theorem F cgp_sucNe ((W B class)) #"pNat B -> W = ms B -> ~ W = mz" (proof (by lia :cert (gt ((0 -1))))))
		(theorem F cgp_sucSame ((W B C class)) #"pNat B /\ pNat C -> W = ms B /\ W = ms C -> B = C" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F pub cgp_lowLayout ((X C class) (bound l set))
			#"sx_isList sxt_BBlock X /\ ((pNat C /\ paLT C word_mod64) /\ paLT (natv (list_len X)) C) -> E. l (yb_layout (sxd_prog X) l /\ yb_low C l)"
			(let* ((n-nat (λ (d) `(Lsyl obl_lenNat ,(pth (up d) 'anl)))) (c-nat (λ (d) (pth (up d) 'anr 'anl 'anl))) (few (λ (d) (pth (up d) 'anr 'anr)))
					# of a pair in the layout: the word, that the block is a number, that it is one of the program's
					(pair (λ (d i b w) `(Lmpd ,(at d i) (Lsyl (!! cgp_layIs ,b ,w) ,(at d 1)))))
					(prog (λ (d) `(Lsyl obl_layAll ,(pth (up d) 'anl)))))
				(named `(Lmpd (Lsyl cgp_layAll anl) (!! eximd l (exp (iand
					(iand (iand
						(!! iald b1 (!! iald d1 (exp ,(let ((known `(Lmpd anr (Lsyl (!! eal d1) (Lsyl (!! eal b1) ,(pth (prog 2) 'anl 'anl))))))
							`(!! xPut w1 (obl_msSetC ,V) (iand
								(sylc xElL (Lsyl xEq2 (opsSym anr)) (Lsyl (Lmpd ,known (Lsyl (!! cgp_layIn b1) ,(at 2 1))) anl))
								(iand (Lsyl (!! obl_layFin n1) (mpbird (Lsyl abp_natC anr) (Lsyl (Lsyl pSuccNat ,(fst known)) anl)))
									,(mps 'cgp_layWord `(iand (iand (Lsyl ,(fst known) anl) ,(n-nat 3)) (iand ,(c-nat 3) (La1i word_mod64Nat)))
										`(iand (iand (iand anr (Lsyl ,(snd known) anl)) ,(few 3)) ,(pth (up 3) 'anr 'anl 'anr))))))))))
						(!! iald b1 (!! iald c1 (!! iald d1 (exp (exp (mEqTrd ,(fst (pair 3 2 'b1 'c1)) (opsSym ,(fst (pair 3 3 'b1 'd1))))))))))
						(!! iald b1 (!! iald c1 (!! iald w1 (!! iald d1 (!! iald e1 (exp (exp (exp (exp
							,(let* ((b (pair 5 2 'b1 'w1)) (c (pair 5 3 'c1 'w1))
									(same-block (mps 'cgp_sucSame `(iand ,(pth b 'anr 'anl) ,(pth c 'anr 'anl)) `(iand ,(fst b) ,(fst c)))))
								`(Lmpd (sylc xElL (Lsyl xEq1 (opsSym ,same-block)) anr) (Lmpd anlr
									(Lsyl (!! eal e1) (Lsyl (!! eal d1) (Lsyl (!! eal b1) ,(pth (prog 5) 'anl 'anr)))))))))))))))))
					(!! iald b1 (!! iald w1 (exp ,(let ((p (pair 2 2 'b1 'w1)))
						`(iand ,(mps 'cgp_sucNe (pth p 'anr 'anl) (fst p))
							,(mps 'cgp_layBelow `(iand (iand ,(pth p 'anr 'anl) ,(n-nat 2)) ,(c-nat 2)) `(iand (iand ,(fst p) ,(pth p 'anr 'anr)) ,(few 2)))))))))))))))
		))
