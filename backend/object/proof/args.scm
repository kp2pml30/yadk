# Arguments of a jump: those of the program, 2 names up, behind the 2 of the arena
(define-library (backend object proof args)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (backend object proof names) F) backend/object/proof/names:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/args"))
		(import-unit F backend/object/proof/names:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(define V 'xSetS)

		(generate F (λ (env mutation)
			(map (λ (r) (equation env r)) '((obq_xZ () () (ol_x (sx_Z))) (obq_xB0 (N) () (ol_x (sx_B0 N))) (obq_xB1 (N) () (ol_x (sx_B1 N)))))))
		(theorem F obl_incNe ((N class)) #"sx_isNat N -> ~ nat_inc N = sx_Z"
			'(mtd (Lsyl pPeano1 natvNat) (exp (mEqTrd (opsSym (Lsyl sxa_incV anl)) (mEqTrd (Lsyl natvEq anr) (La1i natv_Z))))))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		# X = EV by the equation E, its value by RHS, and that of EV by VAL
		(define (at-form e rhs val)
			`(!! opsElim n (exp ,(tr `(Lsyl natvEq ,(tr '(Lsyl ol_xEq anrr) `(La1i ,e))) rhs
				`(opsSym (Lsyl Tsuceq (Lsyl Tsuceq ,(tr '(Lsyl natvEq anrr) val))))))))
		(define n-ty '(Lsyl anl anr))
		(define n-nat `(Lsyl natvNat ,n-ty))
		(define inc-val `(Lsyl sxa_incV ,n-ty))
		(theorem F pub obl_xVal ((X class)) #"sx_isNat X -> natv (ol_x X) = ms (ms (natv X))"
			`(Lmpd (!! sx_isNatCases n) (eord (eord
				(exp ,(tr '(Lsyl natvEq (Lsyl ol_xEq anr)) '(La1i (ax_mp obq_xZ natvEq))
					'(La1i (mEqTr (ax_mp sxb_b1nz (ax_mp (ax_mp sx_isNat_Z sx_isNat_B1) natv_B0)) (ax_mp (mEqTr (ax_mp sx_isNat_Z natv_B1) (ax_mp natv_Z Tb1eq)) Tb0eq)))
					'(La1i (mEqTr (ax_mp Tb10 Tb0eq) (ax_mp (mEqTr (ax_mp (ax_mp Tb10 Teqcom) Tsuceq) (Tsucb1 pZeroNat)) Teqcom)))
					'(opsSym (Lsyl Tsuceq (Lsyl Tsuceq (mEqTrd (Lsyl natvEq anr) (La1i natv_Z)))))))
				(!! opsElim n (exp ,(tr '(Lsyl natvEq (mEqTrd (Lsyl ol_xEq (Lsyl anr anrr)) (La1i obq_xB0)))
					`(sylc natv_B0 (Lsyl nat_incTy ,n-ty) (Lsyl obl_incNe ,n-ty)) `(Lsyl Tb0eq ,inc-val)
					`(opsSym ,(tr `(Lsyl Tsuceq (Lsyl Tsuceq ,(tr '(Lsyl natvEq (Lsyl anr anrr)) `(sylc natv_B0 ,n-ty (Lsyl anl anrr)))))
						`(Lsyl Tsuceq (Dsucb0 ,n-nat)) `(Dsucb1 ,n-nat)))))))
				,(at-form 'obq_xB1
					(tr `(Lsyl natv_B1 (Lsyl nat_incTy ,n-ty)) `(Lsyl Tb1eq ,inc-val)
						`(opsSym ,(tr `(Lsyl Tsuceq (Dsucb1 ,n-nat)) `(Dsucb0 (Lsyl pSuccNat ,n-nat)))))
					`(Lsyl natv_B1 ,n-ty)))))

		(def F obl_up ((M N class) (dummy i x y set)) wff #"A. i A. y (pr i y e. N <-> E. x (pr i x e. M /\ y = ms (ms x)))")
		(define F (congr-lemmas F '((obl_up 2 #t))))
		(theorem F obl_upNil () #"T. -> obl_up mz mz"
			`(!! iald i @ !! iald y @ ibid (exp @ Lsyl xNone (iand ,same anr)) (!! opsElim x (exp @ Lsyl xNone (iand ,same anrl)))))
		(theorem F obl_upCons ((M N class) (v w set)) #"w = ms (ms v) /\ obl_up M N -> obl_up (sxd_cons v M) (sxd_cons w N)"
			(let ((rest '(Lsyl (!! eal y) (Lsyl (!! eal j) (Lsyl anr anl)))))
				`(!! iald i @ !! iald y @ ibid
					(exp @ Lmpd (Lsyl (bi1i (!! sxd_consAt j)) anr) @ eord
						(exp ,(put-names '() `((x ,V)) (λ (lf eq)
							(lf '(and (wcel (pr i x) (sxd_cons v M)) (= y (ms (ms x))))
								`(iand (mpbird (Lsyl obl_consZero anrl) ,same) (mEqTrd anrr (Lsyl anl anll)))))))
						(!! opsElim j @ exp @ Lmpd (mpbid (Lsyl ,'(!! eal y) (Lsyl (!! eal j) (Lsyl anr anll))) anrr)
							(!! eximd x @ anim1d @ exp @ mpbird (Lsyl obl_consUp (Lsyl anrl anl)) anr)))
					(!! opsElim x @ exp @ Lmpd (Lsyl (bi1i (!! sxd_consAt j)) anrl) @ eord
						(exp @ mpbird (Lsyl obl_consZero anrl) (mEqTrd (Lsyl anrr anl) (mEqTrd (Lsyl Tsuceq (Lsyl Tsuceq anrr)) (opsSym (Lsyl anl anll)))))
						(!! opsElim j @ exp @ mpbird (Lsyl obl_consUp anrl)
							(mpbird (Lsyl (!! eal y) (Lsyl (!! eal j) (Lsyl anr anll))) (Lsyl (!! iex x) (iand anrr (Lsyl anrr anl)))))))))
		(theorem F congr_sxd_nats ((A1 B1 class)) #"A1 = B1 -> sxd_nats A1 = sxd_nats B1" 'sxb_spEq)
		(theorem F congr_ol_xs ((A1 B1 class)) #"A1 = B1 -> ol_xs A1 = ol_xs B1" 'ol_xsEq)
		(def F local obl_xsOk ((X class)) wff #"obl_up (sxd_nats X) (sxd_nats (ol_xs X))")
		(define F (congr-lemmas F '((obl_xsOk 1 #t))))
		(theorem F obl_xsOkNil () #"obl_xsOk sx_Nil"
			'(ax_mp tru (mpbird (Lsyl congr_obl_up (iand (La1i sxd_natsNil)
				(mEqTrd (Lsyl congr_sxd_nats (La1i (ax_mp sx_isList_Nil obq_xsNil))) (La1i sxd_natsNil)))) obl_upNil)))
		(theorem F obl_xsOkCons ((x l set)) #"(sx_isNat x /\ sx_isList sxt_Nat l) /\ obl_xsOk l -> obl_xsOk (sx_Cons x l)"
			(let ((x-ty 'anll) (l-ty 'anlr))
				`(mpbird (Lsyl congr_obl_up (iand (sylc sxd_natsCons ,x-ty ,l-ty)
						(mEqTrd (Lsyl congr_sxd_nats (Lsyl obq_xsCons (sylc sx_isList_Cons (Lsyl sx_isNat_el ,x-ty) ,l-ty)))
							(sylc sxd_natsCons (Lsyl ol_xTy ,x-ty) (Lsyl ol_xsTy ,l-ty)))))
					(!! opsUse v (La1i sxd_natvSet) @ !! opsUse w (La1i sxd_natvSet) @
						mpbid (Lsyl congr_obl_up (iand (sylc sxd_consEq anlr ,same) (sylc sxd_consEq anr ,same)))
						(Lsyl obl_upCons (iand (mEqTrd anr (mEqTrd (Lsyl obl_xVal (Lsyl ,x-ty anll)) (Lsyl Tsuceq (Lsyl Tsuceq (opsSym anlr))))) (Lsyl anr anll)))))))
		(theorem F pub obl_xsUp ((X class)) #"sx_isList sxt_Nat X -> obl_up (sxd_nats X) (sxd_nats (ol_xs X))"
			'(Lsyl (!! sx_abE w v congr_obl_xsOk) (!! sx_isListInd x l
				(ax_mp obl_xsOkNil (ax_mp sx_Nil_set (!! sx_abI w v congr_obl_xsOk)))
				(exp (exp (sylc (!! sx_abI w v congr_obl_xsOk) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
					(Lsyl obl_xsOkCons (iand (iand (Lsyl sx_isNat_elE (Lsyl sx_elOf anll)) anlr) (Lsyl (!! sx_abE w v congr_obl_xsOk) (Lsyl sx_elOf anr))))))))))

		# A position of the arguments: 1, 2 or 3 more than one of the list
		(def F obl_front ((P Q M class)) class #"sxd_from1 (sxd_cons P (sxd_cons Q M))")
		(theorem F obl_frontE ((P Q M class) (i w set) (bound j set))
			#"pr i w e. obl_front P Q M -> (i = ms mz /\ w = P \/ i = ms (ms mz) /\ w = Q) \/ E. j (i = ms (ms (ms j)) /\ pr j w e. M)"
			(let* ((i-is '(Lsyl anrl (Lsyl anl anl))) (k-is '(Lsyl anrl anl)))
				`(Lmpd (bi1i (!! sxd_from1At k)) @ !! opsElim k @ exp @ Lmpd (Lsyl (bi1i (!! sxd_consAt l)) anrr) @ eord
					(exp @ orld @ orld @ iand (mEqTrd ,k-is (Lsyl Tsuceq anrl)) anrr)
					(!! opsElim l @ exp @ Lmpd (Lsyl (bi1i (!! sxd_consAt m)) anrr) @ eord
						(exp @ orld @ orrd @ iand (mEqTrd ,i-is (Lsyl Tsuceq (mEqTrd ,k-is (Lsyl Tsuceq anrl)))) anrr)
						(!! opsElim m @ exp @ orrd ,(put-names '() `((j ,V)) (λ (lf eq)
							(lf '(and (= i (ms (ms (ms j)))) (wcel (pr j w) M))
								`(iand (mEqTrd ,i-is (Lsyl Tsuceq (mEqTrd ,k-is (Lsyl Tsuceq anrl)))) anrr)))))))))
		# K and L are the positions 1 and 2 less than I
		(theorem F obl_frontUp ((P Q M class) (i k l w set)) #"(i = ms k /\ k = ms l) /\ pr l w e. sxd_cons Q M -> pr i w e. obl_front P Q M"
			'(mpbird (Lsyl obl_fromUp anll) (mpbird (Lsyl obl_consUp anlr) anr)))
		(define (down to p)
			`(!! opsUse k (La1i obl_msSet) (Lsyl obl_frontUp (iand (iand (mEqTrd ,(to '(Lsyl anl anl)) (Lsyl Tsuceq (mEqTrd (Lsyl Tsuceq (opsSym anlr)) (opsSym anr)))) anr) (Lsyl ,p anl)))))
		(theorem F obl_frontI ((P Q M class) (i w set) (bound j set))
			#"(i = ms mz /\ w = P \/ i = ms (ms mz) /\ w = Q) \/ E. j (i = ms (ms (ms j)) /\ pr j w e. M) -> pr i w e. obl_front P Q M"
			`(eor (eor
				(!! opsUse k (La1i ,(num 0)) @ mpbird (Lsyl obl_fromUp (mEqTrd anll (Lsyl Tsuceq (opsSym anr)))) (mpbird (Lsyl obl_consZero anr) anlr))
				(!! opsUse l (La1i ,(num 0)) ,(down (λ (p) `(Lsyl anl ,p)) '(mpbird (Lsyl obl_consZero anr) anlr))))
				(!! eex j @ !! opsUse l (La1i obl_msSet) ,(down (λ (p) `(Lsyl anl ,p)) '(mpbird (Lsyl obl_consUp anr) anlr)))))
		(theorem F pub obl_frontAt ((P Q M class) (i w set) (bound j set))
			#"pr i w e. obl_front P Q M <-> (i = ms mz /\ w = P \/ i = ms (ms mz) /\ w = Q) \/ E. j (i = ms (ms (ms j)) /\ pr j w e. M)"
			'(ibii (!! obl_frontE j) (!! obl_frontI j)))
		(theorem F obl_frontGo ((P Q M M2 class) (bound x j z set))
			#"obl_up M M2 /\ (x = ms j /\ pr j z e. M) -> pr (ms (ms x)) (ms (ms z)) e. obl_front P Q M2"
			`(!! opsUse i (La1i obl_ms2Set) @ !! opsUse y (La1i obl_ms2Set) @ sylc xElL (sylc xPairEq anlr anr) @ Lsyl (!! obl_frontI k) @ orrd ,(put-names '() `((k ,V)) (λ (lf eq)
				(lf '(and (= i (ms (ms (ms k)))) (wcel (pr k y) M2))
					'(iand (mEqTrd anlr (Lsyl Tsuceq (Lsyl Tsuceq (Lsyl anl (Lsyl anr anll)))))
						(mpbird (Lsyl (!! eal y) (Lsyl (!! eal j) (Lsyl anl anll))) (Lsyl (!! iex z) (iand (Lsyl anr (Lsyl anr anll)) anr)))))))))

		(theorem F pub obl_argsAt ((G A I W class) (bound x set) (hI #"xSet I") (hW #"xSet W"))
			#"pr I W e. yb_args G A <-> E. x (pr I x e. A /\ pr x W e. G)"
			'(ibii
				(Lsyl (!! eex i1 @ !! eex w1 @ mpbid (Lsyl abpD_argsBC anl) anr) (!! xRelE i1 w1 hI hW))
				(Lsyl (!! xRelI i1 w1 hI hW) @ !! xPut i1 hI @ !! xPut w1 hW @
					iand (iand (Lsyl anr anl) anr) (mpbird (Lsyl abpD_argsBC (iand (Lsyl anr anl) anr)) (Lsyl anl anl)))))
		(theorem F pub obl_argsNames ((L A G N M P Q M2 class))
			#"obl_names L A G N /\ obl_up M M2 -> obl_names L A (yb_args G (sxd_from1 M)) (yb_args N (obl_front P Q M2))"
			(let ((c0 (pth 'anl 'anl 'anl)))
				`(!! iald x @ !! iald v @ exp @ Lmpd (Lsyl (bi1i (!! obl_argsAt z ,V ,V)) anr) @ !! opsElim z @ exp @
					Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anrl) @ !! opsElim j @ exp @
					Lmpd (Lmpd (Lsyl anrr anl) (Lsyl (!! eal v) (Lsyl (!! eal z) ,(fst c0)))) @ !! eximd w @ anim2d @ exp @
					mpbird (La1i (!! obl_argsAt k obl_ms2Set ,V)) ,(put-names '() '((k obl_ms2Set)) (λ (lf eq)
						(lf '(and (wcel (pr (ms (ms x)) k) (obl_front P Q M2)) (wcel (pr k w) N))
							`(iand (Lsyl obl_frontGo (iand (Lsyl ,(snd c0) anl) anlr)) anr)))))))))
