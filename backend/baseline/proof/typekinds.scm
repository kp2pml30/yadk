# The types that the blocks of the Lisp's program start with: those of a frame are a set, and say how many names there are
(define-library (backend baseline proof typekinds)
	(import (owl toplevel)
		(core file)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(prefix (only (frontend sx baseline proof maps) F) frontend/sx/baseline/proof/maps:)
		(prefix (only (frontend lisp push ops) F) frontend/lisp/push/ops:)
		(prefix (only (backend baseline proof anywords) F) backend/baseline/proof/anywords:)
		(prefix (only (backend baseline proof booked) F) backend/baseline/proof/booked:)
		(prefix (only (backend baseline proof typelists) F) backend/baseline/proof/typelists:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/typekinds"))
		(import-unit F frontend/sx/baseline/proof/maps:F)
		(import-unit F frontend/lisp/push/ops:F)
		(import-unit F backend/baseline/proof/anywords:F)
		(import-unit F backend/baseline/proof/booked:F)
		(import-unit F backend/baseline/proof/typelists:F)
		(define (str . parts) (flat (apply string-append parts)))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define V 'xSetS)
		(define (sym p) `(opsSym ,p))
		(define (eals xs p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p xs))
		(define (no a b p) `(sylc absurd (La1i ,(ne a b)) ,p))

		# --The type of the parameter X of a frame
		(define (kind x u) (str "((" x #" = u1 /\ " u #" = ll_env \/ " x #" = u2 /\ " u #" = ll_cont) \/ (~ " x #" = u1 /\ ~ " x #" = u2) /\ " u " = ll_value)"))
		(def F local blp_kindIs ((X U class)) wff (kind "X" "U"))
		(theorem F blp_kindIsC ((A B C D class)) #"A = C /\ B = D -> (blp_kindIs A B <-> blp_kindIs C D)" (proof (by congr)))
		(theorem F blp_kindThere ((x set) (bound u set)) "T. -> E. u blp_kindIs x u"
			(let ((type (λ (tag is) `(!! xPut u ,(tset (cons tag 0)) ,is))))
				`(casesd (exp ,(type 4 '(orld (orld (iand anlr anr)))))
					(exp (casesd (exp ,(type 5 '(orld (orrd (iand anlr anr))))) (exp ,(type 3 `(orrd (iand (iand ,(from 2 'anr) anlr) anr)))))))))
		(theorem F blp_kindEnv ((X W class)) #"X = u1 /\ blp_kindIs X W -> W = ll_env"
			`(Lmpd anr (eord (exp (Lmpd anr (eord (exp anrr) (exp ,(no 1 2 `(mEqTrd ,(sym (from 2 'anl)) anrl)))))) (exp (sylc absurd ,(from 0 'anr 'anl 'anl) anll)))))
		(theorem F blp_kindCont ((X W class)) #"X = u2 /\ blp_kindIs X W -> W = ll_cont"
			`(Lmpd anr (eord (exp (Lmpd anr (eord (exp ,(no 1 2 `(mEqTrd ,(sym 'anrl) ,(from 2 'anl)))) (exp anrr)))) (exp (sylc absurd ,(from 0 'anr 'anl 'anr) anll)))))
		(theorem F blp_kindValue ((X W class)) #"(~ X = u1 /\ ~ X = u2) /\ blp_kindIs X W -> W = ll_value"
			`(Lmpd anr (eord (exp (Lmpd anr (eord (exp (sylc absurd ,(from 2 'anl 'anl) anrl)) (exp (sylc absurd ,(from 2 'anl 'anr) anrl))))) (exp anrr))))
		(theorem F blp_kindOne ((X U W class)) #"blp_kindIs X U /\ blp_kindIs X W -> U = W"
			(let ((goes (λ (d thm) `(mEqTrd anrr ,(sym `(Lsyl ,thm (iand anrl ,(from d 'anr))))))))
				`(Lmpd anl (eord (exp (Lmpd anr (eord (exp ,(goes 2 'blp_kindEnv)) (exp ,(goes 2 'blp_kindCont))))) (exp ,(goes 1 'blp_kindValue))))))

		# --Those of N parameters, by 1 more each
		(theorem F blp_frameRowC ((N A B C D class)) #"A = C /\ B = D -> (paLT A N /\ blp_kindIs A B <-> paLT C N /\ blp_kindIs C D)" (proof (by congr)))
		(theorem F blp_frameIn ((N class) (x u set)) #"pr x u e. blv_frameTypes N <-> paLT x N /\ blp_kindIs x u"
			(named `(bitr3 xEdge (!! relationAt i1 y1 (exp (Lsyl blp_frameRowC (iand ,(eqs 'anl) ,(eqs 'anr))))))))
		(theorem F blp_framesMore ((k t j w set)) #"pNat k /\ blp_kindIs k t -> (paLT j (ms k) /\ blp_kindIs j w <-> pr j w e. blv_frameTypes k \/ (j = k /\ w = t))"
			`(ibid
				(exp (Lmpd (Lsyl blp_isLast (iand (iand (Lsyl ble_underNat (iand (Lsyl pSuccNat anll) anrl)) anll) anrl)) (eord
					(exp (orld (Lsyl (bi2i blp_frameIn) (iand anr ,(from 1 'anr 'anr)))))
					(exp (orrd (iand anr (Lsyl blp_kindOne (iand (mpbid (Lsyl blp_kindIsC (iand anr ,same)) ,(from 1 'anr 'anr)) ,(from 1 'anl 'anr)))))))))
				(exp (Lmpd anr (eord
					(exp (Lmpd (Lsyl (bi1i blp_frameIn) anr) (exp (iand (Lsyl blr_belowMore (iand (iand (Lsyl ble_underNat (iand ,(from 3 'anl) anrl)) ,(from 3 'anl)) anrl)) anrr))))
					(exp (iand (mpbird (Lsyl word_ltCongL anrl) (Lsyl blr_belowNext ,(from 2 'anl))) (mpbird (Lsyl blp_kindIsC anr) ,(from 2 'anr)))))))))
		(theorem F blp_framesNext ((k t set) (bound j w set)) #"pNat k /\ blp_kindIs k t -> blv_frameTypes (ms k) = blr_lispTyped (blv_frameTypes k) k t" (named '(!! blr_relationC j w blp_framesMore)))
		(theorem F blp_framesNoneAt ((j w set)) #"T. -> (paLT j mz /\ blp_kindIs j w <-> (pNat j /\ paLT j mz) /\ w = blc_any_type)"
			(let ((never (λ (p) `(exp (sylc absurd (Lsyl blr_notBelow (Lsyl ble_underNat (iand (La1i pZeroNat) ,p))) ,p))))) `(ibid ,(never 'anrl) ,(never '(Lsyl anr anrl)))))
		(theorem F blp_framesNone ((bound j w set)) "blv_frameTypes mz = blp_anyWords mz" (named '(ax_mp tru (!! blr_relationC j w blp_framesNoneAt))))
		(theorem F blp_framesC ((N M class)) "N = M -> blv_frameTypes N = blv_frameTypes M" (proof (by congr)))
		(theorem F blp_framesSetC ((N M class)) "N = M -> (xSet (blv_frameTypes N) <-> xSet (blv_frameTypes M))" (proof (by congr)))
		(theorem F blp_typedXC ((X Y K T class)) "X = Y -> blr_lispTyped X K T = blr_lispTyped Y K T" (proof (by congr)))
		(theorem F blp_framesSetMore ((y set) (bound u g j w set)) "pNat y -> xSet (blv_frameTypes y) -> xSet (blv_frameTypes (ms y))"
			(named `(exp (Lmpd (La1i (ax_mp tru (!! blp_kindThere u))) (!! opsElim u (exp (!! opsUse g anlr
				(mpbird (Lsyl skvSetEq (mEqTrd (Lsyl (!! blp_framesNext j w) (iand ,(from 2 'anl) anlr)) (Lsyl blp_typedXC (opsSym anr)))) (La1i (blz_typedSet ,V ,V ,V))))))))))
		(theorem F blp_framesSet ((N class) (bound y z u g j w set)) "pNat N -> xSet (blv_frameTypes N)"
			(named `(Lmpd Lid (!! interpIndD y z blp_framesSetC blp_framesSetC blp_framesSetC blp_framesSetC
				(La1i (ax_mp blp_anyWordsSet (ax_mp (ax_mp (!! blp_framesNone j w) skvSetEq) bi2)))
				(Lsyl (!! blp_framesSetMore u g j w) anr)))))

		# --How many there are
		(def F local blp_namesOf ((N T class) (dummy x u set)) wff #"A. x (paLT x N <-> E. u pr x u e. T)")
		(theorem F blp_namesOfC ((N T D class)) "T = D -> (blp_namesOf N T <-> blp_namesOf N D)" (proof (by congr)))
		(theorem F blp_namesOfAt ((N T class) (bound x u set)) "blp_namesOf N T -> (paLT x N <-> E. u pr x u e. T)"
			(named '(Lsyl (!! eal x) Lid)))
		(theorem F blp_frameHas ((N class) (x set) (bound u set)) "paLT x N -> E. u pr x u e. blv_frameTypes N"
			(named '(Lmpd (La1i (ax_mp tru (!! blp_kindThere u))) (!! eximd u (exp (Lsyl (bi2i blp_frameIn) Lid))))))
		(theorem F blp_frameCounts ((N class) (bound x u set)) "blp_namesOf N (blv_frameTypes N)"
			(named '(!! ax_gen x (ibii (!! blp_frameHas u) (!! eex u (Lsyl anl (bi1i blp_frameIn)))))))
		(theorem F blp_namesOfLess ((N M T class) (bound x u set)) #"(pNat N /\ blp_namesOf N T) /\ blp_namesOf M T -> ~ paLT N M"
			(named `(!! opsUse x (Lsyl abl_natSet anll) (inotda (sylc absurd (Lsyl ordIrrefl ,(from 2 'anl 'anl)) (mpbid (Lsyl word_ltCongL ,(from 1 'anr))
				(mpbird (Lsyl (!! blp_namesOfAt x u) ,(from 2 'anl 'anr)) (mpbid (Lsyl (!! blp_namesOfAt x u) ,(from 2 'anr)) (mpbird (Lsyl word_ltCongL ,(from 1 'anr)) anr)))))))))
		(theorem F blp_notOver ((N M class)) #"(pNat N /\ pNat M) /\ ~ paLT M N -> paLT N (ms M)" (proof (by lia :cert ((0 1)))))
		(theorem F blp_neitherLess ((N M class)) #"(pNat N /\ pNat M) /\ (~ paLT N M /\ ~ paLT M N) -> N = M"
			'(Lmpd (Lsyl blp_isLast (iand anl (Lsyl blp_notOver (iand anl anrr)))) (eord (exp (sylc absurd (Lsyl anrl anl) anr)) (exp anr))))
		(theorem F pub blp_frameSame ((N M class)) #"(pNat N /\ pNat M) /\ blv_frameTypes N = blv_frameTypes M -> N = M"
			(named `(Lsyl blp_neitherLess (iand anl (iand
				(Lsyl (!! blp_namesOfLess x u) (iand (iand anll (La1i (!! blp_frameCounts x u))) (mpbird (Lsyl blp_namesOfC anr) (La1i (!! blp_frameCounts x u)))))
				(Lsyl (!! blp_namesOfLess x u) (iand (iand anlr (La1i (!! blp_frameCounts x u))) (mpbid (Lsyl blp_namesOfC anr) (La1i (!! blp_frameCounts x u))))))))))

		# --A lambda has no parameter that is a value
		(define Z (num 0))
		(theorem F pub blp_lambdaSet () "xSet blv_lambdaTypes"
			`(ax_mp (ax_mp (ax_mp ,Z (ax_mp ,(tset '(5 . 0)) sxd_consSet)) (ax_mp ,(tset '(4 . 0)) sxd_consSet)) (ax_mp (ax_mp (lpoEntryTypes ,Z ,Z) skvSetEq) bi2)))
		(theorem F blp_noValueAt ((i w set) (bound j set)) #"i = mz /\ w = ll_value -> ~ pr i w e. lpd_body"
			`(mtd (Lsyl (bi2i notor) (iand
				(mtd (La1i ,(ne 3 4)) (exp ,(fst `(xInjD ,(tset 3) ,Z ,(tset 4) ,Z (mEqTrd ,(sym 'anlr) anrr)))))
				(Lsyl (!! skvNoSuc j) anl))) (La1i (bi1i (!! sxd_consAt j)))))
		(theorem F blp_typePairC ((A B C D X Y class)) #"(A = C /\ B = D) /\ X = Y -> (pr A B e. X <-> pr C D e. Y)" (proof (by congr)))
		(theorem F blp_lambdaNoValue ((bound i w j set)) "~ pr mz ll_value e. blv_lambdaTypes"
			(named `(ax_mp tru (!! opsUse i (La1i ,Z) (!! opsUse w (La1i ,(tset '(3 . 0)))
				(mpbid (noteqd (Lsyl blp_typePairC (iand (iand anlr anr) (opsSym (La1i (lpoEntryTypes ,Z ,Z)))))) (Lsyl (!! blp_noValueAt j) (iand anlr anr))))))))
		(theorem F blp_frameValue ((N class) (bound i w set)) "paLT mz N -> pr mz ll_value e. blv_frameTypes N"
			(let ((not (λ (k) `(mpbird (noteqd (Lsyl Teqeq1 anlr)) (La1i ,(ne 0 k))))))
				(named `(!! opsUse i (La1i ,Z) (!! opsUse w (La1i ,(tset '(3 . 0))) (mpbid (Lsyl blp_typePairC (iand (iand anlr anr) ,same))
					(Lsyl (bi2i blp_frameIn) (iand (mpbird (Lsyl word_ltCongL anlr) ,(from 2)) (orrd (iand (iand ,(not 1) ,(not 2)) anr))))))))))
		(theorem F blp_someBelow ((N class)) #"~ paLT N (Tb1 u1) -> pNat N -> paLT mz N" (proof (by lia :cert ((0 1)))))
		(theorem F pub blp_frameNoLambda ((N class)) #"pNat N /\ ~ paLT N (Tb1 u1) -> ~ blv_frameTypes N = blv_lambdaTypes"
			(named `(inotda (sylc absurd (La1i (!! blp_lambdaNoValue i w j)) (mpbid (Lsyl blp_typePairC (iand (La1i (iani mEqId mEqId)) anr)) (Lsyl (!! blp_frameValue i w) (sylc blp_someBelow anlr anll)))))))
		(theorem F pub blp_frameSet ((N class)) "pNat N -> xSet (blv_frameTypes N)" (named '(!! blp_framesSet y z u g j w)))

		# --What a valid program has at a block
		(define frame-fine #"E. n ((~ paLT n (Tb1 u1) /\ blv_isFew n) /\ (t = blv_frameTypes n /\ blv_fine W n t k))")
		(theorem F blp_validAt ((W class) (bound b t k n set)) (str #"blv_validLisp W /\ pr b (pr t k) e. W -> t = blv_lambdaTypes /\ blv_fine W u2 t k \/ " frame-fine)
			(named `(Lmpd anr ,(eals '(b t k) 'anlr))))
		(theorem F blp_oneStart ((W class) (bound b t j set)) #"blv_validLisp W /\ (pr b t e. W /\ pr b j e. W) -> t = j"
			(named `(Lmpd anr ,(eals '(b t j) '(Lsyl anr anll)))))
		(theorem F blp_inTypesC ((W T D class) (b k set)) "T = D -> (pr b (pr T k) e. W <-> pr b (pr D k) e. W)" (proof (by congr)))
		(theorem F blp_fineAtC ((W N K class) (g d set)) "g = d -> (blv_fine W N g K <-> blv_fine W N d K)" (proof (by congr)))
		(theorem F pub blp_fineLambda ((W class) (bound b k g set)) #"blv_validLisp W /\ pr b (pr blv_lambdaTypes k) e. W -> E. g blv_fine W u2 g k"
			(named `(!! opsUse t (La1i blp_lambdaSet) (Lmpd (Lsyl (!! blp_validAt b t k n) (iand anll (mpbird (Lsyl blp_inTypesC anr) anlr))) (eord
				(exp (!! xPut g ,V (mpbird (Lsyl blp_fineAtC anr) (Lsyl anr anlr))))
				(!! opsElim n (exp (sylc absurd (Lsyl blp_frameNoLambda (iand (Lsyl anl (Lsyl anr anrl)) (Lsyl anl anrl))) (mEqTrd ,(sym '(Lsyl anl anrr)) anlr)))))))))
		(theorem F blp_fewC ((N M class)) "N = M -> (blv_isFew N <-> blv_isFew M)" (proof (by congr)))
		(theorem F blp_fineNamesC((W N M K class) (g set)) "N = M -> (blv_fine W N g K <-> blv_fine W M g K)" (proof (by congr)))
		(theorem F pub blp_fineFrame ((W N class) (bound b k g set))
			#"(blv_validLisp W /\ pr b (pr (blv_frameTypes N) k) e. W) /\ (pNat N /\ ~ paLT N (Tb1 u1)) -> blv_isFew N /\ E. g blv_fine W N g k"
			(named `(!! opsUse t (Lsyl blp_framesSet anrl) (Lmpd (Lsyl (!! blp_validAt b t k n) (iand ,(from 1 'anl 'anl) (mpbird (Lsyl blp_inTypesC anr) ,(from 1 'anl 'anr)))) (eord
				(exp (sylc absurd (Lsyl blp_frameNoLambda ,(from 2 'anr)) (mEqTrd ,(sym 'anlr) anrl)))
				(!! opsElim n (exp (Lmpd (Lsyl blp_frameSame (iand (iand (Lsyl anl (Lsyl anr anrl)) ,(from 2 'anr 'anl)) (mEqTrd ,(sym '(Lsyl anl anrr)) anlr))) (exp (iand
					(mpbid (Lsyl blp_fewC anr) (Lsyl anr (Lsyl anl anlr))) (!! xPut g ,V (mpbird (Lsyl blp_fineAtC anr) (mpbid (Lsyl blp_fineNamesC anlr) (Lsyl anr (Lsyl anr ,(from 2 'anr))))))))))))))))
	))
