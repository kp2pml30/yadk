# How many numbers below a bound a class has: there is 1 count, it grows with the bound, and 2 parts of a class have no more than all of it
(define-library (backend baseline proof placecount)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) eqs el-ex)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (bootstrap sx lib context) tr sym)
		(only (backend baseline proof items) wits ind-one ind-none)
		(prefix (only (backend baseline proof placelist) F) backend/baseline/proof/placelist:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/placecount"))
		(import-unit F backend/baseline/proof/placelist:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define S 'xSetS)

		(define in-row #"((pr j n e. i /\ (pNat j /\ pNat n)) /\ j e. D) /\ y = pr (ms j) (ms n)")
		(define out-row #"((pr j n e. i /\ (pNat j /\ pNat n)) /\ ~ j e. D) /\ y = pr (ms j) n")
		(define rows (str #"y = pr mz mz \/ (E. j E. n (" in-row #") \/ E. j E. n (" out-row "))"))
		(def F bcn_countRule ((D class) (dummy i y j n set)) class (str "relationClass i y (" rows ")"))
		(def F bcn_count ((D J N class)) wff "sx_ind (bcn_countRule D) (pr J N)")
		(def F local bcn_countRow ((D class) (i y set) (dummy j n set)) wff rows)
		(theorem F bcn_countRowC ((D class) (i y j z set)) #"i = j /\ y = z -> (bcn_countRow D i y <-> bcn_countRow D j z)" (proof (by congr)))
		(theorem F bcn_countAt ((D class) (i y set)) #"iterEdge i y (bcn_countRule D) <-> bcn_countRow D i y"
			(with-dummies (d1 d2) `(!! relationAt i1 y1 @ exp @ Lsyl bcn_countRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F bcn_noneRow ((D class) (i y set)) "y = pr mz mz -> bcn_countRow D i y" (named 'orl))
		(theorem F bcn_inRow ((D class) (i y set) (bound j n set)) (str in-row " -> bcn_countRow D i y") (named `(orrd (orld ,(ex '(j n) 'Lid)))))
		(theorem F bcn_outRow ((D class) (i y set) (bound j n set)) (str out-row " -> bcn_countRow D i y") (named `(orrd (orrd ,(ex '(j n) 'Lid)))))
		(theorem F bcn_none ((D class)) "bcn_count D mz mz" `(ax_mp tru ,(ind-none 'bcn_countAt `(xSetP ,(num 0) ,(num 0)) 'bcn_noneRow)))
		(define given #"(bcn_count D j n /\ (pNat j /\ pNat n))")
		(define (one-more row set)
			(ind-one 'bcn_countAt set '(Lsyl anl anl)
				`(Lsyl (!! ,row j n) (iand (iand (iand (Lsyl blt_mem (iand ,(on 'anl 'anl 'anr) anr)) ,(on 'anl 'anl 'anl 'anl 'anr)) ,(on 'anl 'anl 'anl 'anr)) ,(on 'anl 'anr)))))
		(theorem F bcn_moreIn ((D class) (bound j n set)) (str given #" /\ j e. D -> bcn_count D (ms j) (ms n)") (one-more 'bcn_inRow '(xSetP obl_msSet obl_msSet)))
		(theorem F bcn_moreOut ((D class) (bound j n set)) (str given #" /\ ~ j e. D -> bcn_count D (ms j) n") (one-more 'bcn_outRow '(xSetP obl_msSet xSetS)))

		# --The last step of a count
		(theorem F bcn_member ((R T class) (j set) (bound z t set)) #"A. z (z es. j -> sx_ind R z) /\ T e. j -> sx_ind R T"
			`(!! opsUse t (Lsyl (bi1i (!! df_clel t)) anr) (mpbid (Lsyl sx_indCong ,(on 'anr 'anl)) (sylc (!! sx_allAt z) ,(on 'anl 'anl) (Lsyl (bi1i mMember) ,(on 'anr 'anr))))))
		(theorem F bcn_countMono ((D class)) "sx_mono (bcn_countRule D)"
			(named `(!! ax_gen i (!! ax_gen j (!! iald y (exp (Lsyl (bi2i bcn_countAt) (Lmpd (Lsyl (bi1i bcn_countAt) anr) (Lsyl
				(orimd (La1i Lid) (orimd
					(!! eximd k (!! eximd n (anim1d (anim1d (anim1d (!! blt_inMore z))))))
					(!! eximd k (!! eximd n (anim1d (anim1d (anim1d (!! blt_inMore z))))))))
				anl)))))))))
		(theorem F bcn_sucNat ((A class)) "pNat A -> pNat (ms A)" (proof (by lia)))
		(theorem F bcn_sucSome ((A class)) "pNat A -> ~ ms A = mz" (proof (by lia)))
		(theorem F bcn_sucIs ((A B class)) #"(pNat A /\ pNat B) /\ ms A = ms B -> A = B" (proof (by lia :cert ((0 1)))))
		(define (stepped j k n) (str "((" j #" e. D /\ " k " = ms " n #") \/ (~ " j #" e. D /\ " k " = " n "))"))
		(define (last j k n) (str "((bcn_count D " j " " n #" /\ pNat " n #") /\ " (stepped j k n) ")"))
		(theorem F bcn_countC ((D J K N class)) "J = K -> (bcn_count D J N <-> bcn_count D K N)" (proof (by congr)))
		(theorem F bcn_lastC ((D class) (j m k n set)) (str "j = m -> (" (last "j" "k" "n") " <-> " (last "m" "k" "n") ")") (proof (by congr)))
		# in ((GIVEN /\ y = PAIR) /\ EDGE) /\ ROW: the pair is that of the row
		(define (halves a b c d) `(xInjD ,a ,b ,c ,d (mEqTrd (opsSym ,(on 'anl 'anl 'anr)) ,(on 'anr 'anr))))
		(define (inverted none in out)
			(named `(Lmpd (Lsyl (ax_mp bcn_countMono (!! sx_indInv y i z)) anl) (!! opsElim y (impd (exp (!! opsElim i (exp (Lmpd (Lsyl (bi1i bcn_countAt) ,(on 'anr 'anr)) (eord (exp ,none) (eord ,in ,out)))))))))))
		(define none-is `(xInjD obl_msSet ,S ,(num 0) ,(num 0) (mEqTrd (opsSym ,(on 'anl 'anl 'anr)) anr)))
		(define (off value side)
			(let ((is (halves 'obl_msSet S 'obl_msSet value)))
				`(!! opsElim j1 (!! eximd n (exp (mpbird
					(Lsyl bcn_lastC (Lsyl bcn_sucIs (iand (iand ,(on 'anl 'anl 'anl 'anr) ,(on 'anr 'anl 'anl 'anr 'anl)) ,(fst is))))
					(iand (iand (Lsyl (!! bcn_member z t1) (iand ,(on 'anl 'anr 'anl) ,(on 'anr 'anl 'anl 'anl))) ,(on 'anr 'anl 'anl 'anr 'anr))
						(,side (iand ,(on 'anr 'anl 'anr) ,(snd is))))))))))
		(theorem F bcn_off ((D class) (j k set) (bound n set)) (str #"bcn_count D (ms j) k /\ pNat j -> E. n " (last "j" "k" "n"))
			(inverted `(sylc absurd (Lsyl bcn_sucSome ,(on 'anl 'anl 'anl 'anr)) ,(fst none-is)) (off 'obl_msSet 'orld) (off S 'orrd)))
		(theorem F bcn_zero ((D class) (k set)) #"bcn_count D mz k /\ T. -> k = mz"
			(let ((never (λ (value) `(!! opsElim j1 (!! opsElim n1 (exp (sylc absurd (Lsyl bcn_sucSome ,(on 'anr 'anl 'anl 'anr 'anl)) (opsSym ,(fst (halves (num 0) S 'obl_msSet value))))))))))
				(inverted (snd `(xInjD ,(num 0) ,S ,(num 0) ,(num 0) (mEqTrd (opsSym ,(on 'anl 'anl 'anr)) anr))) (never 'obl_msSet) (never S))))

		# --There is 1 count
		(define sole "A. m (bcn_count D J m -> m = N)")
		(def F local bcn_sole ((D J N class) (dummy m set)) wff sole)
		(theorem F bcn_soleIs ((D J N class) (bound m set)) (str sole " -> bcn_sole D J N") (named 'Lid))
		(theorem F bcn_soleOut ((D J N class) (bound m set)) (str "bcn_sole D J N -> " sole) (named 'Lid))
		(theorem F bcn_countNC ((D J N K class)) "N = K -> (bcn_count D J N <-> bcn_count D J K)" (proof (by congr)))
		(theorem F bcn_countBoth ((D J K N M class)) #"J = K /\ N = M -> (bcn_count D J N <-> bcn_count D K M)" (proof (by congr)))
		(theorem F bcn_soleAt ((D J N class) (k set)) #"bcn_sole D J N /\ bcn_count D J k -> k = N"
			(named `(!! opsUse m1 (La1i ,S) (mEqTrd (opsSym anr) (Lmpd (mpbird (Lsyl bcn_countNC anr) ,(pth (up 1) 'anr)) (Lsyl (!! eal m1) (Lsyl (!! bcn_soleOut m1) ,(pth (up 1) 'anl))))))))
		(define (only j n) (str "(pNat " n #" /\ (bcn_count D " j " " n #" /\ bcn_sole D " j " " n "))"))
		(def F local bcn_one ((D J class) (dummy n set)) wff (str "E. n " (only "J" "n")))
		(theorem F bcn_oneC ((D J K class)) "J = K -> (bcn_one D J <-> bcn_one D K)" (proof (by congr)))
		(theorem F bcn_onlyC ((D J N K class)) (str "N = K -> (" (only "J" "N") " <-> " (only "J" "K") ")") (proof (by congr)))
		(theorem F bcn_oneIs ((D J N class) (hN "xSet N")) (str (only "J" "N") " -> bcn_one D J") (named `(!! xPut n1 hN (mpbird (Lsyl bcn_onlyC anr) anl))))
		(theorem F bcn_oneOut ((D J class) (bound n set)) (str "bcn_one D J -> E. n " (only "J" "n")) (named 'Lid))
		(theorem F bcn_soleNone ((D class)) "bcn_sole D mz mz" (named '(ax_mp (!! ax_gen m1 (Lsyl bcn_zero (iand Lid (La1i tru)))) (!! bcn_soleIs m1))))
		(theorem F bcn_oneNone ((D class)) "bcn_one D mz" `(ax_mp (iani pZeroNat (iani bcn_none bcn_soleNone)) (bcn_oneIs ,(num 0))))
		(theorem F bcn_oneMore ((D class) (bound j set)) "pNat j -> bcn_one D j -> bcn_one D (ms j)"
			(let* ((count `(iand ,(on 'anl 'anr 'anr 'anl) (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anr 'anl)))) (now `(iand ,count anr))
					# in ((GIVEN /\ SIDE) /\ the other count) /\ its last step
					(was `(Lsyl bcn_soleAt (iand ,(on 'anl 'anl 'anl 'anr 'anr 'anr) ,(on 'anr 'anl 'anl)))) (side (on 'anl 'anl 'anr))
					(all (λ (body) `(Lsyl (!! bcn_soleIs m1) (!! iald m1 (exp (Lmpd (Lsyl (!! bcn_off n1) (iand anr ,(on 'anl 'anl 'anl 'anl))) (!! opsElim n1 (exp (Lmpd ,(on 'anr 'anr) ,body))))))))))
				(named `(exp (Lmpd (Lsyl (!! bcn_oneOut n) anr) (!! opsElim n (exp (casesda
					(Lsyl (bcn_oneIs obl_msSet) (iand (Lsyl bcn_sucNat ,(on 'anl 'anr 'anl)) (iand (Lsyl (!! bcn_moreIn j n) ,now)
						,(all `(eord (exp (mEqTrd anrr (Lsyl Tsuceq (Lsyl ,was anl)))) (exp (sylc absurd anrl (Lsyl ,side anl))))))))
					(Lsyl (bcn_oneIs xSetS) (iand ,(on 'anl 'anr 'anl) (iand (Lsyl (!! bcn_moreOut j n) ,now)
						,(all `(eord (exp (sylc absurd (Lsyl ,side anl) anrl)) (exp (mEqTrd anrr (Lsyl ,was anl))))))))))))))))
		(theorem F bcn_oneAt ((D J class)) "pNat J -> bcn_one D J" (named '(!! interpInd x1 y1 bcn_oneC bcn_oneC bcn_oneC bcn_oneC bcn_oneNone (!! bcn_oneMore y1))))
		(theorem F pub bcn_total ((D J class) (bound n set)) #"pNat J -> E. n (pNat n /\ bcn_count D J n)"
			(named '(Lmpd (Lsyl (!! bcn_oneOut n) bcn_oneAt) (!! eximd n (exp (iand anrl (Lsyl anl anrr)))))))
		(theorem F bcn_only ((D J class) (k l set)) #"pNat J /\ (bcn_count D J k /\ bcn_count D J l) -> pNat k /\ k = l"
			(named (let ((is (λ (p) `(Lsyl bcn_soleAt (iand (Lsyl anr anrr) (Lsyl ,p anl))))))
				`(Lmpd (Lsyl (!! bcn_oneOut n1) (Lsyl bcn_oneAt anl)) (!! opsElim n1 (exp
					(iand (mpbird (Lsyl bNatCong ,(is 'anrl)) anrl) (mEqTrd ,(is 'anrl) (opsSym ,(is 'anrr))))))))))
		(theorem F bcn_onceC ((A B K L class)) #"A = K /\ B = L -> (pNat A /\ A = B <-> pNat K /\ K = L)" (proof (by congr)))
		(theorem F pub bcn_once ((D J K L class) (hK "xSet K") (hL "xSet L")) #"pNat J /\ (bcn_count D J K /\ bcn_count D J L) -> pNat K /\ K = L"
			(named `(!! opsUse k1 (La1i hK) (!! opsUse l1 (La1i hL) (mpbid (Lsyl bcn_onceC (iand ,(at 2 1) ,(at 2 2))) (Lsyl bcn_only (iand ,(pth (up 2) 'anl)
				(iand (mpbird (Lsyl bcn_countNC ,(at 2 1)) ,(pth (up 2) 'anr 'anl)) (mpbird (Lsyl bcn_countNC ,(at 2 2)) ,(pth (up 2) 'anr 'anr))))))))))
))
