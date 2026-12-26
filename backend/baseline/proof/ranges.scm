# A loop of a row over the words from Lo to Hi, by 1 turn of it: rows that take names from the first words of their list have 2 such loops
(define-library (backend baseline proof ranges)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/ranges"))
		(import-unit F backend/baseline/proof/zeros:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))

		# --The block Bl at the word I is right for N steps, from any memory that differs by no octet
		(define (ok w i n) (str "blp_ok P L R Bl " w " (sxd_from1 (cgr_w " i " (cgr_w A (cgr_w Nn mz)))) b " n))
		(define (at n i) (str "blr_rangeAt P L R Bl M A Nn " n " " i " b"))
		(define at-text (str "A. w (blm_same mz M w -> " (ok "w" "I" "N") ")"))
		(def F local blr_rangeAt ((P L R Bl M A Nn N I class) (b set) (dummy w set)) wff at-text)
		(theorem F blr_rangeAtAll ((P L R Bl M A Nn N I class) (b set) (bound w set)) (str (at "N" "I") " -> " at-text) (named 'Lid))
		(theorem F blr_rangeAtOf ((P L R Bl M A Nn N I class) (b set) (bound w set)) (str at-text " -> " (at "N" "I")) (named 'Lid))
		(theorem F blr_rangeAtC ((P L R Bl M A Nn N I K J class) (b set)) (str #"N = K /\ I = J -> (" (at "N" "I") " <-> " (at "K" "J") ")") (proof (by congr)))
		# 1 turn takes T steps
		(define step-text (str #"A. i A. k ((((pNat i /\ ~ paLT i Lo) /\ paLT i Hi) /\ pNat k) /\ " (at "k" "(pAdd i u1)") " -> " (at "(pAdd T k)" "i") ")"))
		(define step "blr_rangeStep P L R Bl M A Nn T Lo Hi b")
		(def F local blr_rangeStep ((P L R Bl M A Nn T Lo Hi class) (b set) (dummy i k set)) wff step-text)
		(theorem F blr_rangeStepAll ((P L R Bl M A Nn T Lo Hi class) (b set) (bound i k set)) (str step " -> " step-text) (named 'Lid))
		(theorem F blr_rangeStepOf ((P L R Bl M A Nn T Lo Hi class) (b set) (bound i k set)) (str step-text " -> " step) (named 'Lid))

		# --With K words to go
		(define (from k) (str "blr_rangeFrom P L R Bl M A Nn T N Lo Hi " k " b"))
		(define from-text (str #"A. i ((pNat i /\ ~ paLT i Lo) /\ pAdd i K = Hi -> " (at "(pAdd (pMul T K) N)" "i") ")"))
		(define given (str #"((pNat T /\ pNat N) /\ (pNat Lo /\ pNat Hi)) /\ (" step #" /\ " (at "N" "Hi") ")"))
		(def F local blr_rangeFrom ((P L R Bl M A Nn T N Lo Hi K class) (b set) (dummy i set)) wff from-text)
		(theorem F blr_rangeFromAll ((P L R Bl M A Nn T N Lo Hi K class) (b set) (bound i set)) (str (from "K") " -> " from-text) (named 'Lid))
		(theorem F blr_rangeFromC ((P L R Bl M A Nn T N Lo Hi K J class) (b set)) (str "K = J -> (" (from "K") " <-> " (from "J") ")") (proof (by congr)))
		(theorem F blr_rangeSwap ((Z T N class)) #"(pNat Z /\ pNat T) /\ pNat N -> pAdd (pAdd Z T) N = pAdd T (pAdd Z N)" (proof (by lia)))
		(theorem F blr_rangeSum ((T K N class)) #"(pNat T /\ pNat K) /\ pNat N -> pAdd (pMul T (ms K)) N = pAdd T (pAdd (pMul T K) N)"
			'(mEqTrd (Lsyl Taddeq1 (sylc pMulS anll anlr)) (Lsyl blr_rangeSwap (iand (iand (sylc pMulNat anll anlr) anll) anr))))
		(theorem F blr_rangeNone ((T N class)) #"pNat T /\ pNat N -> pAdd (pMul T mz) N = N" '(mEqTrd (Lsyl Taddeq1 (Lsyl pMul0 anl)) (Lsyl blr_zeroPlus anr)))
		(theorem F blr_rangeNot ((I L class)) #"(pNat I /\ pNat L) /\ ~ paLT I L -> ~ paLT (pAdd I u1) L" (proof (by lia :cert ((0 1)))))
		(theorem F blr_rangeFirst ((P L R Bl M A Nn T N Lo Hi class) (b set) (bound i set)) (str given " -> " (from "mz"))
			(named `(!! iald i (exp (mpbird (Lsyl blr_rangeAtC (iand (Lsyl blr_rangeNone ,(on 'anl 'anl 'anl)) (Lsyl blr_turnLast (iand (iand ,(on 'anr 'anl 'anl) ,(on 'anl 'anl 'anr 'anr)) ,(on 'anr 'anr)))))
				,(on 'anl 'anr 'anr))))))
		(theorem F blr_rangeMore ((P L R Bl M A Nn T N Lo Hi K class) (b set) (bound i j k set)) (str "(" given #") /\ pNat K -> " (from "K") " -> " (from "(ms K)"))
			# in ((((GIVEN /\ K) /\ from K) /\ of i) /\ j = i + 1) /\ k = the steps to go
			(let* ((of (λ (p) `(Lsyl ,p (Lsyl anl (Lsyl anl (Lsyl anl anl)))))) (known (λ steps (of (apply on (cons 'anl steps))))) (nat-t (known 'anl 'anl 'anl)) (nat-n (known 'anl 'anl 'anr)) (nat-lo (known 'anl 'anr 'anl)) (nat-hi (known 'anl 'anr 'anr))
					(nat-k (of 'anr)) (i-of (λ steps (apply on (append '(anl anl anr) steps)))) (nat-i (i-of 'anl 'anl)) (low (i-of 'anl 'anr)) (sum (i-of 'anr)) (j-is 'anlr) (k-is 'anr)
					(nats `(iand (iand ,nat-i ,nat-k) ,nat-hi)))
				(named `(exp (!! iald i (exp (!! opsUse j (La1i blm_addSet) (!! opsUse k (La1i blm_addSet)
					(mpbird (Lsyl blr_rangeAtC (iand (mEqTrd (Lsyl blr_rangeSum (iand (iand ,nat-t ,nat-k) ,nat-n)) (opsSym (Lsyl Taddeq2 ,k-is))) ,same))
						(Lmpd (iand
								(iand (iand (iand ,nat-i ,low) (Lsyl blr_turnBelow (iand ,nats ,sum))) (mpbird (Lsyl bNatCong ,k-is) (sylc pAddNat (sylc pMulNat ,nat-t ,nat-k) ,nat-n)))
								(mpbid (Lsyl blr_rangeAtC (iand (opsSym ,k-is) ,j-is)) (Lmpd
									(iand (iand (mpbird (Lsyl bNatCong ,j-is) (Lsyl blr_stepNat ,nat-i)) (mpbird (noteqd ,(congr 'congr_paLT j-is same)) (Lsyl blr_rangeNot (iand (iand ,nat-i ,nat-lo) ,low))))
										(Lsyl blr_turnThen (iand ,nats (iand ,sum ,j-is))))
									(Lsyl (!! eal j) (Lsyl (!! blr_rangeFromAll j) ,(on 'anl 'anl 'anl 'anr))))))
							(Lsyl (!! eal k) (Lsyl (!! eal i) (Lsyl (!! blr_rangeStepAll i k) ,(known 'anr 'anl))))))))))))))
		(theorem F blr_range ((P L R Bl M A Nn T N Lo Hi D class) (b set) (bound x y i j k set) (hL "xSet Lo")) (str "(" given #") /\ (pNat D /\ pAdd Lo D = Hi) -> " (at "(pAdd (pMul T D) N)" "Lo"))
			(let ((lo-nat (on 'anl 'anl 'anl 'anr 'anl)))
				(named `(!! opsUse i (La1i hL) (mpbid (Lsyl blr_rangeAtC (iand ,same anr)) (Lmpd
					(iand (iand (mpbird (Lsyl bNatCong anr) ,lo-nat) (mpbird (noteqd ,(congr 'congr_paLT 'anr same)) (Lsyl ordIrrefl ,lo-nat))) (mEqTrd (Lsyl Taddeq1 anr) ,(on 'anl 'anr 'anr)))
					(Lsyl (!! eal i) (Lsyl (!! blr_rangeFromAll i) (Lsyl (Lmpd anrl (Lsyl
						(!! interpIndD x y blr_rangeFromC blr_rangeFromC blr_rangeFromC blr_rangeFromC (!! blr_rangeFirst i) (!! blr_rangeMore i j k)) anl)) anl)))))))))
	))
