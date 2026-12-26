# The block that makes a large integer: its digits, the lowest one first, and the top one isn't 0
(define-library (frontend lisp lower proof large)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) refl sym tr cases*)
		(only (frontend lisp push letters) mp* is-nat value digits number)
		(only (frontend lisp dialect every) every)
		(only (frontend sx baseline proof queue-calls) calls)
		(prefix (only (frontend lisp lower proof octets) F) frontend/lisp/lower/proof/octets:)
		(prefix (only (frontend lisp lower proof build) F) frontend/lisp/lower/proof/build:)
		(prefix (only (frontend lisp lower proof digittrim) F) frontend/lisp/lower/proof/digittrim:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/large"))
		(import-unit F frontend/lisp/lower/proof/octets:F)
		(import-unit F frontend/lisp/lower/proof/build:F)
		(import-unit F frontend/lisp/lower/proof/digittrim:F)
		(define V 'xSetS)
		(define OBJ (pS (num 1) V))
		(define ANYOBJ (pS ANY OBJ))
		(define (natn n) `(La1i ,(is-nat n)))
		(define (val n) `(La1i ,(value n)))
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define (term n) (if (= n 0) '(sx_Z) (list (if (even? n) 'sx_B0 'sx_B1) (term (quotient n 2)))))
		(define (set-of p) `(Lsyl sx_indSet ,p))
		(define (natv-nat p) `(Lsyl natvNat ,p))
		(define (under p) `(Lsyl ,p anl))
		(define (all . ps) (foldr (λ (p q) (if q `(iand ,p ,q) p)) #false ps))
		(define (left . ps) (fold (λ (p q) `(iand ,p ,q)) (car ps) (cdr ps)))
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) names))
		(define top (expt 2 31))

		(define consed '((sx_sized (sx_Cons D L)) (ws_isSet D) (ws_isSet L)))
		(generate F (λ (env mutation)
			(define kept '((ws_isSet A) (ws_isSet D)))
			(define whole `(wceq (nat_eq A ,(term top)) (sx_True)))
			(define none '(wceq (nat_eq D (sx_Z)) (sx_True)))
			(define (more name con last) (list name '(N A D) (append (list (list 'sx_isNat (list con 'N)) '(ws_isSet N)) kept (list last)) (list 's_lz_digits (list con 'N) 'A 'D)))
			(calls env '(s_lz_digits_v)
				(list
					(list 'lgdZeroNone '(A D) (append '((sx_isNat (sx_Z))) kept (list none)) '(s_lz_digits (sx_Z) A D))
					(list 'lgdZeroLast '(A D) (append '((sx_isNat (sx_Z))) kept (list (list 'wn none))) '(s_lz_digits (sx_Z) A D))
					(more 'lgdEvenFull 'sx_B0 whole) (more 'lgdEvenMore 'sx_B0 (list 'wn whole))
					(more 'lgdOddFull 'sx_B1 whole) (more 'lgdOddMore 'sx_B1 (list 'wn whole))
					'(lgdPutNil (N R) ((sx_sized (sx_Nil)) (ws_isSet N) (ws_isSet R)) (s_lz_put_digits (sx_Nil) N R))
					(list 'lgdPutCons '(D L N R) (append consed '((ws_isSet N) (ws_isSet R))) '(s_lz_put_digits (sx_Cons D L) N R))
					'(lgdLenNil () ((sx_sized (sx_Nil))) (list_len (sx_Nil)))))))

		# -- The number of the digits

		(define one (digits 1))
		(define eight (digits 8))
		(define full (digits top))
		(define (left-of n a d) (str "(pAdd (natv " d ") (pMul (natv " a ") (natv " n ")))"))
		(define weight '(La1i lzWeightNat))
		(define base '(La1i lzBaseNat))
		(define (times a b) `(sylc pMulNat ,a ,b))
		(define (plus a b) `(sylc pAddNat ,a ,b))
		(theorem F lgdMulC ((A B C D class)) #"A = C /\ B = D -> pMul A B = pMul C D" (proof (by congr)))
		(theorem F lgdAddC ((A B C D class)) #"A = C /\ B = D -> pAdd A B = pAdd C D" (proof (by congr)))
		(theorem F lgdMsC ((A B class)) #"A = B -> ms A = ms B" (proof (by congr)))
		(theorem F lgdTwice ((N class)) #"pNat N -> Tb0 N = pMul u2 N" (proof (by lia)))
		(theorem F lgdOdd ((N class)) #"pNat N -> Tb1 N = ms (Tb0 N)" (proof (by lia)))
		(theorem F lgdTwiceNat ((N class)) #"pNat N -> pNat (Tb0 N)" (proof (by lia)))
		(theorem F lgdTwiceTop () #"Tb0 u80000000 = u100000000" (proof (by lia)))
		(theorem F lgdSwap ((A N class)) #"pNat A /\ pNat N -> pMul A (Tb0 N) = pMul (Tb0 A) N"
			(tr '(Lsyl Tmuleq2 (Lsyl lgdTwice anr)) (tr (sym `(Dmulass anl ,(nat 2) anr))
				`(Lsyl lgdMulC (iand ,(tr `(Dmulcom anl ,(nat 2)) (sym '(Lsyl lgdTwice anl))) ,refl)))))
		(theorem F lgdOddSum ((D A T class)) #"(pNat D /\ pNat A) /\ pNat T -> pAdd D (pAdd T A) = pAdd (pAdd D A) T" (proof (by lia)))
		(theorem F lgdOddSwap ((D A N class)) #"(pNat D /\ pNat A) /\ pNat N -> pAdd D (pMul A (Tb1 N)) = pAdd (pAdd D A) (pMul (Tb0 A) N)"
			(let ((a (pth 'anl 'anr)) (two '(Lsyl lgdTwiceNat anr)))
				(tr `(Lsyl lgdAddC (iand ,refl ,(tr '(Lsyl Tmuleq2 (Lsyl lgdOdd anr)) (tr `(Lsyl lzMoreTimes (iand ,two ,a))
						`(Lsyl lgdAddC (iand ,(tr `(Dmulcom ,two ,a) `(Lsyl lgdSwap (iand ,a anr))) ,refl))))))
					`(Lsyl lgdOddSum (iand anl ,(times `(Lsyl lgdTwiceNat ,a) 'anr))))))
		(define twice (λ (a) `(Lsyl sxa_dblV ,a)))
		(define parts #"((sx_isNat A /\ sx_isNat D) /\ sx_isNat N)")
		(define a-of (pth 'anl 'anl))
		(define d-of (pth 'anl 'anr))
		(theorem F lgdEven ((N A D class)) (str parts #" /\ ~ N = sx_Z -> " (left-of "(sx_B0 N)" "A" "D") " = " (left-of "N" "(nat_dbl A)" "D"))
			(let ((a (under a-of)) (n (under 'anr)))
				`(Lsyl lgdAddC (iand ,refl ,(tr `(Lsyl Tmuleq2 (sylc natv_B0 ,n anr)) (tr `(Lsyl lgdSwap (iand ,(natv-nat a) ,(natv-nat n)))
					(sym `(Lsyl lgdMulC (iand ,(twice a) ,refl)))))))))
		(theorem F lgdOddLeft ((N A D class)) (str parts " -> " (left-of "(sx_B1 N)" "A" "D") " = " (left-of "N" "(nat_dbl A)" "(nat_add D A)"))
			(tr `(Lsyl lgdAddC (iand ,refl (Lsyl Tmuleq2 (Lsyl natv_B1 anr))))
				(tr `(Lsyl lgdOddSwap (iand (iand ,(natv-nat d-of) ,(natv-nat a-of)) ,(natv-nat 'anr)))
					(sym `(Lsyl lgdAddC (iand (sylc sxa_addV ,d-of ,a-of) (Lsyl lgdMulC (iand ,(twice a-of) ,refl))))))))
		(theorem F lgdOneTimes ((N class)) #"pNat N -> pAdd mz (pMul u1 N) = N" (proof (by lia)))
		(theorem F lgdOneLeft ((N class)) (str "sx_isNat N -> " (left-of "N" one "sx_Z") " = natv N")
			(tr `(Lsyl lgdAddC (iand ,(val 0) (Lsyl lgdMulC (iand ,(val 1) ,refl)))) '(Lsyl lgdOneTimes natvNat)))
		(theorem F lgdFullLeft ((N A D class))
			(str parts #" /\ natv A = u80000000 -> " (left-of "N" "(nat_dbl A)" "D") " = pAdd (natv D) (pMul " (left-of "N" one "sx_Z") " lz_base)")
			(let ((a (under a-of)) (n (under 'anr)))
				`(Lsyl lgdAddC (iand ,refl ,(tr `(Lsyl lgdMulC (iand ,(tr (twice a) (tr '(Lsyl Tb0eq anr) '(La1i lgdTwiceTop))) ,refl))
					(tr `(Dmulcom ,base ,(natv-nat n)) (sym `(Lsyl lgdMulC (iand (Lsyl lgdOneLeft ,n) ,refl)))))))))
		(theorem F lgdNoTimes ((A D class)) #"pNat A /\ pNat D -> pAdd D (pMul A mz) = D" (proof (by lia)))
		(theorem F lgdNoneTimes ((B D class)) #"pNat B /\ pNat D -> pAdd D (pMul mz B) = D" (proof (by lia)))
		(theorem F lgdZeroLeft ((A D class)) (str #"sx_isNat A /\ sx_isNat D -> " (left-of "sx_Z" "A" "D") " = natv D")
			(tr `(Lsyl lgdAddC (iand ,refl (Lsyl Tmuleq2 ,(val 0)))) `(Lsyl lgdNoTimes (iand ,(natv-nat 'anl) ,(natv-nat 'anr)))))

		# -- The units inside of a digit

		(define unit-row (λ (a) (str "pMul U (pow2 " a ") = u80000000")))
		(def F local lgdUnit ((U class) (dummy a set)) wff (str #"E. a (finiteNat a /\ " (unit-row "a") ")"))
		(theorem F lgdUnitE ((U class) (bound a set)) (str #"lgdUnit U -> E. a (finiteNat a /\ " (unit-row "a") ")") 'Lid)
		(theorem F lgdUnitI ((U class) (bound a set)) (str #"E. a (finiteNat a /\ " (unit-row "a") ") -> lgdUnit U") 'Lid)
		(theorem F lgdUnitC ((U W class)) "U = W -> (lgdUnit U <-> lgdUnit W)" (proof (by congr)))
		(theorem F lgdUnitAt ((U A class) (bound a set)) (str #"pNat A /\ " (unit-row "A") " -> lgdUnit U")
			`(!! opsUseNat a anl (Lsyl (!! lgdUnitI a) (Lsyl (!! iex a) (iand ,(fst 'anr) ,(tr `(Lsyl Tmuleq2 (Lsyl xPow ,(snd 'anr))) (snd 'anl)))))))
		(theorem F lgdUnitIn ((U A class)) (str #"pNat A /\ " (unit-row "A") " -> lgdUnit U") (named '(!! lgdUnitAt a)))
		(define pow-none `(ax_mp ,(bkM-nat 2) word_powZero))
		(define (pow-next p) `(Lmpd ,p (La1i (ax_mp ,(bkM-nat 2) word_powSucc))))
		(theorem F lgdTimesOne ((U class)) #"pNat U -> pMul U (ms mz) = U" (proof (by lia)))
		(theorem F lgdUnitTop () "lgdUnit u80000000"
			`(ax_mp (iani ,(bkM-nat 0) (mEqTr (ax_mp ,pow-none Tmuleq2) (ax_mp ,(bkM-nat top) lgdTimesOne))) lgdUnitIn))
		(theorem F lgdHalves ((U A class)) #"pNat U /\ pNat A -> pMul U (pow2 (ms A)) = pMul (Tb0 U) (pow2 A)"
			(let ((p '(La1i word_powNat)))
				(tr `(Lsyl Tmuleq2 ,(tr (pow-next 'anr) (tr `(Dmulcom ,p ,(nat 2)) (sym `(Lsyl lgdTwice ,p))))) `(Lsyl lgdSwap (iand anl ,p)))))
		(theorem F lgdUnitHalf ((U class) (bound a set)) #"pNat U /\ lgdUnit (Tb0 U) -> lgdUnit U"
			(uses '(a) '(Lsyl (!! lgdUnitE a) anr) (let ((a `(Lsyl indNatCv ,(fst 'anr))))
				`(Lsyl lgdUnitIn (iand (Lsyl pSuccNat ,a) ,(tr `(Lsyl lgdHalves (iand ,(pth 'anl 'anl) ,a)) (snd 'anr)))))))
		(theorem F lgdUnitHalfAt ((U class)) #"pNat U /\ lgdUnit (Tb0 U) -> lgdUnit U" (named '(!! lgdUnitHalf a)))
		(theorem F lgdUnitOne () "lgdUnit u1"
			(let loop ((k 0)) (if (= k 31) 'lgdUnitTop `(ax_mp (iani ,(bkM-nat (expt 2 k)) ,(loop (+ k 1))) lgdUnitHalfAt))))
		(theorem F lgdSplitE ((A class) (bound k set)) #"word_split A -> A = mz \/ E. k (finiteNat k /\ A = ms k)" 'Lid)
		(theorem F lgdUnitMore ((U class) (bound a k set)) #"(pNat U /\ lgdUnit U) /\ ~ U = u80000000 -> lgdUnit (Tb0 U)"
			(uses '(a) `(Lsyl (!! lgdUnitE a) ,(pth 'anl 'anr))
				(let* ((u (λ (d) `(Lsyl ,(pth 'anl 'anl) ,(up d)))) (is (λ (d) (snd (at d 1)))))
					(split-ex `(Lsyl (!! lgdSplitE k) (Lsyl word_splitNat (Lsyl indNatCv ,(fst 'anr))))
						`(sylc absurd ,(snd (up 2)) ,(tr (sym (tr `(Lsyl Tmuleq2 ,(tr '(Lsyl xPow anr) `(La1i ,pow-none))) `(Lsyl lgdTimesOne ,(u 2)))) (is 2)))
						'(k)
						(let ((k `(Lsyl indNatCv ,(fst 'anr))))
							`(Lsyl lgdUnitIn (iand ,k ,(tr (sym (tr `(Lsyl Tmuleq2 (Lsyl xPow ,(snd 'anr))) `(Lsyl lgdHalves (iand ,(u 2) ,k)))) (is 2)))))))))
		(theorem F lgdUnitMoreAt ((U class)) #"(pNat U /\ lgdUnit U) /\ ~ U = u80000000 -> lgdUnit (Tb0 U)" (named '(!! lgdUnitMore a k)))
		(theorem F lgdNotLess ((A B C class)) "A = B -> (~ paLT A C <-> ~ paLT B C)" (proof (by congr)))
		(theorem F lgdUnitLow ((U class) (bound a set)) #"pNat U /\ lgdUnit U -> ~ paLT u80000000 U"
			(uses '(a) '(Lsyl (!! lgdUnitE a) anr)
				`(mpbid (Lsyl lgdNotLess ,(snd 'anr)) ,(mp* 'abpT_mulGe (pth 'anl 'anl) '(La1i word_powNat) `(Lsyl abpT_pwPos (Lsyl indNatCv ,(fst 'anr)))))))
		(theorem F lgdUnitLowAt ((U class)) #"pNat U /\ lgdUnit U -> ~ paLT u80000000 U" (named '(!! lgdUnitLow a)))
		(theorem F lgdInDigit ((D U class)) #"((pNat D /\ pNat U) /\ paLT D U) /\ ~ paLT u80000000 U -> paLT D u100000000" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lgdLessTwice ((D U class)) #"(pNat D /\ pNat U) /\ paLT D U -> paLT D (Tb0 U)" (proof (by lia :cert ((0 1)))))
		(theorem F lgdSumTwice ((D U class)) #"(pNat D /\ pNat U) /\ paLT D U -> paLT (pAdd D U) (Tb0 U)" (proof (by lia :cert ((0 1)))))

		# -- The top digit

		(define high (λ (n) (str "((finiteNat " n " /\\ M = ms " n ") /\\ ~ paLT Z (lz_weight " n "))")))
		(def F local lgdHigh ((M Z class) (dummy m set)) wff (str #"(M = mz /\ Z = mz) \/ E. m " (high "m")))
		(theorem F lgdHighE ((M Z class) (bound m set)) (str #"lgdHigh M Z -> (M = mz /\ Z = mz) \/ E. m " (high "m")) 'Lid)
		(theorem F lgdHighI ((M Z class) (bound m set)) (str "E. m " (high "m") " -> lgdHigh M Z") '(orrd Lid))
		(theorem F lgdHighFrom ((M Z class) (bound m set)) (str #"(M = mz /\ Z = mz) \/ E. m " (high "m") " -> lgdHigh M Z") 'Lid)
		(theorem F lgdHighNo ((M Z class) (bound m set)) #"M = mz /\ Z = mz -> lgdHigh M Z" '(Lsyl (!! lgdHighFrom m) (orld Lid)))
		(theorem F lgdHighNone ((M Z class)) #"M = mz /\ Z = mz -> lgdHigh M Z" (named '(!! lgdHighNo m)))
		(theorem F lgdHighC ((M Z K D class)) #"M = K /\ Z = D -> (lgdHigh M Z <-> lgdHigh K D)" (proof (by congr)))
		(theorem F lgdHighRowC ((M Z N class) (m set)) (str #"m = N -> ((M = ms m /\ ~ paLT Z (lz_weight m)) <-> (M = ms N /\ ~ paLT Z (lz_weight N)))") (proof (by congr)))
		(theorem F lgdHighAt ((M Z N class) (bound m set)) #"pNat N /\ (M = ms N /\ ~ paLT Z (lz_weight N)) -> lgdHigh M Z"
			`(!! opsUseNat m anl ,(note `(mpbird (Lsyl lgdHighRowC ,(snd 'anr)) (Lsyl anr anl))
				`(Lsyl (!! lgdHighI m) (Lsyl (!! iex m) (iand (iand ,(fst (at 2 1)) ,(fst 'anr)) ,(snd 'anr)))))))
		(theorem F lgdHighIn ((M Z N class)) #"pNat N /\ (M = ms N /\ ~ paLT Z (lz_weight N)) -> lgdHigh M Z" (named '(!! lgdHighAt m)))
		(theorem F lgdLeast ((Z class)) #"pNat Z /\ ~ paLT mz Z -> Z = mz"
			`(Lmpd (sylc word_compare ,(nat 0) anl) (eord
				(exp (Lmpd (bytes_leCases ,(pth 'anl 'anl) anr) (eord (exp anr) (exp (sylc absurd (Lsyl (Lsyl lzvLeast ,(pth 'anl 'anl)) anl) anr)))))
				(exp (sylc absurd ,(pth 'anl 'anr) anr)))))
		(theorem F lgdUnderOne ((Z class)) #"pNat Z /\ paLT Z (ms mz) -> ~ paLT mz Z" (proof (by lia :cert ((0 1)))))
		(theorem F lgdSome ((Z class)) #"pNat Z /\ ~ Z = mz -> ~ paLT Z (ms mz)"
			`(mtand anr (Lsyl lgdLeast (iand ,(pth 'anl 'anl) (Lsyl lgdUnderOne (iand ,(pth 'anl 'anl) anr))))))
		(theorem F lgdAbove ((D Z P class)) #"(pNat D /\ pNat Z) /\ (pNat P /\ ~ paLT Z P) -> ~ paLT (pAdd D (pMul Z u100000000)) (pMul P u100000000)" (proof (by lia :cert ((0 4294967296)))))
		(theorem F lgdNotOver ((A B C class)) "B = C -> (~ paLT A B <-> ~ paLT A C)" (proof (by congr)))
		(define more "(pAdd D (pMul Z lz_base))")
		(theorem F lgdHighMore ((D Z M class) (bound m set)) (str #"((pNat D /\ pNat Z) /\ ~ " more #" = mz) /\ lgdHigh M Z -> lgdHigh (ms M) " more)
			(let* ((ds (λ (d) `(Lsyl ,(pth 'anl 'anl) ,(up d)))) (sum (λ (d) (plus (fst (ds d)) (times (snd (ds d)) base)))) (m `(Lsyl indNatCv ,(pth 'anr 'anl 'anl))))
				(split-ex '(Lsyl (!! lgdHighE m) anr)
					`(Lsyl lgdHighIn (iand ,(nat 0) (iand (Lsyl lgdMsC ,(fst 'anr))
						(mpbird (Lsyl lgdNotOver (La1i lzWeightNone)) (Lsyl lgdSome (iand ,(sum 1) ,(pth 'anl 'anl 'anr)))))))
					'(m)
					`(Lsyl lgdHighIn (iand (Lsyl pSuccNat ,m) (iand (Lsyl lgdMsC ,(pth 'anr 'anl 'anr))
						(mpbird (Lsyl lgdNotOver (Lsyl lzWeightNext ,m)) (Lsyl lgdAbove (iand ,(ds 1) (iand ,weight ,(snd 'anr)))))))))))
		(theorem F lgdHighMoreAt ((D Z M class)) (str #"((pNat D /\ pNat Z) /\ ~ " more #" = mz) /\ lgdHigh M Z -> lgdHigh (ms M) " more) (named '(!! lgdHighMore m)))

		# -- An object with the word and the first digits

		(define filled
			(flat #"((lz_makingOf K h mz (lz_room G) (lz_empty mz) d o /\ (((lz_roomFor d G /\ bytes_seq d (lz_room G)) /\ mem_raw_loadRel d mz u8 W) /\ lz_digits d A Y)) /\
				(skv_is f u1 (pr yo_any (yo_ofObj o)) /\ skv_is f u2 (pr yo_any (yo_ofObj z))) -> skr_run I T P X h M f J B)"))
		(define (filled-of k a y j) (str "lgdFilled I T P X M B " k " G W " a " " y " " j " o z"))
		(def F local lgdFilled ((I T P X M B K G W A Y J class) (o z set) (dummy h d f set)) wff (str "A. h A. d A. f " filled))
		(theorem F lgdFilledE ((I T P X M B K G W A Y J class) (o z set) (bound h d f set)) (str (filled-of "K" "A" "Y" "J") " -> " filled) (all-of '(h d f) 'Lid))
		(theorem F lgdFilledI ((I T P X M B K G W A Y J class) (o z set) (bound h d f set)) (str "A. h A. d A. f " filled " -> " (filled-of "K" "A" "Y" "J")) 'Lid)
		(define (carried rule p) `(Lsyl (,rule ,ANYOBJ) (iand ,(snd 'anr) ,p)))
		(theorem F lgdPlaceLow ((A G class)) #"(pNat A /\ (pNat G /\ paLT G u8000000)) /\ paLT A G -> paLT (pMul u8 (ms A)) word_mod64" (proof (by lia :cert ((1 8) (0 8)))))
		(theorem F lgdStoreC ((D V U Z E class)) "V = U -> (mem_raw_storeRel D V u8 Z E <-> mem_raw_storeRel D U u8 Z E)" (proof (by congr)))
		(theorem F lgdBitsC ((A B class)) "A = B -> (yb_bits u40 A <-> yb_bits u40 B)" (proof (by congr)))
		(define grown "(pAdd Y (pMul D (lz_weight A)))")
		(define put-given (flat #"((((pNat G /\ paLT G u8000000) /\ paLT A G) /\ V = lz_digitPlace A) /\ (pNat D /\ paLT D lz_base))"))
		(theorem F lgdPut ((I T P X M B K G W A Y V D J class) (o z set) (bound h d f h1 d1 f1 set) (hV #"xSet V") (hD #"xSet D") (hJ #"xSet J"))
			(str put-given " /\\ " (filled-of "K" "(ms A)" grown "J") " -> " (filled-of "K" "A" "Y" "(lz_storeWord V D J)"))
			(let* ((has (λ (d . path) (apply pth (cons (at d 1) path)))) (given (λ (d . path) (apply pth (cons (up d) (cons 'anl path)))))
					(making (λ (d) (has d 'anl 'anl))) (room (λ (d) (has d 'anl 'anr 'anl 'anl 'anl))) (seq (λ (d) (has d 'anl 'anr 'anl 'anl 'anr)))
					(load (λ (d) (has d 'anl 'anr 'anl 'anr))) (low (λ (d) (has d 'anl 'anr 'anr)))
					(a (λ (d) (fst `(Lsyl lz_digitsNat ,(low d))))) (less (λ (d) (given d 'anl 'anl 'anr))) (g (λ (d) (given d 'anl 'anl 'anl))) (is (λ (d) (given d 'anl 'anr)))
					(digit (λ (d) (given d 'anr))) (roomy (λ (d) `(iand ,(room d) (iand ,(a d) ,(less d)))))
					(store `(mpbid (Lsyl lgdStoreC ,(is 2)) ,(pth 'anr 'anl 'anr)))
					(put `(Lsyl lz_digitPut (iand (iand ,(roomy 2) ,(digit 2)) ,store))))
				`(Lsyl (!! lgdFilledI h d f) ,(all-in '(h d f)
					`(!! lz_storeRun h1 d1 f1 ,V hV hD hJ
						(iand (iand ,(has 1 'anr 'anl) ,(making 1)) (iand
							(iand (mpbird (Lsyl lgdBitsC ,(is 1)) (Lsyl skxBits (iand (Lsyl lz_digitPlaceNat ,(a 1)) (Lsyl lgdPlaceLow (iand (iand ,(a 1) ,(g 1)) ,(less 1))))))
								(Lsyl skxBits (iand ,(fst (digit 1)) (Lsyl lzBaseLow ,(digit 1)))))
							,(map-ex '(d1) `(Lsyl (!! lz_digitFits d1 ,V) (iand ,(roomy 1) ,(digit 1))) `(mpbird (Lsyl lgdStoreC ,(is 2)) anr))))
						(Lmpd
							(iand
								(iand ,(pth 'anr 'anl 'anl)
									(iand
										(iand (iand ,(fst put) (Lsyl lz_digitSeq (iand (iand ,(roomy 2) ,store) ,(seq 2)))) (Lsyl lz_digitHead (iand (iand ,(a 2) ,store) ,(load 2))))
										(Lsyl lz_digitsMore (iand
											(Lsyl lz_digitsKeep (iand (Lsyl lz_digitsButSame (iand ,(snd (snd put)) (iand ,(a 2) (Lsyl ordIrrefl ,(a 2))))) ,(low 2)))
											,(fst (snd put))))))
								(iand ,(carried 'lzCarriesOne (has 2 'anr 'anl)) ,(carried 'lzCarriesTwo (has 2 'anr 'anr))))
							(Lsyl (!! lgdFilledE h1 d1 f1) (Lsyl anr ,(up 2)))))))))

		# Behind the first digits A, which have the number Y, the body F puts the others up to the number Z and goes on with J
		(define fills (str "(" (filled-of "k" "G" "Z" "J") " -> " (filled-of "k" "A" "Y" "F") ")"))
		(def F local lgdFills ((I T P X M B G W A Y Z J F class) (dummy k o z set)) wff (str "A. k A. o A. z " fills))
		(define (fills-of a y z j f) (str "lgdFills I T P X M B G W " a " " y " " z " " j " " f))
		(theorem F lgdFillsE ((I T P X M B G W A Y Z J F class) (bound k o z set)) (str (fills-of "A" "Y" "Z" "J" "F") " -> " fills) (all-of '(k o z) 'Lid))
		(theorem F lgdFillsI ((I T P X M B G W A Y Z J F class) (bound k o z set)) (str "A. k A. o A. z " fills " -> " (fills-of "A" "Y" "Z" "J" "F")) 'Lid)
		(theorem F lgdFillsC ((I T P X M B G W A Y Z J F A1 Z1 J1 F1 class))
			(str #"(A = A1 /\ Z = Z1) /\ (J = J1 /\ F = F1) -> (" (fills-of "A" "Y" "Z" "J" "F") " <-> " (fills-of "A1" "Y" "Z1" "J1" "F1") ")") (proof (by congr)))
		(theorem F lgdFillsNone ((I T P X M B G W Y J class) (bound k o z set)) (fills-of "G" "Y" "Y" "J" "J")
			`(ax_mp (!! ax_gen k (!! ax_gen o (!! ax_gen z id))) (!! lgdFillsI k o z)))
		(theorem F lgdFillsNoneAt ((I T P X M B G W Y J class)) (fills-of "G" "Y" "Y" "J" "J") (named '(!! lgdFillsNone k o z)))
		(define fills-put (str put-given " /\\ " (fills-of "(ms A)" grown "Z" "J" "F") " -> " (fills-of "A" "Y" "Z" "J" "(lz_storeWord V D F)")))
		(theorem F lgdFillsPut ((I T P X M B G W A Y Z V D J F class) (bound k o z h d f h1 d1 f1 set) (hV #"xSet V") (hD #"xSet D") (hF #"xSet F")) fills-put
			`(Lsyl (!! lgdFillsI k o z) ,(all-in '(k o z)
				`(Lsyl (!! lgdPut h d f h1 d1 f1 hV hD hF) (iand ,(pth 'anl 'anl) (Lmpd anr (Lsyl (!! lgdFillsE k o z) ,(pth 'anl 'anr))))))))
		(theorem F lgdFillsPutAt ((I T P X M B G W A Y Z V D J F class) (hV #"xSet V") (hD #"xSet D") (hF #"xSet F")) fills-put (named '(!! lgdFillsPut k o z h d f h1 d1 f1 hV hD hF)))

		# -- The digits of a list

		(define len-of (λ (l) (str "(natv (list_len " l "))")))
		(define (given l) (str #"(((pNat G /\ paLT G u8000000) /\ sx_isOTerm R) /\ (((sx_isNat N /\ natv N = lz_digitPlace Q) /\ (pNat Q /\ pNat Y)) /\ pAdd Q " (len-of l) " = G))"))
		(define end "(pAdd Y (pMul Z (lz_weight Q)))")
		(define done (str "lgdHigh " (len-of "L") #" Z /\ (" (given "L") " -> " (fills-of "Q" "Y" end "(yod_term R)" "(yod_term (s_lz_put_digits L N R))") ")"))
		(define (done-of l n q y z) (str "lgdDone I T P X M B G W R " l " " n " " q " " y " " z))
		(def F local lgdDone ((I T P X M B G W R L N Q Y Z class)) wff done)
		(theorem F lgdDoneE ((I T P X M B G W R L N Q Y Z class)) (str (done-of "L" "N" "Q" "Y" "Z") " -> " done) 'Lid)
		(theorem F lgdDoneI ((I T P X M B G W R L N Q Y Z class)) (str done " -> " (done-of "L" "N" "Q" "Y" "Z")) 'Lid)
		(theorem F lgdDoneC ((I T P X M B G W R L N Q Y Z K D class)) (str #"L = K /\ Z = D -> (" (done-of "L" "N" "Q" "Y" "Z") " <-> " (done-of "K" "N" "Q" "Y" "D") ")") (proof (by congr)))
		(define nil-sized '(ax_mp sx_isList_Nil (ax_mp sxt_NatSized sx_isListSized)))
		(theorem F lgdNoLen () (str (len-of "sx_Nil") " = mz") `(mEqTr (ax_mp (ax_mp ,nil-sized lgdLenNil) natvEq) ,(value 0)))
		(theorem F lgdPlus0 ((Q class)) "pNat Q -> pAdd Q mz = Q" (proof (by lia)))
		(define given-g '(anl anl)) (define given-r '(anl anr)) (define given-n '(anr anl anl anl)) (define given-at '(anr anl anl anr))
		(define given-q '(anr anl anr anl)) (define given-y '(anr anl anr anr)) (define given-is '(anr anr))
		(theorem F lgdDoneNil ((I T P X M B G W R N Q Y class)) (done-of "sx_Nil" "N" "Q" "Y" "mz")
			(let ((g (λ (path) (apply pth path))))
				`(ax_mp (iani (ax_mp (iani lgdNoLen mEqId) lgdHighNone)
						(mpbird
							(Lsyl lgdFillsC (iand
								(iand ,(tr (sym (tr `(Lsyl Taddeq2 (La1i lgdNoLen)) `(Lsyl lgdPlus0 ,(g given-q)))) (g given-is)) (Lsyl lgdNoneTimes (iand ,weight ,(g given-y))))
								(iand ,refl (Lsyl lzoTermC (Lsyl lgdPutNil ,(left `(La1i ,nil-sized) (set-of (g given-n)) (set-of (g given-r))))))))
							(La1i lgdFillsNoneAt)))
					lgdDoneI)))

		(theorem F lgdNextPlace ((Q class)) "pNat Q -> pAdd u8 (pMul u8 (ms Q)) = pMul u8 (ms (ms Q))" (proof (by lia)))
		(theorem F lgdNextCount ((Q M G class)) #"(pNat Q /\ pNat M) /\ pAdd Q (ms M) = G -> pAdd (ms Q) M = G" (proof (by lia :cert ((0 1)))))
		(theorem F lgdCountLess ((Q M G class)) #"(pNat Q /\ pNat M) /\ pAdd Q (ms M) = G -> paLT Q G" (proof (by lia :cert ((0 1)))))
		(theorem F lgdEndC ((Y Z W P class)) "W = P -> pAdd Y (pMul Z W) = pAdd Y (pMul Z P)" (proof (by congr)))
		(define cons-digit #"((sx_isNat D /\ paLT (natv D) lz_base) /\ sx_isList sxt_Nat L)")
		(define sum-of "(pAdd (natv D) (pMul Z lz_base))")
		(define next-y "(pAdd Y (pMul (natv D) (lz_weight Q)))")
		(define next-n (str "(nat_add " eight " N)"))
		(theorem F lgdDoneCons ((I T P X M B G W R L N Q Y Z D class))
			(str "(" cons-digit #" /\ (pNat Z /\ ~ " sum-of #" = mz)) /\ " (done-of "L" next-n "(ms Q)" next-y "Z") " -> " (done-of "(sx_Cons D L)" "N" "Q" "Y" sum-of))
			(let* ((d (pth 'anl 'anl 'anl 'anl)) (small (pth 'anl 'anl 'anl 'anr)) (l (pth 'anl 'anl 'anr)) (z (pth 'anl 'anr 'anl)) (some (pth 'anl 'anr 'anr)) (rest '(Lsyl lgdDoneE anr))
					(list-ty `(sylc list_lenTy ,l (La1i sxt_NatSized)))
					(facts `(iand (iand (Lsyl (ax_mp sxt_NatSized sx_isListSized) (sylc sx_isList_Cons (Lsyl sx_isNat_el ,d) ,l)) ,(set-of d)) (Lsyl sx_indSet ,l)))
					(len (tr `(Lsyl natvEq (Lsyl lzoLenC ,facts)) `(Lsyl sxa_incV ,list-ty)))
					(g (λ (path) (apply pth (cons 'anr path)))) (n (g given-n)) (q (g given-q)) (y (g given-y)) (r (g given-r)) (m (natv-nat (under list-ty)))
					(is (tr `(Lsyl Taddeq2 ,(sym (under len))) (g given-is))) (counts `(iand (iand ,q ,m) ,is))
					(n-ty `(sylc nat_addTy ,(natn 8) ,n)) (zn (under z)) (dn (natv-nat (under d))))
				`(Lsyl lgdDoneI (iand
					(mpbird (Lsyl lgdHighC (iand ,len ,refl)) (Lsyl lgdHighMoreAt (iand (iand (iand ,(natv-nat d) ,z) ,some) ,(fst rest))))
					(exp (mpbird
						(Lsyl lgdFillsC (iand
							(iand ,refl
								,(sym (tr `(Lsyl lgdEndC (Lsyl lzWeightNext ,q)) `(Lsyl lzRestSum (iand (iand (iand ,y ,dn) (iand ,zn ,weight)) ,base)))))
							(iand ,refl
								,(tr `(Lsyl lzoTermC (Lsyl lgdPutCons ,(left (under facts) (set-of n) (set-of r))))
									`(Lsyl lz_termPut (iand (iand ,n ,(under d)) ,(mp* 's_lz_put_digitsTy (under l) n-ty r)))))))
						(Lsyl (lgdFillsPutAt sxd_natvSet sxd_natvSet lzoTermSet) (iand
							(iand (iand (iand ,(g given-g) (Lsyl lgdCountLess ,counts)) ,(g given-at)) (iand ,dn ,(under small)))
							(Lmpd
								(iand (iand ,(g given-g) ,r) (iand
									(iand
										(iand ,n-ty ,(tr `(sylc sxa_addV ,(natn 8) ,n) (tr `(Lsyl lgdAddC (iand ,(val 8) ,(g given-at))) `(Lsyl lgdNextPlace ,q))))
										(iand (Lsyl pSuccNat ,q) ,(plus y (times dn weight))))
									(Lsyl lgdNextCount ,counts)))
								,(under (snd rest)))))))))))

		# -- The induction

		(define side (λ (a d) (str "((sx_isNat " a " /\\ sx_isNat " d ") /\\ (lgdUnit (natv " a ") /\\ paLT (natv " d ") (natv " a ")))")))
		(define digits-of (λ (n a d) (str "(s_lz_digits " n " " a " " d ")")))
		(define fixed '(I T P X M B G W R))
		(define F (every F 'lgdGo fixed '(a w i q x) (λ (k a w i q x) (str (side a w) " -> " (done-of (digits-of k a w) i q x (left-of k a w))))))
		(define go-all (λ (n) (str "lgdGoAll I T P X M B G W R " n)))
		(theorem F lgdSideOne () (side one "sx_Z")
			`(iani (iani ,(is-nat 1) ,(is-nat 0)) (iani (mpbir (ax_mp ,(value 1) lgdUnitC) lgdUnitOne)
				(mpbir (ax_mp ,(value 0) word_ltCongL) (mpbir (ax_mp ,(value 1) ordLtCongR) ,(bkM-lt 0 1))))))
		(theorem F lgdNoLow ((D Z class)) #"(pNat D /\ pNat Z) /\ pAdd D (pMul Z u100000000) = mz -> ~ paLT mz D" (proof (by lia :cert ((0 1)))))
		(theorem F lgdNoRest ((D Z class)) #"(pNat D /\ pNat Z) /\ pAdd D (pMul Z u100000000) = mz -> ~ paLT mz Z" (proof (by lia :cert ((0 1)))))
		(theorem F lgdNonZero ((D Z class)) #"(pNat D /\ pNat Z) /\ pAdd D (pMul Z lz_base) = mz -> D = mz /\ Z = mz"
			(named `(iand (Lsyl lgdLeast (iand ,(pth 'anl 'anl) lgdNoLow)) (Lsyl lgdLeast (iand ,(pth 'anl 'anr) lgdNoRest)))))
		(theorem F lgdNatZero ((N class)) #"sx_isNat N /\ natv N = mz -> N = sx_Z" `(Lmpd ,(tr 'anr (sym (val 0))) ,(mp* 'natvInj 'anl (natn 0))))
		(define eq-full (str "nat_eq A " full " = sx_True"))
		(define on-given
			(str "((sx_isNat N /\\ " (go-all "N") #") /\ ((sx_isNat A /\ sx_isNat D) /\ (lgdUnit (natv A) /\ paLT (natv D) (Tb0 (natv A))))) /\ ((("
				eq-full " -> L = sx_Cons D " (digits-of "N" one "sx_Z") #") /\ (~ " eq-full " -> L = " (digits-of "N" "(nat_dbl A)" "D") #")) /\ ~ (natv D = mz /\ N = sx_Z))"))
		(theorem F lgdOn ((I T P X M B G W R N A D L J Q Y class) (bound a w i q x set) (hA #"xSet A") (hD #"xSet D") (hJ #"xSet J") (hQ #"xSet Q") (hY #"xSet Y"))
			(str on-given " -> " (done-of "L" "J" "Q" "Y" (left-of "N" "(nat_dbl A)" "D")))
			(let* ((n (under (pth 'anl 'anl 'anl))) (every (under (pth 'anl 'anl 'anr))) (a (under (pth 'anl 'anr 'anl 'anl))) (d (under (pth 'anl 'anr 'anl 'anr)))
					(inside (under (pth 'anl 'anr 'anr 'anl))) (less (under (pth 'anl 'anr 'anr 'anr))) (some (under (pth 'anr 'anr)))
					(same `(sylc sxa_eqV ,a ,(natn top))) (is-top (tr `(Lsyl natvEq (mpbid ,same anr)) (val top)))
					(not-top `(mtand anr (mpbird (Lsyl (sylc sxa_eqV ,a ,(natn top)) anl) ,(mp* 'natvInj `(Lsyl ,a anl) (natn top) (tr 'anr (sym (val top)))))))
					(rest (mp* 's_lz_digitsTy n (natn 1) (natn 0))) (z `(mpbird (Lsyl bNatCong (Lsyl lgdOneLeft ,n)) ,(natv-nat n)))
					(none `(Lsyl lgdNonZero (iand (iand ,(natv-nat (under d)) ,(under z)) anr))))
				`(casesda
					(mpbird (Lsyl lgdDoneC (iand (Lmpd anr ,(under (pth 'anr 'anl 'anl))) (Lsyl lgdFullLeft (iand (iand (iand ,a ,d) ,n) ,is-top))))
						(Lsyl lgdDoneCons (iand
							(iand
								(iand (iand ,d (mpbid (Lsyl ordLtCongR ,(tr `(Lsyl Tb0eq ,is-top) '(La1i lgdTwiceTop))) ,less)) ,rest)
								(iand ,z (mtand ,some (iand ,(fst none) (Lsyl lgdNatZero (iand ,(under n) ,(tr (sym (under `(Lsyl lgdOneLeft ,n))) (snd none))))))))
							(Lmpd (La1i lgdSideOne)
								(Lsyl (!! lgdGoAt a w i q x (ax_mp ,(is-nat 1) sx_indSet) sx_Z_set (ax_mp hJ (ax_mp (ax_mp ,(is-nat 8) sx_indSet) nat_addSet)) (ax_mp hQ skvSucSet) ldrAddSet) ,every)))))
					(mpbird (Lsyl lgdDoneC (iand (Lmpd anr ,(under (pth 'anr 'anl 'anr))) ,refl))
						(Lmpd
							(iand (iand (Lsyl nat_dblTy ,a) ,d) (iand
								(mpbird (Lsyl lgdUnitC ,(twice a)) (Lsyl lgdUnitMoreAt (iand (iand ,(natv-nat a) ,inside) ,not-top)))
								(mpbird (Lsyl ordLtCongR ,(twice a)) ,less)))
							(Lsyl (!! lgdGoAt a w i q x (ax_mp hA nat_dblSet) hD hJ hQ hY) ,every))))))
		(define on-text (str on-given " -> " (done-of "L" "J" "Q" "Y" (left-of "N" "(nat_dbl A)" "D"))))
		(theorem F lgdOnAt ((I T P X M B G W R N A D L J Q Y class) (hA #"xSet A") (hD #"xSet D") (hJ #"xSet J") (hQ #"xSet Q") (hY #"xSet Y")) on-text
			(named '(!! lgdOn a w i q x hA hD hJ hQ hY)))
		(define s-a (pth 'anr 'anl 'anl)) (define s-w (pth 'anr 'anl 'anr)) (define s-unit (pth 'anr 'anr 'anl)) (define s-less (pth 'anr 'anr 'anr))
		(define s-nats `(iand ,(natv-nat s-w) ,(natv-nat s-a)))
		(define (intro p) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) '(a w i q x)))
		(define (rows full more con-ty n)
			(let ((facts `(iand (iand (iand ,(under con-ty) ,(set-of (under n))) ,(set-of (under s-a))) ,(set-of (under s-w)))))
				`(iand (exp (Lsyl ,full (iand ,facts anr))) (exp (Lsyl ,more (iand ,facts anr))))))
		(theorem F lgdGoEven ((I T P X M B G W R N class) (bound a w i q x set)) (str "(sx_isNat N /\\ " (go-all "N") #") /\ ~ N = sx_Z -> " (go-all "(sx_B0 N)"))
			(let ((n (pth 'anl 'anl 'anl)) (not-z (pth 'anl 'anr)))
				(intro `(mpbird (Lsyl lgdDoneC (iand ,refl (Lsyl lgdEven (iand (iand ,(fst 'anr) ,n) ,not-z))))
					(Lsyl (lgdOnAt ,V ,V ,V ,V ,V) (iand
						(iand ,(pth 'anl 'anl) (iand ,(fst 'anr) (iand ,s-unit (Lsyl lgdLessTwice (iand ,s-nats ,s-less)))))
						(iand ,(rows 'lgdEvenFull 'lgdEvenMore `(sylc sx_isNat_B0 ,n ,not-z) n) (mtand ,not-z ,(snd 'anr)))))))))
		(theorem F lgdNoSum ((D A class)) #"(pNat D /\ pNat A) /\ paLT D A -> ~ pAdd D A = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F lgdGoOdd ((I T P X M B G W R N class) (bound a w i q x set)) (str "sx_isNat N /\\ " (go-all "N") " -> " (go-all "(sx_B1 N)"))
			(let ((n (pth 'anl 'anl)) (sum `(sylc nat_addTy ,s-w ,s-a)) (sum-is `(sylc sxa_addV ,s-w ,s-a)))
				(intro `(mpbird (Lsyl lgdDoneC (iand ,refl (Lsyl lgdOddLeft (iand ,(fst 'anr) ,n))))
					(Lsyl (lgdOnAt ,V (ax_mp ,V (ax_mp ,V nat_addSet)) ,V ,V ,V) (iand
						(iand anl (iand (iand ,s-a ,sum) (iand ,s-unit (mpbird (Lsyl word_ltCongL ,sum-is) (Lsyl lgdSumTwice (iand ,s-nats ,s-less))))))
						(iand ,(rows 'lgdOddFull 'lgdOddMore `(Lsyl sx_isNat_B1 ,n) n)
							(mtand (Lsyl lgdNoSum (iand ,s-nats ,s-less)) ,(tr (sym (under sum-is)) (fst 'anr))))))))))
		(theorem F lgdGoZero ((I T P X M B G W R class) (bound a w i q x set)) (go-all "sx_Z")
			(let* ((nats '(Lsyl anl anl)) (w (snd nats)) (is `(Lsyl lgdZeroLeft ,nats)) (facts `(iand (iand (iand ,(natn 0) ,(set-of (fst nats))) ,(set-of w)) anr))
					(none `(sylc sxa_eqV ,w ,(natn 0))) (w-is `(Lsyl ,(natv-nat 'anr) ,nats)) (both `(iand ,w-is (Lsyl ,(natv-nat 'anl) ,nats))) (more (tr is (sym `(Lsyl lgdNoneTimes (iand ,base ,w-is))))))
				`(ax_mp tru ,(foldr (λ (x p) `(!! iald ,x ,p)) `(La1i (casesda
					(mpbird (Lsyl lgdDoneC (iand (Lsyl lgdZeroNone ,facts) ,(tr is (tr `(Lsyl natvEq (mpbid ,none anr)) (val 0))))) (La1i lgdDoneNil))
					(mpbird (Lsyl lgdDoneC (iand (Lsyl lgdZeroLast ,facts) ,more))
						(Lsyl lgdDoneCons (iand
							(iand
								(iand (iand ,w (Lsyl lgdInDigit (iand (iand ,both ,(pth 'anl 'anr 'anr)) (Lsyl lgdUnitLowAt (iand ,(snd both) ,(pth 'anl 'anr 'anl)))))) (La1i sx_isList_Nil))
								(iand ,(nat 0) (mtand anr (mpbird (Lsyl ,none anl) (Lsyl lgdNatZero (iand (Lsyl ,w anl)
									,(tr (sym `(Lsyl (Lsyl lgdNoneTimes (iand ,base ,w-is)) anl)) 'anr)))))))
							(La1i lgdDoneNil)))))) '(a w i q x)))))
		(define (into set p) `(sylc (!! sx_abI u v lgdGoAllC) ,set ,p))
		(define from '(Lsyl (!! sx_abE u v lgdGoAllC) (Lsyl sx_elOf anr)))
		(theorem F lgdGoAllOf ((I T P X M B G W R A class) (bound a w i q x n set)) (str "sx_isNat A -> " (go-all "A"))
			`(Lsyl (!! sx_abE u v lgdGoAllC) (!! sx_isNatInd n (ax_mp (!! lgdGoZero a w i q x) (ax_mp sx_Z_set (!! sx_abI u v lgdGoAllC)))
				(exp (exp ,(into '(La1i (ax_mp ws_setSet sx_B0_set)) `(Lsyl (!! lgdGoEven a w i q x) (iand (iand ,(pth 'anl 'anl) (Lsyl ,from anl)) anr)))))
				(exp ,(into '(La1i (ax_mp ws_setSet sx_B1_set)) `(Lsyl (!! lgdGoOdd a w i q x) (iand anl ,from)))))))
		(define all-digits (digits-of "A" one "sx_Z"))
		(theorem F lgdAllDone ((I T P X M B G W R A class) (bound a w i q x n set)) (str "sx_isNat A -> " (done-of all-digits eight "mz" "mz" "(natv A)"))
			`(mpbid (Lsyl lgdDoneC (iand ,refl lgdOneLeft)) (Lmpd (La1i lgdSideOne)
				(Lsyl (!! lgdGoAt a w i q x (ax_mp ,(is-nat 1) sx_indSet) sx_Z_set (ax_mp ,(is-nat 8) sx_indSet) ,(num 0) ,(num 0)) (!! lgdGoAllOf a w i q x n)))))
		(theorem F lgdDigits ((I T P X M B G W R A class)) (str "sx_isNat A -> " (done-of all-digits eight "mz" "mz" "(natv A)")) (named '(!! lgdAllDone a w i q x n)))

		(theorem F lgdDigitsAny ((A class)) (str "sx_isNat A -> lgdDone mz mz mz mz mz mz mz mz sx_Z " all-digits " " eight " mz mz (natv A)") 'lgdDigits)
		(theorem F lgdHighOf ((A class)) (str "sx_isNat A -> lgdHigh " (len-of all-digits) " (natv A)") '(Lsyl anl (Lsyl lgdDoneE lgdDigitsAny)))
		(define top-text(str #"sx_isNat A /\ ~ A = sx_Z -> E. m ((finiteNat m /\ natv (list_len " all-digits #") = ms m) /\ ~ paLT (natv A) (lz_weight m))"))
		(theorem F pub lz_largeTop ((A class) (bound m set)) top-text
			`(Lmpd (Lsyl (!! lgdHighE m) (Lsyl lgdHighOf anl)) (eord
				(exp (sylc absurd ,(pth 'anl 'anr) (Lsyl lgdNatZero (iand ,(pth 'anl 'anl) ,(snd 'anr))))) (exp anr))))

		# -- The object

		(define none "(lz_empty mz)")
		(define object "(yo_object yo_refKind mz (lz_room G) (lz_empty mz) d)")
		(theorem F lgdHasC ((H R N S class) (o d set)) "R = N -> (yo_has H o yo_refKind mz R S d <-> yo_has H o yo_refKind mz N S d)" (proof (by congr)))
		(theorem F lgdHas ((H R class) (o d set) (bound q p r b s set)) (str "skv_obj H o mz R " none " d -> lz_hasOctets H (yo_ofObj o) d")
			`(!! opsUse q ,(pth 'anl 'anr 'anl 'anr) (Lsyl (!! lzOwnOctets p r b s) (mpbird (Lsyl lgdHasC anr) (Lsyl skv_val (Lsyl anr anl))))))
		(theorem F lgdHasAt ((H R class) (o d set)) (str "skv_obj H o mz R " none " d -> lz_hasOctets H (yo_ofObj o) d") (named '(!! lgdHas q p r b s)))
		(define rep-given (flat #"((((paLT G u8000000 /\ lz_signs E A S) /\ W = lz_isWide G S) /\ ~ paLT A u20000000) /\ lgdHigh G A)"))
		(define rep-text (str #"(lz_makingOf K H mz (lz_room G) (lz_empty mz) d o /\ (mem_raw_loadRel d mz u8 W /\ lz_digits d G A)) /\ " rep-given " -> lz_rep Y C (yb_set N o " object ") (yo_ofObj o) E"))
		(theorem F lgdNotNone ((A class) (Q wff)) #"A = mz /\ ~ paLT A u20000000 -> Q"
			`(sylc absurd anr (mpbird (Lsyl word_ltCongL anl) (La1i ,(bkM-lt 0 (expt 2 29))))))
		(theorem F lgdRep ((Y C K H N G A S E W class) (o d set) (bound k m n b p e set) (hE #"xSet E") (hW #"xSet W")) rep-text
			(split-ex `(Lsyl (!! lgdHighE k) ,(pth 'anr 'anr))
				`(Lsyl lgdNotNone (iand ,(snd 'anr) ,(pth 'anl 'anr 'anl 'anr)))
				'(k)
				`(Lsyl (lz_wideIs ,OBJ hE hW) (Lsyl (!! lzWideIn n m b p e) (iand
					(iand (Lsyl indNatCv ,(pth 'anr 'anl 'anl)) (Lsyl anl (Lsyl lzTrimSign ,(pth 'anl 'anr 'anl 'anl 'anl 'anr))))
					(iand
						(iand (iand (Lsyl lgdHasAt (Lsyl lzwSelf ,(pth 'anl 'anl 'anl))) ,(pth 'anl 'anl 'anr 'anl)) (iand ,(pth 'anl 'anl 'anr 'anr) ,(pth 'anl 'anr 'anl 'anl 'anl 'anr)))
						(iand (iand ,(pth 'anl 'anr 'anl 'anl 'anl 'anl) ,(pth 'anl 'anr 'anl 'anl 'anr)) (iand ,(pth 'anl 'anr 'anl 'anr) (iand ,(pth 'anr 'anl 'anr) ,(snd 'anr))))))))))
		(theorem F lgdRepAt ((Y C K H N G A S E W class) (o d set) (hE #"xSet E") (hW #"xSet W")) rep-text (named '(!! lgdRep k m n b p e hE hW)))
		(theorem F lgdFitsC ((D R G W class)) #"D = R -> ((lz_roomFor D G /\ (pNat W /\ paLT W word_mod64)) <-> (lz_roomFor R G /\ (pNat W /\ paLT W word_mod64)))" (proof (by congr)))
		(theorem F lgdHeadC ((D R V W E class)) "D = R -> (mem_raw_storeRel D V u8 W E <-> mem_raw_storeRel R V u8 W E)" (proof (by congr)))
		(theorem F lgdHeadFits ((D G W class) (bound x e set)) #"xSet D /\ (lz_roomFor D G /\ (pNat W /\ paLT W word_mod64)) -> E. e mem_raw_storeRel D mz u8 W e"
			`(!! opsUse x anl ,(map-ex '(e) `(Lsyl (!! lz_headFits e ,V) (mpbird (Lsyl lgdFitsC anr) (Lsyl anr anl))) `(mpbid (Lsyl lgdHeadC (Lsyl anr anl)) anr))))
		(theorem F lgdRoomNat ((G class)) "pNat G -> pNat (pMul u8 (ms G))" (proof (by lia)))
		(theorem F lgdRoomLeast ((G class)) "pNat G -> ~ paLT (lz_room G) (lz_room G)" (named '(Lsyl ordIrrefl lgdRoomNat)))
		(define made
			(flat #"(lz_starting I T P X U Y C L M N (ms V) J B /\ ((pNat V /\ yb_bits u40 V) /\ (paLT V N /\ lz_onlyAt L V E))) /\
				(((pNat G /\ (pNat W /\ paLT W word_mod64)) /\ (((((paLT G u8000000 /\ lz_signs E A S) /\ W = lz_isWide G S) /\ ~ paLT A u20000000) /\ lgdHigh G A))) /\
					lgdFills I T P X M B G W mz mz A (lz_place u2 V u1 J) F) ->
				lz_madeFor I T P X U Y C L M N V mz (lz_room G) (lz_storeWord mz W F) B"))
		(theorem F lgdMade ((I T P X U Y C L M N V J B E A S G W F class) (bound k h i s d z o g h1 d1 f1 h2 d2 f2 h3 f3 x set)
				(hV #"xSet V") (hJ #"xSet J") (hE #"xSet E") (hW #"xSet W") (hF #"xSet F")) made
			(let* ((given (λ (d . path) (apply pth (cons (up d) (cons 'anr path))))) (start (λ (d . path) (apply pth (cons (at d 1) path))))
					(g (λ (d) (given d 'anl 'anl 'anl))) (w (λ (d) (given d 'anl 'anl 'anr))) (rep (λ (d) (given d 'anl 'anr)))
					(size (λ (d) `(Lsyl lgdRoomNat ,(g d)))) (making (start 1 'anl 'anr))
					(new (λ (d) `(Lsyl lz_digitsNew (iand (iand ,(size d) ,(g d)) (Lsyl lgdRoomLeast ,(g d))))))
					(store (pth 'anr 'anl 'anr)) (put `(Lsyl lz_headPut (iand ,(new 2) ,store))))
				`(Lsyl (!! lzwMadeI k h i s d z o g) ,(all-in '(k h i s d z o g)
					`(!! lz_storeRun h1 d1 f1 ,V ,(num 0) hW hF
						(iand (iand ,(start 1 'anr 'anl) ,making)
							(iand (iand (La1i (ax_mp (iani ,(bkM-nat 0) ,(bkM-lt 0 (expt 2 64))) skxBits)) (Lsyl skxBits ,(w 1)))
								(Lsyl (!! lgdHeadFits x d1) (iand ,(pth making 'anr 'anl 'anr 'anr 'anr) (iand ,(new 1) ,(w 1))))))
						(Lmpd
							(iand
								(iand ,(pth 'anr 'anl 'anl)
									(iand (iand (iand ,(fst put) (Lsyl lz_headSeq (iand (iand ,(new 2) ,store) (Lsyl lzvZeros ,(size 2))))) ,(snd put)) (La1i lz_digitsNone)))
								(iand ,(carried 'lzCarriesOne (start 2 'anr 'anl)) ,(carried 'lzCarriesTwo (start 2 'anr 'anr))))
							(Lsyl (!! lgdFilledE h1 d1 f1) (Lmpd
								(Lsyl (!! lgdFilledI h2 d2 f2) ,(all-in '(h2 d2 f2)
									`(!! lz_fillNext h3 f3 ,V ,V hV hJ
										,(fst (up 3))
										(iand ,(start 3 'anl 'anl) (iand ,(pth 'anr 'anl 'anl) (Lsyl lzZeroSlots ,(pth 'anr 'anl 'anr 'anl 'anl 'anr))))
										,(snd 'anr)
										(Lsyl (lgdRepAt hE hW) (iand (iand ,(pth 'anr 'anl 'anl) (iand ,(pth 'anr 'anl 'anr 'anl 'anr) ,(pth 'anr 'anl 'anr 'anr))) ,(rep 3))))))
								(Lsyl (!! lgdFillsE h o z) ,(given 2 'anr))))))))))
		(theorem F lgdMadeAt ((I T P X U Y C L M N V J B E A S G W F class) (hV #"xSet V") (hJ #"xSet J") (hE #"xSet E") (hW #"xSet W") (hF #"xSet F")) made
			(named '(!! lgdMade k h i s d z o g h1 d1 f1 h2 d2 f2 h3 f3 x hV hJ hE hW hF)))

		(define large
			(flat (str #"(lz_starting I T P X U Y C L M N (ms V) J B /\ ((pNat V /\ yb_bits u40 V) /\ (paLT V N /\ lz_onlyAt L V E))) /\
				((((sx_isNat A /\ ~ paLT (natv A) u20000000) /\ lz_signs E (natv A) S) /\ (W = lz_isWide G S /\ (pNat W /\ paLT W word_mod64))) /\
					((G = natv (list_len " all-digits #") /\ paLT G u8000000) /\ (sx_isOTerm R /\ yod_term R = lz_place u2 V u1 J))) ->
				lz_madeFor I T P X U Y C L M N V mz (lz_room G) (lz_storeWord mz W (yod_term (s_lz_put_digits " all-digits " " eight " R))) B")))
		(theorem F lgdFirstPlace () "u8 = pMul u8 (ms mz)" (proof (by lia)))
		(theorem F lgdNoPlus ((A class)) "pNat A -> pAdd mz A = A" (proof (by lia)))
		(theorem F lgdFirstEnd ((A class)) "pNat A -> pAdd mz (pMul A (lz_weight mz)) = A"
			(tr `(Lsyl lgdNoPlus ,(times 'Lid weight)) (tr '(Lsyl Tmuleq2 (La1i lzWeightNone)) 'lgdTimesOne)))
		(theorem F pub lz_madeLarge ((I T P X U Y C L M N V J B E A S G W R class) (hV #"xSet V") (hJ #"xSet J") (hE #"xSet E") (hW #"xSet W")) large
			(let* ((a (pth 'anr 'anl 'anl 'anl 'anl)) (is (pth 'anr 'anr 'anl 'anl)) (low (pth 'anr 'anr 'anl 'anr)) (r (pth 'anr 'anr 'anr 'anl)) (word (pth 'anr 'anl 'anr))
					(done `(Lsyl lgdDoneE (Lsyl lgdDigits ,a))) (len (natv-nat `(sylc list_lenTy ,(mp* 's_lz_digitsTy a (natn 1) (natn 0)) (La1i sxt_NatSized))))
					(g `(mpbird (Lsyl bNatCong ,is) ,len)))
				`(Lsyl (lgdMadeAt hV hJ hE hW lzoTermSet) (iand anl (iand
					(iand (iand ,g ,(snd word)) (iand
						(iand (iand (iand ,low ,(pth 'anr 'anl 'anl 'anr)) ,(fst word)) ,(pth 'anr 'anl 'anl 'anl 'anr))
						(mpbird (Lsyl lgdHighC (iand ,is ,refl)) (Lsyl lgdHighOf ,a))))
					(mpbid (Lsyl lgdFillsC (iand (iand ,refl (Lsyl lgdFirstEnd ,(natv-nat a))) (iand ,(pth 'anr 'anr 'anr 'anr) ,refl)))
						(Lmpd
							(iand (iand (iand ,g ,low) ,r) (iand
								(iand (iand ,(natn 8) ,(tr (val 8) '(La1i lgdFirstPlace))) (iand ,(nat 0) ,(nat 0)))
								,(tr `(Lsyl lgdNoPlus ,len) (sym is))))
							,(snd done))))))))
))
