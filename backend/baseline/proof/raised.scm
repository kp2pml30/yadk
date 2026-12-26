# A record of rank 1 is one of rank 0 whose op has a number that is 37 more, but for the ops that only rank 1 has
(define-library (backend baseline proof raised)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) el-ex)
		(backend object proof tac)
		(only (backend baseline proof made) from same sym text with)
		(prefix (only (backend baseline proof meant) F) backend/baseline/proof/meant:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raised"))
		(import-unit F backend/baseline/proof/meant:F)
		(define str string-append)

		(def F blp_plain ((I class)) wff #"pNat I /\ ~ (I = blc_op_addr \/ (I = blc_op_to_word \/ I = blt_opCode))")
		(define raised-text #"(blp_plain i /\ (S = pr i y /\ R = pr (pAdd blv_up i) y))")
		(def F blp_raised ((S R class) (dummy i y set)) wff (str "E. i E. y " raised-text))
		# what the number of the op is raised by, and `S` where `R` is such a record
		(def F local blp_high ((R class) (dummy i y set)) wff #"E. i E. y (blp_plain i /\ R = pr (pAdd blv_up i) y)")
		(def F local blp_down ((R S class) (dummy k y set)) wff #"A. k A. y (pNat k /\ R = pr (pAdd blv_up k) y -> S = pr (pAdd mz k) y)")
		(theorem F blp_highC ((R I Y class) (i y set)) #"i = I /\ y = Y -> ((blp_plain i /\ R = pr (pAdd blv_up i) y) <-> (blp_plain I /\ R = pr (pAdd blv_up I) Y))" (proof (by congr)))
		(theorem F blp_highIs ((R I Y class) (bound i y set) (hI "xSet I") (hY "xSet Y") (hN "blp_plain I")) "R = pr (pAdd blv_up I) Y -> blp_high R"
			(named `(!! xPut i hI (!! xPut y hY (mpbird (Lsyl blp_highC (iand ,(at 2 1) ,(at 2 2))) (iand (La1i hN) ,(up 2)))))))
		(theorem F blp_downC ((R S I Y class) (i y set))
			#"i = I /\ y = Y -> ((pNat i /\ R = pr (pAdd blv_up i) y -> S = pr (pAdd mz i) y) <-> (pNat I /\ R = pr (pAdd blv_up I) Y -> S = pr (pAdd mz I) Y))" (proof (by congr)))
		(theorem F blp_downIs ((R S I Y class) (bound k y set) (hI "xSet I") (hY "xSet Y") (hN "pNat I")) "blp_down R S -> R = pr (pAdd blv_up I) Y -> S = pr (pAdd mz I) Y"
			(named `(exp (!! opsUse k (La1i hI) (!! opsUse y (La1i hY)
				(Lmpd (iand (La1i hN) ,(from 2 'anr)) (mpbid (Lsyl blp_downC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! eal y) (Lsyl (!! eal k) ,(from 2 'anl))))))))))
		(theorem F blp_sameLia ((I K class)) #"(pNat I /\ pNat K) /\ pAdd blv_up I = pAdd blv_up K -> I = pAdd mz K" (proof (by lia :cert ((0 1)))))
		(theorem F blp_pairC ((A B C D class)) #"A = B /\ C = D -> pr A C = pr B D" (proof (by congr)))
		(theorem F blp_inj ((I K class) (y z set) (bound u v set)) #"(pNat I /\ pNat K) /\ pr (pAdd blv_up I) y = pr (pAdd blv_up K) z -> pr I y = pr (pAdd mz K) z"
			(let* ((sum (λ (d side) `(Lsyl ble_natEx (sylc pAddNat (La1i ,(bkM-nat 37)) ,(from d 'anl side)))))
					(pair (λ (k) `(Lsyl blp_pairC (iand ,(at 2 k) ,same))))
					(both `(xInjD xSetS xSetS xSetS xSetS ,(tr (pair 1) (tr (from 2 'anr) (sym (pair 2)))))))
				(named (with 'u (sum 0 'anl) (with 'v (sum 1 'anr)
					`(Lsyl blp_pairC (iand (Lsyl blp_sameLia (iand ,(from 2 'anl) ,(tr (sym (at 2 1)) (tr (fst both) (at 2 2))))) ,(snd both))))))))
		(theorem F blp_raisedC ((S R Z class) (bound i y set)) "S = Z -> (blp_raised S R <-> blp_raised Z R)" (proof (by congr)))
		(theorem F blp_downTo ((S R Z class)) "S = Z -> (blp_down R S <-> blp_down R Z)" (proof (by congr)))
		(theorem F blp_lower ((R class) (bound i y s k z set)) #"blp_high R -> E. s (blp_raised s R /\ blp_down R s)"
			(named (el-ex '(i y) `(!! xPut s ,(pS 'xSetS 'xSetS) (iand
				,(ex '(i y) `(iand ,(from 1 'anl) (iand anr ,(from 1 'anr))))
				(!! iald k (!! ialda z ,(tr (at 2 1) `(Lsyl blp_inj (iand (iand ,(from 2 'anl 'anl) ,(from 0 'anr 'anl)) ,(tr (sym (from 2 'anr)) '(Lsyl anr anr))))))))))))

		# --The shape of `blv_op`: `keep` is a part without the record, and `(R K N X A B C V)` says that the record has these words
		(define s 'xSetS)
		(define z (num 0))
		(define (record k . fields) `(and (R ,k ,@fields) keep))
		(define (op k n) `(and keep ,(record k n s s s z z)))
		(define (one k n v) `(and keep ,(record k n s s z z v)))
		# the rows of `blv_op`, where #false is that of an address, which rank 1 has as its own
		(define shapes
			`((ex (n k) (and keep ,(record 1 s s z z z s)))
				#false
				(ex (a b n) (and keep (or ,(op 3 s) ,(op 4 s) ,(op 23 s) ,(op 5 z) ,(op 6 z) ,(op 24 z) ,(op 25 z))))
				(ex (a b n) (and keep (or ,(op 26 z) ,(op 27 z) ,(op 28 z) ,(op 29 s) ,(op 30 s) ,(op 31 s) ,(op 33 s) ,(op 35 s) ,(op 36 s))))
				(ex (a k n) ,(one 32 s s))
				(ex (a) ,(one 34 (num 64) z))
				(ex (a m n) (and keep (or ,(one 7 s z) ,(one 8 s z) ,(one 9 s s) ,(one 10 z s))))
				(ex (a) (and keep (or (ex (k) ,(one 13 s z)) ,(one 18 z z)
					(ex (b c) (and keep (or (and keep ,(record 16 z s s s s z)) (and keep ,(record 17 z s s s s z))))))))))
		(define do-shape `(ex (a) (and keep (or (ex (b k) (and keep (and keep (R 14 ,s ,z ,s ,s ,z ,z)))) (ex (b) (and keep (and keep (R 15 ,z ,z ,s ,s ,z ,z))))))))
		(define (chain join xs) (fold (λ (l r) (list join l r)) (car xs) (cdr xs)))
		(define (over vars rule p) (foldr (λ (x p) `(!! ,rule ,x ,p)) p vars))
		(define (words r) `(,(num (car r)) ,(apply pS (cdr r))))
		(define (plain k)
			(let ((not (λ (n) `(ax_mp ,(ne k n) absurd)))) `(iani ,(bkM-nat k) (mt (eori ,(not 2) (eori ,(not 11) ,(not 12))) ,(ne 0 1)))))
		# from `blp_down R S`: what the shape says of R with 37 it says of S with 0
		(define (lowered t)
			(if (eq? t 'keep) '(a1i Lid)
				(case (car t)
					((R) `(!! blp_downIs k8 y8 ,@(words (cdr t)) ,(bkM-nat (cadr t))))
					((and) `(animd ,(lowered (cadr t)) ,(lowered (caddr t))))
					((or) (chain 'orimd (map lowered (cdr t))))
					((ex) (over (cadr t) 'eximd (lowered (caddr t)))))))
		# the shape has a record with 37 in each case; #false for a part without one
		(define (high t)
			(if (eq? t 'keep) #false
				(case (car t)
					((R) `(!! blp_highIs i8 y8 ,@(words (cdr t)) ,(plain (cadr t))))
					((and) (let ((l (high (cadr t)))) (if l `(Lsyl ,l anl) `(Lsyl ,(high (caddr t)) anr))))
					((or) (chain 'eori (map high (cdr t))))
					((ex) (over (cadr t) 'eex (high (caddr t)))))))

		(define own-text
			(flat (str #"E. b E. s E. k (F = yb_addr b /\ (pr b (pr s k) e. P /\ (R = blv_put (pAdd blv_up u2) mz X b mz mz mz /\ T = yb_code s))) \/ (
				E. a (F = yo_toAny a /\ ((pr a yo_any e. G \/ E. s pr a (yb_code s) e. G) /\ (R = blv_put (pAdd blv_up " (text 11) #") mz X a mz mz mz /\ T = yo_any))) \/
				F = yo_refEmpty /\ (R = blv_put " (text 74) #" mz X mz mz mz mz /\ T = yo_any) \/
				E. a (pr a yo_any e. G /\ (
					E. s (F = yo_cast s a /\ (R = blv_put (pAdd blv_up " (text 12) #") mz X a mz mz mz /\ T = yb_code s)) \/
					E. b (pr b yo_any e. G /\ (F = yo_eq a b /\ (R = blv_put (pAdd blv_up " (text 5) #") mz X a b mz mz /\ T = yb_bv u1))) \/
					E. b (pr b (yb_bv u40) e. G /\ (
						F = yo_readSlot a b /\ (R = blv_put " (text 75) #" mz X a b mz mz /\ T = yo_any) \/
						E. k ((F = yo_readOctets k a b /\ mem_raw_size k) /\ (R = blv_put " (text 77) " k X a b mz mz /\\ T = yb_bv (pMul u8 k))))))))")))
		(def F blp_own ((P G X F R T class) (dummy a b k s set)) wff own-text)
		(define up-is "blv_op P blv_up G x F R T")
		(define not-low `(sylc absurd (La1i ,(ne 37 0)) (Lsyl anl anr)))
		(theorem F blp_opHigh ((P G F R T class) (x set) (bound a b c n m k s set)) (str up-is #" -> blp_high R \/ blp_own P G x F R T")
			(named `(eori (eori ,(chain 'eori (map (λ (t) (if t `(Lsyl orl ,(high t)) '(Lsyl orr orl))) shapes)) (sylc absurd (La1i ,(ne 37 0)) anl)) (Lsyl orr (Lsyl orr anr)))))
		(theorem F blp_opDown ((P G F R S T class) (x set) (bound a b c n m k s set)) (str "blp_down R S -> " up-is #" -> blv_op P mz G x F S T \/ blp_own P G x F R T")
			(let ((row (λ (t) (if t `(Lsyl ,(lowered t) anl) '(exp (sylc absurd (Lsyl anr anl) (Lsyl orl anr)))))))
				(named `(casesd (exp (exp (Lsyl orr (Lsyl anr anl))))
					(exp (eord (eord (exp (Lsyl orl (Lsyl orl (Lsyl orl (imp ,(chain 'orimd (map row shapes))))))) (exp ,not-low)) (a1i (Lsyl orr (Lsyl orr anr)))))))))
		# in the 2nd case, P is right as it isn't what only rank 1 has: d facts are behind the case
		(define (raise high down)
			(let ((other (λ (d p) `(Lmpd ,p (eord (a1i Lid) (exp (sylc absurd ,(from (+ d 1) 'anr) anr)))))))
				(named `(Lmpd (La1i em) (eord (exp (Lsyl orr anr)) (exp (Lsyl orl
					(Lmpd (Lsyl (!! blp_lower i1 y1 s k1 z1) ,(other 0 `(Lsyl ,high anl)))
						(!! eximd s (exp (iand (Lsyl anl anr) ,(other 1 `(sylc ,down (Lsyl anr anr) ,(from 1 'anl))))))))))))))
		(theorem F pub blp_opRaised ((P G F R T class) (x set) (bound s set)) (str up-is #" -> E. s (blp_raised s R /\ blv_op P mz G x F s T) \/ blp_own P G x F R T")
			(raise 'blp_opHigh 'blp_opDown))

		# --The ops without a value
		(def F blp_ownDo ((G F R class) (dummy a b c k set)) wff
			(flat (str #"E. a E. b E. c ((pr a yo_any e. G /\ pr b (yb_bv u40) e. G) /\ (
				F = yo_writeSlot a b c /\ (pr c yo_any e. G /\ R = blv_put " (text 76) #" mz mz a b c mz) \/
				E. k ((F = yo_writeOctets k a b c /\ mem_raw_size k) /\ (pr c (yb_bv (pMul u8 k)) e. G /\ R = blv_put " (text 78) " k mz a b c mz))))")))
		(theorem F blp_doHigh ((G F R class) (bound a b k set)) #"blv_do blv_up G F R -> blp_high R \/ blp_ownDo G F R"
			(named `(eori (Lsyl orl ,(high do-shape)) (Lsyl orr anr))))
		(theorem F blp_doDown ((G F R S class) (bound a b k set)) #"blp_down R S -> blv_do blv_up G F R -> blv_do mz G F S \/ blp_ownDo G F R"
			(named `(eord (exp (Lsyl orl (Lsyl orl (imp ,(lowered do-shape))))) (a1i (Lsyl orr anr)))))
		(theorem F pub blp_doRaised ((G F R class) (bound s set)) #"blv_do blv_up G F R -> E. s (blp_raised s R /\ blv_do mz G F s) \/ blp_ownDo G F R"
			(raise 'blp_doHigh 'blp_doDown))
	))
