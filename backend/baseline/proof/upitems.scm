# The number of the op of each record of rank 1 is one that the tables of costs have
(define-library (backend baseline proof upitems)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) el-ex)
		(backend object proof tac)
		(only (backend baseline proof made) ands from nest priced same sym text with)
		(prefix (only (backend baseline proof upops) F) backend/baseline/proof/upops:))
	(export F numbered)
	(begin
		(define F (unit "backend/baseline/proof/upitems"))
		(import-unit F backend/baseline/proof/upops:F)
		(define str string-append)
		(define V 'xSetS)
		(define z (num 0))
		(define (opened names first body) (with (car names) first (foldr (λ (x b) (with x 'anr b)) body (cdr names))))

		(define own-numbers '(74 75 76 77 78 79))
		(def F blp_numbered ((I class) (dummy k set)) wff
			(str #"E. k (ble_priced k /\ I = pAdd blv_up k) \/ " (foldr (λ (n r) (let ((is (str "I = " (text n)))) (if r (str "(" is #" \/ " r ")") is))) #false own-numbers)))
		(def F blp_item ((R class) (dummy i n a b c d v set)) wff #"E. i E. n E. a E. b E. c E. d E. v (R = blt_put i n a b c d v /\ blp_numbered i)")
		(theorem F blp_numberC ((I K class) (k set)) #"k = K -> (ble_priced k /\ I = pAdd blv_up k <-> ble_priced K /\ I = pAdd blv_up K)" (proof (by congr)))
		(theorem F blp_numberUp ((K class) (bound k set) (hK "xSet K")) "ble_priced K -> blp_numbered (pAdd blv_up K)" (named `(orld (!! xPut k hK (mpbird (Lsyl blp_numberC anr) (iand anl ,same))))))
		# that of the op K: those below 37 are the ones of rank 0
		(define (numbered k)
			(if (< k 37) `(La1i (ax_mp ,(priced k) (blp_numberUp ,(num k)))) `(orrd ,(nest (- k 74) 6 same))))
		(theorem F blp_itemC ((R I N X B C D A class) (i n a b c d v set))
			(str #"i = I /\ (n = N /\ (a = X /\ (b = B /\ (c = C /\ (d = D /\ v = A))))) -> ((R = blt_put i n a b c d v /\ blp_numbered i) <-> (R = blt_put I N X B C D A /\ blp_numbered I))") (proof (by congr)))
		(theorem F pub blp_itemPut ((R I N X B C D A class) (hI "xSet I") (hN "xSet N") (hX "xSet X") (hB "xSet B") (hC "xSet C") (hD "xSet D") (hA "xSet A"))
			#"R = blv_put I N X B C D A /\ blp_numbered I -> blp_item R"
			(named (foldr (λ (x p) `(!! xPut ,(car x) ,(cadr x) ,p)) `(mpbird (Lsyl blp_itemC ,(ands (map (λ (k) (at 7 k)) (iota 1 1 8)))) ,(up 7))
				'((i hI) (n hN) (a hX) (b hB) (c hC) (d hD) (v hA)))))

		# --A record of rank 0 whose op has a price
		(theorem F blp_priceC ((A B class)) "A = B -> (ble_priced A <-> ble_priced B)" (proof (by congr)))
		(theorem F blp_lowPrice ((S class) (j n a b c d v set)) #"S = blt_put j n a b c d v /\ ble_low S -> ble_priced j"
			(named (opened '(i1 n1 a1 b1 c1 d1 v1) 'anr (let ((rest (pS V V V V V V)))
				`(mpbird (Lsyl blp_priceC (Lsyl anl (xInjD ,V ,rest ,V ,rest ,(tr (sym (from 7 'anl)) '(Lsyl anl anr))))) (Lsyl anr anr))))))
		(define raised-is #"(blp_raised s R /\ ble_fields R)")
		(theorem F blp_itemUp ((R class) (s set)) (str raised-is #" /\ ble_low s -> blp_item R")
			(named (opened '(i y) (from 0 'anl 'anl) (opened '(j n a b c e v) `(Lsyl (!! blp_lowerAt j n a b c e v) (iand (Lsyl anr ,(up 0)) ,(from 2 'anl 'anr)))
				`(Lsyl (blp_itemPut blm_addSet ,V ,V ,V ,V ,V ,V) (iand (Lsyl anr (Lsyl anl anr)) (Lsyl (blp_numberUp ,V) (Lsyl blp_lowPrice (iand (Lsyl anl (Lsyl anl anr)) ,(from 9 'anr))))))))))
		(theorem F blp_fieldsDown ((R class) (s set)) (str raised-is " -> ble_fields s")
			(named (opened '(i y) (from 0 'anl) (opened '(j n a b c e v) `(Lsyl (!! blp_lowerAt j n a b c e v) (iand (Lsyl anr ,(up 0)) ,(from 2 'anr))) '(Lsyl anr (Lsyl anr anr))))))

		# --The ops that only rank 1 has
		(define (own k fields r-is) `(Lsyl (blp_itemPut ,(if (< k 37) 'blm_addSet (num k)) ,@fields) (iand ,r-is ,(numbered k))))
		(theorem F blp_ownItem ((P G F R T class) (x set)) "blp_own P G x F R T -> blp_item R"
			(named `(eori ,(el-ex'(b s k) (own 2 (list z V V z z z) '(Lsyl anl (Lsyl anr anr)))) (eori (eori
				,(el-ex'(a) (own 11 (list z V V z z z) '(Lsyl anl (Lsyl anr anr)))) ,(own 74 (list z V z z z z) '(Lsyl anl anr)))
				,(el-ex'(a) `(Lsyl (eori (eori
					,(el-ex'(s) (own 12 (list z V V z z z) '(Lsyl anl anr)))
					,(el-ex'(b) (own 5 (list z V V V z z) '(Lsyl anl (Lsyl anr anr)))))
					,(el-ex'(b) `(Lsyl (eori ,(own 75 (list z V V V z z) '(Lsyl anl anr)) ,(el-ex'(k) (own 77 (list V V V V z z) '(Lsyl anl anr)))) anr))) anr))))))
		(theorem F blp_ownDoItem ((G F R class)) "blp_ownDo G F R -> blp_item R"
			(named (el-ex'(a b c) `(Lsyl (eori ,(own 76 (list z z V V V z) '(Lsyl anr anr)) ,(el-ex'(k) (own 78 (list V z V V V z) '(Lsyl anr anr)))) anr))))
		(theorem F pub blp_opItem ((P G D F R T class) (x set)) #"((ble_agrees G D /\ blv_isName x) /\ ble_fields R) /\ blv_op P blv_up G x F R T -> blp_item R"
			(named `(Lmpd (Lsyl (!! blp_opRaised s) anr) (eord
				(exp ,(with 's 'anr (let ((raised `(iand (Lsyl anl anr) ,(from 2 'anl 'anr))))
					(opened '(n1 o1 w1) `(Lsyl ble_opMeant (iand (iand ,(from 2 'anl 'anl) (Lsyl blp_fieldsDown ,raised)) (Lsyl anr anr)))
						`(Lsyl blp_itemUp (iand (iand ,(from 3 'anr 'anl) ,(from 5 'anl 'anr)) ,(from 0 'anr 'anr 'anr 'anr 'anl)))))))
				(exp (Lsyl blp_ownItem anr))))))
		(theorem F pub blp_doItem ((G D F R class)) #"(ble_agrees G D /\ ble_fields R) /\ blv_do blv_up G F R -> blp_item R"
			(named `(Lmpd (Lsyl (!! blp_doRaised s) anr) (eord
				(exp ,(with 's 'anr (let ((raised `(iand (Lsyl anl anr) ,(from 2 'anl 'anr))))
					(with 'o1 `(Lsyl ble_doMeant (iand ,(from 2 'anl 'anl) (Lsyl anr anr)))
						`(Lsyl blp_itemUp (iand (iand ,(from 1 'anr 'anl) ,(from 3 'anl 'anr)) ,(from 0 'anr 'anr 'anr 'anr 'anl)))))))
				(exp (Lsyl blp_ownDoItem anr))))))
	))
