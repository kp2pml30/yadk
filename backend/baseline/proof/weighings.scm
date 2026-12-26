# The count past the items that a row makes, whose operands and words may be no sets: then the pair isn't changed by taking another in their place
(define-library (backend baseline proof weighings)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx text terms) el-ex leaf)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof terms) str add-public)
		(only (backend baseline proof weights) ends begins still-of)
		(prefix (only (backend baseline proof weights) F) backend/baseline/proof/weights:))
	(export F weigh-by rule-of)
	(begin
		(define F (unit "backend/baseline/proof/weighings"))
		(import-unit F backend/baseline/proof/weights:F)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (sym . ts) (string->symbol (apply str ts)))
		(define S 'xSetS)

		# --A pair whose 1st part is a set
		(theorem F blt_leadProper ((A B class)) "~ xSet B -> pr A B = pr A A"
			(let ((left '(exp (orld anr))))
				(named `(!! mAbsCond x (oreqd biidd (!! aleqd y (bieq2d (ibid (eord ,left (exp (sylc absurd anl (Lsyl (!! iex y) anr)))) (eord ,left ,left)))))))))
		(theorem F blt_leadSome ((A B class) (bound x set) (hA "xSet A")) "E. x pr A B = pr A x"
			(named `(ax_mp tru (casesd
				(La1i (!! eex v (!! xPut x xSetS (Lsyl xEq2 (mEqTrd (opsSym anl) (opsSym anr))))))
				(exp (!! xPut x hA (mEqTrd (Lsyl blt_leadProper ,(on 'anl 'anr)) (Lsyl xEq2 (opsSym anr)))))))))
		(theorem F pub blt_leadSet ((A B class) (hA "xSet A")) "xSet (pr A B)"
			(named `(ax_mp tru (!! opsUse x (La1i (!! blt_leadSome x hA)) (mpbird (Lsyl skvSetEq anr) (La1i (xSetP hA xSetS)))))))

		# --The steps of `weights` for any operands and words
		(define (awaits r n) (str "blt_awaits blt_weights " r " " n))
		(define (behind r x) (str "(pr (pr (pr I " r ") " x ") Is)"))
		(define rest-sets '((hIs "xSet Is") (hN "xSet N")))
		(theorem F blt_aheadC ((G H Is N class)) (str "G = H -> (" (awaits "(pr G Is)" "N") " <-> " (awaits "(pr H Is)" "N") ")") (proof (by congr)))
		(theorem F blt_itemAs ((I R X Is N class) (bound r x set) (hI "xSet I"))
			(str "T. -> E. r E. x (" (awaits (behind "R" "X") "N") " <-> " (awaits (behind "r" "x") "N") ")")
			(named `(!! opsUse s (La1i (!! blt_leadSome s hI)) (!! opsUse y (La1i (!! blt_leadSome y (blt_leadSet hI)))
				(!! xPut r xSetS (!! xPut x xSetS (Lsyl blt_aheadC
					(mEqTrd ,(on 'anl 'anl 'anr) (sylc xPairEq (mEqTrd ,(on 'anl 'anl 'anl 'anr) (Lsyl xEq2 (opsSym ,(on 'anl 'anr)))) (opsSym anr))))))))))
		(define (taken body) (named `(ax_mp tru (Lsyl ,(el-ex '(r x) body) (!! blt_itemAs r x hI)))))
		(define (out by) (taken `(exp (Lsyl ,by (mpbid anl anr)))))
		(define (out-one by) (taken `(exp (Lsyl ,by (iand (mpbid anl ,(on 'anr 'anl)) ,(on 'anr 'anr))))))
		(define (in by) (taken `(exp (mpbird anl (Lsyl ,by anr)))))
		(define (step name) `(,name hI xSetS xSetS hIs hN h))
		(define (add F name rule bound text proof) (add-public F name `((I R X Is N class) ,@bound (hI "xSet I") ,@rest-sets (h ,(str rule " I"))) text proof))
		(define nat #" /\ pNat N")
		(define item (behind "R" "X"))
		(define F (add F 'blt_passStill "blt_opStill" '() (str (awaits item "N") " -> " (awaits "Is" "N") nat) (out (step 'blt_stillOut))))
		(define F (add F 'blt_passBegin "blt_opBegins" '() (str (awaits item "N") " -> " (awaits "Is" "(ms N)") nat) (out (step 'blt_beginOut))))
		(define F (add F 'blt_passEnd "blt_opEnds" '((bound k set)) (str (awaits item "N") " -> E. k ((" (awaits "Is" "k") #" /\ pNat k) /\ N = ms k)")
			(out `(!! blt_endOut k hI xSetS xSetS hIs hN h))))
		(define F (add F 'blt_passOne "blt_opEnds" '() (str (awaits item "(ms N)") nat " -> " (awaits "Is" "N") nat) (out-one (step 'blt_endOne))))
		(define F (add F 'blt_putStill "blt_opStill" '() (str (awaits "Is" "N") nat " -> " (awaits item "N")) (in (step 'blt_stillIn))))
		(define F (add F 'blt_putBegin "blt_opBegins" '() (str (awaits "Is" "(ms N)") nat " -> " (awaits item "N")) (in (step 'blt_beginIn))))
		(define F (add F 'blt_putEnd "blt_opEnds" '() (str (awaits "Is" "N") nat " -> " (awaits item "(ms N)")) (in (step 'blt_endIn))))

		# --What is still to end is a number
		(theorem F blt_pairNat ((F A B class) (hF "xSet F") (hA "xSet A") (hB "xSet B")) "pr F (pr A B) e. blt_weights -> pNat A"
			(let* ((p-is (snd `(xInjD hF (xSetP hA hB) ,(pS (pS S S) S) xSetS ,(on 'anl 'anl))))
					(kind (λ (a b) `(exp (mpbird (Lsyl blt_natC ,(fst `(xInjD hA hB ,(num a) ,(num b) (mEqTrd ,p-is ,(on 'anr 'anr))))) (La1i ,(bkM-nat a)))))))
				(named `(Lsyl ,(el-ex '(i r x p) `(Lmpd anr (eord ,(kind 1 0) (eord ,(kind 0 1) ,(kind 0 0))))) (!! blt_weightsOut i r x p)))))
		(theorem F pub blt_awaitsNat ((R N class) (hR "xSet R") (hN "xSet N")) (str (awaits "R" "N") " -> pNat N")
			(let ((n-is (λ (a b eq) `(mpbird (Lsyl blt_natC ,(snd `(xInjD hR hN ,a ,b ,eq)))))))
				(named `(Lsyl (eori ,(append (n-is (num 0) (num 0) 'Lid) (list `(La1i ,(bkM-nat 0))))
						,(el-ex '(f r a b j) (append (n-is (pS S S) 'blm_addSet 'anr) (list `(sylc pAddNat ,(on 'anl 'anr) (Lsyl (blt_pairNat xSetS xSetS xSetS) ,(on 'anl 'anl 'anr)))))))
					(Lsyl anr (Lsyl (!! blt_countsOut f r a b j) blt_countsAll))))))

		# --The kind of each op
		(define (among k ks) (cond ((not (= k (car ks))) `(orrd ,(among k (cdr ks)))) ((null? (cdr ks)) 'Lid) (else '(orld Lid))))
		(define (ruled word) (λ (F k) (add-theorem F (sym "blt_" word (number->string k)) '() (str "blt_op" word " " (number-text k)) `(ax_mp mEqId ,(among k (if (equal? word "Ends") ends begins))))))
		(define F (fold (ruled "Ends") F ends))
		(define F (fold (ruled "Begins") F begins))
		(define (kind-of k) (cond ((memv k ends) 'end) ((memv k begins) 'begin) (else 'still)))
		(define (rule-of k) (case (kind-of k) ((end) (sym "blt_Ends" (number->string k))) ((begin) (sym "blt_Begins" (number->string k))) (else `(ax_mp mEqId ,(still-of k)))))

		# --A row: from the count at its items, whose ops are OPS, that at the item OWN with any operands and words. HIS and HN are the sets of the rest and of N,
		#   AW proves the count at the items in the context
		(define (more s n) (if (= n 0) s `(ax_mp ,(more s (- n 1)) skvSucSet)))
		(define (nats p n) (if (= n 0) p `(Lsyl pSuccNat ,(nats p (- n 1)))))
		(define (weigh-by own ops his hn aw)
			(define (rest-set ops) (if (null? ops) his `(blt_leadSet (blt_leadSet (blt_leadSet ,(num (car ops)))))))
			(define (call name k ops s) `(,name ,(num k) ,(rest-set ops) ,s ,(rule-of k)))
			(define (put name s aw nat) `(Lsyl (,name ,(num own) ,his ,s ,(rule-of own)) (iand ,aw ,nat)))
			# J bodies more are to end than the base, of the set S, which NAT proves to be a number; EQ proves that N is 1 more than the base, if it's a new one
			(define (go ops aw s nat j eq)
				(if (null? ops)
					(let ((is (λ (kind n new) (and (eq? (kind-of own) kind) (= j n) (eq? new (if eq #true #false))))) (same-n (λ (p) `(mpbid (Lsyl blt_awaitsC (iand (La1i mEqId) (opsSym ,eq))) ,p))))
						(cond
							((is 'still 0 #false) (put 'blt_putStill s aw nat))
							((is 'begin 1 #false) (put 'blt_putBegin s aw nat))
							((is 'still 1 #true) (same-n (put 'blt_putStill (more s 1) aw (nats nat 1))))
							((is 'end 0 #true) (same-n (put 'blt_putEnd s aw nat)))
							(else (error "weigh-by: the sum isn't that of the op" own))))
					(let* ((k (car ops)) (r (cdr ops)) (kind (kind-of k)))
						(cond
							((and (eq? kind 'end) (> j 0)) (go r (fst `(Lsyl ,(call 'blt_passOne k r (more s (- j 1))) (iand ,aw ,(nats nat (- j 1))))) s nat (- j 1) eq))
							((and (eq? kind 'end) eq) (error "weigh-by: below the 2nd base" own))
							((eq? kind 'end)
								`(sylc (!! eex k ,(leaf (go r (on 'anr 'anl 'anl) S (on 'anr 'anl 'anr) 0 (on 'anr 'anr)))) (Lsyl (!! blt_passEnd k ,@(cdr (call 'blt_passEnd k r s))) ,aw) Lid))
							(else
								(let ((p `(Lsyl ,(call (if (eq? kind 'still) 'blt_passStill 'blt_passBegin) k r (more s j)) ,aw)))
									(go r (fst p) s (or nat (snd p)) (if (eq? kind 'still) j (+ j 1)) eq)))))))
			(go ops aw hn (if (null? ops) `(Lsyl (blt_awaitsNat ,his ,hn) ,aw) #false) 0 #false))
	))
