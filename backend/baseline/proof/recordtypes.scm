# The types of the block 0 of rank 0, which the words of its record are: none is `any-type`, so the loop over them ends. Every other record goes on without it
(define-library (backend baseline proof recordtypes)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) words-text offset)
		(backend baseline proof recordchecks)
		(backend baseline proof recordruns)
		(prefix (only (backend baseline proof recordruns) F) backend/baseline/proof/recordruns:)
		(prefix (only (backend baseline proof grows) F) backend/baseline/proof/grows:)
		(prefix (only (backend baseline proof loops) F) backend/baseline/proof/loops:))
	(export F types-text)
	(begin
		(define F (unit "backend/baseline/proof/recordtypes"))
		(import-unit F backend/baseline/proof/recordruns:F)
		(import-unit F backend/baseline/proof/grows:F)
		(import-unit F backend/baseline/proof/loops:F)
		(define str string-append)
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))

		# --A word of the list where the record has it
		(theorem F blr_listAtC ((M T L K J X Y class)) #"K = J /\ X = Y -> (blt_at M T L (pMul u8 K) X <-> blt_at M T L (pMul u8 J) Y)" (proof (by congr)))
		(theorem F blr_listWord ((M T Q L E X class) (bound j w k z set)) #"blt_words M T Q mz L mz E X /\ (pNat j /\ paLT j E) -> E. w (blt_at M T L (pMul u8 j) w /\ pr j w e. X)"
			(let* ((word '(Lsyl anr (Lmpd anr (Lsyl (!! blr_wordOf j w) (Lsyl anl anl))))) (at (on 'anr 'anr 'anl 'anl)))
				(named `(Lmpd (Lmpd anr (Lsyl (!! blr_wordHas j w) anl)) (!! eximd w (exp (iand
					(Lmpd (Lsyl (!! blr_wordOut k z) ,word) (eord
						(exp (sylc absurd (Lsyl blr_notBelow ,(on 'anl 'anl 'anr 'anl)) anrl))
						,(elim '(k z) `(exp (mpbird (Lsyl blr_listAtC (iand (opsSym (Lsyl blr_zeroIs ,(on 'anr 'anl))) (mEqTrd ,(on 'anr 'anr 'anr) (opsSym (Lsyl blm_zero (Lsyl blr_atNat ,at)))))) ,at)))))
					anr)))))))
		(define none "A. j A. x (pr j x e. X -> ~ x = blc_any_type)")
		(def F local blr_noAny ((X class) (dummy j x set)) wff none)
		(theorem F blr_noAnyAll ((X class) (bound j x set)) (str "blr_noAny X -> " none) 'Lid)

		# --The loop is at each number with the same memory
		(def F local blr_still ((M class) (dummy i m set)) class "relationClass i m (m = M)")
		(theorem F blr_stillC ((I J U V M class)) #"I = J /\ U = V -> (U = M <-> V = M)" (proof (by congr)))
		(theorem F blr_stillIn ((M I U class) (bound i m set) (hI "xSet I") (hU "xSet U")) "U = M -> pr I U e. blr_still M"
			(named `(Lsyl (!! xRelI i m hI hU) (!! xPut i hI (!! xPut m hU (iand (iand anlr anr) (mpbird (Lsyl blr_stillC (iand anlr anr)) anll)))))))
		(theorem F blr_stillOut ((M I U class) (bound i m set) (hI "xSet I") (hU "xSet U")) "pr I U e. blr_still M -> U = M"
			(named `(Lsyl (!! eex i (!! eex m (mpbid (Lsyl blr_stillC anl) anr))) (!! xRelE i m hI hU))))

		(define F (lemma F 'blr_typesBelow #"(pNat J /\ paLT J E) /\ (pNat E /\ paLT E u10000000000000000) -> paLT J u10000000000000000" '((0 1) (1 1))))
		(define F (lemma F 'blr_typesNext #"((pNat J /\ paLT J E) /\ (pNat E /\ paLT E u10000000000000000)) /\ Jn = pAdd J u1 -> paLT Jn u10000000000000000" '((0 1) (1 1) (2 1))))
		(define F (lemma F 'blr_typesPlaces #"(pNat Q /\ pNat K) /\ ~ paLT u800000000000 (pAdd (pAdd Q K) u8) -> paLT Q u1000000000000 /\ paLT K u1000000000000" '(((0 1)) ((0 1)))))

		(define classes '(P L R N M Ro A Q I E X Wn Wa Wb Wc Wd Wv))
		(define facts `((hM "xSet M") (hA "xSet A") (hQ "xSet Q") (hE "xSet E") (gR "Gi -> blm_ready P L M A N") (gW ,(str "Gi -> " rec)) (gX "Gi -> blt_words M Ro Q mz (pAdd Q blc_size_record) mz E X")))
		(define nat-n (pth 'gR 'anl 'anr))
		(define num-e `(Lsyl blr_bitsNat ,(bits-in 'gW "e")))
		(define nat-e (fst num-e))
		(define lap-k (still-steps types-lap))
		(define end-k (still-steps types-end))
		(define (still-at i m p) `(Lsyl (!! blr_stillOut i1 m1 ,i ,m) ,p))

		# --1 word, in the context (Gi /\ the lap) /\ the word w
		(define F (add-theorem F 'blr_typesLap `((,@classes class) (b set) (Gi wff) (bound i j m k w i1 m1 k1 z x set) ,@facts (gY "Gi -> blr_noAny X"))
			(str "Gi -> blr_lap P L R bln_types (blr_still M) (cgr_w A (cgr_w Q (cgr_w E mz))) E " (number-text lap-k) " b")
			(let* ((given (λ (p) `(Lsyl ,p ,(on 'anl 'anl)))) (lap (λ steps (apply on (append '(anl anr) steps))))
					(i-in (lap 'anl 'anl)) (j-is (lap 'anl 'anr 'anl)) (nat-k (lap 'anl 'anr 'anr)) (m-is (still-at 'xSetS 'xSetS (lap 'anr 'anl))) (word (on 'anr 'anl))
					(nat-i (fst i-in)) (below `(iand ,i-in ,(given num-e))) (nat-j `(mpbird (Lsyl bNatCong ,j-is) (sylc pAddNat ,nat-i ,(n 1)))) (bits-j `(Lsyl blm_bitsOf (iand ,nat-j (Lsyl blr_typesNext (iand ,below ,j-is)))))
					(nat-l `(sylc pAddNat ,(given (fst 'gW)) ,(n (offset "blc_size_record")))) (nat-o `(sylc pMulNat ,(n 8) ,nat-i))
					(places `(Lsyl blr_typesPlaces (iand (iand ,nat-l ,nat-o) ,(pth word 'anr 'anr)))) (bits-l `(Lsyl obl_bits48 (iand ,nat-l ,(fst places)))) (bits-o `(Lsyl obl_bits48 (iand ,nat-o ,(snd places))))
					(goes-on `(mpbid (Lsyl blr_recordM ,m-is) (Lmpd (Lsyl (!! blr_stillIn i1 m1 xSetS xSetS) ,m-is) (Lsyl (!! blr_lapsGoAt m) ,(lap 'anr 'anr))))))
				(named `(Lsyl (!! blr_lapIs i j m k) (!! iald i (!! iald j (!! iald m (!! iald k (exp
					(Lmpd (Lsyl (!! blr_listWord i w k1 z) (iand (Lsyl gX anl) ,(on 'anr 'anl 'anl))) (!! opsElim w (exp (mpbird (Lsyl blr_recordM ,m-is)
						,(run types-lap (ready-with (given 'gR) nat-k) goes-on
							(list (cons '(base Q) (given (place-of 'gW))) (cons '(word E) (given (bits-in 'gW "e"))) (cons '(word J) `(Lsyl blm_bitsOf (iand ,nat-i (Lsyl blr_typesBelow ,below)))) (cons '(word Jn) bits-j)
								(cons '(word Js) bits-o) (cons '(word Ql) bits-l) (cons '(fact (ltu J E)) (snd i-in)) (cons '(fact (add (at Q 0) 64)) `(iand ,same ,bits-l))
								(cons '(fact (shl 3 J)) `(Lsyl blm_shl (iand (iand ,nat-i ,bits-o) ,same))) (cons '(fact (add Ql Js)) `(Lsyl blr_recordSum ,word)) (cons '(base Pj) `(Lsyl blr_recordArea ,word)) (cons '(load Pj) (fst word))
								(cons `(fact (eq X ,(offset "blc_any-type"))) `(Lmpd anrr (Lsyl (!! eal w) (Lsyl (!! eal i) (Lsyl (!! blr_noAnyAll i w) ,(given 'gY))))))
								(cons '(fact (add J 1)) `(iand (opsSym ,j-is) ,bits-j))))))))))))))))))

		# --All of them, and the 2 ways around the loop
		(define (behind-text k) (str "(pAdd " (number-text k) " N)"))
		(define (laps-text n) (str "(pAdd (pMul " (number-text lap-k) " E) " n ")"))
		(define typed-k (still-steps (car types-start)))
		(define untyped-k (still-steps (cadr types-start)))
		(define goal (list 'gO (str "Gi -> " (ok-text "next-record+122" '("A" "Q" "E") "N"))))
		(define record-goal (λ (i steps) (str "Gi -> " (ok-text "next-record+134" (list "A" "Q" "E" i) steps))))
		(define F (add-theorem F 'blr_typesAll `((,@classes class) (b set) (Gi wff) (bound c d i j m k w i1 m1 k1 z x set) ,@facts (gY "Gi -> blr_noAny X") ,goal)
			(record-goal "mz" (str "(pAdd " (number-text typed-k) " " (laps-text (behind-text end-k)) ")"))
			(let* ((nat-end `(sylc pAddNat ,(n end-k) ,nat-n)) (given (λ (p) `(Lsyl ,p anl))))
				(named (run (car types-start) (ready-with 'gR `(sylc pAddNat (sylc pMulNat ,(n lap-k) ,nat-e) ,nat-end))
					`(Lsyl (!! blr_laps c d i j m k w hM) (iand (iand (iand (iand ,nat-e ,nat-end) ,(n lap-k)) (iand (!! blr_typesLap i j m k w i1 m1 k1 z x hM hA hQ hE gR gW gX gY)
						(Lsyl (!! blr_lapsGoIs w) (!! iald w (exp (mpbird (Lsyl blr_recordM ,(still-at 'hE 'xSetS 'anr))
							,(run types-end (given 'gR) (given 'gO)
								(list (cons '(base Q) (given (place-of 'gW))) (cons '(word E) (given (bits-in 'gW "e"))) (cons '(fact (ltu E E)) `(Lsyl ordIrrefl ,(given nat-e)))))))))))
						(Lsyl (!! blr_stillIn i1 m1 ,(num 0) hM) ,same)))
					(list (cons '(base Q) (place-of 'gW)) (cons '(word E) (bits-in 'gW "e"))))))))

		(define most (max untyped-k (+ typed-k end-k)))
		(define types-text (λ (n) (str "(pAdd (pAdd " (number-text most) " (pMul " (number-text lap-k) " E)) " n ")")))
		(define top (types-text "N"))
		(define F (lemma F 'blr_typesMost (str #"pNat N /\ pNat E -> pNat " top #" /\ ~ paLT " top " (pAdd " (number-text typed-k) " " (laps-text (behind-text end-k)) ")") #false))
		(define F (lemma F 'blr_untypedMost (str #"pNat N /\ pNat E -> pNat " top #" /\ ~ paLT " top " " (behind-text untyped-k)) #false))
		(theorem F blr_recordArgC ((P L R B M A Q E I J K class) (b set)) (str "I = J -> (blp_ok P L R B M " (words-text '("A" "Q" "E" "I")) " b K <-> blp_ok P L R B M " (words-text '("A" "Q" "E" "J")) " b K)") (proof (by congr)))
		(define F (add-theorem F 'blr_recordTypes `((,@classes class) (b set) (Gi wff) (bound c d i j m k w i1 m1 k1 z x set) ,@facts (hI "xSet I") (gT #"Gi -> (I = mz -> blr_noAny X)") ,goal) (record-goal "I" top)
			(let ((given (λ (p) `(Lsyl ,p anl))) (nats `(iand ,nat-n ,nat-e)))
				(named `(casesd
					(exp (mpbird (Lsyl blr_recordArgC anr) ,(raised-by (given `(Lsyl blr_typesMost ,nats)) `(hA hQ hE ,(num 0))
						`(!! blr_typesAll c d i j m k w i1 m1 k1 z x hM hA hQ hE ,(given 'gR) ,(given 'gW) ,(given 'gX) (Lmpd anr ,(given 'gT)) ,(given 'gO)))))
					(exp ,(raised-by (given `(Lsyl blr_untypedMost ,nats)) '(hA hQ hE hI)
						(run (cadr types-start) (given 'gR) (given 'gO)
							(list (cons '(base Q) (given (place-of 'gW))) (cons '(word E) (given (bits-in 'gW "e"))) (cons '(word I) (given (bits-in 'gW "op"))) (cons '(fact (eq I 0)) 'anr))))))))))
))
