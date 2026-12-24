# Before a system call: the names in the registers that it destroys go to their cells
(define-library (backend amd64-baseline proof spills)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof opstate) F) backend/amd64-baseline/proof/opstate:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/spills"))
		(import-unit F backend/amd64-baseline/proof/opstate:F)
		(define same '(La1i mEqId))

		(define (slots m) `(sx_isList (sxt_Slot) ,m))
		(define goals
			`((abl_spillsNil (E I) (,(slots '(sx_Nil)) (ws_isSet E) (ws_isSet I)) (bl_spills E (sx_Nil) I))
				(abl_spillsCons (E X R I) (,(slots '(sx_Cons X R)) (ws_isSet E) (ws_isSet I)) (bl_spills E (sx_Cons X R) I))))
		(generate F (λ (env mutation) (map (λ (r) (equation env r 'bl_spill 'bl_holds 'bl_has 'nat_eq)) goals)))

		(define spilled (λ (c) (string-append "ws_if (bl_has bl_lost (sx_arg1 " c ") = sx_True) (bl_spill P (sx_arg1 " c ") (sx_arg2 " c ") K) K")))
		(theorem F abl_spillsOf ((P A C K class)) (string-append "A = C -> " (spilled "A") " = " (spilled "C"))
			`(sxn_syl3 ws_ifEq (Lsyl Teqeq1 (sylc bl_hasEq ,same sxx_arg1Eq)) ,(mp* 'bl_spillEq same 'sxx_arg1Eq 'sxx_arg2Eq same) ,same))
		(theorem F abl_spillsNext ((P C Q I class))
			(string-append #"(sx_isList sxt_Slot (sx_Cons C Q) /\ ws_isSet P) /\ ws_isSet I -> bl_spills P (sx_Cons C Q) I = "
				"ws_if (bl_has bl_lost (sx_arg1 C) = sx_True) (bl_spill P (sx_arg1 C) (sx_arg2 C) (bl_spills P Q I)) (bl_spills P Q I)")
			(tr (mp* 'abl_spillsCons (pth 'anl 'anl) (pth 'anl 'anr) 'anr) '(Lsyl abl_spillsOf (La1i sx_arg1Node))))

		# -- The places P, by which the code spills, agree with the places E that the names have by then on all slots to come

		(def F local abl_agree ((P E Q class) (dummy a y set)) wff
			#"A. a A. y ((sx_isNat a /\ sx_isNat y) /\ abl_slotAt Q a y -> (bl_holds P a y = sx_True <-> bl_holds E a y = sx_True))")
		(theorem F abl_agreeIs ((P E Q class) (bound a y set))
			#"abl_agree P E Q <-> A. a A. y ((sx_isNat a /\ sx_isNat y) /\ abl_slotAt Q a y -> (bl_holds P a y = sx_True <-> bl_holds E a y = sx_True))" 'biid)
		(theorem F abl_agreeOf ((P E Q A B X Y class))
			(string-append #"A = B /\ X = Y -> (((sx_isNat A /\ sx_isNat X) /\ abl_slotAt Q A X -> (bl_holds P A X = sx_True <-> bl_holds E A X = sx_True)) <-> "
				#"((sx_isNat B /\ sx_isNat Y) /\ abl_slotAt Q B Y -> (bl_holds P B Y = sx_True <-> bl_holds E B Y = sx_True)))") '(:steps (by congr)))
		(theorem F abl_agreeAt ((P E Q A Y class) (bound a y set))
			#"abl_agree P E Q /\ ((sx_isNat A /\ sx_isNat Y) /\ abl_slotAt Q A Y) -> (bl_holds P A Y = sx_True <-> bl_holds E A Y = sx_True)"
			`(!! opsUse a (Lsyl sx_indSet ,(pth 'anr 'anl 'anl)) (!! opsUse y (Lsyl (Lsyl sx_indSet ,(pth 'anr 'anl 'anr)) anl)
				(Lmpd (Lsyl anr ,(up 2)) (mpbid (Lsyl abl_agreeOf (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! eal y) (Lsyl (!! eal a) (Lsyl (bi1i (!! abl_agreeIs a y)) (Lsyl anl ,(up 2))))))))))
		(theorem F abl_agreeI ((G wff) (P E Q class) (bound a y set)
				(h #"G /\ ((sx_isNat a /\ sx_isNat y) /\ abl_slotAt Q a y) -> (bl_holds P a y = sx_True <-> bl_holds E a y = sx_True)")) "G -> abl_agree P E Q"
			'(Lsyl (bi2i (!! abl_agreeIs a y)) (!! iald a (!! ialda y h))))
		(theorem F abl_agreeSelf ((P Q class) (bound a y set)) "T. -> abl_agree P P Q" '(!! abl_agreeI a y (La1i biid)))
		(define sets '(iand (Lsyl sx_indSet (Lsyl anl (Lsyl anl anr))) (Lsyl sx_indSet (Lsyl anr (Lsyl anl anr)))))
		(theorem F abl_agreeRest ((P E H Q class) (bound a y set)) #"(H e. sxt_Slot /\ sx_isList sxt_Slot Q) /\ abl_agree P E (sx_Cons H Q) -> abl_agree P E Q"
			`(!! abl_agreeI a y (Lsyl (!! abl_agreeAt b c) (iand (Lsyl anr anl) (iand (Lsyl anl anr) (Lmpd (orrd (Lsyl anr anr)) (Lsyl abl_slotTo (iand (Lsyl anl anl) ,sets))))))))
		(theorem F abl_pRegInj ((A B class)) "sx_pReg A = sx_pReg B -> A = B" (tr '(La1i (ax_mp sx_arg1Node Teqcom)) 'sxx_arg1Eq '(La1i sx_arg1Node)))
		(theorem F abl_agreeEvict ((P E D X Q class) (bound a y set))
			#"(((sx_isPlaces E /\ sx_isNat D) /\ sx_isNat X) /\ abl_out Q D) /\ abl_agree P E Q -> abl_agree P (bl_evict E D X) Q"
			(let* ((types (pth 'anl 'anl 'anl)) (a (pth 'anr 'anl 'anl)) (y (pth 'anr 'anl 'anr)) (slot '(Lsyl anr anr))
					(place `(Lsyl abl_evictAt (iand ,types ,y))) (up (λ (p) `(Lsyl ,p anl)))
					(other `(mtd (Lsyl abl_outAt (iand ,(pth 'anl 'anl 'anr) (Lsyl sx_indSet ,y))) (exp (mpbid (Lsyl abl_slotCg2 (iand (iand ,same anr) ,same)) ,(up slot)))))
					(moved `(casesd
						(exp (bitrd (Lsyl Teqeq1 (Lsyl ws_ifT anr)) (ibid
							(exp (sylc absurd (La1i ,(sx-sym-ne 'pCell 'pReg)) ,(tr '(La1i (ax_mp sx_headNode Teqcom)) '(Lsyl sx_headEq anr) '(La1i sx_headNode))))
							(exp (sylc absurd ,(up (up other)) (Lsyl abl_pRegInj ,(tr '(opsSym anr) '(Lsyl (Lsyl anl anr) anl))))))))
						(exp (Lsyl Teqeq1 (Lsyl ws_ifF anr))))))
				`(!! abl_agreeI a y (bitrd (Lsyl (!! abl_agreeAt b c) (iand (Lsyl anr anl) anr))
					(bicomd (bitrd (Lsyl abl_holdsIs (iand (iand ,(mp* 'bl_evictTy (pth types 'anl 'anl) (pth types 'anl 'anr) (pth types 'anr)) ,a) ,y))
						(bitrd (Lsyl Teqeq1 ,place) (bitrd ,moved
							(bicomd (Lsyl abl_holdsIs (iand (iand ,(pth types 'anl 'anl) ,a) ,y)))))))))))

		# -- The induction over the slots, for all places and memories

		(def F local abl_passOn ((N X V D Ls T E I H M R class) (dummy m set)) wff #"A. m (abl_now N V Ls E H M R m -> abl_does N X V D Ls T I R m)")
		(theorem F abl_passOnIs ((N X V D Ls T E I H M R class) (bound m set))
			#"abl_passOn N X V D Ls T E I H M R <-> A. m (abl_now N V Ls E H M R m -> abl_does N X V D Ls T I R m)" 'biid)
		(theorem F abl_passOnOf ((N X V D Ls T E B I H M R class)) #"E = B -> (abl_passOn N X V D Ls T E I H M R <-> abl_passOn N X V D Ls T B I H M R)" '(:steps (by congr)))
		(theorem F abl_nowOf ((N V Ls E B H M R K class)) #"E = B -> (abl_now N V Ls E H M R K <-> abl_now N V Ls B H M R K)" '(:steps (by congr)))
		(theorem F abl_nowAt ((N X V D Ls T E I H M R K J class))
			#"K = J -> ((abl_now N V Ls E H M R K -> abl_does N X V D Ls T I R K) <-> (abl_now N V Ls E H M R J -> abl_does N X V D Ls T I R J))" '(:steps (by congr)))
		(theorem F abl_passOnAt ((N X V D Ls T E I H M R class) (k set) (bound m set))
			#"abl_passOn N X V D Ls T E I H M R /\ abl_now N V Ls E H M R k -> abl_does N X V D Ls T I R k"
			`(Lmpd anr (!! opsUse m (La1i ws_setSet) (mpbid (Lsyl abl_nowAt anr) (Lsyl (!! eal m) (Lsyl (bi1i (!! abl_passOnIs m)) (Lsyl anl anl)))))))
		(define (hyps e k q r)
			(string-append "((sx_isPlaces " e #" /\ (abl_agree P " e " " q #" /\ abl_queue " q #")) /\ (abl_now N V Ls " e " H M " r " " k #" /\ abl_passOn N X V D Ls T (bl_evicts " e " " q ") I H M " r "))"))
		(define (goal e k q) (string-append "(" (hyps e k q "R") " -> abl_does N X V D Ls T (bl_spills P " q " I) R " k ")"))
		(def F local abl_spillsOk ((N X V D Ls T P I H M R Q class) (dummy e k set)) wff (string-append "A. e A. k " (goal "e" "k" "Q")))
		(theorem F abl_spillsOkIs ((N X V D Ls T P I H M R Q class) (bound e k set)) (string-append "abl_spillsOk N X V D Ls T P I H M R Q <-> A. e A. k " (goal "e" "k" "Q")) 'biid)
		(theorem F abl_spillsOkCg ((N X V D Ls T P I H M R A B class)) "A = B -> (abl_spillsOk N X V D Ls T P I H M R A <-> abl_spillsOk N X V D Ls T P I H M R B)" '(:steps (by congr)))
		(theorem F abl_spillsOkOf ((N X V D Ls T P I H M R Q A B K J class)) (string-append #"A = B /\ K = J -> (" (goal "A" "K" "Q") " <-> " (goal "B" "J" "Q") ")") '(:steps (by congr)))
		(theorem F abl_spillsAt ((N X V D Ls T P I H M R Q E class) (k set) (bound e j set))
			(string-append #"abl_spillsOk N X V D Ls T P I H M R Q /\ " (hyps "E" "k" "Q" "R") " -> abl_does N X V D Ls T (bl_spills P Q I) R k")
			`(Lmpd anr (!! opsUse e (Lsyl sx_indSet ,(pth 'anr 'anl 'anl)) (!! opsUse j (La1i ws_setSet) (mpbid (Lsyl abl_spillsOkOf (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl (!! eal j) (Lsyl (!! eal e) (Lsyl (bi1i (!! abl_spillsOkIs e j)) (Lsyl anl ,(up 2))))))))))
		(theorem F abl_spillsStep ((N X V D Ls T P I H M C Q E class) (r k set) (bound m set))
			(string-append #"(((ws_isSet P /\ ws_isSet I) /\ (C e. sxt_Slot /\ sx_isList sxt_Slot Q)) /\ abl_spillsOk N X V D Ls T P I H M r Q) /\ " (hyps "E" "k" "(sx_Cons C Q)" "r")
				" -> abl_does N X V D Ls T (bl_spills P (sx_Cons C Q) I) r k")
			(let* ((g (λ (k . path) (apply pth (cons (up k) path))))
					(p (λ (k) (g k 'anl 'anl 'anl 'anl))) (i (λ (k) (g k 'anl 'anl 'anl 'anr))) (cell (λ (k) (g k 'anl 'anl 'anr))) (hyp (λ (k) (g k 'anl 'anr)))
					(e (λ (k) (g k 'anr 'anl 'anl))) (agree (λ (k) (g k 'anr 'anl 'anr 'anl))) (now (λ (k) (g k 'anr 'anr 'anl))) (next (λ (k) (g k 'anr 'anr 'anr)))
					(list-t (λ (k) `(sylc sx_isList_Cons ,(fst (cell k)) ,(snd (cell k))))) (reg (λ (k) `(Lsyl anr (Lsyl sx_isSlotInv (Lsyl sx_isSlot_elE ,(fst (cell k)))))))
					(queue (λ (k) `(mpbid (Lsyl abl_queueCons ,(cell k)) ,(g k 'anr 'anl 'anr 'anr)))) (rest (λ (k) `(Lsyl (!! abl_agreeRest a y) (iand ,(cell k) ,(agree k)))))
					(evicts (λ (k) (mp* 'abl_evictsCons (list-t k) `(Lsyl sx_indSet ,(e k))))) (types (λ (k) `(iand (iand ,(e k) ,(fst (reg k))) ,(snd (reg k)))))
					(open (λ (k) `(Lsyl abl_spillsNext (iand (iand ,(list-t k) ,(p k)) ,(i k)))))
					# the queue as the hypothesis wants it, from places F with the equation EQ of the places behind it, in the memory of NOW
					(on (λ (k f agree now eq) `(Lsyl (!! abl_spillsAt e j) (iand ,(hyp k) (iand (iand ,f (iand ,agree ,(snd (queue k)))) (iand ,now (mpbid (Lsyl abl_passOnOf ,eq) ,(next k))))))))
					# where the register is destroyed
					(evicts-l (λ (k lost) (tr (evicts k) `(sylc bl_evictsEq (Lsyl ws_ifT ,lost) ,same))))
					(both `(Lsyl (!! abl_agreeAt a y) (iand ,(agree 3) (iand (iand ,(fst (reg 3)) ,(snd (reg 3))) (Lsyl abl_slotHead ,(cell 3))))))
					(holds-e (λ (holds) `(mpbid ,both ,holds)))
					(word (λ (holds) `(Lsyl abl_wordsAt (iand ,(pth (now 3) 'anl 'anr) (iand (iand ,(snd (reg 3)) (Lsyl sx_indSet ,(fst (reg 3)))) (mpbid (Lsyl abl_holdsIs ,(types 3)) ,(holds-e holds)))))))
					(far (λ (holds) `(Lsyl abl_ltFar (iand (Lsyl natvNat ,(snd (reg 3))) ,(pth (word holds) 'anl 'anr)))))
					(kept `(Lsyl abl_memStore (iand (iand ,(pth (now 3) 'anr) ,(pth 'anl 'anr 'anl 'anr 'anr)) (iand (iand (Lsyl natvNat ,(snd (reg 3))) ,(far '(Lsyl anl anr))) (Lsyl anr anr))))))
				`(mpbird (Lsyl abl_letOf ,(open 0)) (casesd
					(exp (mpbird (Lsyl abl_letOf (Lsyl ws_ifT anr)) (abl_doesAsk (!! abl_doSpill m
						(iand (iand (Lsyl anl ,(pth (word 'anr) 'anl 'anl)) ,(snd (word 'anr))) (iand ,(snd (reg 3)) ,(far 'anr)))
						,(on 3 (mp* 'bl_evictTy (e 3) (fst (reg 3)) (snd (reg 3)))
							`(Lsyl (!! abl_agreeEvict a y) (iand (iand ,(types 3) ,(pth (queue 3) 'anl 'anr)) ,(rest 3)))
							`(iand (iand (Lsyl abl_knownSpill (iand (iand ,(pth (now 3) 'anl 'anl) ,(types 3)) (iand ,(holds-e '(Lsyl anl anr)) (Lsyl anr anr))))
								(Lsyl abl_wordsSpill (iand ,(pth (now 3) 'anl 'anr) ,(types 3)))) ,kept)
							(evicts-l 3 (at 3 1)))
						,(on 3 (e 3) (rest 3) (now 3)
							(tr (evicts-l 3 (at 3 1)) `(sylc bl_evictsEq (Lsyl ws_ifF (mtd anr (bi2d ,both))) ,same)))))))
					(exp (mpbird (Lsyl abl_letOf (Lsyl ws_ifF anr))
						,(on 1 (e 1) (rest 1) (now 1) (tr (evicts 1) `(sylc bl_evictsEq (Lsyl ws_ifF anr) ,same)))))))))
		(theorem F abl_spillsAll ((N X V D Ls T P I H M Q class) (r set)) #"ws_isSet P /\ ws_isSet I -> sx_isList sxt_Slot Q -> abl_spillsOk N X V D Ls T P I H M r Q"
			(let ((all (λ (p) `(Lsyl (bi2i (!! abl_spillsOkIs e k)) (!! iald e (!! ialda k ,p))))))
				(by-list 'abl_spillsOkCg
					(all `(mpbird (Lsyl abl_letOf ,(mp* 'abl_spillsNil '(La1i sx_isList_Nil) '(Lsyl anl anl) '(Lsyl anr anl)))
						(Lsyl (!! abl_passOnAt m) (iand (mpbid (Lsyl abl_passOnOf (sylc abl_evictsNil (La1i sx_isList_Nil) (Lsyl sx_indSet ,(pth 'anr 'anl 'anl)))) ,(pth 'anr 'anr 'anr)) ,(pth 'anr 'anr 'anl)))))
					(all `(Lsyl (!! abl_spillsStep m) (iand (iand (iand ,(up 4) (iand (Lsyl sx_elOf ,(at 4 1)) ,(at 4 2))) (Lsyl ,(ih 'abl_spillsOkCg 3) anl)) anr))))))
		(theorem F pub abl_doSpills ((G wff) (N X V E Ls T S I H M class) (r k set) (bound m set)
				(hr #"G -> (abl_regsOk S /\ ws_isSet I) /\ abl_now N V Ls (sx_arg1 S) H M r k")
				(hx #"G /\ abl_now N V Ls (sx_arg1 (bl_free S)) H M r m -> abl_does N X V E Ls T I r m"))
			"G -> abl_does N X V E Ls T (bl_spills (sx_arg1 S) (sx_arg2 S) I) r k"
			(let* ((parts `(Lsyl (bi1i abl_regsParts) ,(pth 'hr 'anl 'anl))) (types `(Lsyl sx_isRegsInv ,(pth parts 'anl 'anl))) (e (pth types 'anr 'anl)))
				`(Lsyl (!! abl_spillsAt e j) (iand (sylc abl_spillsAll (iand (Lsyl sx_indSet ,e) ,(pth 'hr 'anl 'anr)) ,(pth types 'anr 'anr))
					(iand (iand ,e (iand (La1i (ax_mp tru (!! abl_agreeSelf a y))) ,(pth parts 'anr 'anr)))
						(iand ,(snd 'hr) (Lsyl (bi2i (!! abl_passOnIs m)) (!! ialda m (Lsyl hx (iand anl (mpbird (Lsyl abl_nowOf (La1i sx_arg1Node)) anr)))))))))))
))
