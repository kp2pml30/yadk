# The queue of the registers: what is in a list of slots, and that each register is there once
(define-library (backend amd64-baseline proof queue)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof rel) F) backend/amd64-baseline/proof/rel:)
		(prefix (only (backend amd64-baseline proof moveeqs) F) backend/amd64-baseline/proof/moveeqs:)
		(prefix (only (backend amd64-baseline proof places) F) backend/amd64-baseline/proof/places:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/queue"))
		(import-unit F backend/amd64-baseline/proof/rel:F)
		(import-unit F backend/amd64-baseline/proof/moveeqs:F)
		(import-unit F backend/amd64-baseline/proof/places:F)

		(define (slots m) `(sx_isList (sxt_Slot) ,m))
		(define goals
			`((abl_catNil (S) (,(slots '(sx_Nil)) (ws_isSet S)) (list_append (sx_Nil) S))
				(abl_catCons (X R S) (,(slots '(sx_Cons X R)) (ws_isSet S)) (list_append (sx_Cons X R) S))))
		(generate F (λ (env mutation) (map (λ (r) (equation env r)) goals)))

		(define refl '(La1i mEqId))
		(define nil-t '(La1i sx_isList_Nil))
		(theorem F abl_elOf ((A B T class)) #"A = B -> (A e. T <-> B e. T)" '(:steps (by congr)))
		(theorem F abl_caseCg ((T X Y class) (bound a b set))
			#"X = Y -> ((X = sx_Nil \/ E. a E. b ((a e. T /\ sx_isList T b) /\ X = sx_Cons a b)) <-> (Y = sx_Nil \/ E. a E. b ((a e. T /\ sx_isList T b) /\ Y = sx_Cons a b)))"
			'(:steps (by congr)))
		(theorem F pub abl_listCase ((T X class) (bound a b set))
			#"sx_isList T X -> X = sx_Nil \/ E. a E. b ((a e. T /\ sx_isList T b) /\ X = sx_Cons a b)"
			`(ax_mp tru ,(by-list '(!! abl_caseCg a b) '(La1i (orl mEqId))
				`(Lsyl (orrd (!! abl_put a (La1i ws_setSet) (!! abl_put b (La1i ws_setSet)
					(iand (iand (mpbird (Lsyl abl_elOf (Lsyl anr anl)) (Lsyl sx_elOf ,(at 4 1))) (mpbird (Lsyl sx_indCong anr) ,(at 4 2)))
						(sylc sx_Cons_eq (opsSym (Lsyl anr anl)) (opsSym anr)))))) anl))))
		# G -> goal by the cases of the list P: G /\ X = sx_Nil, and G /\ ((a e. T /\ sx_isList T b) /\ X = sx_Cons a b)
		(define (cases-of p a b none some)
			`(Lmpd (Lsyl (!! abl_listCase ,a ,b) ,p) (eord (exp ,none) (!! opsElim ,a (!! opsElim ,b (exp ,some))))))
		(define cons-t `(sylc sx_isList_Cons ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anl 'anr)))
		(define (app-l p) `(sylc list_appendEq ,p ,refl))

		(theorem F abl_catHead ((B S class)) #"sx_isList sxt_Slot B /\ (ws_isSet S /\ sx_head S = sym_Cons) -> sx_head (list_append B S) = sym_Cons"
			(cases-of 'anl 'a 'b
				(tr `(Lsyl sx_headEq ,(tr (app-l 'anr) (mp* 'abl_catNil nil-t (pth 'anl 'anr 'anl)))) (pth 'anl 'anr 'anr))
				(tr `(Lsyl sx_headEq ,(tr (app-l '(Lsyl anr anr)) (mp* 'abl_catCons cons-t (pth 'anl 'anr 'anl)))) '(La1i sx_headNode))))

		# What is in a queue
		(theorem F abl_slotIs ((Q A Y class) (bound b c set))
			#"abl_slotAt Q A Y <-> E. b E. c ((sx_isList sxt_Slot b /\ sx_isList sxt_Slot c) /\ Q = list_append b (sx_Cons (sx_slot A Y) c))" 'biid)
		(theorem F pub abl_slotI ((B C Q A Y class))
			#"(sx_isList sxt_Slot B /\ sx_isList sxt_Slot C) /\ Q = list_append B (sx_Cons (sx_slot A Y) C) -> abl_slotAt Q A Y"
			`(Lsyl (bi2i (!! abl_slotIs b c)) (!! abl_put b (Lsyl sx_indSet (Lsyl anl anl)) (!! abl_put c (Lsyl sx_indSet (Lsyl (Lsyl anr anl) anl))
				(iand (iand (mpbird (Lsyl sx_indCong (Lsyl anr anl)) ,(pth 'anl 'anl 'anl 'anl)) (mpbird (Lsyl sx_indCong anr) ,(pth 'anl 'anl 'anl 'anr)))
					,(tr (pth 'anl 'anl 'anr) `(opsSym (sylc list_appendEq (Lsyl anr anl) (sylc sx_Cons_eq ,refl anr)))))))))
		# G -> goal from P: G -> abl_slotAt Q A Y; BODY in G /\ ((the lists b and c) /\ Q = ..)
		(define (from-slot p b c body) `(Lmpd (Lsyl (bi1i (!! abl_slotIs ,b ,c)) ,p) (!! opsElim ,b (!! opsElim ,c (exp ,body)))))
		# the end of a split is a set, from the 2 sets and the list C
		(define (end-set sets c) `(sylc sx_Cons_set (sylc sx_slot_set ,(fst sets) ,(snd sets)) (Lsyl sx_indSet ,c)))
		(define (no-nil eq) (tr '(opsSym (La1i sx_headNode)) `(Lsyl sx_headEq ,eq)))
		(define ne-nil `(La1i ,(sx-sym-ne 'Nil 'Cons)))
		(theorem F abl_noSplit ((B C A Y class)) #"(ws_isSet A /\ ws_isSet Y) /\ ((sx_isList sxt_Slot B /\ sx_isList sxt_Slot C) /\ sx_Nil = list_append B (sx_Cons (sx_slot A Y) C)) -> sym_Nil = sym_Cons"
			(tr (no-nil '(Lsyl anr anr)) `(Lsyl abl_catHead (iand ,(pth 'anr 'anl 'anl) (iand ,(end-set 'anl (pth 'anr 'anl 'anr)) (La1i sx_headNode))))))
		(theorem F pub abl_slotNil ((A Y class)) #"ws_isSet A /\ ws_isSet Y -> ~ abl_slotAt sx_Nil A Y"
			`(mtd ,ne-nil (exp ,(from-slot 'anr 'b 'c '(Lsyl abl_noSplit (iand (Lsyl anl anl) anr))))))
		(theorem F abl_slotOf ((H R A Y class))
			#"(H e. sxt_Slot /\ sx_isList sxt_Slot R) /\ (ws_isSet A /\ ws_isSet Y) -> abl_slotAt (sx_Cons H R) A Y -> H = sx_slot A Y \/ abl_slotAt R A Y"
			(let* ((s (end-set (pth 'anl 'anl 'anl 'anr) (pth 'anl 'anr 'anl 'anr))) (eq (pth 'anl 'anr 'anr))
					(none (tr eq (app-l 'anr) (mp* 'abl_catNil nil-t s)))
					(some (tr eq (app-l '(Lsyl anr anr)) (mp* 'abl_catCons cons-t s))))
				`(exp,(from-slot 'anr 'b 'c (cases-of (pth 'anr 'anl 'anl) 'd 'e
					`(orld ,(tr '(opsSym (La1i sx_arg1Node)) `(Lsyl sxx_arg1Eq ,none) '(La1i sx_arg1Node)))
					`(orrd (Lsyl abl_slotI (iand (iand ,(pth 'anr 'anl 'anr) ,(pth 'anl 'anr 'anl 'anr))
						,(tr '(opsSym (La1i sx_arg2Node)) `(Lsyl sxx_arg2Eq ,some) '(La1i sx_arg2Node))))))))))
		(theorem F abl_slotTo ((H R A Y class))
			#"(H e. sxt_Slot /\ sx_isList sxt_Slot R) /\ (ws_isSet A /\ ws_isSet Y) -> H = sx_slot A Y \/ abl_slotAt R A Y -> abl_slotAt (sx_Cons H R) A Y"
			`(eord
				(exp (Lsyl abl_slotI (iand (iand ,nil-t ,(pth 'anl 'anl 'anr))
					(opsSym ,(tr (mp* 'abl_catNil nil-t (end-set '(Lsyl anr anl) (pth 'anl 'anl 'anr))) `(sylc sx_Cons_eq (opsSym anr) ,refl))))))
				(exp ,(from-slot 'anr 'b 'c
					(let ((more `(sylc sx_isList_Cons ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anr 'anl 'anl))))
						`(Lsyl abl_slotI (iand (iand ,more ,(pth 'anr 'anl 'anr))
							(opsSym ,(tr (mp* 'abl_catCons more (end-set (pth 'anl 'anl 'anr) (pth 'anr 'anl 'anr))) `(sylc sx_Cons_eq ,refl (opsSym (Lsyl anr anr))))))))))))
		(theorem F pub abl_slotCons ((H R A Y class))
			#"(H e. sxt_Slot /\ sx_isList sxt_Slot R) /\ (ws_isSet A /\ ws_isSet Y) -> (abl_slotAt (sx_Cons H R) A Y <-> H = sx_slot A Y \/ abl_slotAt R A Y)"
			'(ibid abl_slotOf abl_slotTo))
		(theorem F abl_slotCg ((P Q A Y class)) #"P = Q -> (abl_slotAt P A Y <-> abl_slotAt Q A Y)" '(:steps (by congr)))
		(theorem F abl_slotCatCg ((M N R A Y class))
			#"M = N -> ((abl_slotAt (list_append M R) A Y <-> abl_slotAt M A Y \/ abl_slotAt R A Y) <-> (abl_slotAt (list_append N R) A Y <-> abl_slotAt N A Y \/ abl_slotAt R A Y))"
			'(:steps (by congr)))
		(theorem F pub abl_slotCat ((Q R A Y class))
			#"sx_isList sxt_Slot R /\ (ws_isSet A /\ ws_isSet Y) -> sx_isList sxt_Slot Q -> (abl_slotAt (list_append Q R) A Y <-> abl_slotAt Q A Y \/ abl_slotAt R A Y)"
			(let ((x-in `(Lsyl sx_elOf ,(at 3 1))) (sets (pth (up 3) 'anr)))
				(by-list 'abl_slotCatCg
					`(ibid
						(exp (orrd (mpbid (Lsyl abl_slotCg ,(tr (mp* 'abl_catNil nil-t '(Lsyl sx_indSet (Lsyl anl anl))))) anr)))
						(exp (mpbird (Lsyl abl_slotCg ,(tr (mp* 'abl_catNil nil-t '(Lsyl sx_indSet (Lsyl anl anl)))))
							(Lmpd anr (eord (Lsyl absurd (Lsyl abl_slotNil (Lsyl anr anl))) idd)))))
					`(bitrd (Lsyl abl_slotCg ,(mp* 'abl_catCons `(sylc sx_isList_Cons ,x-in ,(at 3 2)) `(Lsyl sx_indSet ,(pth (up 3) 'anl))))
						(bitrd (Lsyl abl_slotCons (iand (iand ,x-in ,(mp* 'list_appendTy (at 3 2) (pth (up 3) 'anl) '(La1i sxt_SlotSized))) ,sets))
							(bitrd (oreq2d ,(ih 'abl_slotCatCg 3))
								(bitrd (La1i (bicom orass)) (oreq1d (Lsyl bicom (Lsyl abl_slotCons (iand (iand ,x-in ,(at 3 2)) ,sets)))))))))))

		# Each register once
		(def F abl_out ((Q A class) (dummy z set)) wff #"A. z ~ abl_slotAt Q A z")
		(def F abl_queue ((Q class) (dummy a y z b c set)) wff
			#"A. a A. y A. b A. c ((sx_isList sxt_Slot b /\ sx_isList sxt_Slot c) /\ Q = list_append b (sx_Cons (sx_slot a y) c) -> abl_home a /\ A. z (~ abl_slotAt b a z /\ ~ abl_slotAt c a z))")
		(theorem F abl_outIs ((Q A class) (bound z set)) #"abl_out Q A <-> A. z ~ abl_slotAt Q A z" 'biid)
		(theorem F abl_queueIs ((Q class) (bound a y z b c set))
			#"abl_queue Q <-> A. a A. y A. b A. c ((sx_isList sxt_Slot b /\ sx_isList sxt_Slot c) /\ Q = list_append b (sx_Cons (sx_slot a y) c) -> abl_home a /\ A. z (~ abl_slotAt b a z /\ ~ abl_slotAt c a z))"
			'biid)
		(define (slot-eq q a y) `(Lsyl abl_slotCg2 (iand (iand ,q ,a) ,y)))
		(theorem F abl_slotCg2 ((P Q A B Y Z class)) #"(P = Q /\ A = B) /\ Y = Z -> (abl_slotAt P A Y <-> abl_slotAt Q B Z)" '(:steps (by congr)))
		(theorem F abl_homeOf ((A B class)) #"A = B -> (abl_home A <-> abl_home B)" '(:steps (by congr)))
		(theorem F abl_outOf ((P Q A B class)) #"P = Q /\ A = B -> (abl_out P A <-> abl_out Q B)" '(:steps (by congr)))
		(theorem F abl_outAt ((Q A Z class)) #"abl_out Q A /\ ws_isSet Z -> ~ abl_slotAt Q A Z"
			`(!! opsUse z anr (mpbid (noteqd ,(slot-eq refl refl 'anr)) (Lsyl (!! eal z) (Lsyl (bi1i (!! abl_outIs z)) (Lsyl anl anl))))))
		(theorem F abl_outI ((G wff) (Q A class) (bound z set) (h #"G -> ~ abl_slotAt Q A z")) #"G -> abl_out Q A" '(Lsyl (bi2i (!! abl_outIs z)) (!! iald z h)))
		# at a split
		(theorem F abl_queueAt ((Q A Y B C class))
			#"(abl_queue Q /\ (ws_isSet A /\ ws_isSet Y)) /\ ((sx_isList sxt_Slot B /\ sx_isList sxt_Slot C) /\ Q = list_append B (sx_Cons (sx_slot A Y) C)) -> abl_home A /\ (abl_out B A /\ abl_out C A)"
			(let* ((a (at 4 1)) (y (at 4 2)) (b (at 4 3)) (c (at 4 4)) (split (pth (up 4) 'anr))
					(all `(Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl (!! eal y) (Lsyl (!! eal a) (Lsyl (bi1i (!! abl_queueIs a y z b c)) ,(pth (up 4) 'anl 'anl)))))))
					(it `(Lmpd (iand (iand (mpbird (Lsyl sx_indCong ,b) ,(pth split 'anl 'anl)) (mpbird (Lsyl sx_indCong ,c) ,(pth split 'anl 'anr)))
						,(tr (snd split) `(opsSym (sylc list_appendEq ,b (sylc sx_Cons_eq (sylc sx_slot_eq ,a ,y) ,c))))) ,all))
					(out (λ (l side) `(!! abl_outI z (mpbid (noteqd ,(slot-eq l a refl)) (Lsyl ,side (Lsyl (!! eal z) ,(snd it))))))))
				`(!! opsUse a ,(pth 'anl 'anr 'anl) (!! opsUse y ,(pth 'anl 'anl 'anr 'anr) (!! opsUse b (Lsyl sx_indSet ,(pth (up 2) 'anr 'anl 'anl)) (!! opsUse c (Lsyl sx_indSet ,(pth (up 3) 'anr 'anl 'anr))
					(iand (mpbid (Lsyl abl_homeOf ,a) ,(fst it)) (iand ,(out b 'anl) ,(out c 'anr)))))))))
		(theorem F abl_queueI ((G wff) (Q class) (bound a y b c set)
			(h #"G /\ ((sx_isList sxt_Slot b /\ sx_isList sxt_Slot c) /\ Q = list_append b (sx_Cons (sx_slot a y) c)) -> abl_home a /\ (abl_out b a /\ abl_out c a)"))
			#"G -> abl_queue Q"
			(let ((out (λ (p) `(Lsyl (!! eal z) (Lsyl (bi1i (!! abl_outIs z)) (Lsyl ,p (Lsyl anr h)))))))
				`(Lsyl (bi2i (!! abl_queueIs a y z b c)) (!! iald a (!! iald y (!! iald b (!! iald c (exp (iand (Lsyl anl h) (!! iald z (iand ,(out 'anl) ,(out 'anr))))))))))))
		(define set-ay '(La1i (iani (! ws_setSet a) (! ws_setSet y))))
		(define set-az '(La1i (iani (! ws_setSet a) (! ws_setSet z))))
		(theorem F pub abl_queueNil () #"abl_queue sx_Nil"
			`(ax_mp tru (!! abl_queueI a y b c (sylc absurd ,ne-nil (Lsyl abl_noSplit (iand ,set-ay anr))))))

		(theorem F abl_slotEta0 ((X Y class)) #"X = Y -> (X = sx_slot (sx_arg1 X) (sx_arg2 X) <-> Y = sx_slot (sx_arg1 Y) (sx_arg2 Y))" '(:steps (by congr)))
		(theorem F abl_slotEta ((H class)) #"H e. sxt_Slot -> H = sx_slot (sx_arg1 H) (sx_arg2 H)"
			`(Lsyl (!! sx_abE w u abl_slotEta0) (Lsyl (!! sx_isSlotInd a b (exp (sylc (!! sx_abI w u abl_slotEta0) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_slot_set)))
				,(sym '(sylc sx_slot_eq (La1i sx_arg1Node) (La1i sx_arg2Node)))))) sx_isSlot_elE)))
		(theorem F abl_slotSets ((H class)) #"H e. sxt_Slot -> ws_isSet (sx_arg1 H) /\ ws_isSet (sx_arg2 H)"
			'(Lsyl (anim sx_indSet sx_indSet) (Lsyl anr (Lsyl sx_isSlotInv sx_isSlot_elE))))
		(theorem F abl_slotReg ((H A Y class)) #"H = sx_slot A Y -> sx_arg1 H = A" (tr 'sxx_arg1Eq '(La1i sx_arg1Node)))
		# the first of a queue
		(theorem F abl_slotHead ((H R class)) #"H e. sxt_Slot /\ sx_isList sxt_Slot R -> abl_slotAt (sx_Cons H R) (sx_arg1 H) (sx_arg2 H)"
			'(Lmpd (orld (Lsyl abl_slotEta anl)) (Lsyl abl_slotTo (iand Lid (Lsyl abl_slotSets anl)))))
		(theorem F abl_queueOf ((H R class))
			#"H e. sxt_Slot /\ sx_isList sxt_Slot R -> abl_queue (sx_Cons H R) -> (abl_home (sx_arg1 H) /\ abl_out R (sx_arg1 H)) /\ abl_queue R"
			(let* ((s (end-set '(Lsyl abl_slotSets (Lsyl anl anl)) '(Lsyl anr anl)))
					(first `(Lsyl abl_queueAt (iand (iand anr (Lsyl abl_slotSets (Lsyl anl anl))) (iand (iand ,nil-t (Lsyl anr anl))
						(opsSym ,(tr (mp* 'abl_catNil nil-t s) `(sylc sx_Cons_eq (opsSym (Lsyl abl_slotEta (Lsyl anl anl))) ,refl)))))))
					(more `(sylc sx_isList_Cons ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anl 'anl)))
					(rest `(Lsyl abl_queueAt (iand (iand (Lsyl anr anl) ,set-ay) (iand (iand ,more ,(pth 'anr 'anl 'anr))
						(opsSym ,(tr (mp* 'abl_catCons more (end-set set-ay (pth 'anr 'anl 'anr))) `(sylc sx_Cons_eq ,refl (opsSym (Lsyl anr anr)))))))))
					(out `(mtd (Lsyl abl_outAt (iand ,(pth rest 'anr 'anl) (La1i ws_setSet))) (exp (Lmpd (orrd anr) (Lsyl abl_slotTo (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anl 'anr 'anl 'anl)) ,set-az)))))))
				`(exp (iand (iand ,(fst first) ,(snd (snd first)))
					(!! abl_queueI a y b c (iand ,(fst rest) (iand (!! abl_outI z ,out) ,(snd (snd rest)))))))))
		(theorem F abl_queueTo ((H R class))
			#"H e. sxt_Slot /\ sx_isList sxt_Slot R -> (abl_home (sx_arg1 H) /\ abl_out R (sx_arg1 H)) /\ abl_queue R -> abl_queue (sx_Cons H R)"
			(let* ((s (end-set set-ay (pth 'anl 'anr 'anl 'anr))) (eq (pth 'anl 'anr 'anr)) (g (pth 'anl 'anl 'anl)) (q (pth 'anl 'anl 'anr))
					(none (tr eq (app-l 'anr) (mp* 'abl_catNil nil-t s)))
					(some (tr eq (app-l '(Lsyl anr anr)) (mp* 'abl_catCons cons-t s)))
					(head (λ (p) (tr '(opsSym (La1i sx_arg1Node)) `(Lsyl sxx_arg1Eq ,p) '(La1i sx_arg1Node))))
					(tail (λ (p) (tr '(opsSym (La1i sx_arg2Node)) `(Lsyl sxx_arg2Eq ,p) '(La1i sx_arg2Node))))
					# at b = sx_Nil, H is the slot of a
					(reg `(Lsyl abl_slotReg ,(head none)))
					# at b = sx_Cons d e the split is one of R, so a is in R, and not the register of H
					(split `(iand (iand ,(pth 'anr 'anl 'anr) ,(pth 'anl 'anr 'anl 'anr)) ,(tail some)))
					(rest `(Lsyl abl_queueAt (iand (iand ,(snd q) ,set-ay) ,split)))
					(same (tr `(Lsyl ,(tr `(Lsyl sxx_arg1Eq ,(head some))) anl) '(Lsyl abl_slotReg anr)))
					(other `(mtd (Lsyl abl_outAt (iand ,(pth q 'anl 'anr) (La1i ws_setSet)))
						(exp (mpbird ,(slot-eq refl same refl) (Lsyl (Lsyl abl_slotI ,split) anl)))))
					(out `(mtd (sylc obq_norI ,other (Lsyl abl_outAt (iand ,(pth rest 'anr 'anl) (La1i ws_setSet))))
						(exp (Lmpd (mpbid (Lsyl abl_slotCg (Lsyl (Lsyl anr anr) anl)) anr) (Lsyl abl_slotOf (iand (Lsyl (Lsyl anl anr) anl) ,set-az)))))))
				`(exp (!! abl_queueI a y b c ,(cases-of (pth 'anr 'anl 'anl) 'd 'e
					`(iand (mpbid (Lsyl abl_homeOf ,reg) ,(pth q 'anl 'anl)) (iand (!! abl_outI z (mpbird (noteqd (Lsyl abl_slotCg anr)) (La1i (ax_mp (iani ws_setSet ws_setSet) abl_slotNil))))
						(mpbid (Lsyl abl_outOf (iand ,(tail none) ,reg)) ,(pth q 'anl 'anr))))
					`(iand ,(fst rest) (iand (!! abl_outI z ,out) ,(snd (snd rest)))))))))
		(theorem F pub abl_queueCons ((H R class))
			#"H e. sxt_Slot /\ sx_isList sxt_Slot R -> (abl_queue (sx_Cons H R) <-> (abl_home (sx_arg1 H) /\ abl_out R (sx_arg1 H)) /\ abl_queue R)"
			'(ibid abl_queueOf abl_queueTo))
		(theorem F abl_queueCg ((M N class)) #"M = N -> (abl_queue M <-> abl_queue N)" '(:steps (by congr)))
		(theorem F abl_snocCg ((M N K D class)) #"M = N -> ((abl_queue M /\ abl_out M D -> abl_queue (list_append M K)) <-> (abl_queue N /\ abl_out N D -> abl_queue (list_append N K)))"
			'(:steps (by congr)))
		(theorem F pub abl_queueSnoc ((Q D X class))
			#"(sx_isNat D /\ sx_isNat X) /\ abl_home D -> sx_isList sxt_Slot Q -> abl_queue Q /\ abl_out Q D -> abl_queue (list_append Q (sx_Cons (sx_slot D X) sx_Nil))"
			(let* ((z-set '(La1i ws_setSet)) (reg '(La1i sx_arg1Node))
					(slot (λ (g) `(Lsyl sx_isSlot_el (sylc sx_isSlot_slot ,(pth g 'anl 'anl) ,(pth g 'anl 'anr)))))
					(last-t (λ (g) `(sylc sx_isList_Cons ,(slot g) ,nil-t))) (d-set (λ (g) `(Lsyl sx_indSet ,(pth g 'anl 'anl))))
					(k 4) (g (up k)) (x `(Lsyl sx_elOf ,(at k 1))) (l (at k 2)) (cell `(iand ,x ,l))
					(q (mp* 'abl_queueOf cell '(Lsyl anl anr)))
					(last-x `(Lsyl (Lsyl anl (Lsyl abl_slotSets ,x)) anl)) (x-sets `(Lsyl abl_slotSets ,x))
					# D is not the register of the first slot
					(ne `(mtd (Lsyl abl_outAt (iand (Lsyl anr anr) ,(snd x-sets)))
						(exp (mpbid ,(slot-eq refl `(opsSym ,(tr '(opsSym (La1i sx_arg1Node)) '(Lsyl abl_slotReg anr))) refl) (Lsyl (Lsyl abl_slotHead ,cell) anl)))))
					(z-sets `(iand ,(fst x-sets) ,z-set))
					(not-last `(mpbird (noteqd (Lsyl abl_slotCons (iand (iand ,(slot g) ,nil-t) ,z-sets))) (sylc obq_norI ,ne (Lsyl abl_slotNil ,z-sets))))
					(out-l `(!! abl_outI z (mtd (Lsyl abl_outAt (iand (Lsyl anr anr) ,z-set))
						(exp (Lmpd (orrd anr) (Lsyl (Lsyl abl_slotTo (iand ,cell (iand ,(d-set g) ,z-set))) anl)))))))
				(by-list 'abl_snocCg
					`(a1d (mpbird (Lsyl abl_queueCg (sylc abl_catNil ,nil-t (Lsyl sx_indSet ,(last-t 'Lid))))
						(Lmpd (iand (iand (mpbird (La1i (ax_mp sx_arg1Node abl_homeOf)) anr)
							(!! abl_outI z (Lsyl abl_slotNil (iand (sylc sxx_setEq (La1i (ax_mp sx_arg1Node Teqcom)) ,(d-set 'Lid)) ,z-set)))) (La1i abl_queueNil))
							(Lsyl abl_queueTo (iand ,(slot 'Lid) ,nil-t)))))
					`(exp (mpbird (Lsyl abl_queueCg (sylc abl_catCons (sylc sx_isList_Cons ,x ,l) (Lsyl sx_indSet ,(last-t g))))
						(Lmpd (iand (iand ,(pth q 'anl 'anl)
							(!! abl_outI z (mpbird (noteqd (Lmpd ,l (Lsyl abl_slotCat (iand ,(last-t g) ,z-sets))))
								(sylc obq_norI (Lsyl abl_outAt (iand ,(pth q 'anl 'anr) ,z-set)) ,not-last))))
							(Lmpd (iand ,(snd q) ,out-l) (Lsyl ,(ih 'abl_snocCg 3) anl)))
							(Lsyl abl_queueTo (iand ,x ,(mp* 'list_appendTy l (last-t g) '(La1i sxt_SlotSized))))))))))
))
