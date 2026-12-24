# The functions on the registers keep `abl_regsOk`
(define-library (backend amd64-baseline proof regs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(prefix (only (backend amd64-baseline proof spare) F) backend/amd64-baseline/proof/spare:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/regs"))
		(import-unit F backend/amd64-baseline/proof/spare:F)

		(define refl '(La1i mEqId))
		(define nil-t '(La1i sx_isList_Nil))
		(define sized '(La1i sxt_SlotSized))
		(define (set-of p) `(Lsyl sx_indSet ,p))

		(def F abl_homesOk ((E Q class) (dummy a y set)) wff #"A. a A. y (sx_isNat y /\ bl_place E y = sx_pReg a -> abl_slotAt Q a y)")
		(theorem F abl_homesIs ((E Q class) (bound a y set)) #"abl_homesOk E Q <-> A. a A. y (sx_isNat y /\ bl_place E y = sx_pReg a -> abl_slotAt Q a y)" 'biid)
		(theorem F pub abl_regsParts ((S class))
			#"abl_regsOk S <-> (sx_isRegs S /\ sx_head (sx_arg2 S) = sym_Cons) /\ (abl_homesOk (sx_arg1 S) (sx_arg2 S) /\ abl_queue (sx_arg2 S))" 'biid)
		(theorem F abl_homeAtCg ((A B Y Z E Q class))
			#"A = B /\ Y = Z -> ((sx_isNat Y /\ bl_place E Y = sx_pReg A -> abl_slotAt Q A Y) <-> (sx_isNat Z /\ bl_place E Z = sx_pReg B -> abl_slotAt Q B Z))"
			'(:steps (by congr)))
		(theorem F pub abl_homesAt ((E Q A Y class)) #"abl_homesOk E Q /\ ((ws_isSet A /\ sx_isNat Y) /\ bl_place E Y = sx_pReg A) -> abl_slotAt Q A Y"
			`(!! opsUse a ,(pth 'anr 'anl 'anl) (!! opsUse y ,(set-of (pth 'anl 'anr 'anl 'anr))
				(Lmpd (iand ,(pth (up 2) 'anr 'anl 'anr) ,(pth (up 2) 'anr 'anr))
					(mpbid (Lsyl abl_homeAtCg (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! eal y) (Lsyl (!! eal a) (Lsyl (bi1i (!! abl_homesIs a y)) ,(pth (up 2) 'anl)))))))))
		(theorem F abl_homesI ((G wff) (E Q class) (bound a y set) (h #"G /\ (sx_isNat y /\ bl_place E y = sx_pReg a) -> abl_slotAt Q a y")) #"G -> abl_homesOk E Q"
			'(Lsyl (bi2i (!! abl_homesIs a y)) (!! iald a (!! ialda y h))))
		(theorem F abl_partsCg ((E D Q R class))
			#"E = D /\ Q = R -> (sx_head Q = sym_Cons /\ (abl_homesOk E Q /\ abl_queue Q) <-> sx_head R = sym_Cons /\ (abl_homesOk D R /\ abl_queue R))" '(:steps (by congr)))
		(theorem F abl_regsArgs ((E Q class)) #"sx_arg1 (sx_regs E Q) = E /\ sx_arg2 (sx_regs E Q) = Q" '(iani sx_arg1Node sx_arg2Node))
		(theorem F abl_regsI ((E Q class))
			#"(sx_isPlaces E /\ sx_isList sxt_Slot Q) /\ (sx_head Q = sym_Cons /\ (abl_homesOk E Q /\ abl_queue Q)) -> abl_regsOk (sx_regs E Q)"
			(let ((p '(mpbird (La1i (ax_mp abl_regsArgs abl_partsCg)) anr)))
				`(Lsyl (bi2i abl_regsParts) (iand (iand (sylc sx_isRegs_regs ,(pth 'anl 'anl) ,(pth 'anl 'anr)) ,(fst p)) ,(snd p)))))
		# E, Q and what is known of them, from the proof of `abl_regsOk S`
		(define (parts p) `(Lsyl (bi1i abl_regsParts) ,p))
		(define (e-of p) `(Lsyl anl (Lsyl anr (Lsyl sx_isRegsInv ,(pth (parts p) 'anl 'anl)))))
		(define (q-of p) `(Lsyl anr (Lsyl anr (Lsyl sx_isRegsInv ,(pth (parts p) 'anl 'anl)))))
		(define (head-of p) (pth (parts p) 'anl 'anr))
		(define (homes-of p) (pth (parts p) 'anr 'anl))
		(define (queue-of p) (pth (parts p) 'anr 'anr))
		(define (no-reg eq) `(sylc absurd (La1i ,(sx-sym-ne 'pCell 'pReg)) ,(tr '(opsSym (La1i sx_headNode)) `(Lsyl sx_headEq ,eq) '(La1i sx_headNode))))

		(theorem F pub abl_setOk ((S X P class))
			#"(abl_regsOk S /\ sx_isNat X) /\ (sx_isPlace P /\ ~ sx_head P = sym_pReg) -> abl_regsOk (bl_set S X P)"
			(let* ((s (pth 'anl 'anl)) (x (pth 'anl 'anr)) (p (pth 'anr 'anl)) (g (up 2)) (w (λ (p) `(Lsyl ,p ,g))) (y (pth 'anl 'anr 'anl)))
				`(Lsyl abl_regsI (iand (iand ,(mp* 'bl_putTy (e-of s) x p) ,(q-of s)) (iand ,(head-of s) (iand
					(!! abl_homesI a y (casesd
						(exp (sylc absurd ,(w (pth 'anr 'anr)) ,(tr `(Lsyl sx_headEq ,(tr `(opsSym ,(tr `(sylc bl_placeEq ,refl anr) (mp* 'abl_atName (w (e-of s)) (w x) (w p)))) (pth 'anl 'anr 'anr))) '(La1i sx_headNode))))
						(exp (Lsyl abl_homesAt (iand ,(w (homes-of s)) (iand (iand (La1i ws_setSet) ,y)
							,(tr `(opsSym ,(mp* 'abl_atNameNe (w (e-of s)) (w x) y (w p) 'anr)) (pth 'anl 'anr 'anr))))))))
					,(queue-of s)))))))

		# A name goes to a register: `bl_take` and `bl_params`
		(theorem F abl_homesPut ((E Q D X class))
			#"((sx_isPlaces E /\ sx_isList sxt_Slot Q) /\ (sx_isNat D /\ sx_isNat X)) /\ abl_homesOk E Q -> abl_homesOk (bl_put E X (sx_pReg D)) (list_append Q (sx_Cons (sx_slot D X) sx_Nil))"
			(let* ((w (λ (p) `(Lsyl ,p ,(up 2)))) (e (w (pth 'anl 'anl 'anl))) (q (w (pth 'anl 'anl 'anr))) (d (w (pth 'anl 'anr 'anl))) (x (w (pth 'anl 'anr 'anr)))
					(p `(Lsyl sx_isPlace_pReg ,d)) (y (pth 'anl 'anr 'anl)) (is (pth 'anl 'anr 'anr)) (sets '(La1i (iani (! ws_setSet a) (! ws_setSet y))))
					(slot `(Lsyl sx_isSlot_el (sylc sx_isSlot_slot ,d ,x)))
					(cat '(Lsyl (sylc abl_slotCat (iand (sylc sx_isList_Cons (Lsyl sx_isSlot_el (Lsyl (sylc sx_isSlot_slot anl anr) (Lsyl anr anl))) (La1i sx_isList_Nil))
						(La1i (iani (! ws_setSet a) (! ws_setSet y)))) (Lsyl anr (Lsyl anl anl))) anl)))
				`(!! abl_homesI a y (mpbird ,cat (casesd
					(exp (orrd (Lmpd (orld (sylc sx_slot_eq
							,(tr '(opsSym (La1i sx_arg1Node)) `(Lsyl sxx_arg1Eq ,(tr `(opsSym ,(tr `(sylc bl_placeEq ,refl anr) (mp* 'abl_atName e x p))) is)) '(La1i sx_arg1Node)) (opsSym anr)))
						(Lsyl abl_slotTo (iand (iand ,slot ,nil-t) ,sets)))))
					(exp (orld (Lsyl abl_homesAt (iand ,(w 'anr) (iand (iand (La1i ws_setSet) ,y) ,(tr `(opsSym ,(mp* 'abl_atNameNe e x y p 'anr)) is)))))))))))
		(theorem F abl_homesEvict ((E H R class))
			#"((sx_isPlaces E /\ (H e. sxt_Slot /\ sx_isList sxt_Slot R)) /\ abl_homesOk E (sx_Cons H R)) -> abl_homesOk (bl_evict E (sx_arg1 H) (sx_arg2 H)) R"
			(let* ((w (λ (p) `(Lsyl ,p ,(up 2)))) (cell (w (pth 'anl 'anr))) (reg `(Lsyl anr (Lsyl sx_isSlotInv (Lsyl sx_isSlot_elE ,(fst cell))))) (y (pth 'anl 'anr 'anl))
					(is (tr `(opsSym (Lsyl abl_evictAt (iand (iand (iand ,(w (pth 'anl 'anl)) ,(fst reg)) ,(snd reg)) ,y))) (pth 'anl 'anr 'anr)))
					(old (tr '(opsSym (Lsyl ws_ifF anr)) is)))
				`(!! abl_homesI a y (casesd
					(exp ,(no-reg (tr '(opsSym (Lsyl ws_ifT anr)) is)))
					(exp (Lmpd (Lmpd (Lsyl abl_homesAt (iand ,(w 'anr) (iand (iand (La1i ws_setSet) ,y) ,old)))
							(Lsyl abl_slotOf (iand ,cell (La1i (iani (! ws_setSet a) (! ws_setSet y))))))
						(eord (exp (sylc absurd (Lsyl anr anl) (iand
								,(tr `(Lsyl ,old anl) '(Lsyl sx_pReg_eq (opsSym (Lsyl abl_slotReg anr))))
								(opsSym ,(tr '(Lsyl sxx_arg2Eq anr) '(La1i sx_arg2Node)))))) idd)))))))
		(theorem F abl_takeFirst ((E H R X class))
			#"((sx_isPlaces E /\ (H e. sxt_Slot /\ sx_isList sxt_Slot R)) /\ sx_isNat X) /\ (abl_homesOk E (sx_Cons H R) /\ abl_queue (sx_Cons H R)) -> abl_regsOk (sx_regs (bl_put (bl_evict E (sx_arg1 H) (sx_arg2 H)) X (sx_pReg (sx_arg1 H))) (list_append R (sx_Cons (sx_slot (sx_arg1 H) X) sx_Nil)))"
			(let* ((e (pth 'anl 'anl 'anl)) (cell (pth 'anl 'anl 'anr)) (r (snd cell)) (x (pth 'anl 'anr)) (reg `(Lsyl anr (Lsyl sx_isSlotInv (Lsyl sx_isSlot_elE ,(fst cell)))))
					(d (fst reg)) (v (mp* 'bl_evictTy e d (snd reg))) (slot `(Lsyl sx_isSlot_el (sylc sx_isSlot_slot ,d ,x))) (last-t `(sylc sx_isList_Cons ,slot ,nil-t))
					(q `(sylc abl_queueOf ,cell ,(pth 'anr 'anr))))
				`(Lsyl abl_regsI (iand (iand ,(mp* 'bl_putTy v x `(Lsyl sx_isPlace_pReg ,d)) ,(mp* 'list_appendTy r last-t sized))
					(iand (Lsyl abl_catHead (iand ,r (iand ,(set-of last-t) (La1i sx_headNode)))) (iand
						(Lsyl abl_homesPut (iand (iand (iand ,v ,r) (iand ,d ,x)) (Lsyl abl_homesEvict (iand (iand ,e ,cell) ,(pth 'anr 'anl)))))
						(Lmpd (iand ,(snd q) ,(pth q 'anl 'anr)) (Lmpd ,r (Lsyl abl_queueSnoc (iand (iand ,d ,x) ,(pth q 'anl 'anl)))))))))))
		(theorem F abl_regsOf ((S R class)) #"S = R -> (abl_regsOk S <-> abl_regsOk R)" '(:steps (by congr)))
		(theorem F abl_homesOf ((E Q R class)) #"Q = R -> (abl_homesOk E Q /\ abl_queue Q <-> abl_homesOk E R /\ abl_queue R)" '(:steps (by congr)))
		(theorem F pub abl_takeOk ((S X class)) #"abl_regsOk S /\ sx_isNat X -> abl_regsOk (bl_take S X)"
			(let* ((g '(Lsyl anl anl)) (h '(Lsyl anr anr)) (first (tr `(Lsyl sxx_arg1Eq ,h) '(La1i sx_arg1Node))) (rest (tr `(Lsyl sxx_arg2Eq ,h) '(La1i sx_arg2Node)))
					(reg `(Lsyl sxx_arg1Eq ,first)))
				`(Lmpd (Lsyl (!! abl_listCase a b) ,(q-of 'anl)) (eord
					(exp (sylc absurd (La1i ,(sx-sym-ne 'Nil 'Cons)) ,(tr '(opsSym (La1i sx_headNode)) '(Lsyl sx_headEq (opsSym anr)) (head-of g))))
					(!! opsElim a (!! opsElim b (exp (mpbird (Lsyl abl_regsOf ,(tr `(Lsyl ws_ifF (mpbird (noteqd (Lsyl Teqeq1 ,(tr `(Lsyl sx_headEq ,h) '(La1i sx_headNode)))) (La1i ,(sx-sym-ne 'Cons 'Nil))))
							`(sylc sx_regs_eq (sxn_syl3 bl_putEq (sxn_syl3 bl_evictEq ,refl ,reg (Lsyl sxx_arg2Eq ,first)) ,refl (Lsyl sx_pReg_eq ,reg))
								(sylc list_appendEq ,rest (sylc sx_Cons_eq (sylc sx_slot_eq ,reg ,refl) ,refl)))))
						(Lsyl abl_takeFirst (iand (iand (iand ,(e-of g) (Lsyl anl anr)) (Lsyl anr anl)) (mpbid (Lsyl abl_homesOf ,h) (iand ,(homes-of g) ,(queue-of g)))))))))))))

		# After a system call
		(theorem F pub abl_freeOk ((S class)) #"abl_regsOk S -> abl_regsOk (bl_free S)"
			(let* ((s '(Lsyl anl anl)) (y (pth 'anl 'anr 'anl)) (kept (λ (p) `(Lsyl bl_keptTy ,p))) (sets '(La1i (iani (! ws_setSet a) (! ws_setSet y))))
					(is (tr `(opsSym ,(mp* 'abl_evictsAt y (q-of s) (e-of s))) (pth 'anl 'anr 'anr)))
					(old (tr '(opsSym (Lsyl ws_ifF anr)) is)) (in `(Lsyl abl_homesAt (iand ,(homes-of s) (iand (iand (La1i ws_setSet) ,y) ,old))))
					(arg (tr `(Lsyl sxx_arg1Eq ,old) '(La1i sx_arg1Node))))
				`(Lsyl abl_regsI (iand (iand (sylc bl_evictsTy ,(e-of 'Lid) ,(q-of 'Lid)) (sylc bl_spareTy (La1i bl_lostTy) ,(kept (q-of 'Lid)))) (iand
					,(tr `(Lsyl sx_headEq (sylc abl_spareCons (La1i bl_lostTy) ,(set-of (kept (q-of 'Lid))))) '(La1i sx_headNode)) (iand
					(!! abl_homesI a y (casesd
						(exp ,(no-reg (tr '(opsSym (Lsyl ws_ifT anr)) is)))
						(exp (Lmpd (mpbird (sylc abl_keptSlot ,sets ,(q-of s)) (iand ,in (mtd anr (exp (iand
								(iand ,(tr `(Lsyl sx_headEq (Lsyl ,old anl)) '(La1i sx_headNode)) ,(tr `(sylc bl_hasEq ,refl (Lsyl ,arg anl)) 'anr))
								(mpbird (Lsyl abl_slotCg2 (iand (iand ,refl (Lsyl ,arg anl)) ,refl)) (Lsyl ,in anl)))))))
							(Lsyl abl_spareIn (iand (iand (La1i bl_lostTy) ,(kept (q-of s))) ,sets))))))
					(Lsyl abl_freeQueue (iand ,(q-of 'Lid) ,(queue-of 'Lid)))))))))
		(theorem F pub abl_copyOk ((S X Y class)) #"(abl_regsOk S /\ sx_isNat X) /\ sx_isNat Y -> abl_regsOk (bl_copy S X Y)"
			(let ((not-reg (λ (c) `(exp (mpbird (noteqd (Lsyl Teqeq1 anr)) (La1i ,(sx-sym-ne c 'pReg)))))))
				`(casesd
					(exp (mpbird (Lsyl abl_regsOf (Lsyl ws_ifT anr)) (Lsyl abl_setOk (iand (Lsyl anl anl)
						(iand (sylc bl_placeTy ,(e-of (pth 'anl 'anl 'anl)) (Lsyl anr anl)) (Lmpd anr (eord ,(not-reg 'pConst) ,(not-reg 'pLab))))))))
					(exp (mpbird (Lsyl abl_regsOf (Lsyl ws_ifF anr)) (Lsyl abl_takeOk (Lsyl anl anl)))))))

		# At the start of a block
		(define goals
			(let ((some '(sx_isList (sxt_BTy) (sx_Cons X R))))
				`((abl_paramsNil (I D E Q) ((sx_isList (sxt_BTy) (sx_Nil)) (ws_isSet I) (ws_isSet D) (ws_isSet E) (ws_isSet Q)) (bl_params (sx_Nil) I D E Q))
					(abl_paramsNone (X R I E Q) (,some (ws_isSet I) (ws_isSet E) (ws_isSet Q)) (bl_params (sx_Cons X R) I (sx_Nil) E Q))
					(abl_paramsSome (X R I D S E Q) (,some (ws_isSet I) (sx_isList (sxt_Nat) (sx_Cons D S)) (ws_isSet E) (ws_isSet Q)) (bl_params (sx_Cons X R) I (sx_Cons D S) E Q)))))
		(generate F (λ (env mutation) (map (λ (r) (equation env r 'bl_spare 'bl_put 'nat_inc 'list_append)) goals)))
		# what holds of the arguments of `bl_params` besides the types
		(def F local abl_starts ((I D E Q class)) wff
			#"((sx_isNat I /\ sx_isList sxt_Nat D) /\ (sx_isPlaces E /\ sx_isList sxt_Slot Q)) /\ ((abl_homesOk E Q /\ abl_queue (bl_spare D Q)) /\ sx_head (bl_spare D Q) = sym_Cons)")
		(def F local abl_entersOk ((T class) (dummy i d e q set)) wff #"A. i A. d A. e A. q (abl_starts i d e q -> abl_regsOk (bl_params T i d e q))")
		(theorem F abl_entersIs ((T class) (bound i d e q set)) #"abl_entersOk T <-> A. i A. d A. e A. q (abl_starts i d e q -> abl_regsOk (bl_params T i d e q))" 'biid)
		(theorem F abl_entersCg ((S T class)) #"S = T -> (abl_entersOk S <-> abl_entersOk T)" '(:steps (by congr)))
		(theorem F abl_startsCg ((T I D E Q I2 D2 E2 Q2 class))
			#"((I = I2 /\ D = D2) /\ E = E2) /\ Q = Q2 -> ((abl_starts I D E Q -> abl_regsOk (bl_params T I D E Q)) <-> (abl_starts I2 D2 E2 Q2 -> abl_regsOk (bl_params T I2 D2 E2 Q2)))"
			'(:steps (by congr)))
		(theorem F abl_startsOf ((D S I E Q class)) #"D = S -> (abl_starts I D E Q <-> abl_starts I S E Q)" '(:steps (by congr)))
		(theorem F abl_paramsOf ((D S T I E Q class)) #"D = S -> (abl_regsOk (bl_params T I D E Q) <-> abl_regsOk (bl_params T I S E Q))" '(:steps (by congr)))
		(theorem F abl_entersAt ((T I D E Q class)) #"abl_entersOk T /\ abl_starts I D E Q -> abl_regsOk (bl_params T I D E Q)"
			`(Lmpd anr (!! opsUse i ,(set-of (pth 'anr 'anl 'anl 'anl)) (!! opsUse d ,(set-of (pth 'anl 'anr 'anl 'anl 'anr)) (!! opsUse e ,(set-of (pth (up 2) 'anr 'anl 'anr 'anl))
				(!! opsUse q ,(set-of (pth (up 3) 'anr 'anl 'anr 'anr))
					(mpbid (Lsyl abl_startsCg (iand (iand (iand ,(at 4 1) ,(at 4 2)) ,(at 4 3)) ,(at 4 4)))
						(Lsyl (!! eal q) (Lsyl (!! eal e) (Lsyl (!! eal d) (Lsyl (!! eal i) (Lsyl (bi1i (!! abl_entersIs i d e q)) ,(pth (up 4) 'anl)))))))))))))
		(theorem F abl_entersNil ((I D E Q class)) #"abl_starts I D E Q -> abl_regsOk (bl_params sx_Nil I D E Q)"
			(let* ((d (pth 'anl 'anl 'anr)) (e (pth 'anl 'anr 'anl)) (q (pth 'anl 'anr 'anr)) (sets '(La1i (iani (! ws_setSet a) (! ws_setSet y)))))
				`(mpbird (Lsyl abl_regsOf ,(mp* 'abl_paramsNil nil-t (set-of (pth 'anl 'anl 'anl)) (set-of d) (set-of e) (set-of q)))
					(Lsyl abl_regsI (iand (iand ,e (sylc bl_spareTy ,d ,q)) (iand (Lsyl anr anr) (iand
						(!! abl_homesI a y (Lmpd (Lsyl abl_homesAt (iand ,(pth 'anl 'anr 'anl 'anl) (iand (iand (La1i ws_setSet) (Lsyl anl anr)) (Lsyl anr anr))))
							(Lsyl abl_spareIn (iand (iand (Lsyl ,d anl) (Lsyl ,q anl)) ,sets))))
						,(pth 'anr 'anl 'anr))))))))
		(theorem F abl_entersNone ((X R I E Q class)) #"sx_isList sxt_BTy (sx_Cons X R) /\ abl_starts I sx_Nil E Q -> abl_regsOk (bl_params (sx_Cons X R) I sx_Nil E Q)"
			(let* ((e (pth 'anr 'anl 'anr 'anl)) (q (pth 'anr 'anl 'anr 'anr)) (same `(sylc abl_spareNil ,nil-t ,(set-of q))))
				`(mpbird (Lsyl abl_regsOf ,(mp* 'abl_paramsNone 'anl (set-of (pth 'anr 'anl 'anl 'anl)) (set-of e) (set-of q)))
					(Lsyl abl_regsI (iand (iand ,e ,q) (iand ,(tr `(Lsyl sx_headEq (opsSym ,same)) (pth 'anr 'anr 'anr))
						(iand ,(pth 'anr 'anr 'anl 'anl) (mpbid (Lsyl abl_queueCg ,same) ,(pth 'anr 'anr 'anl 'anr)))))))))
		(theorem F abl_entersSome ((X R I D S E Q class))
			#"(sx_isList sxt_BTy (sx_Cons X R) /\ abl_entersOk R) /\ abl_starts I (sx_Cons D S) E Q -> abl_regsOk (bl_params (sx_Cons X R) I (sx_Cons D S) E Q)"
			(let* ((i (pth 'anr 'anl 'anl 'anl)) (ds (pth 'anr 'anl 'anl 'anr)) (d `(Lsyl sx_isNat_elE (Lsyl anl (Lsyl abl_listCons ,ds)))) (s `(Lsyl anr (Lsyl abl_listCons ,ds)))
					(e (pth 'anr 'anl 'anr 'anl)) (q (pth 'anr 'anl 'anr 'anr)) (slot (λ (x) `(Lsyl sx_isSlot_el (sylc sx_isSlot_slot ,d ,x)))) (last-t `(sylc sx_isList_Cons ,(slot i) ,nil-t))
					(rest `(sylc bl_spareTy ,s ,q)) (cat `(Lmpd ,s (Lsyl abl_spareCat (iand ,q ,last-t))))
					(old `(mpbid (Lsyl abl_queueCons (iand ,(slot '(La1i sx_isNat_Z)) ,rest)) (mpbid (Lsyl abl_queueCg (sylc abl_spareCons ,ds ,(set-of q))) ,(pth 'anr 'anr 'anl 'anr)))))
				`(mpbird (Lsyl abl_regsOf ,(mp* 'abl_paramsSome (pth 'anl 'anl) (set-of i) ds (set-of e) (set-of q)))
					(Lsyl abl_entersAt (iand (Lsyl anr anl) (iand
						(iand (iand (Lsyl nat_incTy ,i) ,s) (iand ,(mp* 'bl_putTy e i `(Lsyl sx_isPlace_pReg ,d)) ,(mp* 'list_appendTy q last-t sized)))
						(iand (iand (Lsyl abl_homesPut (iand (iand (iand ,e ,q) (iand ,d ,i)) ,(pth 'anr 'anr 'anl 'anl)))
								(mpbird (Lsyl abl_queueCg ,cat) (Lmpd (iand ,(snd old) (mpbid (La1i (ax_mp sx_arg1Node abl_outCg)) ,(pth old 'anl 'anr)))
									(Lmpd ,rest (Lsyl abl_queueSnoc (iand (iand ,d ,i) (mpbid (La1i (ax_mp sx_arg1Node abl_homeOf)) ,(pth old 'anl 'anl))))))))
							,(tr `(Lsyl sx_headEq ,cat) `(Lsyl abl_catHead (iand ,rest (iand ,(set-of last-t) (La1i sx_headNode))))))))))))
		(theorem F abl_entersAll ((T class)) #"sx_isList sxt_BTy T -> abl_entersOk T"
			(let ((all (λ (p) `(Lsyl (bi2i (!! abl_entersIs i d e q)) (!! iald i (!! iald d (!! iald e (!! iald q (exp ,p)))))))))
				`(ax_mp tru ,(by-list 'abl_entersCg (all '(Lsyl abl_entersNil anr))
					(all (let ((full `(sylc sx_isList_Cons (Lsyl sx_elOf ,(at 4 1)) ,(at 4 2))) (g (λ (p) `(iand (Lsyl ,p anl) (mpbid (Lsyl abl_startsOf (Lsyl anr anr)) (Lsyl anr anl))))))
						`(Lmpd (Lsyl (!! abl_listCase a b) ,(pth 'anr 'anl 'anl 'anr)) (eord
							(exp (mpbird (Lsyl abl_paramsOf anr) (Lsyl abl_entersNone (iand (Lsyl ,full anl) (mpbid (Lsyl abl_startsOf anr) (Lsyl anr anl))))))
							(!! opsElim a (!! opsElim b (exp (mpbird (Lsyl abl_paramsOf (Lsyl anr anr))
								(Lsyl abl_entersSome ,(g `(iand ,full (Lsyl ,(ih 'abl_entersCg 3) anl))))))))))))))))
		(theorem F pub abl_enterOk ((T class)) #"sx_isList sxt_BTy T -> abl_regsOk (bl_enter T)"
			(let ((e '(La1i sx_isPlaces_noPlace)))
				`(Lsyl abl_entersAt (iand abl_entersAll (iand
					(iand (iand (La1i ,(sxb-isnat 1)) (La1i bl_orderTy)) (iand ,e ,nil-t))
					(iand (iand (!! abl_homesI a y ,(no-reg (tr '(opsSym (Lsyl abl_pqaNo (Lsyl anl anr))) '(Lsyl anr anr)))) (La1i abl_orderQueue))
						,(tr '(Lsyl sx_headEq (sylc abl_spareCons (La1i bl_orderTy) (La1i sx_Nil_set))) '(La1i sx_headNode))))))))
))
