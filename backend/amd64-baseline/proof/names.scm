# The names of the bottom keep their values: when one goes to its cell, when an op changes registers, and when one is new
(define-library (backend amd64-baseline proof names)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend amd64-baseline proof rest) F) backend/amd64-baseline/proof/rest:)
		(prefix (only (backend amd64-baseline proof regs) F) backend/amd64-baseline/proof/regs:)
		(prefix (only (backend amd64-baseline proof rel) F) backend/amd64-baseline/proof/rel:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/names"))
		(import-unit F backend/amd64-baseline/proof/rest:F)
		(import-unit F backend/amd64-baseline/proof/regs:F)
		(import-unit F backend/amd64-baseline/proof/rel:F)
		(import-unit F logic/word/lia:F)

		(define refl '(La1i mEqId))
		(define is-set '(La1i ws_setSet))
		(def F abl_known ((Ls E R K G class) (dummy y t v n set)) wff
			#"A. y A. t A. v (yb_at G y t v -> E. n (((sx_isNat n /\ natv n = y) /\ paLT y u1000) /\ (x_word v /\ abl_held (bl_place E n) Ls R K n v)))")
		(theorem F pub abl_knownNames ((Ls S R K G class)) #"abl_names Ls S R K G <-> abl_known Ls (sx_arg1 S) R K G" 'biid)
		(theorem F abl_knownIs ((Ls E R K G class) (bound y t v n set))
			#"abl_known Ls E R K G <-> A. y A. t A. v (yb_at G y t v -> E. n (((sx_isNat n /\ natv n = y) /\ paLT y u1000) /\ (x_word v /\ abl_held (bl_place E n) Ls R K n v)))"
			'biid)
		(theorem F abl_heldAt ((A B Ls E R K V class)) #"A = B -> (abl_held (bl_place E A) Ls R K A V <-> abl_held (bl_place E B) Ls R K B V)" '(:steps (by congr)))
		(theorem F abl_heldTo ((P Q L R K Y U class)) #"P = Q -> (abl_held P L R K Y U <-> abl_held Q L R K Y U)" '(:steps (by congr)))
		(theorem F abl_heldOf ((A V W Ls E R K class)) #"V = W -> (x_word V /\ abl_held (bl_place E A) Ls R K A V <-> x_word W /\ abl_held (bl_place E A) Ls R K A W)" '(:steps (by congr)))
		(theorem F abl_atOf ((G A B T S V W class)) #"(A = B /\ T = S) /\ V = W -> (yb_at G A T V <-> yb_at G B S W)" '(:steps (by congr)))
		(theorem F abl_ltOf ((A B C class)) #"A = B -> (paLT A C <-> paLT B C)" '(:steps (by congr)))
		(theorem F pub abl_knownAt ((Ls E R K G X T V class))
			#"abl_known Ls E R K G /\ ((sx_isNat X /\ (xSet T /\ xSet V)) /\ yb_at G (natv X) T V) -> paLT (natv X) u1000 /\ (x_word V /\ abl_held (bl_place E X) Ls R K X V)"
			(let ((y (at 4 1)) (t (at 4 2)) (v (at 4 3)) (g (up 3)) (body '(Lsyl anr anr)))
				`(!! opsUse y (La1i sxd_natvSet) (!! opsUse t ,(pth 'anl 'anr 'anl 'anr 'anl) (!! opsUse v ,(pth (up 2) 'anr 'anl 'anr 'anr)
					(Lmpd (Lmpd (mpbird (Lsyl abl_atOf (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) ,(pth g 'anr 'anr))
							(Lsyl (!! eal v) (Lsyl (!! eal t) (Lsyl (!! eal y) (Lsyl (bi1i (!! abl_knownIs y t v n)) ,(pth g 'anl))))))
						(!! opsElim n (exp (iand (mpbid (Lsyl abl_ltOf ,y) ,(pth 'anr 'anl 'anr)) (mpbid (Lsyl abl_heldOf ,v)
							(iand ,(pth body 'anl) (mpbid (Lsyl abl_heldAt ,(mp* 'natvInj (pth 'anr 'anl 'anl 'anl) (pth (up 4) 'anr 'anl 'anl) (tr (pth 'anr 'anl 'anl 'anr) y)))
								,(pth body 'anr)))))))))))))
		(theorem F pub abl_knownTo ((G wff) (Ls E R K D S M H class) (bound n t v set) (h0 #"G -> abl_known Ls E R K H")
				(h #"G /\ ((sx_isNat n /\ paLT (natv n) u1000) /\ (x_word v /\ (yb_at H (natv n) t v /\ abl_held (bl_place E n) Ls R K n v))) -> abl_held (bl_place D n) Ls S M n v"))
			#"G -> abl_known Ls D S M H"
			`(Lsyl (bi2i (!! abl_knownIs y t v n)) (!! iald y (!! iald t (!! ialda v
				(Lmpd (Lmpd anr (Lsyl (!! eal v) (Lsyl (!! eal t) (Lsyl (!! eal y) (Lsyl (bi1i (!! abl_knownIs y t v n)) (Lsyl h0 anl))))))
					(!! eximd n (exp (iand (Lsyl anl anr) (iand ,(pth 'anr 'anr 'anl) (Lsyl h (iand (Lsyl anl anl)
						(iand (iand ,(pth 'anr 'anl 'anl 'anl) (mpbird (Lsyl abl_ltOf ,(pth 'anr 'anl 'anl 'anr)) ,(pth 'anr 'anl 'anr)))
							(iand ,(pth 'anr 'anr 'anl) (iand (mpbird (Lsyl abl_atOf (iand (iand ,(pth 'anr 'anl 'anl 'anr) ,refl) ,refl)) (Lsyl anr anl)) ,(pth 'anr 'anr 'anr))))))))))))))))

		# A name goes from its register to its cell
		(theorem F abl_heldIs ((P L R K Y U class) (bound d set))
			(string-append #"abl_held P L R K Y U <-> (E. d (P = sx_pReg d /\ (abl_home d /\ x_reg R (natv d) = U)) \/ P = sx_pCell /\ (abl_cellNo Y /\ mem_raw_loadRel K (abp_cell (natv Y)) u8 U)) \/ "
				#"(E. d (P = sx_pConst d /\ (sx_isNat d /\ natv d = U)) \/ E. d (P = sx_pLab d /\ (abl_fourI L (sx_iLab d) U /\ paLT U u80000000)))")
			'biid)
		(theorem F abl_heldCell ((L R K Y U class)) #"abl_cellNo Y /\ mem_raw_loadRel K (abp_cell (natv Y)) u8 U -> abl_held sx_pCell L R K Y U"
			`(Lsyl (bi2i (!! abl_heldIs e)) (orld (orrd (iand ,refl Lid)))))
		(theorem F abl_homeHas ((A B R U class)) #"A = B -> (abl_home A /\ x_reg R (natv A) = U <-> abl_home B /\ x_reg R (natv B) = U)" '(:steps (by congr)))
		(theorem F abl_heldInReg ((D L R K Y U class)) #"abl_home D /\ x_reg R (natv D) = U -> abl_held (sx_pReg D) L R K Y U"
			`(!! opsUse e (Lsyl sx_indSet (Lsyl anl (Lsyl anl anl))) (Lsyl (bi2i (!! abl_heldIs e)) (orld (orld (Lsyl (!! iex e) (iand (Lsyl sx_pReg_eq (opsSym anr))
				(mpbird (Lsyl abl_homeHas anr) anl))))))))
		(theorem F abl_heldMem ((P L R K M Y U class))
			#"(P = sx_pCell -> mem_raw_loadRel K (abp_cell (natv Y)) u8 U -> mem_raw_loadRel M (abp_cell (natv Y)) u8 U) /\ abl_held P L R K Y U -> abl_held P L R M Y U"
			`(mpbird (La1i (!! abl_heldIs e)) (Lmpd (mpbid (La1i (!! abl_heldIs e)) anr) (eord (eord (exp (orld (orld anr))) (exp (orld (orrd (iand (Lsyl anl anr)
				(iand ,(pth 'anr 'anr 'anl) (Lmpd ,(pth 'anr 'anr 'anr) (Lmpd (Lsyl anl anr) (Lsyl anl anl))))))))) (exp (orrd anr))))))
		(theorem F abl_cellEq ((A B class)) #"A = B -> abp_cell A = abp_cell B" '(:steps (by congr)))
		(theorem F abl_ltFar ((A class)) #"pNat A /\ paLT A u1000 -> paLT A u2000" (proof (by lia :cert ((0 1)))))
		(theorem F abl_loadOf ((K A B U class)) #"A = B -> (mem_raw_loadRel K A u8 U <-> mem_raw_loadRel K B u8 U)" '(:steps (by congr)))
		(theorem F abl_wordOf ((K A U V class)) #"U = V -> (mem_raw_loadRel K A u8 U <-> mem_raw_loadRel K A u8 V)" '(:steps (by congr)))
		(theorem F pub abl_knownSpill ((Ls E D Y R K M G class))
			#"(abl_known Ls E R K G /\ ((sx_isPlaces E /\ sx_isNat D) /\ sx_isNat Y)) /\ (bl_holds E D Y = sx_True /\ mem_raw_storeRel K (abp_cell (natv Y)) u8 (x_reg R (natv D)) M) -> abl_known Ls (bl_evict E D Y) R M G"
			(let* ((g (up 2)) (nats (pth g 'anl 'anr)) (n (pth 'anl 'anr 'anl 'anl)) (held (pth 'anl 'anr 'anr 'anr 'anr)) (y (snd nats)) (store (pth g 'anr 'anr))
					(is `(Lsyl abl_evictAt (iand ,nats ,n)))
					# in the register D
					(eq '(Lsyl anr anr)) (reg `(Lsyl abl_heldReg (iand ,held ,(tr '(Lsyl sx_headEq (Lsyl anl anr)) '(La1i sx_headNode)))))
					(cell-eq `(Lsyl abl_cellEq (Lsyl natvEq ,eq)))
					(word (tr `(Lsyl abl_regNo (opsSym ,(tr '(Lsyl sxx_arg1Eq (Lsyl anl anr)) '(La1i sx_arg1Node)))) (snd reg)))
					(same-name (mp* 'natvInj `(Lsyl ,n anl) `(Lsyl ,y anl) 'anr)))
				`(!! abl_knownTo n t v (Lsyl anl anl) (casesd
					(exp (mpbird (Lsyl abl_heldTo ,(tr is '(Lsyl ws_ifT anr))) (Lsyl abl_heldCell (iand
						(iand ,n (Lsyl abl_ltFar (iand (Lsyl natvNat ,n) ,(pth 'anl 'anr 'anl 'anr))))
						(mpbird (Lsyl abl_loadOf ,cell-eq) (mpbid (Lsyl abl_wordOf ,word) (Lsyl abl_cellGet (iand (Lsyl natvNat ,y) ,store))))))))
					(exp (mpbird (Lsyl abl_heldTo ,(tr is '(Lsyl ws_ifF anr))) (Lsyl abl_heldMem (iand
						(a1d (Lsyl abl_cellKeep (iand (iand (iand (Lsyl natvNat ,y) (Lsyl natvNat ,n))
							(mtd anr (exp (iand ,(tr `(sylc bl_placeEq ,refl ,same-name) `(Lsyl (mpbid (Lsyl abl_holdsIs ,nats) ,(pth g 'anr 'anl)) anl)) ,same-name)))) ,store)))
						,held))))))))

		# An op changes a register without a name, besides those that never have one
		(def F abl_vacant ((E D class) (dummy n set)) wff #"A. n (sx_isNat n /\ sx_head (bl_place E n) = sym_pReg -> ~ natv (sx_arg1 (bl_place E n)) = D)")
		(theorem F abl_vacantIs ((E D class) (bound n set))
			#"abl_vacant E D <-> A. n (sx_isNat n /\ sx_head (bl_place E n) = sym_pReg -> ~ natv (sx_arg1 (bl_place E n)) = D)" 'biid)
		(theorem F pub abl_vacantFirst ((S H R class))
			#"abl_regsOk S /\ (sx_arg2 S = sx_Cons H R /\ (H e. sxt_Slot /\ sx_isList sxt_Slot R)) -> abl_vacant (bl_evict (sx_arg1 S) (sx_arg1 H) (sx_arg2 H)) (natv (sx_arg1 H))"
			(let* ((parts '(Lsyl (bi1i abl_regsParts) anl)) (cell (pth 'anr 'anr)) (e `(Lsyl anl (Lsyl anr (Lsyl sx_isRegsInv ,(pth parts 'anl 'anl)))))
					(ok `(mpbid (Lsyl abl_homesOf ,(pth 'anr 'anl)) ,(snd parts))) (reg `(Lsyl anr (Lsyl sx_isSlotInv (Lsyl sx_isSlot_elE ,(fst cell)))))
					(out `(Lsyl anr (Lsyl anl (sylc abl_queueOf ,cell ,(snd ok)))))
					(eta `(Lsyl abl_regEta (iand (sylc bl_placeTy (Lsyl ,(mp* 'bl_evictTy e (fst reg) (snd reg)) anl) (Lsyl anl anr)) (Lsyl anr anr))))
					(at-n `(Lsyl abl_homesAt (iand (Lsyl (Lsyl abl_homesEvict (iand (iand ,e ,cell) ,(fst ok))) anl)
						(iand (iand (Lsyl sx_indSet ,(snd eta)) (Lsyl anl anr)) ,(fst eta))))))
				`(Lsyl (bi2i (!! abl_vacantIs n)) (!! ialda n (mtd (Lsyl abl_outAt (iand (Lsyl ,out anl) ,is-set))
					(exp (mpbid (Lsyl abl_slotCg2 (iand (iand ,refl ,(mp* 'natvInj `(Lsyl ,(snd eta) anl) `(Lsyl ,(fst reg) ,(up 2)) 'anr)) ,refl)) (Lsyl ,at-n anl))))))))
		(theorem F pub abl_knownSpare ((Ls E D R S K G class)) #"(abl_known Ls E R K G /\ abl_vacant E D) /\ abl_spare D R S -> abl_known Ls E S K G"
			`(!! abl_knownTo n t v (Lsyl anl anl) (Lsyl abl_spareHeld (iand (iand (Lsyl anr anl)
				(exp (Lmpd (iand ,(pth 'anl 'anr 'anl 'anl) anr) (Lsyl (!! eal n) (Lsyl (bi1i (!! abl_vacantIs n)) ,(pth (up 2) 'anl 'anr))))))
				,(pth 'anr 'anr 'anr 'anr)))))

		# A new name
		(theorem F abl_inPair ((G B Y C class)) #"B = C -> (pr Y B e. G <-> pr Y C e. G)" '(:steps (by congr)))
		(theorem F abl_atPair ((G T V class) (y b set)) #"b = pr T V -> (bytes_at G y b <-> yb_at G y T V)" '(bitrd (La1i xEdge) abl_inPair))
		(theorem F abl_setNew ((G A class) (y s w t v set)) #"yb_at (yb_set G A (pr s w)) y t v -> y = A /\ v = w \/ ~ y = A /\ yb_at G y t v"
			`(!! opsUse b (La1i (xSetP ws_setSet ws_setSet)) (Lmpd (mpbid (La1i abp_updAt) (mpbird (Lsyl abl_atPair anr) anl))
				(orimd (exp (iand (Lsyl anl anr) (Lsyl anr (xInjD ws_setSet ws_setSet ws_setSet ws_setSet ,(tr '(opsSym (Lsyl anr anl)) '(Lsyl anr anr))))))
					(exp (iand (Lsyl anl anr) (mpbid (Lsyl abl_atPair (Lsyl anr anl)) (Lsyl anr anr))))))))
		(theorem F abl_knownPutSet ((Ls E X P R K G class) (s w set))
			#"(abl_known Ls E R K G /\ ((sx_isPlaces E /\ sx_isNat X) /\ (sx_isPlace P /\ paLT (natv X) u1000))) /\ (x_word w /\ abl_held P Ls R K X w) -> abl_known Ls (bl_put E X P) R K (yb_set G (natv X) (pr s w))"
			(let* ((g '(Lsyl anl anl)) (e (pth g 'anl 'anr 'anl 'anl)) (x (pth g 'anl 'anr 'anl 'anr)) (p (pth g 'anl 'anr 'anr 'anl))
					(old (λ (q) `(Lsyl ,q anl))) (n (pth 'anr 'anl 'anl 'anl)))
				`(Lsyl (bi2i (!! abl_knownIs y t v n)) (!! iald y (!! iald t (!! ialda v (Lmpd (Lsyl abl_setNew anr) (eord
					(exp (!! abl_put n (Lsyl sx_indSet ,x) (iand (iand (iand (mpbird (Lsyl sx_indCong anr) ,(old x)) ,(tr '(Lsyl natvEq anr) '(opsSym (Lsyl (Lsyl anl anr) anl))))
							(mpbird (Lsyl abl_ltOf (Lsyl (Lsyl anl anr) anl)) ,(old (pth g 'anl 'anr 'anr 'anr))))
						(mpbird (Lsyl abl_heldOf (Lsyl (Lsyl anr anr) anl)) (iand ,(old (pth g 'anr 'anl))
							(mpbird (Lsyl abl_heldAt anr) (mpbird (Lsyl abl_heldTo ,(mp* 'abl_atName (old e) (old x) (old p))) ,(old (pth g 'anr 'anr)))))))))
					(exp (Lmpd (Lmpd (Lsyl anr anr) (Lsyl (!! eal v) (Lsyl (!! eal t) (Lsyl (!! eal y) (Lsyl (bi1i (!! abl_knownIs y t v n)) ,(pth g 'anl 'anl))))))
						(!! eximd n (exp (iand (Lsyl anl anr) (iand ,(pth 'anr 'anr 'anl) (mpbird (Lsyl abl_heldTo ,(mp* 'abl_atNameNe (old e) (old x) n (old p)
								`(mtd (Lsyl (Lsyl anl anr) anl) (exp ,(tr `(opsSym (Lsyl ,(pth 'anr 'anl 'anl 'anr) anl)) '(Lsyl natvEq anr))))))
							,(pth 'anr 'anr 'anr))))))))))))))))
		(theorem F abl_knownWith ((Ls E R K G A T V S W class)) #"T = S /\ V = W -> (abl_known Ls E R K (yb_set G A (pr T V)) <-> abl_known Ls E R K (yb_set G A (pr S W)))"
			'(:steps (by congr)))
		(theorem F abl_heldWith ((P Ls R K X V W class)) #"V = W -> (x_word V /\ abl_held P Ls R K X V <-> x_word W /\ abl_held P Ls R K X W)" '(:steps (by congr)))
		(theorem F pub abl_knownPut ((Ls E X P R K G T V class))
			#"(abl_known Ls E R K G /\ ((sx_isPlaces E /\ sx_isNat X) /\ (sx_isPlace P /\ paLT (natv X) u1000))) /\ (xSet T /\ (x_word V /\ abl_held P Ls R K X V)) -> abl_known Ls (bl_put E X P) R K (yb_set G (natv X) (pr T V))"
			`(!! opsUse s ,(pth 'anr 'anl) (!! opsUse w (Lsyl abl_natSet ,(pth 'anl 'anr 'anr 'anl 'anl)) (mpbid (Lsyl abl_knownWith (iand (Lsyl anr anl) anr))
				(Lsyl abl_knownPutSet (iand ,(pth (up 2) 'anl) (mpbird (Lsyl abl_heldWith anr) ,(pth (up 2) 'anr 'anr))))))))

		# The words in the registers
		(theorem F abl_wordsIs ((E R class) (bound y z set)) #"abl_words E R <-> A. y A. z (sx_isNat y /\ bl_place E y = sx_pReg z -> (abl_home z /\ paLT (natv y) u1000) /\ x_word (x_reg R (natv z)))" 'biid)
		(theorem F abl_wordsCg ((Y Z A B E R class))
			#"Y = Z /\ A = B -> ((sx_isNat Y /\ bl_place E Y = sx_pReg A -> (abl_home A /\ paLT (natv Y) u1000) /\ x_word (x_reg R (natv A))) <-> (sx_isNat Z /\ bl_place E Z = sx_pReg B -> (abl_home B /\ paLT (natv Z) u1000) /\ x_word (x_reg R (natv B))))"
			'(:steps (by congr)))
		(theorem F pub abl_wordsAt ((E R Y D class)) #"abl_words E R /\ ((sx_isNat Y /\ ws_isSet D) /\ bl_place E Y = sx_pReg D) -> (abl_home D /\ paLT (natv Y) u1000) /\ x_word (x_reg R (natv D))"
			`(!! opsUse y (Lsyl sx_indSet ,(pth 'anr 'anl 'anl)) (!! opsUse z ,(pth 'anl 'anr 'anl 'anr)
				(Lmpd (iand ,(pth (up 2) 'anr 'anl 'anl) ,(pth (up 2) 'anr 'anr))
					(mpbid (Lsyl abl_wordsCg (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! eal z) (Lsyl (!! eal y) (Lsyl (bi1i (!! abl_wordsIs y z)) ,(pth (up 2) 'anl)))))))))
		(theorem F abl_wordsI ((G wff) (E R class) (bound y z set) (h #"G /\ (sx_isNat y /\ bl_place E y = sx_pReg z) -> (abl_home z /\ paLT (natv y) u1000) /\ x_word (x_reg R (natv z))")) #"G -> abl_words E R"
			'(Lsyl (bi2i (!! abl_wordsIs y z)) (!! iald y (!! ialda z h))))
		(theorem F abl_wordIs ((A B class)) #"A = B -> (x_word A <-> x_word B)" '(:steps (by congr)))
		(theorem F abl_homeWord ((A B R class)) #"A = B -> (abl_home A /\ x_word (x_reg R (natv A)) <-> abl_home B /\ x_word (x_reg R (natv B)))" '(:steps (by congr)))
		(theorem F abl_regHead ((P D class)) #"P = sx_pReg D -> sx_head P = sym_pReg /\ sx_arg1 P = D"
			`(iand ,(tr 'sx_headEq '(La1i sx_headNode)) ,(tr 'sxx_arg1Eq '(La1i sx_arg1Node))))
		(define y-t (pth 'anl 'anr 'anl))
		(define is-reg (pth 'anl 'anr 'anr))
		(define old-word (λ (words eq) `(Lsyl abl_wordsAt (iand ,words (iand (iand ,y-t (La1i ws_setSet)) ,eq)))))
		(theorem F pub abl_wordsSpill ((E D Y R class)) #"abl_words E R /\ ((sx_isPlaces E /\ sx_isNat D) /\ sx_isNat Y) -> abl_words (bl_evict E D Y) R"
			(let ((is `(Lsyl abl_evictAt (iand ,(pth (up 2) 'anr) ,y-t))))
				`(!! abl_wordsI y z (casesd
					(exp (sylc absurd (La1i ,(sx-sym-ne 'pCell 'pReg)) ,(tr '(opsSym (La1i sx_headNode)) `(Lsyl sx_headEq ,(tr `(opsSym ,(tr is '(Lsyl ws_ifT anr))) is-reg)) '(La1i sx_headNode))))
					(exp ,(old-word (pth (up 2) 'anl) (tr `(opsSym ,(tr is '(Lsyl ws_ifF anr))) is-reg)))))))
		(theorem F pub abl_wordsSpare ((E D R S class)) #"(abl_words E R /\ abl_vacant E D) /\ abl_spare D R S -> abl_words E S"
			(let* ((old `(Lsyl abl_wordsAt (iand ,(pth 'anl 'anl 'anl) (iand (iand (Lsyl anl anr) (La1i ws_setSet)) (Lsyl anr anr))))) (reg '(Lsyl abl_regHead (Lsyl anr anr)))
					(other `(mpbid (noteqd (Lsyl Teqeq1 (Lsyl natvEq ,(snd reg)))) (Lmpd (iand (Lsyl anl anr) ,(fst reg)) (Lsyl (!! eal n) (Lsyl (bi1i (!! abl_vacantIs n)) ,(pth 'anl 'anl 'anr)))))))
				`(!! abl_wordsI n z (iand ,(fst old) (mpbird (Lsyl abl_wordIs (Lsyl abl_spareReg (iand ,(pth 'anl 'anr) (iand ,(pth old 'anl 'anl) ,other)))) ,(snd old))))))
		(theorem F pub abl_wordsPut ((E X P R class))
			#"(abl_words E R /\ ((sx_isPlaces E /\ sx_isNat X) /\ (sx_isPlace P /\ paLT (natv X) u1000))) /\ (sx_head P = sym_pReg -> abl_home (sx_arg1 P) /\ x_word (x_reg R (natv (sx_arg1 P)))) -> abl_words (bl_put E X P) R"
			(let* ((g (up 2)) (e (pth g 'anl 'anr 'anl 'anl)) (x (pth g 'anl 'anr 'anl 'anr)) (p (pth g 'anl 'anr 'anr 'anl))
					(new `(Lsyl abl_regHead ,(tr `(opsSym ,(tr `(sylc bl_placeEq ,refl anr) (mp* 'abl_atName e x p))) is-reg)))
					(it `(mpbid (Lsyl abl_homeWord ,(snd new)) (Lmpd ,(fst new) ,(pth g 'anr)))))
				`(!! abl_wordsI y z (casesd
					(exp (iand (iand ,(fst it) (mpbird (Lsyl abl_ltOf (Lsyl natvEq anr)) ,(pth g 'anl 'anr 'anr 'anr))) ,(snd it)))
					(exp ,(old-word (pth g 'anl 'anl) (tr `(opsSym ,(mp* 'abl_atNameNe e x y-t p 'anr)) is-reg)))))))
))
