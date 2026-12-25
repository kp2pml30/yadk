# The names after a system call and the move of its result to the register of the new name
(define-library (backend amd64-baseline proof after)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd num pS)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof enter) F) backend/amd64-baseline/proof/enter:)
		(prefix (only (backend amd64-baseline proof names) F) backend/amd64-baseline/proof/names:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/after"))
		(import-unit F backend/amd64-baseline/proof/enter:F)
		(import-unit F backend/amd64-baseline/proof/names:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))

		# -- A register has 1 name

		(theorem F abj_slotSets ((A Y class)) #"abl_home A /\ sx_isNat Y -> ws_isSet A /\ ws_isSet Y" '(iand (Lsyl sx_indSet (Lsyl anl (Lsyl anl anl))) (Lsyl sx_indSet anr)))
		(theorem F abj_slotHome ((Q A Y class)) #"abl_queue Q /\ (ws_isSet A /\ ws_isSet Y) -> abl_slotAt Q A Y -> abl_home A"
			`(syl5 (bi1i (!! abl_slotIs b c)) (!! opsElim b (!! opsElim c (exp (Lsyl anl abl_queueAt))))))
		(theorem F abj_slotOne ((Q A Y Z class)) #"(abl_queue Q /\ (abl_home A /\ (sx_isNat Y /\ sx_isNat Z))) /\ abl_slotAt Q A Z -> abl_slotAt Q A Y -> Y = Z"
			(let* ((g '(Lsyl anl anl)) (a (pth g 'anr 'anl)) (y (pth g 'anr 'anr 'anl)) (z (pth g 'anr 'anr 'anr)) (set-az `(Lsyl abj_slotSets (iand ,a ,z)))
					(el `(Lsyl sx_isSlot_el (sylc sx_isSlot_slot (Lsyl anl (Lsyl anl ,a)) ,y)))
					(outs `(Lsyl abl_queueAt (iand (iand ,(pth g 'anl) (Lsyl abj_slotSets (iand ,a ,y))) anr)))
					(no (λ (side) `(exp (sylc absurd (Lsyl (Lsyl abl_outAt (iand ,(pth outs 'anr side) (Lsyl sx_indSet ,z))) anl) anr))))
					(first `(Lsyl abl_slotCons (iand (iand ,el ,(pth 'anr 'anl 'anr)) ,set-az))))
				`(syl5 (bi1i (!! abl_slotIs b c)) (!! opsElim b (!! opsElim c (exp
					(Lmpd (mpbid (Lmpd ,(pth 'anr 'anl 'anl) (Lsyl abl_slotCat (iand (sylc sx_isList_Cons ,el ,(pth 'anr 'anl 'anr)) ,set-az))) (mpbid (Lsyl abl_slotCg (Lsyl anr anr)) (Lsyl anr anl)))
						(eord ,(no 'anl) (exp (Lmpd (mpbid (Lsyl ,first anl) anr) (Lsyl (eord (exp (Lsyl sx_slot_inj2 anr)) ,(no 'anr)) anl)))))))))))

		# -- The registers

		(def F abj_lost ((E X R class) (dummy y z set)) wff
			#"A. y A. z (sx_isNat y /\ bl_place E y = sx_pReg z -> y = X \/ ~ natv z = x_r11 /\ ((abl_home z /\ paLT (natv y) u1000) /\ x_word (x_reg R (natv z))))")
		(theorem F abj_lostIs ((E X R class) (bound y z set))
			#"abj_lost E X R <-> A. y A. z (sx_isNat y /\ bl_place E y = sx_pReg z -> y = X \/ ~ natv z = x_r11 /\ ((abl_home z /\ paLT (natv y) u1000) /\ x_word (x_reg R (natv z))))" 'biid)
		(theorem F abj_lostCg ((E X R Y Z A B class))
			#"Y = Z /\ A = B -> ((sx_isNat Y /\ bl_place E Y = sx_pReg A -> Y = X \/ ~ natv A = x_r11 /\ ((abl_home A /\ paLT (natv Y) u1000) /\ x_word (x_reg R (natv A)))) <-> (sx_isNat Z /\ bl_place E Z = sx_pReg B -> Z = X \/ ~ natv B = x_r11 /\ ((abl_home B /\ paLT (natv Z) u1000) /\ x_word (x_reg R (natv B)))))"
			'(:steps (by congr)))
		(theorem F abj_lostAt ((E X R Y A class))
			#"abj_lost E X R /\ ((sx_isNat Y /\ ws_isSet A) /\ bl_place E Y = sx_pReg A) -> Y = X \/ ~ natv A = x_r11 /\ ((abl_home A /\ paLT (natv Y) u1000) /\ x_word (x_reg R (natv A)))"
			`(!! opsUse y (Lsyl sx_indSet ,(pth 'anr 'anl 'anl)) (!! opsUse z ,(pth 'anl 'anr 'anl 'anr)
				(Lmpd (iand ,(pth (up 2) 'anr 'anl 'anl) ,(pth (up 2) 'anr 'anr))
					(mpbid (Lsyl abj_lostCg (iand anlr anr)) (Lsyl (!! eal z) (Lsyl (!! eal y) (Lsyl (bi1i (!! abj_lostIs y z)) ,(pth (up 2) 'anl)))))))))
		(theorem F abj_callKeep ((R S Z J class)) #"x_callEffect R S Z /\ (pNat J /\ x_keep J) -> x_reg S J = x_reg R J"
			`(!! opsUse i (Lsyl abl_natSet ,(pth 'anr 'anl)) (Lmpd ,(pth 'anl 'anr 'anr) (mpbid (Lsyl abp_scKeepC anr) (Lsyl (!! eal i) (Lsyl anr (Lsyl anl anl)))))))
		(theorem F abj_regSame ((R S T Z D W E class))
			#"(x_callEffect R S Z /\ x_movEffect S T D W) /\ ((abl_home E /\ ~ natv E = x_r11) /\ ~ natv E = D) -> x_reg T (natv E) = x_reg R (natv E)"
			(let* ((home (pth 'anr 'anl 'anl)) (n `(Lsyl natvNat ,(pth home 'anl 'anl))))
				(tr `(Lsyl abl_movKeep (iand ,(pth 'anl 'anr) (iand ,n ,(pth 'anr 'anr))))
					`(Lsyl abj_callKeep (iand ,(pth 'anl 'anl) (iand ,n (iand ,(pth home 'anr 'anl) (iand ,(pth 'anr 'anl 'anr) (Lsyl abl_numFlags ,(pth home 'anl))))))))))

		(define big #"((abl_regsOk P /\ (sx_isNat X /\ paLT (natv X) u1000)) /\ ((ws_isSet D /\ bl_place (sx_arg1 P) X = sx_pReg D) /\ abj_lost (sx_arg1 P) X R)) /\ (x_callEffect R S Z /\ x_movEffect S T (natv D) W)")
		(define regs (pth 'anl 'anl 'anl))
		(define name (pth 'anl 'anl 'anr 'anl))
		(define d-set (pth 'anl 'anr 'anl 'anl))
		(define its-place (pth 'anl 'anr 'anl 'anr))
		(define homes `(Lsyl anr (Lsyl (bi1i abl_regsParts) ,regs)))
		(define places `(Lsyl anl (Lsyl anr (Lsyl sx_isRegsInv (Lsyl anl (Lsyl anl (Lsyl (bi1i abl_regsParts) ,regs)))))))
		(define its-slot `(Lsyl abl_homesAt (iand (Lsyl anl ,homes) (iand (iand ,d-set ,name) ,its-place))))
		(theorem F abj_itsHome ((P X D R S T Z W class)) (s big " -> abl_home D")
			`(Lmpd ,its-slot (Lsyl abj_slotHome (iand (Lsyl anr ,homes) (iand ,d-set (Lsyl sx_indSet ,name))))))
		(theorem F abj_others ((P X D R S T Z W Y A class))
			(s "(" big #") /\ ((sx_isNat Y /\ ws_isSet A) /\ (bl_place (sx_arg1 P) Y = sx_pReg A /\ ~ Y = X)) -> ((abl_home A /\ paLT (natv Y) u1000) /\ x_word (x_reg R (natv A))) /\ x_reg T (natv A) = x_reg R (natv A)")
			(let* ((old (λ (p) `(Lsyl ,p anl))) (y (pth 'anr 'anl 'anl)) (a-set (pth 'anr 'anl 'anr)) (at-y (pth 'anr 'anr 'anl))
					(lost `(Lmpd ,(pth 'anr 'anr 'anr) (Lsyl abj_lostAt (iand ,(old (pth 'anl 'anr 'anr)) (iand (iand ,y ,a-set) ,at-y)))))
					(home (pth lost 'anr 'anl 'anl)) (d-home (old 'abj_itsHome))
					(slot `(Lsyl abl_homesAt (iand ,(old `(Lsyl anl ,homes)) (iand (iand ,a-set ,y) ,at-y))))
					(ne `(mtd ,(pth 'anr 'anr 'anr) (exp (Lmpd
						(mpbid (Lsyl abl_slotCg2 (iand (iand ,same ,(mp* 'natvInj (pth (old home) 'anl 'anl) (pth (old d-home) 'anl 'anl) 'anr)) ,same)) ,(old slot))
						(Lsyl abj_slotOne (iand (iand ,(old (old `(Lsyl anr ,homes))) (iand ,(old d-home) (iand ,(old y) ,(old (old name))))) ,(old (old its-slot)))))))))
				`(iand (Lsyl anr ,lost) (Lsyl abj_regSame (iand ,(old 'anr) (iand (iand ,home (Lsyl anl ,lost)) ,ne))))))
		(theorem F abj_afterWords ((P X D R S T Z W class)) (s "(" big ") /\\ x_word W -> abl_words (sx_arg1 P) T")
			(let* ((g (up 3)) (eq `(sylc bl_placeEq ,same anr))
					(is `(Lsyl sx_pReg_inj1 ,(tr '(opsSym (Lsyl (Lsyl anr anr) anl)) eq `(Lsyl ,its-place ,g))))
					(other `(Lsyl abj_others (iand (Lsyl anl (Lsyl anl anl)) (iand (iand ,(pth 'anl 'anr 'anl) (La1i ws_setSet)) (iand ,(pth 'anl 'anr 'anr) anr))))))
				`(!! abl_wordsI y z (casesd
					(exp (iand (iand (mpbird (Lsyl abl_homeOf ,is) (Lsyl abj_itsHome ,g)) (mpbird (Lsyl abl_ltOf (Lsyl natvEq anr)) (Lsyl ,(pth 'anl 'anl 'anr 'anr) ,g)))
						(mpbird (Lsyl abl_wordIs ,(tr `(Lsyl abl_regOf (Lsyl natvEq ,is)) `(Lsyl abl_movHas (Lsyl ,(pth 'anr 'anr) ,g)))) ,(pth 'anl 'anl 'anr))))
					(exp (iand ,(pth other 'anl 'anl) (mpbird (Lsyl abl_wordIs (Lsyl anr ,other)) ,(pth other 'anl 'anr))))))))

		# -- The names but the new one

		(theorem F abj_edge ((A B C D G class)) #"A = B /\ C = D -> (pr A C e. G <-> pr B D e. G)" '(:steps (by congr)))
		(theorem F abj_butAt ((G X class) (a b set)) #"pr a b e. abl_but G X <-> pr a b e. G /\ ~ a = X"
			'(bitr3 xEdge (!! relationAt y u (exp (aneqd (Lsyl abj_edge (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))) (noteqd (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anl))))))))
		(theorem F abj_butIs ((G X class) (y t v set)) #"yb_at (abl_but G X) y t v <-> yb_at G y t v /\ ~ y = X"
			'(ax_mp tru (!! opsUse b (La1i (xSetP xSetS xSetS)) (bitr3d (Lsyl abl_inPair anr) (bitrd (La1i abj_butAt) (aneqd (Lsyl abl_inPair anr) (La1i Lbiid)))))))
		(theorem F abj_butNot ((G X N class) (t v set)) #"yb_at (abl_but G X) (natv N) t v -> ~ natv N = X"
			`(!! opsUse y (La1i sxd_natvSet) (mpbid (noteqd (Lsyl Teqeq1 anr)) (Lsyl anr (Lsyl (bi1i abj_butIs) (mpbird (Lsyl abl_atOf (iand (iand anr ,same) ,same)) anl))))))
		(theorem F abj_heldRegs ((P L R S K Y U class))
			#"(sx_head P = sym_pReg -> x_reg S (natv (sx_arg1 P)) = x_reg R (natv (sx_arg1 P))) /\ abl_held P L R K Y U -> abl_held P L S K Y U"
			(let ((arg (tr '(Lsyl sxx_arg1Eq (Lsyl anl anr)) '(La1i sx_arg1Node))))
				`(Lsyl (bi2i (!! abl_heldIs d)) (Lmpd (Lsyl (bi1i (!! abl_heldIs d)) anr) (orimd
					(orim1d (!! eximd d (exp (iand (Lsyl anl anr) (iand ,(pth 'anr 'anr 'anl)
						,(tr `(Lsyl abl_regOf (Lsyl natvEq (opsSym ,arg))) `(Lmpd ,(tr '(Lsyl sx_headEq (Lsyl anl anr)) '(La1i sx_headNode)) ,(pth 'anl 'anl))
							`(Lsyl abl_regOf (Lsyl natvEq ,arg)) (pth 'anr 'anr 'anr)))))))
					(La1i Lid))))))
		(theorem F abj_cellsIs ((K M class) (bound y v set))
			#"abp_cellsEq K M <-> A. y A. v ((pNat y /\ paLT y u1000) -> mem_raw_loadRel K (abp_cell y) u8 v -> mem_raw_loadRel M (abp_cell y) u8 v)" 'biid)
		(theorem F abj_cellCg ((K M Y Z V W class))
			#"Y = Z /\ V = W -> (((pNat Y /\ paLT Y u1000) -> mem_raw_loadRel K (abp_cell Y) u8 V -> mem_raw_loadRel M (abp_cell Y) u8 V) <-> ((pNat Z /\ paLT Z u1000) -> mem_raw_loadRel K (abp_cell Z) u8 W -> mem_raw_loadRel M (abp_cell Z) u8 W))"
			'(:steps (by congr)))
		(theorem F abj_cellsAt ((K M Y class) (v set)) #"abp_cellsEq K M /\ (pNat Y /\ paLT Y u1000) -> mem_raw_loadRel K (abp_cell Y) u8 v -> mem_raw_loadRel M (abp_cell Y) u8 v"
			`(!! opsUse y (Lsyl abl_natSet (Lsyl anl anr)) (!! opsUse w (La1i xSetS) (Lmpd ,(pth (up 2) 'anr) (mpbid (Lsyl abj_cellCg (iand anlr anr))
				(Lsyl (!! eal w) (Lsyl (!! eal y) (Lsyl (bi1i (!! abj_cellsIs y w)) ,(pth (up 2) 'anl)))))))))
		(theorem F abj_afterOld ((Ls P X D R S T Z W K M G class))
			(s "(" big #") /\ (abp_cellsEq K M /\ abl_known Ls (sx_arg1 P) R K (abl_but G (natv X))) -> abl_known Ls (sx_arg1 P) T M (abl_but G (natv X))")
			(let* ((g '(Lsyl anl anl)) (n (pth 'anr 'anl 'anl)) (held (pth 'anr 'anr 'anr 'anr)) (at-n (pth 'anr 'anr 'anr 'anl)) (old (λ (p) `(Lsyl ,p anl)))
					(eta `(Lsyl abl_regEta (iand (sylc bl_placeTy ,(old `(Lsyl ,places ,g)) ,(old n)) anr))))
				`(!! abl_knownTo n t v (Lsyl anr anr) (Lsyl abl_heldMem (iand
					(a1d (Lsyl abj_cellsAt (iand ,(pth 'anl 'anr 'anl) (iand (Lsyl natvNat ,n) ,(pth 'anr 'anl 'anr)))))
					(Lsyl abj_heldRegs (iand (exp (Lsyl anr (Lsyl abj_others (iand ,(old g) (iand (iand ,(old n) (Lsyl sx_indSet (Lsyl anr ,eta)))
							(iand (Lsyl anl ,eta) (mtd ,(old `(Lsyl abj_butNot ,at-n)) (exp (Lsyl natvEq anr)))))))))
						,held)))))))

		# -- The new name

		(theorem F abj_setNew ((G A class) (y s w t v set)) #"yb_at (yb_set G A (pr s w)) y t v -> y = A /\ (t = s /\ v = w) \/ ~ y = A /\ yb_at G y t v"
			`(!! opsUse b (La1i (xSetP ws_setSet ws_setSet)) (Lmpd (mpbid (La1i abp_updAt) (mpbird (Lsyl abl_atPair anr) anl))
				(orimd (exp (iand (Lsyl anl anr) (xInjD ws_setSet ws_setSet ws_setSet ws_setSet ,(tr '(opsSym (Lsyl anr anl)) '(Lsyl anr anr)))))
					(exp (iand (Lsyl anl anr) (mpbid (Lsyl abl_atPair (Lsyl anr anl)) (Lsyl anr anr))))))))
		(theorem F abj_knownSet ((Ls E R K G X class) (s w set))
			#"(abl_known Ls E R K (abl_but G (natv X)) /\ (sx_isNat X /\ paLT (natv X) u1000)) /\ (x_word w /\ abl_held (bl_place E X) Ls R K X w) -> abl_known Ls E R K (yb_set G (natv X) (pr s w))"
			(let* ((g '(Lsyl anl anl)) (old (λ (q) `(Lsyl ,q anl))) (x (pth g 'anl 'anr 'anl)))
				`(Lsyl (bi2i (!! abl_knownIs y t v n)) (!! iald y (!! iald t (!! ialda v (Lmpd (Lsyl abj_setNew anr) (eord
					(exp (!! abl_put n (Lsyl sx_indSet ,x) (iand (iand (iand (mpbird (Lsyl sx_indCong anr) ,(old x)) ,(tr '(Lsyl natvEq anr) '(opsSym (Lsyl (Lsyl anl anr) anl))))
							(mpbird (Lsyl abl_ltOf (Lsyl (Lsyl anl anr) anl)) ,(old (pth g 'anl 'anr 'anr))))
						(mpbird (Lsyl abl_heldOf (Lsyl ,(pth 'anr 'anr 'anr) anl)) (iand ,(old (pth g 'anr 'anl)) (mpbird (Lsyl abl_heldAt anr) ,(old (pth g 'anr 'anr))))))))
					(exp (Lmpd (Lsyl (bi2i abj_butIs) (iand (Lsyl anr anr) (Lsyl anl anr)))
						(Lsyl (!! eal v) (Lsyl (!! eal t) (Lsyl (!! eal y) (Lsyl (bi1i (!! abl_knownIs y t v n)) ,(pth g 'anl 'anl)))))))))))))))
		(theorem F abj_typedIs ((G class) (bound y b t v set)) #"abl_typed G <-> A. y A. b (pr y b e. G -> (E. t E. v b = pr t v) /\ abp_narrow b)" 'biid)
		(theorem F abj_pairCg ((A B C D class)) #"A = C /\ B = D -> pr A B = pr C D" '(:steps (by congr)))
		(theorem F abj_typedAt ((G class) (bound y b t v set)) #"abl_typed G /\ pr y b e. G -> (E. t E. v b = pr t v) /\ abp_narrow b"
			'(Lmpd anr (Lsyl (!! eal b) (Lsyl (!! eal y) (Lsyl (bi1i (!! abj_typedIs y b t v)) anl)))))
		(theorem F abj_typedBut ((G X class)) #"abl_typed G -> abl_typed (abl_but G X)"
			'(Lsyl (bi2i (!! abj_typedIs y b t v)) (!! iald y (!! ialda b (Lsyl (!! abj_typedAt y b t v) (iand anl (Lsyl anl (Lsyl (bi1i abj_butAt) anr))))))))
		(theorem F abj_typedSet ((G X class) (s w set)) #"abl_typed (abl_but G X) /\ abp_narrow (pr s w) -> abl_typed (yb_set G X (pr s w))"
			'(Lsyl (bi2i (!! abj_typedIs y b t v)) (!! iald y (!! iald b (exp (Lmpd (mpbid (La1i abp_updAt) (mpbird (La1i xEdge) anr)) (eord
				(exp (iand (!! xPut t ws_setSet (!! xPut v ws_setSet (mEqTrd (Lsyl anr (Lsyl anr (Lsyl anl anl))) (opsSym (Lsyl abj_pairCg (iand anlr anr))))))
					(mpbird (Lsyl abp_narrowCg (Lsyl anr anr)) (Lsyl anr (Lsyl anl anl)))))
				(exp (Lsyl (!! abj_typedAt y b t v) (iand (Lsyl anl (Lsyl anl anl))(Lsyl (bi2i abj_butAt) (iand (mpbid (La1i xEdge) (Lsyl anr anr)) (Lsyl anl anr)))))))))))))
		(theorem F abj_widthsIs ((E G class) (bound y t v n set))
			#"abl_widths E G <-> A. y A. t A. v A. n (yb_at G y t v /\ (sx_isNat n /\ natv n = y) -> paLT mz (natv (ab_width E n)) -> t = yb_bv (natv (ab_width E n))) /\ abl_typed G" 'biid)
		(theorem F abj_bvOf ((E A B class)) #"A = B -> yb_bv (natv (ab_width E A)) = yb_bv (natv (ab_width E B))" '(:steps (by congr)))
		(theorem F abj_widthsSet ((E G X class) (s w set))
			#"(abl_widths E (abl_but G (natv X)) /\ abp_narrow (pr s w)) /\ (sx_isNat X /\ s = yb_bv (natv (ab_width E X))) -> abl_widths E (yb_set G (natv X) (pr s w))"
			(let ((g '(Lsyl anl anl)) (n (pth 'anl 'anr 'anr)))
				`(Lsyl (bi2i (!! abj_widthsIs y t v n)) (iand (!! iald y (!! iald t (!! iald v (!! ialda n (Lmpd (Lsyl abj_setNew (Lsyl anl anr)) (eord
					(exp (a1d ,(tr (pth 'anr 'anr 'anl) (pth g 'anr 'anr) `(Lsyl abj_bvOf ,(mp* 'natvInj (pth g 'anr 'anl) (pth n 'anl) (tr '(opsSym (Lsyl anl anr)) `(opsSym ,(pth n 'anr))))))))
					(exp (Lmpd (iand (Lsyl (bi2i abj_butIs) (iand (Lsyl anr anr) (Lsyl anl anr))) ,n)
						(Lsyl (!! eal n) (Lsyl (!! eal v) (Lsyl (!! eal t) (Lsyl (!! eal y) (Lsyl anl (Lsyl (bi1i (!! abj_widthsIs y t v n)) ,(pth g 'anl 'anl)))))))))))))))
						(Lsyl abj_typedSet (iand (Lsyl anr (Lsyl (bi1i (!! abj_widthsIs y t v n)) (Lsyl anl anl))) (Lsyl anr anl)))))))
		(theorem F abj_fullCg ((Ls P E Q M G X A B C D class))
			#"A = B /\ C = D -> ((abl_names Ls P Q M (yb_set G X (pr A C)) /\ abl_widths E (yb_set G X (pr A C))) <-> (abl_names Ls P Q M (yb_set G X (pr B D)) /\ abl_widths E (yb_set G X (pr B D))))" '(:steps (by congr)))
		(theorem F abj_bvCg ((A B class)) #"A = B -> yb_bv A = yb_bv B" '(:steps (by congr)))
		(theorem F pub abj_after ((Ls P X D R S T Z W K M G E class))
			(s "(" big #") /\ ((x_word W /\ abp_cellsEq K M) /\ ((abl_names Ls P R K (abl_but G (natv X)) /\ abl_widths E (abl_but G (natv X))) /\ natv (ab_width E X) = u40)) -> "
				#"(abl_names Ls P T M (yb_set G (natv X) (pr (yb_bv u40) W)) /\ abl_widths E (yb_set G (natv X) (pr (yb_bv u40) W))) /\ abl_words (sx_arg1 P) T")
			(let* ((g (up 2)) (of-big (λ (p) `(Lsyl ,p ,(pth g 'anl)))) (it (λ steps (apply pth (append (list g 'anr) steps))))
					(old `(Lsyl abj_afterOld (iand ,(pth g 'anl) (iand ,(it 'anl 'anr) (Lsyl (bi1i abl_knownNames) ,(it 'anr 'anl 'anl))))))
					(held `(mpbird (Lsyl abl_heldTo ,(of-big its-place)) (Lsyl abl_heldInReg (iand ,(of-big 'abj_itsHome) ,(tr `(Lsyl abl_movHas ,(of-big (pth 'anr 'anr))) '(opsSym anr)))))))
				`(iand
					(!! opsUse s (La1i ,(pS (num 0) (num 64))) (!! opsUse w (Lsyl abl_natSet ,(pth 'anl 'anr 'anl 'anl 'anl)) (mpbid (Lsyl abj_fullCg (iand anlr anr)) (iand
						(Lsyl (bi2i abl_knownNames) (Lsyl abj_knownSet (iand (iand ,old ,(of-big (pth 'anl 'anl 'anr)))
							(iand (mpbird (Lsyl abl_wordIs anr) ,(it 'anl 'anl)) ,held))))
						(Lsyl abj_widthsSet (iand (iand ,(it 'anr 'anl 'anr) (mpbird (Lsyl abp_narrowCg (Lsyl abj_pairCg (iand anlr ,same))) (La1i (ax_mp xSetS abp_narrowBig)))) (iand ,(of-big name) ,(tr 'anlr `(Lsyl abj_bvCg (opsSym ,(it 'anr 'anr)))))))))))
					(Lsyl abj_afterWords (iand anl ,(pth 'anr 'anl 'anl))))))))
