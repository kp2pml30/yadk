# The ops whose result may be known without code: constants, addresses, copies of known names and shifts by 64 or more
(define-library (backend amd64-baseline proof knownops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof letops) op-proof has-of clear next both nat-at op-at fits-at now-at bv word-type)
		(prefix (only (backend amd64-bootstrap proof valzero) F) backend/amd64-bootstrap/proof/valzero:)
		(prefix (only (backend amd64-baseline proof letops) F) backend/amd64-baseline/proof/letops:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/knownops"))
		(import-unit F backend/amd64-bootstrap/proof/valzero:F)
		(import-unit F backend/amd64-baseline/proof/letops:F)
		(define same '(La1i mEqId))
		(define any-bv '(xSetP (xSetN pZeroNat) xSetS))

		# -- Known places

		(theorem F abl_knownDef ((E Y class)) #"bl_known E Y = sx_True <-> (sx_head (bl_place E Y) = sym_pConst \/ sx_head (bl_place E Y) = sym_pLab)"
			'(ibii(Lsyl anl abs_ifT) ws_ifT))
		(theorem F abl_knownNot ((H class)) #"H = sym_pConst \/ H = sym_pLab -> ~ H = sym_pReg"
			(let ((no (λ (con) `(mtd (La1i ,(sx-sym-ne con 'pReg)) (exp (mEqTrd (opsSym anl) anr))))))
				`(eori ,(no 'pConst) ,(no 'pLab))))
		(theorem F abl_heldAway ((P L R K Y X U class) (bound d set)) #"abl_held P L R K Y U /\ (sx_head P = sym_pConst \/ sx_head P = sym_pLab) -> abl_held P L R K X U"
			(let ((no (λ (con eq) `(Lmpd (Lsyl anr anl) (eord ,@(map (λ (known) `(exp (sylc absurd (La1i ,(sx-sym-ne known con)) ,(tr '(opsSym anr) `(Lsyl ,eq anl))))) '(pConst pLab)))))))
				`(Lmpd (mpbid (La1i (!! abl_heldIs d)) anl) (eord
					(eord (!! opsElim d (exp ,(no 'pReg (tr '(Lsyl sx_headEq (Lsyl anl anr)) '(La1i sx_headNode)))))
						(exp ,(no 'pCell (tr '(Lsyl sx_headEq (Lsyl anl anr)) '(La1i sx_headNode)))))
					(exp (Lsyl (bi2i (!! abl_heldIs d)) (orrd anr)))))))
		(theorem F abl_constOf ((A B U class)) #"A = B -> (sx_isNat A /\ natv A = U <-> sx_isNat B /\ natv B = U)" '(:steps (by congr)))
		(theorem F abl_labOf ((A B L U class)) #"A = B -> (abl_fourI L (sx_iLab A) U /\ paLT U u80000000 <-> abl_fourI L (sx_iLab B) U /\ paLT U u80000000)" '(:steps (by congr)))
		(theorem F abl_heldConst ((C L R K Y U class) (bound d set)) #"sx_isNat C /\ natv C = U -> abl_held (sx_pConst C) L R K Y U"
			`(!! opsUse d (Lsyl sx_indSet anl) (Lsyl (bi2i (!! abl_heldIs d)) (orrd (orld (Lsyl (!! iex d) (iand (Lsyl sx_pConst_eq (opsSym anr)) (mpbird (Lsyl abl_constOf anr) anl))))))))
		(theorem F abl_heldLab ((C L R K Y U class) (bound d set)) #"sx_isNat C /\ (abl_fourI L (sx_iLab C) U /\ paLT U u80000000) -> abl_held (sx_pLab C) L R K Y U"
			`(!! opsUse d (Lsyl sx_indSet anl) (Lsyl (bi2i (!! abl_heldIs d)) (orrd (orrd (Lsyl (!! iex d) (iand (Lsyl sx_pLab_eq (opsSym anr)) (mpbird (Lsyl abl_labOf anr) (Lsyl anr anl)))))))))
		(theorem F abl_placesOf ((S class)) #"abl_regsOk S -> sx_isPlaces (sx_arg1 S)" `(Lsyl anl (Lsyl anr (Lsyl sx_isRegsInv ,(pth '(Lsyl (bi1i abl_regsParts) Lid) 'anl 'anl)))))
		(define (not-reg con) `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne con 'pReg))))

		# -- Copies

		(theorem F pub abl_copyStep ((G wff) (N X V E Ls T S F A H M B C Y U class) (r k set) (bound v m set)
				(ho "G -> bl_op S F = ws_if (bl_known (sx_arg1 S) Y = sx_True) sx_Nil (bl_let S F)")
				(ha "G -> bl_after S A F = bl_copy S A Y")
				(hr #"G -> (abl_regsOk S /\ abl_now N V Ls (sx_arg1 S) H M r k) /\ (sx_isNat A /\ paLT (natv A) u1000)")
				(hy #"G -> (sx_isNat Y /\ (xSet B /\ xSet U)) /\ yb_at H (natv Y) B U")
				(hf #"G -> xSet C /\ abl_copies F Y")
				(hc "G -> abl_cont N X V E Ls T (sx_arg1 (bl_after S A F)) (yb_set H (natv A) (pr C U)) M"))
			"G -> abl_does N X V E Ls T (bl_op S F) r k"
			(let* ((up (λ (p) `(Lsyl ,p anl))) (value `(Lsyl anr (Lsyl abl_knownAt (iand ,(pth 'hr 'anl 'anr 'anl 'anl) hy)))) (set-word (up `(iand (Lsyl anl hf) (Lsyl anl ,value))))
					(known '(mpbid (La1i abl_knownDef) anr)))
				`(casesda
					(abl_setStep ,(tr (up 'ho) '(Lsyl ws_ifT anr)) ,(tr (up 'ha) `(Lsyl ws_ifT ,known)) ,(up 'hr) ,set-word
						(iand (iand (sylc bl_placeTy (Lsyl abl_placesOf ,(up (pth 'hr 'anl 'anl))) ,(up (pth 'hy 'anl 'anl))) (Lsyl abl_knownNot ,known))
							(Lsyl (!! abl_heldAway d) (iand ,(up `(Lsyl anr ,value)) ,known)))
						,(up 'hc))
					(!! abl_letStep v m ,(tr (up 'ho) '(Lsyl ws_ifF anr)) ,(tr (up 'ha) '(Lsyl ws_ifF (mtd anr (La1i (bi2i abl_knownDef))))) ,(up 'hr) ,set-word ,(up 'hc)
						(!! abl_toCopy v (iand (iand ,clear (Lsyl abl_readyHas (iand ,(pth 'anr 'anl) (Lsyl hy (Lsyl anl anl))))) (Lsyl (Lsyl anr hf) (Lsyl anl anl))) ,next)))))
		(theorem F abl_copiesIs ((F Y class) (bound i set)) #"abl_copies F Y <-> (E. i F = sx_bZext i Y \/ F = sx_bWord Y) \/ E. i F = sx_bCode i Y" 'biid)
		(theorem F abl_copiesWord ((Y class) (bound i set)) #"abl_copies (sx_bWord Y) Y" `(ax_mp tru (Lsyl (bi2i (!! abl_copiesIs i)) (orld (orrd ,same)))))
		(theorem F abl_copiesZext((I Y class) (bound i set)) #"ws_isSet I -> abl_copies (sx_bZext I Y) Y"
			`(!! opsUse i Lid (Lsyl (bi2i (!! abl_copiesIs i)) (orld (orld (Lsyl (!! iex i) (sylc sx_bZext_eq (opsSym anr) ,same)))))))
		(theorem F pub abl_letZext ((N X V E Ls T S A Z D H M P L W O J I Y class) (r k set))
			#"(sx_isNat I /\ sx_isNat Y) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bZext I Y) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bZext I Y)) r k"
			(op-proof 'abl_invZext 'sxd_opZext '(w s) both (pth 'anr 'anl) (λ (cont)
				`(!! abl_copyStep v m (La1i abl_opZext) (La1i abl_afterZext) ,(now-at 'anl) (iand (iand ,(pth 'anl 'anl 'anr) (iand (La1i ,any-bv) (La1i xSetS))) ,(pth 'anr 'anr 'anl 'anr))
					(iand ,(bv 'sxd_natvSet) (Lsyl (!! abl_copiesZext i) (Lsyl sx_indSet ,(pth 'anl 'anl 'anl)))) ,cont))))
		(theorem F pub abl_letWord ((N X V E Ls T S A Z D H M P L W O J Y class) (r k set))
			#"sx_isNat Y /\ abl_atStep N X V E Ls T S A Z D H M (sx_bWord Y) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bWord Y)) r k"
			(op-proof 'abl_invWord 'sxd_opWord '(t w) (nat-at 'Lid) (pth 'anr 'anr) (λ (cont)
				`(!! abl_copyStep v m (La1i abl_opWord) (La1i abl_afterWord) ,(now-at 'anl) (iand (iand ,(pth 'anl 'anl) (iand (La1i (xSetP (xSetN ,(nat 1)) xSetS)) (La1i xSetS))) ,(pth 'anr 'anl))
					(iand (La1i ,word-type) (La1i (!! abl_copiesWord i))) ,cont))))
		(theorem F abl_typesSet ((S class)) "xSet (sxd_from1 (sxd_ty S))" '(ax_mp (ax_mp sxd_trSet Lid) sxd_from1Set))
		(theorem F abl_copiesCode ((I Y class) (bound i set)) #"ws_isSet I -> abl_copies (sx_bCode I Y) Y"
			`(!! opsUse i Lid (Lsyl (bi2i (!! abl_copiesIs i)) (orrd (Lsyl (!! iex i) (sylc sx_bCode_eq (opsSym anr) ,same))))))
		(theorem F pub abl_letCode ((N X V E Ls T S A Z D H M P L W O J I Y class) (r k set))
			#"(sx_isList sxt_BTy I /\ sx_isNat Y) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bCode I Y) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bCode I Y)) r k"
			(op-proof 'abl_invCode 'sxd_opCode '(w) `(iand (La1i abl_typesSet) ,(nat-at 'Lid 'anr)) (pth 'anr 'anr 'anr) (λ (cont)
				`(!! abl_copyStep v m (La1i abl_opCode) (La1i abl_afterCode) ,(now-at 'anl) (iand (iand ,(pth 'anl 'anl 'anr) (iand (La1i ,word-type) (La1i xSetS))) ,(pth 'anr 'anl))
					(iand (La1i (xSetP (xSetN ,(nat 1)) abl_typesSet)) (Lsyl (!! abl_copiesCode i) (Lsyl sx_indSet ,(pth 'anl 'anl 'anl)))) ,cont)) 'j))

		# -- Shifts

		(theorem F abl_below64 ((K class)) #"sx_isNat K -> (nat_lt K (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) = sx_True <-> paLT (natv K) u40)"
			`(bitrd (sylc sxa_ltV Lid (La1i ,(sxb-isnat 64))) (Lsyl ordLtCongR ,(sxb-natv 64))))
		# the 2 cases of the count, which is a number by COUNT, for the word s of BITS that is 0 by ZERO in the second case
		(define (shift-proof op after count bits zero cont code)
			(let ((up (λ (p) `(Lsyl ,p anl))) (below `(Lsyl abl_below64 (Lsyl ,count anl))) (type (bv 'xSetS)) (word `(Lsyl (!! abl_bitsWord d) (Lsyl ,bits anl))))
				`(casesda
					(!! abl_letStep v m ,(tr `(La1i ,op) '(Lsyl ws_ifT anr)) ,(tr `(La1i ,after) '(Lsyl ws_ifT anr)) ,(up (now-at 'anl)) (iand ,type ,word) ,(up cont)
						,(code `(iand (Lsyl ,count (Lsyl anl anl)) (Lsyl (mpbid ,below anr) anl))))
					(abl_setStep ,(tr `(La1i ,op) '(Lsyl ws_ifF anr)) ,(tr `(La1i ,after) '(Lsyl ws_ifF anr)) ,(up (now-at 'anl)) (iand ,type ,word)
						(iand (iand (La1i (ax_mp sx_isNat_Z sx_isPlace_pConst)) ,(not-reg 'pConst))
							(Lsyl (!! abl_heldConst d) (iand (La1i sx_isNat_Z) ,(tr '(La1i natv_Z) (sym (zero up `(mtbid ,below anr)))))))
						,(up cont)))))
		(define (has-word y at) `(Lsyl anl (Lsyl anr (Lsyl abl_knownAt (iand ,(pth (now-at 'anl) 'anl 'anr 'anl 'anl) (iand (iand ,y (iand (La1i ,any-bv) (La1i xSetS))) ,at))))))
		(theorem F pub abl_letShl ((N X V E Ls T S A Z D H M P L W O J I C Y class) (r k set))
			#"(sx_isNat I /\ (sx_isNat C /\ sx_isNat Y)) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bShl I C Y) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bShl I C Y)) r k"
			(op-proof 'abl_invShl 'sxd_opShl '(w a s) `(iand ,(nat-at 'Lid 'anr 'anl) ,(nat-at 'Lid 'anr 'anr)) (pth 'anr 'anl) (λ (cont)
				(let* ((nI (pth 'anl 'anl 'anl)) (nC (pth 'anl 'anl 'anr 'anl)) (nY (pth 'anl 'anl 'anr 'anr)) (binds (pth (op-at 'anl) 'anr 'anl)) (at-y (pth 'anr 'anr 'anl 'anr)) (rem (pth 'anr 'anr 'anr))
						(as (fst (mp* 'abs_boolT (mp* 'ab_asTy nI (fst binds) nY) (tr '(opsSym (La1i abs_fopShl)) (fits-at 'anl)))))
						(width `(Lsyl abl_widthIs (iand (iand (iand ,nI ,nY) ,binds) (iand ,as ,at-y)))) (bits (pth 'anr 'anr 'anl 'anl)) (low (λ (p) `(Lsyl ,p (Lsyl anl anl)))) (nW (pth bits 'anl 'anl 'anl)))
					(shift-proof 'abl_opShl 'abl_afterShl nC bits
						(λ (up big) (mp* '(!! abp_zeroShl d d1 d2) (up `(Lsyl anl ,(has-word nY at-y))) (up nW) (up `(Lsyl natvNat ,nC)) big (up (pth bits 'anl 'anr)) (up `(Lsyl abpT_pwPos ,nW)) (up rem) (up (pth bits 'anr 'anl))))
						cont
						(λ (count) `(!! abl_toShl v (iand (iand ,clear (Lsyl abl_readyHas (iand ,(pth 'anr 'anl) (iand (iand ,(low nY) (iand (La1i ,any-bv) (La1i xSetS))) ,(low at-y)))))
								(iand (iand ,(low nI) ,(low `(mpbid (Lsyl abl_bitsOf ,width) ,bits))) ,count))
							,(low `(mpbid (Lsyl abl_remOf ,width) ,rem)) ,next)))))))
		(theorem F pub abl_letLshr ((N X V E Ls T S A Z D H M P L W O J C Y class) (r k set))
			#"(sx_isNat C /\ sx_isNat Y) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bLshr C Y) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bLshr C Y)) r k"
			(op-proof 'abl_invLshr 'sxd_opLshr '(w a s) both (pth 'anr 'anl) (λ (cont)
				(let* ((nC (pth 'anl 'anl 'anl)) (nY (pth 'anl 'anl 'anr)) (at-y (pth 'anr 'anr 'anl 'anr)) (div (pth 'anr 'anr 'anr)) (bits (pth 'anr 'anr 'anl 'anl)) (low (λ (p) `(Lsyl ,p (Lsyl anl anl)))) (word (has-word nY at-y)))
					(shift-proof 'abl_opLshr 'abl_afterLshr nC bits
						(λ (up big) (mp* '(!! abp_zeroLshr q z x d d1 t e) (up `(Lsyl anl ,word)) (up `(Lsyl natvNat ,nC)) big (up `(mpbird (La1i (ordLtCongR abp_pow64)) (Lsyl anr ,word))) (up div) (up (pth bits 'anr 'anl))))
						cont
						(λ (count) `(!! abl_toLshr v (iand (iand ,clear (Lsyl abl_readyHas (iand ,(pth 'anr 'anl) (iand (iand ,(low nY) (iand (La1i ,any-bv) (La1i xSetS))) ,(low at-y)))))
							(iand ,(low (pth bits 'anr 'anl)) ,count)) ,(low div) ,next)))))))

		# -- Constants and addresses

		(theorem F pub abl_letConst ((N X V E Ls T S A Z D H M P L W O J I C class) (r k set))
			#"(sx_isNat I /\ sx_isNat C) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bConst I C) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bConst I C)) r k"
			(op-proof 'abl_invConst 'sxd_opConst '() both (pth 'anr 'anr) (λ (cont)
				`(abl_setStep (La1i abl_opConst) (La1i abl_afterConst) ,(now-at 'anl) (iand ,(bv 'sxd_natvSet) (Lsyl (!! abl_bitsWord d) ,(pth 'anr 'anl)))
					(iand (iand (Lsyl sx_isPlace_pConst ,(pth 'anl 'anl 'anr)) ,(not-reg 'pConst)) (Lsyl (!! abl_heldConst d) (iand ,(pth 'anl 'anl 'anr) ,same))) ,cont))))
		(def F abl_addrOk ((P L Ls class) (dummy i b w set)) wff
			#"A. i A. b A. w (sx_isNat i /\ (pr (natv i) b e. P /\ pr (natv i) w e. L) -> x_word w /\ (abl_fourI Ls (sx_iLab i) w /\ paLT w u80000000))")
		(theorem F abl_addrIs ((P L Ls class) (bound i b w set))
			#"abl_addrOk P L Ls <-> A. i A. b A. w (sx_isNat i /\ (pr (natv i) b e. P /\ pr (natv i) w e. L) -> x_word w /\ (abl_fourI Ls (sx_iLab i) w /\ paLT w u80000000))" 'biid)
		(theorem F abl_addrOf ((P L Ls A B C D U W class))
			(string-append #"(A = B /\ C = D) /\ U = W -> ((sx_isNat A /\ (pr (natv A) C e. P /\ pr (natv A) U e. L) -> x_word U /\ (abl_fourI Ls (sx_iLab A) U /\ paLT U u80000000)) <-> "
				#"(sx_isNat B /\ (pr (natv B) D e. P /\ pr (natv B) W e. L) -> x_word W /\ (abl_fourI Ls (sx_iLab B) W /\ paLT W u80000000)))") '(:steps (by congr)))
		(theorem F abl_addrAt ((P L Ls I B W class) (bound i b w set))
			#"abl_addrOk P L Ls /\ ((sx_isNat I /\ (xSet B /\ xSet W)) /\ (pr (natv I) B e. P /\ pr (natv I) W e. L)) -> x_word W /\ (abl_fourI Ls (sx_iLab I) W /\ paLT W u80000000)"
			(let ((g '(Lsyl anl (Lsyl anl anl))))
				`(!! opsUse i (Lsyl sx_indSet ,(pth 'anr 'anl 'anl)) (!! opsUse b (Lsyl ,(pth 'anr 'anl 'anr 'anl) anl) (!! opsUse w (Lsyl ,(pth 'anr 'anl 'anr 'anr) (Lsyl anl anl))
					(Lmpd (iand (Lsyl ,(pth 'anr 'anl 'anl) ,g) (Lsyl ,(pth 'anr 'anr) ,g))
						(mpbid (Lsyl abl_addrOf (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))
							(Lsyl (!! eal w) (Lsyl (!! eal b) (Lsyl (!! eal i) (Lsyl (bi1i (!! abl_addrIs i b w)) (Lsyl anl ,g))))))))))))
		(theorem F pub abl_letAddr ((N X V E Ls T S A Z D H M P L W O J I class) (r k set))
			#"(sx_isNat I /\ abl_addrOk P L Ls) /\ abl_atStep N X V E Ls T S A Z D H M (sx_bAddr I) r k P L W O J -> abl_does N X V E Ls T (bl_op S (sx_bAddr I)) r k"
			(op-proof 'abl_invAddr 'sxd_opAddr '(t y w) (nat-at 'Lid 'anl) (pth 'anr 'anr) (λ (cont)
				(let ((word `(Lsyl (!! abl_addrAt i b x) (iand ,(pth 'anl 'anl 'anr) (iand (iand ,(pth 'anl 'anl 'anl) (iand (La1i (xSetP xSetS xSetS)) (La1i xSetS))) ,(pth 'anr 'anl))))))
					`(abl_setStep (La1i abl_opAddr) (La1i abl_afterAddr) ,(now-at 'anl) (iand (La1i (xSetP (xSetN ,(nat 1)) xSetS)) (Lsyl anl ,word))
						(iand (iand (Lsyl sx_isPlace_pLab ,(pth 'anl 'anl 'anl)) ,(not-reg 'pLab)) (Lsyl (!! abl_heldLab d) (iand ,(pth 'anl 'anl 'anl) (Lsyl anr ,word)))) ,cont)))))
))
