# The Idx, Ty and CodeVal decoders are injective on typed values; the key equivalence of `bk_bv`
(define-library (bootstrap sx-compiler bridge inj)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler bridge ty) sxc-arg)
		(prefix (only (bootstrap sx-compiler bridge seen) F) bootstrap/sx-compiler/bridge/seen:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/inj"))
		(import-unit F bootstrap/sx-compiler/bridge/seen:F)
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (L . l) (Ll l))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define (app thm . hs) (fold (λ (acc h) `(Lmpd ,h ,acc)) `(La1i ,thm) hs))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		(define (anls k) (Ll (rep 'anl k)))
		(define (proj k n) (cond ((= n 1) 'Lid) ((= k n) 'anr) ((= k 1) (anls (- n 1))) (else `(Lsyl anr ,(anls (- n k))))))
		(define (exps k body) (if (<= k 1) body `(exp ,(exps (- k 1) body))))
		# `X = Y` for a class Y from `at: P X -> T t -> D X = D t -> X = t`, context `((Q X /\ T Y) /\ D X = D Y)`, `hx: Q X -> P X`
		(define (at-c at hx cg deq setY)
			(lets ((lift (λ (p) `(Lsyl ,p anl)))
					(tu `(mpbird (Lsyl ,cg anr) ,(lift 'anlr)))
					(eu (tr (lift 'anr) (sym `(Lsyl ,deq anr)))))
				`(!! opsUse u (Lsyl (!! sxb_setE u) ,setY) ,(tr `(sxn_syl3 ,at (Lsyl ,hx ,(lift 'anll)) ,tu ,eu) 'anr))))
		# unary numerals: `ir_isSet` of `k` (0 is `cz`) and `~ m = n`
		(define (num-set k) (if (= k 0) 'ir_czIsSet (string->symbol (string-append "ir_n" (number->string k) "IsSet"))))
		(define (num-ne m n)
			(cond ((= m 0) 'ir_czNeS) ((= n 0) 'ir_sNeCz)
				(else `(ax_mp ,(num-ne (- m 1) (- n 1)) (ax_mp ,(num-set (- n 1)) (ax_mp ,(num-set (- m 1)) ir_sNe))))))
		# Idx: `sxc_ii X` is injectivity at X
		(def F local sxc_ii ((X class) (dummy w set)) wff #"A. w (sx_isc_Idx w -> sxb_idx X = sxb_idx w -> X = w)")
		(def F local sxc_ii1 ((X Y class)) wff #"sxb_idx X = sxb_idx Y -> X = Y")
		(def F local sxc_ii2 ((A Y class)) wff #"sx_isc_Idx A /\ sxc_ii A -> sxc_ii1 (sx_s A) Y")
		(theorem F sxc_iiCong ((X Y class)) #"X = Y -> (sxc_ii X <-> sxc_ii Y)"
			'(!! aleqd w @ imeq2d @ imeqd (Lsyl Teqeq1 sxb_spEq) Teqeq1))
		(theorem F sxc_iiPAt ((t set) (bound x set)) #"t ec. {x | sxc_ii x} <-> sxc_ii t"
			'(!! mBeta x @ Lsyl sxc_iiCong (bi2i mSetEq)))
		(theorem F sxc_ii1Cong ((X Y Z class)) #"Y = Z -> (sxc_ii1 X Y <-> sxc_ii1 X Z)"
			'(imeqd (Lsyl Teqeq2 sxb_spEq) Teqeq2))
		(theorem F sxc_ii2Cong ((A Y Z class)) #"Y = Z -> (sxc_ii2 A Y <-> sxc_ii2 A Z)" '(imeq2d sxc_ii1Cong))
		(theorem F sxc_iiAt ((X class) (t set)) #"sxc_ii X -> sx_isc_Idx t -> sxb_idx X = sxb_idx t -> X = t"
			'(!! get w @ exp @ mpbid (Lsyl (imeqd sx_indCong (imeqd (Lsyl Teqeq2 sxb_spEq) Teqeq2)) (Lsyl (bi2i mSetEq) anl)) anr))
		(define s-set '(La1i (ax_mp ws_setSet sx_s_set)))
		(theorem F sxc_iiZ () #"sxc_ii sx_cz"
			(lets ((ne `(mtd (La1i ir_czNeS) (exp ,(tr (sym '(La1i sxb_idxZ)) 'anr '(Lsyl sxb_idxS anll))))))
				`(!! ax_gen w @ Lsyl (!! sx_abE x v sxc_ii1Cong) @ !! sx_isc_IdxInd a
					(ax_mp (ax_mp mEqId ax_1) (ax_mp sx_cz_set (!! sx_abI x v sxc_ii1Cong)))
					(exp @ sylc (!! sx_abI x v sxc_ii1Cong) ,s-set (Lsyl absurd ,ne)))))
		(theorem F sxc_iiS ((A class)) #"sx_isc_Idx A -> sxc_ii A -> sxc_ii (sx_s A)"
			(lets ((ne0 `(mtd (La1i ir_sNeCz) (exp ,(tr (sym '(Lsyl sxb_idxS anll)) 'anr '(La1i sxb_idxZ)))))
					(h0 `(ax_mp (Lsyl absurd ,ne0) (ax_mp sx_cz_set (!! sx_abI x v sxc_ii2Cong))))
					# context `((Idx b /\ b ec. P) /\ (Idx A /\ sxc_ii A)) /\ eq`
					(iA (L 'anl 'anr 'anl)) (iiA (L 'anr 'anr 'anl)) (ib (L 'anll 'anl))
					(eq (tr (sym `(Lsyl sxb_idxS ,iA)) 'anr `(Lsyl sxb_idxS ,ib)))
					(ab `(sxn_syl3 sxc_iiAt ,iiA ,ib (sxn_syl3 ir_sInj (Lsyl sxb_idxSet ,iA) (Lsyl sxb_idxSet ,ib) ,eq)))
					(h1 `(exp @ sylc (!! sx_abI x v sxc_ii2Cong) ,s-set (exp @ exp @ Lsyl sx_s_eq ,ab))))
				`(exp @ !! iald w @ Lcom12 @ Lsyl (!! sx_abE x v sxc_ii2Cong) @ !! sx_isc_IdxInd b ,h0 ,h1)))
		(theorem F sxc_iiAll ((X class)) #"sx_isc_Idx X -> sxc_ii X"
			`(Lsyl (!! sx_abE x v sxc_iiCong) @ !! sx_isc_IdxInd a
				(ax_mp sxc_iiZ (ax_mp sx_cz_set (!! sx_abI x v sxc_iiCong)))
				(exp @ sylc (!! sx_abI x v sxc_iiCong) ,s-set (sylc sxc_iiS anl (Lsyl (bi1i (!! sxc_iiPAt x)) anr)))))
		(theorem F pub sxc_idxInj ((X Y class)) #"sx_isc_Idx X -> sx_isc_Idx Y -> sxb_idx X = sxb_idx Y -> X = Y"
			`(exp @ exp ,(at-c 'sxc_iiAt 'sxc_iiAll 'sx_indCong 'sxb_spEq '(Lsyl sx_indSet anlr))))
		# Width
		(theorem F sxc_wdInj ((X Y class)) #"sx_isc_Width X -> sx_isc_Width Y -> sxb_wd X = sxb_wd Y -> X = Y"
			(lets ((hy 'anr) (hx (L 'anr 'anl)) (eq (L 'anr 'anl 'anl))
					(wd (λ (h k) (tr `(Lsyl sxb_wdEq ,h) `(La1i ,(list-ref '(sxb_wd1 sxb_wd8 sxb_wd64) k)))))
					(leaf (λ (kx ky)
						(if (= kx ky) (tr hx (sym hy))
							`(sylc absurd (La1i ,(num-ne kx ky)) ,(tr (sym (wd hx kx)) eq (wd hy ky))))))
					(cx (λ (kx) `(exp (Lmpd (Lsyl sx_isc_WidthInv ,(L 'anlr 'anl))
						(eord (eord (exp ,(leaf kx 0)) (exp ,(leaf kx 1))) (exp ,(leaf kx 2))))))))
				`(exp @ exp @ Lmpd (Lsyl sx_isc_WidthInv anll) (eord (eord ,(cx 0) ,(cx 1)) ,(cx 2)))))
		# the Ty group: inversion by equations on the arguments
		(define (hq h) `(Lsyl Teqeq1 (Lsyl sx_headEq ,h)))
		(define (aq j h) (case j ((1) `(Lsyl ws_fstEq (Lsyl sx_argsEq ,h))) (else `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,h))))))
		(theorem F sxc_tyCg ((X Y class)) #"X = Y -> (sx_isc_Ty X <-> sx_isc_Ty Y)"
			`(aneqd sx_indCong (oreqd (oreqd (oreqd ,(hq 'Lid) ,(hq 'Lid)) ,(hq 'Lid)) ,(hq 'Lid))))
		(def F local sxc_tyV ((X class)) wff
			#"X = sx_tWord (sx_arg1 X) /\ sx_isc_Width (sx_arg1 X) \/ X = sx_tCode (sx_arg1 X) /\ sx_isc_IrList__c_Ty (sx_arg1 X) \/ X = sx_tMem (sx_arg1 X) /\ sx_isc_Width (sx_arg1 X) \/ X = sx_tTable (sx_arg1 X) (sx_arg2 X) /\ (sx_isc_Width (sx_arg1 X) /\ sx_isc_Ty (sx_arg2 X))")
		(def F local sxc_ilV ((X class)) wff
			#"X = sx_nil \/ X = sx_pair (sx_arg1 X) (sx_arg2 X) /\ (sx_isc_Ty (sx_arg1 X) /\ sx_isc_IrList__c_Ty (sx_arg2 X))")
		(define a1 (aq 1 'Lid))
		(define a2 (aq 2 'Lid))
		(define wc `(Lsyl sx_indCong ,a1))
		(theorem F sxc_tyVCg ((X Y class)) #"X = Y -> (sxc_tyV X <-> sxc_tyV Y)"
			`(oreqd (oreqd (oreqd (aneqd (Teqeqd Lid (Lsyl sx_tWord_eq ,a1)) ,wc) (aneqd (Teqeqd Lid (Lsyl sx_tCode_eq ,a1)) (Lsyl sxw_iltCg ,a1)))
					(aneqd (Teqeqd Lid (Lsyl sx_tMem_eq ,a1)) ,wc))
				(aneqd (Teqeqd Lid (sylc sx_tTable_eq ,a1 ,a2)) (aneqd ,wc (Lsyl sxc_tyCg ,a2)))))
		(theorem F sxc_ilVCg ((X Y class)) #"X = Y -> (sxc_ilV X <-> sxc_ilV Y)"
			`(oreqd Teqeq1 (aneqd (Teqeqd Lid (sylc sx_pair_eq ,a1 ,a2)) (aneqd (Lsyl sxc_tyCg ,a1) (Lsyl sxw_iltCg ,a2)))))
		(define a1e (sxc-arg 1 refl))
		(define a2e (sxc-arg 2 refl))
		(define (set1 K) `(La1i (ax_mp ws_setSet ,K)))
		(define (set2 K) `(La1i (ax_mp ws_setSet (ax_mp ws_setSet ,K))))
		(define (oneq K) (sym `(Lsyl ,K ,a1e)))
		(define (twoq K) (sym `(sylc ,K ,a1e ,a2e)))
		(define (tyin cg h) `(mpbird (Lsyl ,cg ,a1e) ,h))
		(define (tyin2 cg h) `(mpbird (Lsyl ,cg ,a2e) ,h))
		(theorem F sxc_tyInv ((X class)) #"sx_isc_Ty X -> sxc_tyV X"
			(lets ((ab '(!! sx_abI x v sxc_tyVCg)))
				`(Lsyl (!! sx_abE x v sxc_tyVCg) @ !! sx_isc_TyInd a b
					(sylc ,ab ,(set1 'sx_tWord_set) (Lsyl orl (Lsyl orl (Lsyl orl (iand ,(oneq 'sx_tWord_eq) ,(tyin 'sx_indCong 'Lid))))))
					(exp @ sylc ,ab ,(set1 'sx_tCode_set) (Lsyl orl (Lsyl orl (Lsyl orr (iand ,(oneq 'sx_tCode_eq) ,(tyin 'sxw_iltCg 'anl))))))
					(sylc ,ab ,(set1 'sx_tMem_set) (Lsyl orl (Lsyl orr (iand ,(oneq 'sx_tMem_eq) ,(tyin 'sx_indCong 'Lid)))))
					(exp @ exp @ sylc ,ab ,(set2 'sx_tTable_set)
						(Lsyl orr (iand ,(twoq 'sx_tTable_eq) (iand ,(tyin 'sx_indCong 'anll) ,(tyin2 'sxc_tyCg 'anlr)))))
					(ax_mp sx_isc_IrList__c_Ty_nil sx_isc_IrList__c_Ty_el)
					(exp @ exp @ exp @ Lsyl sx_isc_IrList__c_Ty_el (sylc sx_isc_IrList__c_Ty_pair ,(L 'anll 'anl) ,(L 'anr 'anl))))))
		(theorem F sxc_ilInv ((X class)) #"sx_isc_IrList__c_Ty X -> sxc_ilV X"
			(lets ((ab '(!! sx_abI x v sxc_ilVCg)))
				`(Lsyl (!! sx_abE x v sxc_ilVCg) @ !! sx_isc_IrList__c_TyInd a b
					(Lsyl sx_isc_Ty_el sx_isc_Ty_tWord)
					(exp @ Lsyl sx_isc_Ty_el (Lsyl sx_isc_Ty_tCode anl))
					(Lsyl sx_isc_Ty_el sx_isc_Ty_tMem)
					(exp @ exp @ Lsyl sx_isc_Ty_el (sylc sx_isc_Ty_tTable anll anlr))
					(ax_mp (ax_mp mEqId orl) (ax_mp sx_nil_set ,ab))
					(exp @ exp @ exp @ sylc ,ab ,(set2 'sx_pair_set)
						(Lsyl orr (iand ,(twoq 'sx_pair_eq) (iand ,(tyin 'sxc_tyCg (L 'anll 'anl)) ,(tyin2 'sxw_iltCg (L 'anr 'anl)))))))))
		# Ty: `sxc_ti X` (`sxc_li X`) is injectivity at X against Ty (IrList Ty) values
		(def F local sxc_ti ((X class) (dummy w set)) wff #"A. w (sx_isc_Ty w -> sxb_ty X = sxb_ty w -> X = w)")
		(def F local sxc_li ((X class) (dummy w set)) wff #"A. w (sx_isc_IrList__c_Ty w -> sxb_ty X = sxb_ty w -> X = w)")
		(theorem F sxc_tiCong ((X Y class)) #"X = Y -> (sxc_ti X <-> sxc_ti Y)"
			'(!! aleqd w @ imeq2d @ imeqd (Lsyl Teqeq1 sxb_trEq) Teqeq1))
		(theorem F sxc_liCong ((X Y class)) #"X = Y -> (sxc_li X <-> sxc_li Y)"
			'(!! aleqd w @ imeq2d @ imeqd (Lsyl Teqeq1 sxb_trEq) Teqeq1))
		(theorem F sxc_tiPAt ((t set) (bound x set)) #"t ec. {x | sxc_ti x} <-> sxc_ti t"
			'(!! mBeta x @ Lsyl sxc_tiCong (bi2i mSetEq)))
		(theorem F sxc_liPAt ((t set) (bound x set)) #"t ec. {x | sxc_li x} <-> sxc_li t"
			'(!! mBeta x @ Lsyl sxc_liCong (bi2i mSetEq)))
		(theorem F sxc_tiAt ((X class) (t set)) #"sxc_ti X -> sx_isc_Ty t -> sxb_ty X = sxb_ty t -> X = t"
			'(!! get w @ exp @ mpbid (Lsyl (imeqd sxc_tyCg (imeqd (Lsyl Teqeq2 sxb_trEq) Teqeq2)) (Lsyl (bi2i mSetEq) anl)) anr))
		(theorem F sxc_liAt ((X class) (t set)) #"sxc_li X -> sx_isc_IrList__c_Ty t -> sxb_ty X = sxb_ty t -> X = t"
			'(!! get w @ exp @ mpbid (Lsyl (imeqd sxw_iltCg (imeqd (Lsyl Teqeq2 sxb_trEq) Teqeq2)) (Lsyl (bi2i mSetEq) anl)) anr))
		(define setY '(Lsyl sx_indSet (Lsyl anl anlr)))
		(theorem F sxc_tiAtC ((X Y class)) #"sxc_ti X -> sx_isc_Ty Y -> sxb_ty X = sxb_ty Y -> X = Y"
			`(exp @ exp ,(at-c 'sxc_tiAt 'Lid 'sxc_tyCg 'sxb_trEq setY)))
		(theorem F sxc_liAtC ((X Y class)) #"sxc_li X -> sx_isc_IrList__c_Ty Y -> sxb_ty X = sxb_ty Y -> X = Y"
			`(exp @ exp ,(at-c 'sxc_liAt 'Lid 'sxw_iltCg 'sxb_trEq setY)))
		# a leaf: x of constructor K with n hypotheses, w of constructor K2, context
		# `(((H /\ typing of w) /\ ty x = ty w) /\ branch of w's inversion)`
		(define (tag K) (case K ((tWord) 0) ((tCode) 1) ((tMem) 2) (else 3)))
		(define (dec K h1 h2)
			(case K
				((tWord) `(Lsyl sxb_tyWord ,h1)) ((tCode) `(Lsyl sxb_tyCode ,h1)) ((tMem) `(Lsyl sxb_tyMem ,h1))
				((tTable) `(sylc sxb_tyTable ,h1 ,h2)) ((nil) '(La1i sxb_tyNil)) (else `(sylc sxb_tyPair ,h1 ,h2))))
		(define (tys h) `(Lsyl sxb_tySet (Lsyl anl ,h)))
		(define (rest-set K h1 h2)
			(case K
				((tWord tMem) '(La1i sxb_wdSet)) ((tCode) (tys h1))
				(else `(sylc ir_pairIsSet (La1i sxb_wdSet) ,(tys h2)))))
		(define (leaf K n K2)
			(lets ((H (λ (k) `(Lsyl ,(proj k n) ,(anls 3))))
					(eq (L 'anr 'anl))
					(weq (if (eq? K2 'nil) 'anr (L 'anl 'anr)))
					(two (memq K2 '(tTable pair)))
					(g1 (if two (L 'anl 'anr 'anr) (L 'anr 'anr)))
					(g2 (L 'anr 'anr 'anr))
					(x2 (case K ((tTable) (H 2)) ((pair) (H 3)) (else #f)))
					(dx (dec K (if (eq? K 'nil) #f (H 1)) x2))
					(dw (tr `(Lsyl sxb_trEq ,weq) (dec K2 g1 g2)))
					(ex (tr (sym dx) eq dw))
					(back (λ (p) (tr p (sym weq)))))
				(case K
					((nil) (if (eq? K2 'nil) (sym weq) `(sylc absurd (Lsyl ir_pairNeCz ,(tys g1)) ,(sym ex))))
					((pair)
						(if (eq? K2 'nil) `(sylc absurd (Lsyl ir_pairNeCz ,(tys (H 1))) ,ex)
							(lets ((ij (app 'ir_pairInjC (tys (H 1)) (tys (H 3)) (tys g1) (tys g2) ex)))
								(back `(sylc sx_pair_eq (sxn_syl3 sxc_tiAtC ,(H 2) ,g1 (Lsyl anl ,ij))
									(sxn_syl3 sxc_liAtC ,(H 4) ,g2 (Lsyl anr ,ij)))))))
					(else
						(lets ((ij (app 'ir_pairInjC `(La1i ,(num-set (tag K))) (rest-set K (H 1) x2)
									`(La1i ,(num-set (tag K2))) (rest-set K2 g1 g2) ex))
								(r `(Lsyl anr ,ij)))
							(cond
								((not (eq? K K2)) `(sylc absurd (La1i ,(num-ne (tag K) (tag K2))) (Lsyl anl ,ij)))
								((eq? K 'tWord) (back `(Lsyl sx_tWord_eq (sxn_syl3 sxc_wdInj ,(H 1) ,g1 ,r))))
								((eq? K 'tMem) (back `(Lsyl sx_tMem_eq (sxn_syl3 sxc_wdInj ,(H 1) ,g1 ,r))))
								((eq? K 'tCode) (back `(Lsyl sx_tCode_eq (sxn_syl3 sxc_liAtC ,(H 2) ,g1 ,r))))
								(else
									(lets ((r2 (app 'ir_pairInjC '(La1i sxb_wdSet) (tys x2) '(La1i sxb_wdSet) (tys g2) r)))
										(back `(sylc sx_tTable_eq (sxn_syl3 sxc_wdInj ,(H 1) ,g1 (Lsyl anl ,r2))
											(sxn_syl3 sxc_tiAtC ,(H 3) ,g2 (Lsyl anr ,r2))))))))))))
		# the lemma of constructor K: its n hypotheses imply injectivity at its value
		(define (c-proof K n)
			(lets ((lst (memq K '(nil pair)))
					(inv (if lst 'sxc_ilInv 'sxc_tyInv))
					(ks (if lst '(nil pair) '(tWord tCode tMem tTable)))
					(bs (map (λ (K2) `(exp ,(leaf K n K2))) ks))
					(body `(!! iald w @ exp @ exp @ Lmpd (Lsyl ,inv ,(L 'anr 'anl)) ,(fold (λ (acc b) `(eord ,acc ,b)) (car bs) (cdr bs)))))
				(if (= n 0) `(ax_mp tru ,body) (exps n body))))
		(theorem F sxc_tiWord ((A class)) #"sx_isc_Width A -> sxc_ti (sx_tWord A)" (c-proof 'tWord 1))
		(theorem F sxc_tiCode ((A class)) #"sx_isc_IrList__c_Ty A -> sxc_li A -> sxc_ti (sx_tCode A)" (c-proof 'tCode 2))
		(theorem F sxc_tiMem ((A class)) #"sx_isc_Width A -> sxc_ti (sx_tMem A)" (c-proof 'tMem 1))
		(theorem F sxc_tiTable ((A B class)) #"sx_isc_Width A -> sx_isc_Ty B -> sxc_ti B -> sxc_ti (sx_tTable A B)" (c-proof 'tTable 3))
		(theorem F sxc_liNil () #"sxc_li sx_nil" (c-proof 'nil 0))
		(theorem F sxc_liPair ((A B class)) #"sx_isc_Ty A -> sxc_ti A -> sx_isc_IrList__c_Ty B -> sxc_li B -> sxc_li (sx_pair A B)"
			(c-proof 'pair 4))
		(theorem F sxc_tiAll ((X class)) #"sx_isc_Ty X -> sxc_ti X"
			(lets ((abT '(!! sx_abI x v sxc_tiCong)) (abL '(!! sx_abI x v sxc_liCong))
					(pT (λ (h) `(Lsyl (bi1i (!! sxc_tiPAt x)) ,h))) (pL (λ (h) `(Lsyl (bi1i (!! sxc_liPAt x)) ,h))))
				`(Lsyl (!! sx_abE x v sxc_tiCong) @ !! sx_isc_TyInd a b
					(sylc ,abT ,(set1 'sx_tWord_set) sxc_tiWord)
					(exp @ sylc ,abT ,(set1 'sx_tCode_set) (sylc sxc_tiCode anl ,(pL 'anr)))
					(sylc ,abT ,(set1 'sx_tMem_set) sxc_tiMem)
					(exp @ exp @ sylc ,abT ,(set2 'sx_tTable_set) (sxn_syl3 sxc_tiTable anll anlr ,(pT 'anr)))
					(ax_mp sxc_liNil (ax_mp sx_nil_set ,abL))
					(exp @ exp @ exp @ sylc ,abL ,(set2 'sx_pair_set)
						(Lmpd ,(pL 'anr) (sxn_syl3 sxc_liPair ,(L 'anll 'anl) ,(pT (L 'anlr 'anl)) ,(L 'anr 'anl)))))))
		(theorem F pub sxc_tyInj ((X Y class)) #"sx_isc_Ty X -> sx_isc_Ty Y -> sxb_ty X = sxb_ty Y -> X = Y"
			'(exp @ exp @ sxn_syl3 sxc_tiAtC (Lsyl sxc_tiAll anll) anlr anr))
		# CodeVal: `cv (vCode c) = sxb_code c` from `h: Code c`
		(define (cv-code h)
			(lets ((at `(Lsyl sxb_codeGAt ,h)))
				(tr `(sylc sxb_cvCode (La1i ws_setSet) (sylc sxb_setEq ,(sym at) (Lsyl sxb_codeSet (Lsyl anl ,h)))) at)))
		(def F local sxc_cvh ((A Y class)) wff
			#"sx_isc_Idx A -> sxb_ap (sxb_cvG sxb_codeG) (sx_vHelper A) = sxb_ap (sxb_cvG sxb_codeG) Y -> sx_vHelper A = Y")
		(theorem F sxc_cvhCong ((A Y Z class)) #"Y = Z -> (sxc_cvh A Y <-> sxc_cvh A Z)"
			`(imeq2d (imeqd (Lsyl Teqeq2 (sylc sxb_apEq ,refl Lid)) Teqeq2)))
		(theorem F sxc_cvhAll ((A Y class)) #"sx_isc_CodeVal Y -> sxc_cvh A Y"
			(lets ((ab '(!! sx_abI x v sxc_cvhCong))
					# context `(typing of c /\ Idx A) /\ eq`
					(hC `(sylc ,ab ,(set1 'sx_vCode_set) (exp @ exp @ sylc absurd (Lsyl sxc_codeNeH anll)
						,(tr (sym (cv-code 'anll)) (sym 'anr) '(Lsyl sxb_cvHelper anlr)))))
					(ex (tr (sym '(Lsyl sxb_cvHelper anlr)) 'anr '(Lsyl sxb_cvHelper anll)))
					(ij (app 'ir_pairInjC '(La1i ir_czIsSet) '(Lsyl sxb_idxSet anlr) '(La1i ir_czIsSet) '(Lsyl sxb_idxSet anll) ex))
					(hH `(sylc ,ab ,(set1 'sx_vHelper_set) (exp @ exp @ Lsyl sx_vHelper_eq (sxn_syl3 sxc_idxInj anlr anll (Lsyl anr ,ij))))))
				`(Lsyl (!! sx_abE x v sxc_cvhCong) (!! sx_isc_CodeValInd c ,hC ,hH))))
		(def F local sxc_cvi ((Y X class)) wff
			#"sx_isc_CodeVal Y -> sxb_ap (sxb_cvG sxb_codeG) X = sxb_ap (sxb_cvG sxb_codeG) Y -> X = Y")
		(theorem F sxc_cviCong ((Y X Z class)) #"X = Z -> (sxc_cvi Y X <-> sxc_cvi Y Z)"
			`(imeq2d (imeqd (Lsyl Teqeq1 (sylc sxb_apEq ,refl Lid)) Teqeq1)))
		(theorem F sxc_cviAll ((Y X class)) #"sx_isc_CodeVal X -> sxc_cvi Y X"
			(lets ((ab '(!! sx_abI x v sxc_cviCong))
					# context `(typing of c /\ CodeVal Y) /\ eq`
					(hC `(sylc ,ab ,(set1 'sx_vCode_set)
						(exp @ exp @ Lsyl Teqcom (mpbid (sylc sxc_cvCode anlr anll) ,(tr (sym 'anr) (cv-code 'anll))))))
					(hH `(sylc ,ab ,(set1 'sx_vHelper_set) (exp @ exp @ Lmpd anr (Lmpd anll (Lsyl sxc_cvhAll anlr))))))
				`(Lsyl (!! sx_abE x v sxc_cviCong) (!! sx_isc_CodeValInd c ,hC ,hH))))
		(theorem F pub sxc_cvInj ((X Y class))
			#"sx_isc_CodeVal X -> sx_isc_CodeVal Y -> sxb_ap (sxb_cvG sxb_codeG) X = sxb_ap (sxb_cvG sxb_codeG) Y -> X = Y"
			'(exp @ exp @ Lmpd anr @ Lmpd anlr @ Lsyl sxc_cviAll anll))
		# the key of `c-bk-blk`: the old block's value is V exactly when the SX block's is
		(theorem F pub sxc_bk_bvIff ((B L J V class))
			#"bk_at L J = sxb_blk sxb_codeG B -> sx_isc_Block sxt_c_CodeVal B -> sx_isc_CodeVal V -> (bk_bv L J = sxb_ap (sxb_cvG sxb_codeG) V <-> c_bk_bv B = V)"
			(lets ((lift (λ (p) `(Lsyl ,p anl)))
					(h (lift '(sylc sxc_bk_bvAt anll anlr)))
					(tv (lift '(Lsyl sx_isc_CodeVal_elE (Lsyl c_bk_bvTy anlr)))))
				`(exp @ exp @ ibid (exp (sxn_syl3 sxc_cvInj ,tv ,(lift 'anr) ,(tr (sym h) 'anr)))
					(exp ,(tr h `(sylc sxb_apEq ,refl anr))))))))
