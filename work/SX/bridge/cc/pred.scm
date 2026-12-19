# Bridges of the Bool predicates of the generated SX backend on decoded YAIR terms and ops to R3.1.3's
# `bk_isOp`, `bk_isBr`, `bk_isEnd`, `bk_op1`, `p4c_unary`, `p4c_ureg`, for a decoding graph `G` of sets on `T`
(define-library (SX bridge cc pred)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (SX enc gen) sx-sym-ne)
		(only (SX bridge bridge) sxb-natv)
		(only (R3.1.3 stage R2.3.2b yair irData) ir_numNe ir_numSet)
		(prefix (only (SX bridge cc term) F) SX/bridge/cc/term:)
		(prefix (only (SX bridge cc x86) F) SX/bridge/cc/x86:)
		(prefix (only (SX cc export bk image) F) SX/cc/export/bk/image:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/pred"))
		(import-unit F SX/bridge/cc/term:F)
		(import-unit F SX/bridge/cc/x86:F)
		(import-unit F SX/cc/export/bk/image:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		(define (p a b) `(sylc ir_pairEq ,a ,b))
		(define (ps a b) `(sylc ir_pairIsSet ,a ,b))
		(define (hq h) `(Lsyl Teqeq1 (Lsyl sx_headEq ,h)))
		(define (appl thm hs) (fold (λ (acc h) `(Lmpd ,h ,acc)) `(La1i ,thm) hs))
		(define (app thm . hs) (appl thm hs))
		(define (mpl thm hs) (fold (λ (acc h) `(ax_mp ,h ,acc)) thm hs))
		(define cz1 '(La1i ir_czIsSet))
		(define st1 '(La1i ir_setIsSet))
		(theorem F sxc_n14Set () #"ir_isSet ir_n14" '(ir_sIsSet ir_n13IsSet))
		(define (nset k) `(La1i ,(if (= k 14) 'sxc_n14Set (ir_numSet k))))
		(define (nne m n) `(La1i ,(ir_numNe m n)))
		# in a context, `sx_head Y = S` of a node `Y` of head `S`, and `~ sx_head Y = sym_K` for its head `h`
		(define hd '(mEqTrd (Lsyl sx_headEq (La1i mEqId)) (La1i sx_headNode)))
		(define (hne h k) `(mtbird (Lsyl Teqeq1 ,hd) (La1i ,(sx-sym-ne h k))))
		# premise `i` of `n` in the context `exp` makes of `n` premises
		(define (pj n i) (cond ((= n 1) 'Lid) ((= i n) 'anr) (else `(Lsyl ,(pj (- n 1) i) anl))))
		(define (wrap n body) (cond ((= n 0) `(ax_mp ir_czIsSet ,body)) ((= n 1) body) (else `(exp ,(wrap (- n 1) body)))))
		(define (node h n) `(La1i ,(mpl (string->symbol (string-append "sx_" (symbol->string h) "_set")) (rep 'ws_setSet n))))
		# Bool and `natv` of an `if`
		(theorem F sxc_tf () #"~ sx_False = sx_True"
			`(ax_mp ,(sx-sym-ne 'False 'True) (con3 (mEqTrd (La1i (ax_mp sx_headNode Teqcom)) (mEqTrd (Lsyl sx_headEq Lid) (La1i sx_headNode))))))
		(theorem F sxc_boolIf ((p wff)) #"ws_if p sx_True sx_False = sx_True <-> p"
			'(cases (bithd ws_ifT Lid) (binthd (mtbird (Lsyl Teqeq1 ws_ifF) (La1i sxc_tf)) Lid)))
		(theorem F sxc_natvIf ((p q wff) (A B class)) #"(p <-> q) -> natv (ws_if p A B) = ws_if q (natv A) (natv B)"
			`(casesd (exp ,(tr '(Lsyl natvEq (Lsyl ws_ifT anr)) (sym '(Lsyl ws_ifT (mpbid anl anr)))))
				(exp ,(tr '(Lsyl natvEq (Lsyl ws_ifF anr)) (sym '(Lsyl ws_ifF (mtbid anl anr)))))))
		# the kinds of a term `ir_pair N R` by its tag `N`
		(define st3 (ps st1 (ps st1 st1)))
		(define (inj c d) `(Lsyl anl ,(app 'ir_pairInjC 'anll 'anlr c d 'anr)))
		(theorem F sxc_opTag ((N R class)) #"ir_isSet N -> ir_isSet R -> bk_isOp (ir_pair N R) -> N = cz"
			`(exp @ Lcom12 @ !! eex f @ !! eex a @ !! eex k @ Lcom12 @ exp ,(inj cz1 st3)))
		(theorem F sxc_brTag ((N R class)) #"ir_isSet N -> ir_isSet R -> bk_isBr (ir_pair N R) -> N = ir_n2"
			`(exp @ Lcom12 @ !! eex i @ !! eex b @ !! eex c @ Lcom12 @ exp ,(inj (nset 2) st3)))
		(theorem F sxc_endTag ((N R class)) #"ir_isSet N -> ir_isSet R -> bk_isEnd (ir_pair N R) -> N = ir_n3 \/ N = ir_n4"
			`(exp @ Lcom12 @ eori
				(!! eex x @ !! eex a @ Lcom12 @ exp @ Lsyl orl ,(inj (nset 3) (ps st1 st1)))
				(!! eex x @ Lcom12 @ exp @ Lsyl orr ,(inj (nset 4) st1))))
		(theorem F sxc_nOp ((N R class)) #"ir_isSet N -> ir_isSet R -> ~ N = cz -> ~ bk_isOp (ir_pair N R)"
			'(exp @ exp @ mtd anr (sylc sxc_opTag anll anlr)))
		(theorem F sxc_nBr ((N R class)) #"ir_isSet N -> ir_isSet R -> ~ N = ir_n2 -> ~ bk_isBr (ir_pair N R)"
			'(exp @ exp @ mtd anr (sylc sxc_brTag anll anlr)))
		(theorem F sxc_nEnd ((N R class)) #"ir_isSet N -> ir_isSet R -> ~ N = ir_n3 -> ~ N = ir_n4 -> ~ bk_isEnd (ir_pair N R)"
			'(exp @ exp @ exp @ mtd (Lsyl (bi2i notor) (iand anlr anr)) (sylc sxc_endTag an3l anllr)))
		(theorem F sxc_opI ((F A K class)) #"ir_isSet F -> ir_isSet A -> ir_isSet K -> bk_isOp (ir_op F A K)"
			`(exp @ exp @ !! ir_use f anll @ !! ir_use a (Lsyl anlr anl) @ !! ir_use k (Lsyl anr (Lsyl anl anl)) @
				Lsyl (!! iex f) @ Lsyl (!! iex a) @ Lsyl (!! iex k) @ Lsyl Teqcom ,(p refl (p '(Lsyl anr (Lsyl anl anl)) (p '(Lsyl anr anl) 'anr)))))
		(theorem F sxc_brI ((I B C class)) #"ir_isSet I -> ir_isSet B -> ir_isSet C -> bk_isBr (ir_br I B C)"
			`(exp @ exp @ !! ir_use i anll @ !! ir_use b (Lsyl anlr anl) @ !! ir_use c (Lsyl anr (Lsyl anl anl)) @
				Lsyl (!! iex i) @ Lsyl (!! iex b) @ Lsyl (!! iex c) @ Lsyl Teqcom ,(p refl (p '(Lsyl anr (Lsyl anl anl)) (p '(Lsyl anr anl) 'anr)))))
		(theorem F sxc_jmpI ((I A class)) #"ir_isSet I -> ir_isSet A -> bk_isEnd (ir_jmp I A)"
			`(exp @ !! ir_use x anl @ !! ir_use a (Lsyl anr anl) @ Lsyl orl @ Lsyl (!! iex x) @ Lsyl (!! iex a) @
				Lsyl Teqcom ,(p refl (p '(Lsyl anr anl) 'anr))))
		(theorem F sxc_exitI ((I class)) #"ir_isSet I -> bk_isEnd (ir_exit I)"
			(with-dummies (a) `(!! ir_use x Lid @ Lsyl orr @ Lsyl (!! iex x) @ Lsyl Teqcom ,(p refl 'anr))))
		(theorem F sxc_isOpCg ((A B class)) #"A = B -> (bk_isOp A <-> bk_isOp B)" '(!! exeqd f @ !! exeqd a @ !! exeqd k Teqeq1))
		(theorem F sxc_isBrCg ((A B class)) #"A = B -> (bk_isBr A <-> bk_isBr B)" '(!! exeqd i @ !! exeqd b @ !! exeqd c Teqeq1))
		(theorem F sxc_isEndCg ((A B class)) #"A = B -> (bk_isEnd A <-> bk_isEnd B)"
			'(oreqd (!! exeqd x @ !! exeqd a Teqeq1) (!! exeqd x Teqeq1)))
		# sethood of the decoded `IrList Ty`, `Eff` and `Op`
		(theorem F sxc_iltCg ((X Y class)) #"X = Y -> (sx_isc_IrList__c_Ty X <-> sx_isc_IrList__c_Ty Y)"
			`(aneqd sx_indCong (oreqd ,(hq 'Lid) ,(hq 'Lid))))
		(theorem F sxc_iltT ((X class)) #"sx_isc_IrList sxt_c_Ty X -> sx_isc_IrList__c_Ty X"
			(lets ((e (hq '(bi2i mSetEq)))
					(ty `(Lsyl (bi1i (!! mBeta x (aneqd (Lsyl sx_indCong (bi2i mSetEq)) (oreqd (oreqd (oreqd ,e ,e) ,e) ,e)))) anll))
					(ih '(Lsyl (bi1i (!! mBeta x (Lsyl sxc_iltCg (bi2i mSetEq)))) anr)))
				`(Lsyl (!! sx_abE x v sxc_iltCg) (!! sx_isc_IrListInd a b
					(ax_mp sx_isc_IrList__c_Ty_nil (ax_mp sx_nil_set (!! sx_abI x v sxc_iltCg)))
					(exp @ exp @ sylc (!! sx_abI x v sxc_iltCg) ,(node 'pair 2) (sylc sx_isc_IrList__c_Ty_pair ,ty ,ih))))))
		(theorem F sxc_efSetCg ((X Y class)) #"X = Y -> (ws_isSet (sxb_ef X) <-> ws_isSet (sxb_ef Y))"
			'(ibid (Lsyl sxb_setEq sxb_efCg) (Lsyl sxb_setEq (Lsyl sxb_efCg Teqcom))))
		(theorem F sxc_efS ((A class)) #"sx_isc_Eff A -> ws_isSet (sxb_ef A)"
			`(Lsyl (!! sx_abE x v sxc_efSetCg) (!! sx_isc_EffInd a
				(ax_mp ir_czIsSet (sylc (!! sx_abI x v sxc_efSetCg) ,(node 'eStore8 0) (sylc sxb_setEq (La1i (ax_mp sxb_efStore8 Teqcom)) ,(ps cz1 cz1))))
				(sylc (!! sx_abI x v sxc_efSetCg) ,(node 'eSet 1) (sylc sxb_setEq (La1i (ax_mp sxb_efSet Teqcom)) ,(ps (nset 1) '(Lsyl sxb_tySet anl)))))))
		# per `Op` rule in `sx_isc_OpInd`'s order: head, premises, equation `sxb_op G (sx_K ..) = ir_fK ..`, tag
		(define op-cases
			'((fEq64 0 sxb_opEq64 2) (fAdd64 0 sxb_opAdd64 3) (fSub64 0 sxb_opSub64 4) (fZext8 0 sxb_opZext8 5) (fLoad8 0 sxb_opLoad8 6)
				(fLtU64 0 sxb_opLtU64 11) (fTrunc8 0 sxb_opTrunc8 12) (fShr32 0 sxb_opShr32 13) (fShl32 0 sxb_opShl32 14)
				(fConst1 1 sxb_opConst1 0) (fConst64 1 sxb_opConst64 1) (fGet 1 sxb_opGet 7) (fAddr 2 sxb_opAddr 8) (fMem 1 sxb_opMem 9)
				(fTable 2 sxb_opTable 10)))
		# sethood of the decoded op's second component
		(define (op-rest h)
			(case h
				((fConst1 fConst64) '(Lsyl ws_natSet (Lsyl natvNat Lid)))
				((fGet) '(Lsyl sxb_tySet anl))
				((fAddr) (ps '(Lsyl (!! sxb_apSet1T g hG) (Lsyl sx_elOf anl)) '(Lsyl sxb_tySet (Lsyl anl (Lsyl sxc_iltT anr)))))
				((fMem) '(Lsyl sxb_idxSet Lid))
				((fTable) (ps '(Lsyl sxb_idxSet anl) '(Lsyl sxb_tySet (Lsyl anl anr))))
				(else cz1)))
		# `sx_isc_Op T X -> q X` by `q`'s congruence `cg`, `body h e tag rest` the case's `q` from its equation `e`
		(define (op-ind cg body)
			`(Lsyl (!! sx_abE x v ,cg) (!! sx_isc_OpInd a b
				,@(map (λ (c) (lets ((h (car c)) (n (cadr c)))
						(wrap n `(sylc (!! sx_abI x v ,cg) ,(node h n) ,(body h `(La1i ,(caddr c)) (cadddr c) (op-rest h))))))
					op-cases))))
		(theorem F sxc_opSetCg ((G X Y class)) #"X = Y -> (ws_isSet (sxb_op G X) <-> ws_isSet (sxb_op G Y))"
			'(ibid (Lsyl sxb_setEq sxb_opCg) (Lsyl sxb_setEq (Lsyl sxb_opCg Teqcom))))
		(theorem F sxc_opSet ((T G A class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Op T A -> ws_isSet (sxb_op G A)"
			(op-ind 'sxc_opSetCg (λ (h e tag r) `(sylc sxb_setEq ,(sym e) ,(ps (nset tag) r)))))
		# `sx_head X = sym_K <-> sxb_op G X = ir_fK` for a nullary op `K`
		(define (op-is k)
			(let ((tk (cadddr (assq k op-cases))))
				(op-ind (string->symbol (string-append "sxc_is" (symbol->string k) "Cg"))
					(λ (h e tag r)
						(if (eq? h k) `(bithd ,hd ,e)
							`(binthd ,(hne h k) (mtbird (Lsyl Teqeq1 ,e) ,(app 'ir_pairNe1 (nset tag) r (nset tk) cz1 (nne tag tk)))))))))
		(define op-is-cg `(bieqd ,(hq 'Lid) (Lsyl Teqeq1 sxb_opCg)))
		(theorem F sxc_isfShr32Cg ((G X Y class))
			#"X = Y -> ((sx_head X = sym_fShr32 <-> sxb_op G X = ir_fShr32) <-> (sx_head Y = sym_fShr32 <-> sxb_op G Y = ir_fShr32))" op-is-cg)
		(theorem F sxc_isfShl32Cg ((G X Y class))
			#"X = Y -> ((sx_head X = sym_fShl32 <-> sxb_op G X = ir_fShl32) <-> (sx_head Y = sym_fShl32 <-> sxb_op G Y = ir_fShl32))" op-is-cg)
		(theorem F sxc_isfZext8Cg ((G X Y class))
			#"X = Y -> ((sx_head X = sym_fZext8 <-> sxb_op G X = ir_fZext8) <-> (sx_head Y = sym_fZext8 <-> sxb_op G Y = ir_fZext8))" op-is-cg)
		(theorem F sxc_isfTrunc8Cg ((G X Y class))
			#"X = Y -> ((sx_head X = sym_fTrunc8 <-> sxb_op G X = ir_fTrunc8) <-> (sx_head Y = sym_fTrunc8 <-> sxb_op G Y = ir_fTrunc8))" op-is-cg)
		(theorem F sxc_isfShr32 ((T G X class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Op T X -> (sx_head X = sym_fShr32 <-> sxb_op G X = ir_fShr32)" (op-is 'fShr32))
		(theorem F sxc_isfShl32 ((T G X class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Op T X -> (sx_head X = sym_fShl32 <-> sxb_op G X = ir_fShl32)" (op-is 'fShl32))
		(theorem F sxc_isfZext8 ((T G X class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Op T X -> (sx_head X = sym_fZext8 <-> sxb_op G X = ir_fZext8)" (op-is 'fZext8))
		(theorem F sxc_isfTrunc8 ((T G X class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Op T X -> (sx_head X = sym_fTrunc8 <-> sxb_op G X = ir_fTrunc8)" (op-is 'fTrunc8))
		# per `Term` rule in `sx_isc_TermInd`'s order: (head premises); `tm-info` gives the case's equation
		# `sxb_tm G (sx_K ..) = ir_K ..`, the sethoods of the components, the tag, the second component's sethood, the arity
		(define tm-cases '((op 4) (eff 4) (br 5) (jmp 2) (exit 1)))
		(define (tm-info h n)
			(lets ((q (λ (i) (pj n i)))
					(ix (λ (i) `(Lsyl sxb_idxSet ,(q i)))) (il (λ (i) `(Lsyl sxb_ilSet ,(q i)))) (tm (λ (i) `(Lsyl sxb_tmSet ,(q i)))))
				(case h
					((op eff)
						(let ((o (if (eq? h 'op) `(Lsyl (!! sxc_opSet g hG) ,(q 1)) `(Lsyl sxc_efS ,(q 1)))))
							(list (app (if (eq? h 'op) 'sxb_tmOp 'sxb_tmEff) (q 1) (q 2) (q 3) o) (list o (il 2) (tm 3))
								(if (eq? h 'op) 0 1) (ps o (ps (il 2) (tm 3))) 3)))
					((br) (list (app 'sxb_tmBr (q 1) (q 2) (q 4)) (list (ix 1) (tm 2) (tm 4)) 2 (ps (ix 1) (ps (tm 2) (tm 4))) 3))
					((jmp) (list (app 'sxb_tmJmp (q 1) (q 2)) (list (ix 1) (il 2)) 3 (ps (ix 1) (il 2)) 2))
					(else (list (app 'sxb_tmExit (q 1)) (list (ix 1)) 4 (ix 1) 1)))))
		# `sx_isc_Term T X -> (L X <-> K (sxb_tm G X))`, `kcg` the congruence of `K`, `heads` where `L` holds
		(define (tm-pred cg kcg heads lt lf pos neg)
			`(Lsyl (!! sx_abE x v ,cg) (!! sx_isc_TermInd a b c
				,@(map (λ (c) (lets ((h (car c)) (n (cadr c)) (i (tm-info h n)) (e (car i)))
						(wrap n `(sylc (!! sx_abI x v ,cg) ,(node h (list-ref i 4))
							,(if (memq h heads) `(bithd ,(lt h) (mpbird (Lsyl ,kcg ,e) ,(pos h (cadr i))))
								`(binthd ,(lf h) (mtbird (Lsyl ,kcg ,e) ,(neg (nset (caddr i)) (list-ref i 3) (caddr i)))))))))
					tm-cases))))
		(theorem F sxc_isOpQCg ((G X Y class))
			#"X = Y -> ((sx_head X = sym_op <-> bk_isOp (sxb_tm G X)) <-> (sx_head Y = sym_op <-> bk_isOp (sxb_tm G Y)))"
			`(bieqd ,(hq 'Lid) (Lsyl sxc_isOpCg sxb_trEq)))
		(theorem F sxc_isBrQCg ((G X Y class))
			#"X = Y -> ((sx_head X = sym_br <-> bk_isBr (sxb_tm G X)) <-> (sx_head Y = sym_br <-> bk_isBr (sxb_tm G Y)))"
			`(bieqd ,(hq 'Lid) (Lsyl sxc_isBrCg sxb_trEq)))
		(theorem F sxc_isEndQCg ((G X Y class))
			#"X = Y -> ((sx_head X = sym_jmp \/ sx_head X = sym_exit <-> bk_isEnd (sxb_tm G X)) <-> (sx_head Y = sym_jmp \/ sx_head Y = sym_exit <-> bk_isEnd (sxb_tm G Y)))"
			`(bieqd (oreqd ,(hq 'Lid) ,(hq 'Lid)) (Lsyl sxc_isEndCg sxb_trEq)))
		(theorem F sxc_tmIsOp ((T G X class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Term T X -> (sx_head X = sym_op <-> bk_isOp (sxb_tm G X))"
			(tm-pred 'sxc_isOpQCg 'sxc_isOpCg '(op) (λ (h) hd) (λ (h) (hne h 'op))
				(λ (h cs) (appl 'sxc_opI cs)) (λ (ns r t) (app 'sxc_nOp ns r (nne t 0)))))
		(theorem F sxc_tmIsBr ((T G X class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Term T X -> (sx_head X = sym_br <-> bk_isBr (sxb_tm G X))"
			(tm-pred 'sxc_isBrQCg 'sxc_isBrCg '(br) (λ (h) hd) (λ (h) (hne h 'br))
				(λ (h cs) (appl 'sxc_brI cs)) (λ (ns r t) (app 'sxc_nBr ns r (nne t 2)))))
		(theorem F sxc_tmIsEnd ((T G X class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Term T X -> (sx_head X = sym_jmp \/ sx_head X = sym_exit <-> bk_isEnd (sxb_tm G X))"
			(tm-pred 'sxc_isEndQCg 'sxc_isEndCg '(jmp exit) (λ (h) `(Lsyl ,(if (eq? h 'jmp) 'orl 'orr) ,hd))
				(λ (h) `(Lsyl (bi2i notor) (iand ,(hne h 'jmp) ,(hne h 'exit))))
				(λ (h cs) (appl (if (eq? h 'jmp) 'sxc_jmpI 'sxc_exitI) cs)) (λ (ns r t) (app 'sxc_nEnd ns r (nne t 3) (nne t 4)))))
		# the bridges
		(theorem F pub sxc_bk_isOp ((T G X class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Term T X -> (c_bk_isOp X = sx_True <-> bk_isOp (sxb_tm G X))"
			'(Lsyl (ax_mp sxc_boolIf bitr) (!! sxc_tmIsOp g hG)))
		(theorem F pub sxc_bk_isBr ((T G X class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Term T X -> (c_bk_isBr X = sx_True <-> bk_isBr (sxb_tm G X))"
			'(Lsyl (ax_mp sxc_boolIf bitr) (!! sxc_tmIsBr g hG)))
		(theorem F pub sxc_bk_isEnd ((T G X class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Term T X -> (c_bk_isEnd X = sx_True <-> bk_isEnd (sxb_tm G X))"
			'(Lsyl (ax_mp sxc_boolIf bitr) (!! sxc_tmIsEnd g hG)))
		(theorem F pub sxc_bk_op1 ((T G X class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Term T X -> natv (c_bk_op1 X) = bk_op1 (sxb_tm G X)"
			(tr '(Lsyl sxc_natvIf (!! sxc_bk_isOp g hG)) `(sxn_syl3 ws_ifEq biidd ,(sxb-natv 1) (La1i natv_Z)) '(La1i sxb_iteIf)))
		(define (oi k) `(!! ,(string->symbol (string-append "sxc_is" (symbol->string k))) g hG))
		(theorem F pub sxc_p4c_unary__p ((T G F class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Op T F -> (c_p4c_unary__p F = sx_True <-> p4c_unary (sxb_op G F))"
			`(Lsyl (ax_mp sxc_boolIf bitr) (oreqd (oreqd (oreqd ,(oi 'fShr32) ,(oi 'fShl32)) ,(oi 'fZext8)) ,(oi 'fTrunc8))))
		(theorem F pub sxc_p4c_ureg ((T G F class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sx_isc_Op T F -> natv (c_p4c_ureg F) = p4c_ureg (sxb_op G F)"
			(tr `(Lsyl sxc_natvIf (oreqd ,(oi 'fShr32) ,(oi 'fShl32))) '(sxn_syl3 ws_ifEq biidd (La1i sxc_x_rcx) (La1i sxc_x_rax))
				'(La1i sxb_iteIf)))))
