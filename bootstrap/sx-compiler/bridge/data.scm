# The decoders of YAIR's lists by an element graph, `Val c`, `Tab c`, `Old c`, `Heap` and `Data c`, and the bridges
# of the export's accessors `c_bk_d*`, `c_p4_old`, `c_p4_heaps`
(define-library (bootstrap sx-compiler bridge data)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler bridge ty) sxc-arg sxc-case)
		(prefix (only (bootstrap sx-compiler bridge term) F) bootstrap/sx-compiler/bridge/term:)
		(prefix (only (bootstrap sx-compiler export bk layout) F) bootstrap/sx-compiler/export/bk/layout:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/data"))
		(import-unit F bootstrap/sx-compiler/bridge/term:F)
		(import-unit F bootstrap/sx-compiler/export/bk/layout:F)
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define (p a b) `(sylc ir_pairEq ,a ,b))
		(define (ps a b) `(sylc ir_pairIsSet ,a ,b))
		(define (rnest f l) (if (null? (cdr l)) (car l) `(,f ,(car l) ,(rnest f (cdr l)))))
		(define (aq j h)
			(case j
				((1) `(Lsyl ws_fstEq (Lsyl sx_argsEq ,h)))
				((2) `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,h))))
				(else `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,h)))))))
		# `IrList t` by an element graph `E`, each element value made a set
		(def F sxb_gE ((E class) (dummy x set)) class #"sxb_fn x (sxb_sg (sxb_ap E x))")
		(def F sxb_gl ((E X class)) class #"sxb_lst sym_nil (sxb_gE E) sxb_irK cz X")
		(theorem F pub sxb_glEq ((E X Y class)) #"X = Y -> sxb_gl E X = sxb_gl E Y" 'sxb_spEq)
		(theorem F sxb_gEAt ((E X class)) #"ws_isSet X -> sxb_ap (sxb_gE E) X = sxb_sg (sxb_ap E X)"
			(with-dummies (x) '(sylc (sxb_apFn (Lsyl sxb_sgEq (sylc sxb_apEq (La1i mEqId) Lid))) Lid (La1i sxb_sgSet))))
		(theorem F sxb_gEs ((E T class) (bound a set)) #"a ec. T -> ws_isSet (sxb_ap (sxb_gE E) a)"
			'(La1i (ax_mp sxb_sgSet (ax_mp (ax_mp (ax_mp ws_setSet sxb_gEAt) Teqcom) sxb_setEq))))
		(theorem F pub sxb_glNil ((E class)) #"sxb_gl E sx_nil = cz" '(ax_mp ir_czIsSet (ax_mp (ax_mp sym_nil_nat ws_natSet) sxb_lstNil)))
		(theorem F pub sxb_glSet ((T E X class)) #"sx_isc_IrList T X -> ws_isSet (sxb_gl E X)"
			'(!! sxb_spSet i y z b (!! sxbr_lT a c) (!! sxbr_lS a c d sxb_gEs sxb_irKs) ir_czIsSet))
		(theorem F pub sxb_glCons ((T E H L class))
			#"H e. T -> sx_isc_IrList T L -> ws_isSet (sxb_ap E H) -> sxb_gl E (sx_pair H L) = ir_pair (sxb_ap E H) (sxb_gl E L)"
			(lets ((lc '(!! sxb_lstCons i y z b a c d sxb_gEs sxb_irKs ir_czIsSet)))
				`(exp (exp (mEqTrd (Lmpd anlr (Lmpd anll (Lmpd (La1i sym_pair_ne_nil) (Lmpd (La1i (ax_mp sym_pair_nat ws_natSet)) (La1i ,lc)))))
					(mEqTrd (sylc sxb_irKAt (Lsyl (!! sxb_apSet1T a sxb_gEs) anll) (Lsyl sxb_glSet anlr))
						,(p '(mEqTrd (Lsyl sxb_gEAt (Lsyl sx_elSet anll)) (Lsyl sxb_sgT anr)) refl)))))))
		# `Val c`: a word to its numeral, a code value by `G`, a handle to its index
		(def F sxb_val ((G X class)) class
			#"ws_if (sx_head X = sym_wordV) (natv (sx_arg1 X)) (ws_if (sx_head X = sym_codeV) (sxb_ap G (sx_arg1 X)) (sxb_idx (sx_arg1 X)))")
		(def F sxb_valG ((G class) (dummy x set)) class #"sxb_fn x (sxb_val G x)")
		(def F sxb_vl ((G X class)) class #"sxb_gl (sxb_valG G) X")
		(define a1 (sxc-arg 1 refl))
		(define val-clauses `((wordV . ,refl) (codeV . ,refl)))
		(theorem F pub sxb_valWord ((G N class)) #"sxb_val G (sx_wordV N) = natv N"
			`(ax_mp ir_czIsSet ,(sxc-case refl 'wordV `((wordV . (Lsyl natvEq ,a1))) refl)))
		(theorem F pub sxb_valCode ((G C class)) #"sxb_val G (sx_codeV C) = sxb_ap G C"
			`(ax_mp ir_czIsSet ,(sxc-case refl 'codeV `((wordV . ,refl) (codeV . (sylc sxb_apEq ,refl ,a1))) refl)))
		(theorem F pub sxb_valHandle ((G I class)) #"sxb_val G (sx_handleV I) = sxb_idx I"
			`(ax_mp ir_czIsSet ,(sxc-case refl 'handleV val-clauses `(Lsyl sxb_spEq ,a1))))
		# `Tab c`, `Old c`, `Heap` (the octets as their index graph), `Data c`: right-nested `ir_pair`
		(def F sxb_tab ((G X class)) class #"ir_pair (sxb_idx (sx_arg1 X)) (ir_pair (sxb_ty (sx_arg2 X)) (sxb_vl G (sx_arg3 X)))")
		(def F sxb_tabG ((G class) (dummy x set)) class #"sxb_fn x (sxb_tab G x)")
		(def F sxb_old ((G X class)) class #"ir_pair (natv (sx_arg1 X)) (ir_pair (sxb_vl G (sx_arg2 X)) (sxb_gl (sxb_tabG G) (sx_arg3 X)))")
		(def F sxb_heap ((X class)) class
			#"ir_pair (sxb_idx (sx_arg1 X)) (ir_pair (natv (sx_arg2 X)) (ir_pair (natv (sx_arg3 X)) (sxb_ix (sxb_natl (sx_arg4 X)))))")
		(def F sxb_heapG ((dummy x set)) class #"sxb_fn x (sxb_heap x)")
		(def F sxb_data ((G X class)) class #"ir_pair (sxb_old G (sx_arg1 X)) (sxb_gl sxb_heapG (sx_arg2 X))")
		(define a2 (sxc-arg 2 refl))
		(define a3 (sxc-arg 3 refl))
		(define a4 (sxc-arg 4 refl))
		(theorem F pub sxb_tabTab ((G I E C class)) #"sxb_tab G (sx_tab I E C) = ir_pair (sxb_idx I) (ir_pair (sxb_ty E) (sxb_vl G C))"
			`(ax_mp ir_czIsSet ,(p `(Lsyl sxb_spEq ,a1) (p `(Lsyl sxb_trEq ,a2) `(Lsyl sxb_spEq ,a3)))))
		(theorem F pub sxb_oldOld ((G K P B class))
			#"sxb_old G (sx_old K P B) = ir_pair (natv K) (ir_pair (sxb_vl G P) (sxb_gl (sxb_tabG G) B))"
			`(ax_mp ir_czIsSet ,(p `(Lsyl natvEq ,a1) (p `(Lsyl sxb_spEq ,a2) `(Lsyl sxb_spEq ,a3)))))
		(theorem F sxb_oldCg ((G X Y class)) #"X = Y -> sxb_old G X = sxb_old G Y"
			(p `(Lsyl natvEq ,(aq 1 'Lid)) (p `(Lsyl sxb_spEq ,(aq 2 'Lid)) `(Lsyl sxb_spEq ,(aq 3 'Lid)))))
		(theorem F sxb_ixCg ((L M class)) #"L = M -> sxb_ix L = sxb_ix M" '(!! wrCode_relCong i b (Lsyl sxb_nthEq Lid)))
		(theorem F pub sxb_heapHeap ((H N X B class))
			#"sxb_heap (sx_heap H N X B) = ir_pair (sxb_idx H) (ir_pair (natv N) (ir_pair (natv X) (sxb_ix (sxb_natl B))))"
			`(ax_mp ir_czIsSet ,(p `(Lsyl sxb_spEq ,a1) (p `(Lsyl natvEq ,a2) (p `(Lsyl natvEq ,a3) `(Lsyl sxb_ixCg (Lsyl sxb_spEq ,a4)))))))
		(theorem F pub sxb_dataData ((G O H class)) #"sxb_data G (sx_data O H) = ir_pair (sxb_old G O) (sxb_gl sxb_heapG H)"
			`(ax_mp ir_czIsSet ,(p `(Lsyl sxb_oldCg ,a1) `(Lsyl sxb_spEq ,a2))))
		# the arguments' typings of a typed node, by the type's induction: `ind` the induction, `set` the sethood of the
		# node at sets, `vs` its bound variables, `paths` the hypotheses of the induction step
		(define (inv ind set vs paths)
			(lets ((js (if (= (length paths) 2) '(1 2) '(1 2 3)))
					(cg (rnest 'aneqd (map (λ (j) `(Lsyl sx_indCong ,(aq j 'Lid))) js)))
					(q (rnest 'iand (map (λ (j) `(mpbird (Lsyl sx_indCong ,(sxc-arg j refl)) ,(list-ref paths (- j 1)))) js)))
					(body (fold (λ (acc _) `(exp ,acc)) `(sylc (!! sx_abI x v ,cg) (La1i ,set) ,q) (cdr paths))))
				`(Lsyl (!! sx_abE x v ,cg) (!! ,ind ,@vs ,body))))
		(define ss '(ax_mp ws_setSet (ax_mp ws_setSet (ax_mp ws_setSet sx_old_set))))
		(theorem F pub sxb_oldInv ((T X class))
			#"sx_isc_Old T X -> sx_isNat (sx_arg1 X) /\ (sx_isc_IrList (sxt_c_Val T) (sx_arg2 X) /\ sx_isc_IrList (sxt_c_Tab T) (sx_arg3 X))"
			(inv 'sx_isc_OldInd ss '(a b c) '(anll anlr anr)))
		(theorem F pub sxb_dataInv ((T X class))
			#"sx_isc_Data T X -> sx_isc_Old T (sx_arg1 X) /\ sx_isc_IrList sxt_c_Heap (sx_arg2 X)"
			(inv 'sx_isc_DataInd '(ax_mp ws_setSet (ax_mp ws_setSet sx_data_set)) '(a b) '(anl anr)))
		# `bk_fst`, `bk_snd` of a pair of sets
		(theorem F sxb_fstS ((A B class) (hA #"ir_isSet A") (hB #"ir_isSet B")) #"bk_fst (ir_pair A B) = A"
			'(!! ax_gen w @ bitr (!! mBeta aux3 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq) @ ibii
				(!! eex aux1 @ !! eex aux4 @ !! eex aux2 @ mpbid
					(Lsyl eal @ Lsyl anl @ Lsyl (ax_mp hB @ ax_mp hA ir_pairInjR) @ sylc ir_eqtr3
						(Lsyl (bi1i ir_pairOp) anlr) anll) (Lsyl (bi2i mMember) anr))
				(Lmpd (La1i (ax_mp hB @ ax_mp hA ir_pairIsSet)) @ eximd @ exp @ Lmpd
					(Lsyl (ax_mp hB @ ax_mp hA ir_pairOpC) anr) @ eximd @ eximd @ exp @ iand
					(iand (Lsyl anr anl) (Lsyl anr anr))
					(Lsyl (bi1i mMember) @ mpbird (Lsyl eal @ Lsyl anll anr) (Lsyl anl anl)))))
		(theorem F sxb_sndS ((A B class) (hA #"ir_isSet A") (hB #"ir_isSet B")) #"bk_snd (ir_pair A B) = B"
			'(!! ax_gen w @ bitr (!! mBeta aux3 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq) @ ibii
				(!! eex aux1 @ !! eex aux2 @ !! eex aux4 @ mpbid
					(Lsyl eal @ Lsyl anr @ Lsyl (ax_mp hB @ ax_mp hA ir_pairInjR) @ sylc ir_eqtr3
						(Lsyl (bi1i ir_pairOp) anlr) anll) (Lsyl (bi2i mMember) anr))
				(Lmpd (La1i (ax_mp hB @ ax_mp hA ir_pairIsSet)) @ eximd @ exp @ Lmpd
					(Lsyl (ax_mp hB @ ax_mp hA ir_pairOpC) anr) @ eximd @ eximd @ exp @ iand
					(iand (Lsyl anr anl) (Lsyl anr anr))
					(Lsyl (bi1i mMember) @ mpbird (Lsyl eal @ Lsyl anlr anr) (Lsyl anl anl)))))
		(theorem F sxb_fstCg ((X Y class)) #"X = Y -> bk_fst X = bk_fst Y"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ aneq1d @ aneq1d @ Lsyl Teqeq2 Lid))
		(theorem F sxb_sndCg ((X Y class)) #"X = Y -> bk_snd X = bk_snd Y"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ aneq1d @ aneq1d @ Lsyl Teqeq2 Lid))
		(theorem F sxb_fstPr ((A B class)) #"ir_isSet A -> ir_isSet B -> bk_fst (ir_pair A B) = A"
			'(exp @ !! ir_use a anl @ !! ir_use b (Lsyl anr anl) @ mEqTrd
				(Lsyl sxb_fstCg (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anr anl)) (Lsyl ir_eqcom anr)))
				(mEqTrd (La1i (sxb_fstS ir_setIsSet ir_setIsSet)) (Lsyl anr anl))))
		(theorem F sxb_sndPr ((A B class)) #"ir_isSet A -> ir_isSet B -> bk_snd (ir_pair A B) = B"
			'(exp @ !! ir_use a anl @ !! ir_use b (Lsyl anr anl) @ mEqTrd
				(Lsyl sxb_sndCg (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anr anl)) (Lsyl ir_eqcom anr)))
				(mEqTrd (La1i (sxb_sndS ir_setIsSet ir_setIsSet)) anr)))
		# the accessors, in the context of the typing
		(define o1 '(Lsyl ws_natSet (Lsyl natvNat (Lsyl anl sxb_oldInv))))
		(define o2 '(Lsyl sxb_glSet (Lsyl anl (Lsyl anr sxb_oldInv))))
		(define o3 '(Lsyl sxb_glSet (Lsyl anr (Lsyl anr sxb_oldInv))))
		(define o23 (ps o2 o3))
		(theorem F pub sxb_oldSet ((T G X class)) #"sx_isc_Old T X -> ws_isSet (sxb_old G X)" (ps o1 o23))
		(theorem F pub sxc_bk_dk ((T G X class)) #"sx_isc_Old T X -> natv (c_bk_dk X) = bk_dk (sxb_old G X)"
			(sym `(sylc sxb_fstPr ,o1 ,o23)))
		(theorem F pub sxc_bk_dp ((T G X class)) #"sx_isc_Old T X -> sxb_vl G (c_bk_dp X) = bk_dp (sxb_old G X)"
			(sym `(mEqTrd (Lsyl sxb_fstCg (sylc sxb_sndPr ,o1 ,o23)) (sylc sxb_fstPr ,o2 ,o3))))
		(theorem F pub sxc_bk_dt ((T G X class)) #"sx_isc_Old T X -> sxb_gl (sxb_tabG G) (c_bk_dt X) = bk_dt (sxb_old G X)"
			(sym `(mEqTrd (Lsyl sxb_sndCg (sylc sxb_sndPr ,o1 ,o23)) (sylc sxb_sndPr ,o2 ,o3))))
		(define d1 '(Lsyl sxb_oldSet (Lsyl anl sxb_dataInv)))
		(define d2 '(Lsyl sxb_glSet (Lsyl anr sxb_dataInv)))
		(theorem F pub sxc_p4_old ((T G X class)) #"sx_isc_Data T X -> sxb_old G (c_p4_old X) = p4_old (sxb_data G X)"
			(sym `(sylc sxb_fstPr ,d1 ,d2)))
		(theorem F pub sxc_p4_heaps ((T G X class)) #"sx_isc_Data T X -> sxb_gl sxb_heapG (c_p4_heaps X) = p4_heaps (sxb_data G X)"
			(sym `(sylc sxb_sndPr ,d1 ,d2)))))
