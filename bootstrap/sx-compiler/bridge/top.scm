# Bridges of the traversal (`e2e/defs`) in the graph form of the main theorem's premises (`bootstrap/sx-compiler/top/from`)
(define-library (bootstrap sx-compiler bridge top)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(prefix (only (bootstrap sx-compiler bridge walk) F) bootstrap/sx-compiler/bridge/walk:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/top"))
		(import-unit F bootstrap/sx-compiler/bridge/walk:F)
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define sets '(La1i ws_setSet))
		(define (natset h) `(Lsyl ws_natSet (Lsyl natvNat ,h)))
		(define st-at '(bi1i (!! mBeta x (Lsyl sx_indCong (bi2i mSetEq)))))
		(theorem F sxc_bkFstEq ((A B class)) #"A = B -> bk_fst A = bk_fst B"
			'(!! mAbsCond aux1 @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq1d @ aneq1d Teqeq2))
		(define a1 '(Lsyl ws_fstEq (Lsyl sx_argsEq Lid)))
		(define a2 '(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq Lid))))
		(define a3 '(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl sx_argsEq Lid)))))
		(theorem F sxc_stCg ((K X Y class)) #"X = Y -> sxb_st K X = sxb_st K Y"
			`(sylc ir_pairEq (Lsyl sxb_glEq ,a1) (sylc ir_pairEq (Lsyl sxb_glEq ,a2) (Lsyl natvEq ,a3))))
		(theorem F pub sxb_stSet ((K U class)) #"sx_isc_State U -> ws_isSet (sxb_st K U)"
			`(sylc ir_pairIsSet (Lsyl sxb_glSet c_r34_BTy)
				(sylc ir_pairIsSet (Lsyl sxb_glSet c_r34_WTy) ,(natset 'c_r34_ITy))))
		# the graphs of the state decoder, of `r34-B`, of the block-list decoder
		(def F sxc_stG ((dummy y set)) class #"sxb_fn y (sxb_st sxb_codeG y)")
		(def F sxc_bfG ((dummy y set)) class #"sxb_fn y (c_r34_B y)")
		(def F sxc_lbG ((dummy y set)) class #"sxb_fn y (sxb_gl (sxb_blkG sxb_codeG) y)")
		(theorem F pub sxc_stGAt ((U class)) #"sx_isc_State U -> sxb_ap sxc_stG U = sxb_st sxb_codeG U"
			(with-dummies (y) '(sylc (sxb_apFn sxc_stCg) sx_indSet sxb_stSet)))
		(theorem F pub sxc_bfGAt ((U class)) #"sx_isc_State U -> sxb_ap sxc_bfG U = c_r34_B U"
			(with-dummies (y) '(sylc (sxb_apFn c_r34_BEq) sx_indSet (Lsyl sx_indSet c_r34_BTy))))
		(theorem F pub sxc_lbGAt ((T X class)) #"sx_isc_IrList T X -> sxb_ap sxc_lbG X = sxb_gl (sxb_blkG sxb_codeG) X"
			(with-dummies (y) '(sylc (sxb_apFn sxb_glEq) sx_indSet sxb_glSet)))
		(theorem F pub sxc_r34_BG ((bound u set))
			#"A. u (u ec. sxt_c_State -> sxb_ap sxc_lbG (sxb_ap sxc_bfG u) = r34_B (sxb_ap sxc_stG u))"
			(lets ((hS st-at) (bT `(Lsyl c_r34_BTy ,hS)))
				`(ax_gen (mEqTrd (sylc sxb_apEq ,refl (Lsyl sxc_bfGAt ,hS))
					(mEqTrd (Lsyl sxc_lbGAt ,bT)
						(mEqTrd (Lsyl sxc_r34_B ,hS) ,(sym `(Lsyl sxc_bkFstEq (Lsyl sxc_stGAt ,hS)))))))))
		# the block-list decoder at `r34-blocks`' cons of the entry block
		(theorem F pub sxc_lbCons ((M V class))
			#"sx_isc_Module M -> sx_isc_State V -> sxb_ap sxc_lbG (sx_pair (c_r34_entry M) (sxb_ap sxc_bfG V)) = ir_pair (sxb_ap (sxb_blkG sxb_codeG) (c_r34_entry M)) (sxb_ap sxc_lbG (sxb_ap sxc_bfG V))"
			(lets ((bfE '(Lsyl sxc_bfGAt anr)) (bT '(Lsyl c_r34_BTy anr))
					(eT '(Lsyl c_r34_entryTy anl)) (eE `(Lsyl sx_isc_Block_el ,eT))
					(blkS `(Lsyl sxb_blkSet ,eT))
					(apS `(sylc sxb_setEq ,(sym `(sylc sxb_blkGAt (Lsyl sx_indSet ,eT) ,blkS)) ,blkS))
					(tl `(mEqTrd (sylc sxb_apEq ,refl ,bfE) (Lsyl sxc_lbGAt ,bT))))
				`(exp (mEqTrd (sylc sxb_apEq ,refl (sylc sx_pair_eq ,refl ,bfE))
					(mEqTrd (Lsyl sxc_lbGAt (sylc sx_isc_IrList_pair ,eE ,bT))
						(mEqTrd (Lmpd ,apS (Lmpd ,bT (Lmpd ,eE (La1i sxb_glCons))))
							(sylc ir_pairEq ,refl ,(sym tl))))))))
		(theorem F pub sxc_lbConsE ((M V class))
			#"sx_isc_Module M -> sx_isc_State V -> sxb_ap (sxb_blkG sxb_codeG) (c_r34_entry M) = r34_entry (sxb_mod M) -> sxb_ap sxc_lbG (sx_pair (c_r34_entry M) (sxb_ap sxc_bfG V)) = ir_pair (r34_entry (sxb_mod M)) (sxb_ap sxc_lbG (sxb_ap sxc_bfG V))"
			'(exp (exp (mEqTrd (sylc sxc_lbCons (Lsyl anl anl) (Lsyl anr anl)) (sylc ir_pairEq anr (La1i mEqId))))))
		# the sethood premises of the term and data bridges at the code value decoder, and of the heap decoder
		(theorem F pub sxc_cvGSet ((T K class) (bound g set)) #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)"
			'(La1i sxw_cvSet))
		(theorem F pub sxb_heapSet ((X class)) #"sx_isc_Heap X -> ws_isSet (sxb_heap X)"
			(lets ((inv (λ (p) `(Lsyl ,p sx_isc_HeapInv))) (hL (inv '(Lsyl anr (Lsyl anr (Lsyl anr anr))))))
				`(sylc ir_pairIsSet (Lsyl sxb_idxSet ,(inv '(Lsyl anl anr)))
					(sylc ir_pairIsSet ,(natset (inv '(Lsyl anl (Lsyl anr anr))))
						(sylc ir_pairIsSet ,(natset (inv '(Lsyl anl (Lsyl anr (Lsyl anr anr)))))
							(sylc sxb_setEq (Lsyl (!! sxb_bytesIx i y z b a c d x l w v k) ,hL)
								(Lsyl (!! sxb_bytesSet i y z b a c d x l w v sxb_natTE) ,hL)))))))
		# `r34-done` in the graph form of `sxtop_hDn`
		(def F sxc_dnG ((M class) (dummy y set)) class #"sxb_fn y (c_r34_done M y)")
		(theorem F sxc_dnGAt ((M U class)) #"sx_isc_Module M -> sx_isc_State U -> sxb_ap (sxc_dnG M) U = c_r34_done M U"
			(with-dummies (y)
				'(exp (sylc (sxb_apFn (sylc c_r34_doneEq (La1i mEqId) Lid)) (Lsyl sx_indSet anr)
					(sylc c_r34_doneSet (Lsyl sx_indSet anl) (Lsyl sx_indSet anr))))))
		(define neFT '(mt Teqcom sxa_neTF))
		(theorem F sxc_ifFT ((q wff)) #"ws_if q sx_False sx_True = sx_True <-> ~ q"
			`(cases (binthd (mtbird (Lsyl Teqeq1 ws_ifT) (La1i ,neFT)) notnot1) (bithd ws_ifF Lid)))
		(theorem F sxc_ifTT ((p q wff)) #"ws_if p (ws_if q sx_False sx_True) sx_False = sx_True <-> p /\ ~ q"
			`(cases (bitrd (Lsyl Teqeq1 ws_ifT) (bitrd (La1i sxc_ifFT) (bicomd bian1)))
				(binthd (mtbird (Lsyl Teqeq1 ws_ifF) (La1i ,neFT)) (ax_mp anl con3))))
		(theorem F sxc_boolHd ((X class)) #"sx_isBool X -> (sx_head X = sym_True <-> X = sx_True)"
			(lets ((hd '(mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))))
				`(Lmpd sx_isBoolInv (eord (exp (bithd ,hd anr))
					(exp (binthd (mtbird (Lsyl Teqeq1 ,hd) (La1i ,(sx-sym-ne 'False 'True))) (mtbird (Lsyl Teqeq1 anr) (La1i ,neFT))))))))
		(theorem F sxc_ltCgL ((A B C class)) #"A = C -> (paLT A B <-> paLT C B)"
			'(!! exeqd d (aneq2d (Lsyl Teqeq1 (sylc pAddEq (Lsyl Tsuceq Lid) (La1i mEqId))))))
		# an empty decoded code list is an empty SX one
		(define gl-cg '(bieqd (Lsyl Teqeq1 (Lsyl sx_headEq Lid)) (Lsyl Teqeq1 (Lsyl sxb_glEq Lid))))
		(theorem F sxc_glNil ((X class)) #"sx_isc_IrList sxt_c_Code X -> (sx_head X = sym_nil <-> sxb_gl sxb_codeG X = cz)"
			(lets ((ab `(!! sx_abI x v ,gl-cg))
					(aT '(Lsyl sx_elOf anll))
					(aC `(Lsyl sx_isc_Code_elE ,aT))
					(apS `(sylc sxb_setEq ,(sym `(Lsyl sxb_codeGAt ,aC)) (Lsyl sxb_codeSet (Lsyl anl ,aC))))
					(gc `(Lmpd ,apS (sylc sxb_glCons ,aT anlr))))
				`(Lsyl (!! sx_abE x v ,gl-cg) (!! sx_isc_IrListInd a b
					(ax_mp (ax_mp sxb_glNil (ax_mp sx_headNode bith)) (ax_mp sx_nil_set ,ab))
					(exp @ exp @ sylc ,ab (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_pair_set)))
						(binthd (mtbird (La1i (ax_mp sx_headNode Teqeq1)) (La1i ,(sx-sym-ne 'pair 'nil)))
							(mtbird (Lsyl Teqeq1 ,gc) (Lsyl ir_pairNeCz ,apS))))))))
		(define fun-sz '(!! sxc_funSz a x b c d e f g v p q r s t u w y))
		(define fun-sz2 '(!! sxc_funSz a m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16))
		(theorem F pub sxc_r34_doneG ((M class) (bound u set))
			#"sx_isc_Module M -> A. u (u ec. sxt_c_State -> (sxb_ap (sxc_dnG M) u = sx_True <-> r34_done (sxb_mod M) (sxb_ap sxc_stG u)))"
			(lets ((hM 'anl) (hS `(Lsyl ,st-at anr))
					(stE `(Lsyl sxc_stGAt ,hS))
					(WE `(mEqTrd (Lsyl sxb_fstCg (Lsyl sxb_sndCg ,stE)) ,(sym `(Lsyl sxc_r34_W ,hS))))
					(IE `(mEqTrd (Lsyl sxb_sndCg (Lsyl sxb_sndCg ,stE)) ,(sym `(Lsyl sxc_r34_I ,hS))))
					(fT `(Lsyl c_mod_funcsTy ,hM))
					(LE `(mEqTrd (Lsyl (!! sxc_seq_len a (!! sxb_funEs a) ,fun-sz) ,fT) (Lsyl ws_lenEq (Lsyl sxc_mod_funcs ,hM))))
					(LT `(Lsyl anl (Lsyl (!! sxbr_lenS i y z b a c d p q v x e f g w (!! sxb_funEs a) ,fun-sz2) ,fT)))
					(IT `(Lsyl c_r34_ITy ,hS))
					(PW `(bitr4d (Lsyl sxc_glNil (Lsyl c_r34_WTy ,hS)) (Lsyl Teqeq1 ,WE)))
					(QL `(bitrd (Lsyl sxc_boolHd (sylc nat_ltTy ,IT ,LT))
						(bitrd (sylc sxa_ltV ,IT ,LT) (bitrd (Lsyl sxc_ltCgL ,(sym IE)) (Lsyl ordLtCongR ,LE))))))
				`(!! iald u (exp (bitrd (Lsyl Teqeq1 (sylc sxc_dnGAt ,hM ,hS))
					(bitrd (La1i sxc_ifTT) (aneqd ,PW (noteqd ,QL))))))))))
