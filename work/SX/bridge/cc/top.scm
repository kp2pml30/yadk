# Bridges of the traversal (`R3.1.3/top/defs`) in the graph form of the main theorem's premises (`SX/top/from`)
(define-library (SX bridge cc top)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX bridge cc walk) F) SX/bridge/cc/walk:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/top"))
		(import-unit F SX/bridge/cc/walk:F)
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
		# the sethood premises of the term and data bridges at the code value decoder, and of the heap decoder
		(theorem F pub sxc_cvGSet ((T K class) (bound g set)) #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)"
			'(La1i sxw_cvSet))
		(theorem F pub sxb_heapSet ((X class)) #"sx_isc_Heap X -> ws_isSet (sxb_heap X)"
			(lets ((inv (λ (p) `(Lsyl ,p sx_isc_HeapInv))) (hL (inv '(Lsyl anr (Lsyl anr anr)))))
				`(sylc ir_pairIsSet (Lsyl sxb_idxSet ,(inv '(Lsyl anl anr)))
					(sylc ir_pairIsSet ,(natset (inv '(Lsyl anl (Lsyl anr anr))))
						(sylc sxb_setEq (Lsyl (!! sxb_bytesIx i y z b a c d x l w v k) ,hL)
							(Lsyl (!! sxb_bytesSet i y z b a c d x l w v sxb_natTE) ,hL))))))))
