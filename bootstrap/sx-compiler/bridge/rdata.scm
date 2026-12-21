# The data of an invocation `c_r34_data` against R3.1.3's `r34_data`: its tables, then the one heap
(define-library (bootstrap sx-compiler bridge rdata)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler bridge top) F) bootstrap/sx-compiler/bridge/top:)
		(prefix (only (bootstrap sx-compiler bridge mem) F) bootstrap/sx-compiler/bridge/mem:)
		(prefix (only (bootstrap sx-compiler bridge tabs) F) bootstrap/sx-compiler/bridge/tabs:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/rdata"))
		(import-unit F bootstrap/sx-compiler/bridge/top:F)
		(import-unit F bootstrap/sx-compiler/bridge/mem:F)
		(import-unit F bootstrap/sx-compiler/bridge/tabs:F)
		(define (sym h) `(Lsyl Teqcom ,h))
		(define (app thm . hs) (fold (λ (acc h) `(Lmpd ,h ,acc)) `(La1i ,thm) hs))
		(define a1 '(Lsyl ws_fstEq (Lsyl sx_argsEq Lid)))
		(define a2 '(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq Lid))))
		(define a3 '(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl sx_argsEq Lid)))))
		(define a4 '(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl sx_argsEq Lid))))))
		(theorem F sxc_heapCg ((X Y class)) #"X = Y -> sxb_heap X = sxb_heap Y"
			`(sylc ir_pairEq (Lsyl sxb_idxEq ,a1)
				(sylc ir_pairEq (Lsyl natvEq ,a2) (sylc ir_pairEq (Lsyl natvEq ,a3) (Lsyl sxb_ixEq (Lsyl sxb_spEq ,a4))))))
		(theorem F pub sxc_heapGAt ((X class)) #"sx_isc_Heap X -> sxb_ap sxb_heapG X = sxb_heap X"
			(with-dummies (y) '(sylc (sxb_apFn sxc_heapCg) sx_indSet sxb_heapSet)))
		(theorem F sxc_oldCg ((G X Y class)) #"X = Y -> sxb_old G X = sxb_old G Y"
			`(sylc ir_pairEq (Lsyl natvEq ,a1) (sylc ir_pairEq (Lsyl sxb_spEq ,a2) (Lsyl sxb_spEq ,a3))))
		(theorem F sxc_dataCg ((G X Y class)) #"X = Y -> sxb_data G X = sxb_data G Y"
			`(sylc ir_pairEq (Lsyl sxc_oldCg ,a1) (Lsyl sxb_spEq ,a2)))
		(theorem F pub sxc_dataSet ((T G X class)) #"sx_isc_Data T X -> ws_isSet (sxb_data G X)"
			'(sylc ir_pairIsSet (Lsyl sxb_oldSet (Lsyl anl sxb_dataInv)) (Lsyl sxb_glSet (Lsyl anr sxb_dataInv))))
		(def F sxc_ddG ((dummy x set)) class #"sxb_fn x (sxb_data (sxb_cvG sxb_codeG) x)")
		(theorem F pub sxc_ddGAt ((X class)) #"sx_isc_Data sxt_c_CodeVal X -> sxb_ap sxc_ddG X = sxb_data (sxb_cvG sxb_codeG) X"
			(with-dummies (y) '(sylc (sxb_apFn sxc_dataCg) sx_indSet sxc_dataSet)))
		(theorem F pub sxc_r34_data ((M A B K class))
			#"sx_isc_Module M -> sx_isc_Seq sxt_Nat A -> sx_isNat B -> sx_isNat K -> sxb_data (sxb_cvG sxb_codeG) (c_r34_data M A B K) = r34_data (sxb_mod M) (sxb_nats A) (natv B) (natv K)"
			(lets ((hK 'anr) (hB '(Lsyl anr anl)) (hA '(Lsyl anr (Lsyl anl anl))) (hM '(Lsyl anl (Lsyl anl anl)))
					(hpTy (app 'sx_isc_Heap_heap '(La1i c_fe_hMTy) `(Lsyl c_fe_hzTy ,hM) '(La1i c_r34_hmaxTy) `(Lsyl c_r34_memTy ,hM)))
					(at `(Lsyl sxc_heapGAt ,hpTy))
					(apSet `(sylc sxb_setEq ,(sym at) (Lsyl sxb_heapSet ,hpTy)))
					(gl `(mEqTrd ,(app 'sxb_glCons `(Lsyl sx_isc_Heap_el ,hpTy) '(La1i sx_isc_IrList_nil) apSet)
						(sylc ir_pairEq (mEqTrd ,at (Lsyl sxc_r34_heap ,hM)) (La1i sxb_glNil)))))
				`(exp (exp (exp (mEqTrd (La1i sxb_dataData) (sylc ir_pairEq ,(app 'sxc_r34_tabs hM hA hB hK) ,gl)))))))))
