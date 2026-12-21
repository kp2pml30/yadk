# The element premises of a table list's length (`sxc_hLenP` at `sxb_tabG G`, `sxt_c_Tab T`)
(define-library (bootstrap sx-compiler bridge tab)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler bridge data) F) bootstrap/sx-compiler/bridge/data:)
		(prefix (only (bootstrap sx-compiler export fe tmpl) F) bootstrap/sx-compiler/export/fe/tmpl:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/tab"))
		(import-unit F bootstrap/sx-compiler/bridge/data:F)
		(import-unit F bootstrap/sx-compiler/export/fe/tmpl:F)
		(define (inv p) `(Lsyl ,p sx_isc_TabInv))
		(define tab-set
			`(sylc ir_pairIsSet (Lsyl sxb_idxSet ,(inv '(Lsyl anl anr)))
				(sylc ir_pairIsSet (Lsyl sxb_tySet ,(inv '(Lsyl anl (Lsyl anl (Lsyl anr anr)))))
					(Lsyl sxb_glSet ,(inv '(Lsyl anr (Lsyl anr anr)))))))
		(define tab-cong
			'(sylc ir_pairEq (Lsyl sxb_idxEq (Lsyl sxx_arg1Eq Lid))
				(sylc ir_pairEq (Lsyl sxb_trEq (Lsyl sxx_arg2Eq Lid)) (Lsyl sxb_glEq (Lsyl sxx_arg3Eq Lid)))))
		(theorem F pub sxc_tabSet ((G T X class)) #"sx_isc_Tab T X -> ws_isSet (sxb_ap (sxb_tabG G) X)"
			(with-dummies (x) `(sylc sxb_setEq (Lsyl Teqcom (sylc (sxb_apFn ,tab-cong) sx_indSet ,tab-set)) ,tab-set)))
		(theorem F pub sxc_tabEl ((G T class) (a set)) #"a ec. sxt_c_Tab T -> ws_isSet (sxb_ap (sxb_tabG G) a)"
			'(Lsyl sxc_tabSet (Lsyl sx_isc_Tab_elE sx_elOf)))
		(theorem F pub sxc_tabAll ((T class) (a set)) #"sxx_allSized T -> a ec. sxt_c_Tab T -> sx_sized a"
			'(exp @ Lmpd (Lsyl sx_isc_Tab_elE (Lsyl sx_elOf anr)) @ Lmpd anl (La1i sx_isc_TabSized)))
		(theorem F pub sxc_tabCvAll ((a set)) #"a ec. sxt_c_Tab sxt_c_CodeVal -> sx_sized a"
			'(ax_mp sxt_c_CodeValSized sxc_tabAll))))
