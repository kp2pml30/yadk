# The premises of `arith`'s bridges discharged by the other waves' lemmas and `idx`, `len`, `heap`, `prefix`: for any
# code values but the tables' lengths, at E's code values (`bridge/tab`) all
(define-library (bootstrap sx-compiler bridge hyp)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(prefix (only (bootstrap sx-compiler bridge prefix) F) bootstrap/sx-compiler/bridge/prefix:)
		(prefix (only (bootstrap sx-compiler decode nat pow) F) bootstrap/sx-compiler/decode/nat/pow:)
		(prefix (only (bootstrap sx-compiler bridge slotof) F) bootstrap/sx-compiler/bridge/slotof:)
		(prefix (only (bootstrap sx-compiler bridge tab) F) bootstrap/sx-compiler/bridge/tab:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/hyp"))
		(import-unit F bootstrap/sx-compiler/bridge/prefix:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/pow:F)
		(import-unit F bootstrap/sx-compiler/bridge/slotof:F)
		(import-unit F bootstrap/sx-compiler/bridge/tab:F)
		(theorem F pub sxc_hPow2P () #"sxc_hPow2" (with-dummies (x1) '(ax_gen sxa_a64Pow2V)))
		(theorem F pub sxc_hSlotP () #"sxc_hSlot" (with-dummies (x1 x2) '(ax_gen (ax_gen (Lsyl (imim2i Teqcom) sxbs_slotOfN)))))
		(theorem F sxc_heapEl ((a set)) #"a ec. sxt_c_Heap -> ws_isSet (sxb_ap sxb_heapG a)"
			'(Lsyl anl (Lsyl sxc_heapD (Lsyl sx_isc_Heap_elE sx_elOf))))
		(theorem F pub sxc_hHeapsP () #"sxc_hLen sxb_heapG sxt_c_Heap"
			(with-dummies (a1 b1 w1 v1 x1) '(sxc_hLenP sxc_heapEl sxc_heapAll)))
		(theorem F pub sxc_hypP ((G T class)) #"sxc_hLen (sxb_tabG G) (sxt_c_Tab T) -> sxc_hyp G T"
			(with-dummies (x1 w1 v1 a1)
				'(iand (iand (La1i sxc_hPow2P) (iand Lid (La1i sxc_hHeapsP)))
					(La1i (iani sxc_hPreP (iani sxc_hSlotP sxc_hIdxP))))))
		(theorem F pub sxc_hTabsP ((G class)) #"sxc_hLen (sxb_tabG G) (sxt_c_Tab sxt_c_CodeVal)"
			(with-dummies (a1 b1 w1 v1 x1) '(sxc_hLenP sxc_tabEl sxc_tabCvAll)))
		(theorem F pub sxc_hypCv ((G class)) #"sxc_hyp G sxt_c_CodeVal" '(ax_mp sxc_hTabsP sxc_hypP))))
