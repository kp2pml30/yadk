# The premises of `arith`'s bridges discharged by the other waves' lemmas and `idx`, `len`, `heap`, `prefix`: for any
# code values but the tables' lengths, at E's code values (`cc/tab`) all
(define-library (SX bridge cc hyp)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(prefix (only (SX bridge cc prefix) F) SX/bridge/cc/prefix:)
		(prefix (only (SX bridge nat pow) F) SX/bridge/nat/pow:)
		(prefix (only (SX bridge cc slotof) F) SX/bridge/cc/slotof:)
		(prefix (only (SX bridge cc tab) F) SX/bridge/cc/tab:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/hyp"))
		(import-unit F SX/bridge/cc/prefix:F)
		(import-unit F SX/bridge/nat/pow:F)
		(import-unit F SX/bridge/cc/slotof:F)
		(import-unit F SX/bridge/cc/tab:F)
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
