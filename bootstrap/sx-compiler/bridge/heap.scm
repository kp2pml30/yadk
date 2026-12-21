# Heaps are sized (the export's `sx_isc_HeapSized`), the `hS` premise of `len`'s `sxc_hLenP` at `sxt_c_Heap`
(define-library (bootstrap sx-compiler bridge heap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler bridge idx) F) bootstrap/sx-compiler/bridge/idx:)
		(prefix (only (bootstrap sx-compiler bridge len) F) bootstrap/sx-compiler/bridge/len:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/heap"))
		(import-unit F bootstrap/sx-compiler/bridge/idx:F)
		(import-unit F bootstrap/sx-compiler/bridge/len:F)
		(theorem F pub sxc_heapAll ((a set)) #"a ec. sxt_c_Heap -> sx_sized a"
			'(Lsyl sx_isc_HeapSized (Lsyl sx_isc_Heap_elE sx_elOf)))))
