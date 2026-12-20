# Heaps are sized (the export's `sx_isc_HeapSized`), the `hS` premise of `len`'s `sxc_hLenP` at `sxt_c_Heap`
(define-library (SX bridge cc heap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX bridge cc idx) F) SX/bridge/cc/idx:)
		(prefix (only (SX bridge cc len) F) SX/bridge/cc/len:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/heap"))
		(import-unit F SX/bridge/cc/idx:F)
		(import-unit F SX/bridge/cc/len:F)
		(theorem F pub sxc_heapAll ((a set)) #"a ec. sxt_c_Heap -> sx_sized a"
			'(Lsyl sx_isc_HeapSized (Lsyl sx_isc_Heap_elE sx_elOf)))))
