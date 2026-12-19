# Heaps are sized (C's `rec-sized` on the rule of `Heap`), the `hS` premise of `len`'s `sxc_hLenP` at `sxt_c_Heap`
(define-library (SX bridge cc heap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (SX rec sized) rec-sized)
		(prefix (only (SX bridge cc idx) F) SX/bridge/cc/idx:)
		(prefix (only (SX bridge cc len) F) SX/bridge/cc/len:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/heap"))
		(import-unit F SX/bridge/cc/idx:F)
		(import-unit F SX/bridge/cc/len:F)
		(theorem F sxc_natAll ((bound x set)) #"A. x (x ec. sxt_Nat -> sx_sized x)"
			'(!! ax_gen x (Lsyl sx_natSized (Lsyl sx_isNat_elE sx_elOf))))
		# the known facts of `rec-sized` take no bound variables
		(theorem F sxc_natsSized ((X class)) #"sx_isList sxt_Nat X -> sx_sized X"
			(with-dummies (i1 y1 z1 w1 v1 x1 a1 b1) '(ax_mp sxc_natAll rec_sizedList)))
		(theorem F sxc_idxSz ((X class)) #"sx_isc_Idx X -> sx_sized X" (with-dummies (w1 v1 a1) 'sxc_idxSized))
		(theorem F sxc_heapAt ((i y set) (bound a b c set))
			#"iterEdge i y sxr_c_Heap <-> E. a E. b E. c (sx_isc_Idx a /\ (sx_isNat b /\ (sx_isList sxt_Nat c /\ y = sx_heap a b c)))"
			'(!! relationAt p q @ exp @ !! exeqd a @ !! exeqd b @ !! exeqd c @ aneq2d @ aneq2d @ aneq2d
				(Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)))
		(generate F (λ (env m) (rec-sized env 'sxc_heapSized 'sxc_heapAt
			'((sx_isc_Idx . sxc_idxSz) (sx_isNat . sx_natSized) (sx_isList . sxc_natsSized)))))
		(theorem F pub sxc_heapAll ((a set)) #"a ec. sxt_c_Heap -> sx_sized a"
			(with-dummies (i1 y1 z1 w1 v1 x1 a1 b1 c1) '(Lsyl sxc_heapSized (Lsyl sx_isc_Heap_elE sx_elOf))))))
