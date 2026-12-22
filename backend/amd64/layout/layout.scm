# Transpiled once from R3.1.3/backend/layout.mm1 at 53d8059; this is the source
(define-library (backend amd64 layout layout)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64 layout packed) F) backend/amd64/layout/packed:))
	(export F)
	(begin
		(define F (unit "backend/amd64/layout/layout"))
		(import-unit F backend/amd64/layout/packed:F)
		# An operation whose result occupies de Bruijn index X here (never an entry or jump argument)
		(def F p4c_defAt ((L J M T X O class) (dummy i n set)) wff
			#"E. n (X = bk_num n /\ (paLT n (bk_en L J M T) /\ ( E. i ((word_below M i /\ bk_isOp (bk_node L J i mz)) /\ (pAdd (pAdd (bk_en L J i mz) n) u1 = bk_en L J M T /\ O = bk_node L J i mz)) \/ E. i ((word_below T i /\ bk_isOp (bk_node L J M i)) /\ (pAdd (pAdd (bk_en L J M i) n) u1 = bk_en L J M T /\ O = bk_node L J M i)))) )")
		(def F p4c_direct ((L D J M T X class) (R set) (dummy h k set)) wff
			#"word_below (p4_nh D) R /\ E. h E. k (h = p4_handle D R /\ p4c_defAt L J M T X (ir_op (ir_fMem h) cz k))")
		(def F p4c_unique ((D class) (dummy r s set)) wff
			#"A. r A. s (word_below (p4_nh D) r -> word_below (p4_nh D) s -> p4_handle D r = p4_handle D s -> r = s)")
		(def F p4c_unary ((F class)) wff #"F = ir_fShr32 \/ F = ir_fShl32 \/ F = ir_fZext8 \/ F = ir_fTrunc8")
		# Memory operations, memory effects, and those of 8 octets among both
		(def F p4c_load ((F class)) wff #"F = ir_fLoad8 \/ F = ir_fLoad64")
		(def F p4c_store ((F class)) wff #"F = ir_eStore8 \/ F = ir_eStore64")
		(def F p4c_wide ((F class)) wff #"F = ir_fLoad64 \/ F = ir_eStore64")
		(def F p4c_extraTy ((O Y class) (dummy a f h k set)) wff
			#"E. f E. a E. k (O = ir_op f a k /\ ( ((f = ir_fLoad8 \/ f = ir_fTrunc8) /\ Y = ir_tWord ir_w8) \/ (((f = ir_fZext8 \/ f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fLoad64) /\ Y = ir_tWord ir_w64) \/ E. h (f = ir_fMem h /\ Y = ir_tMem ir_w64))))")
		(def F p4c_arg ((L J M T X Y class) (dummy o set)) wff
			#"bk_arg L J M T X Y \/ E. o (p4c_defAt L J M T X o /\ p4c_extraTy o Y)")
		(def F p4c_size ((L J M T class) (dummy a f h k set)) class
			#"wr_ite (E. f E. a E. k ((bk_node L J M T = ir_op f a k /\ p4c_load f) \/ (bk_node L J M T = ir_eff f a k /\ p4c_store f))) (Tb0 (Tb1 u4)) (wr_ite (E. f E. a E. k (bk_node L J M T = ir_op f a k /\ p4c_unary f)) (Tb1 u1) (wr_ite (E. h E. k bk_node L J M T = ir_op (ir_fMem h) cz k) u2 (bk_size L J M T)))")
		(def F p4c_szG ((L J M class) (dummy s t set)) class #"relationClass t s (s = p4c_size L J M t)")
		(def F p4c_ns ((L J M T class)) class #"bk_sum (p4c_szG L J M) T")
		(def F p4c_gszG ((L J class) (dummy m s set)) class
			#"relationClass m s (s = p4c_ns L J m (bk_gl L J m))")
		(def F p4c_gs ((L J M class)) class #"bk_sum (p4c_gszG L J) M")
		(def F p4c_bszG ((L class) (dummy j s set)) class
			#"relationClass j s (s = p4c_gs L j (ms (bk_n L j)))")
		# The startup's slots, before block 0
		(def F p4_k0 () class #"Tb1 (Tb0 (Tb1 u2))")
		(def F p4c_bs ((L J class)) class #"pAdd p4_k0 (bk_sum (p4c_bszG L) J)")
		(def F p4c_total ((L class)) class #"p4c_bs L (bk_nb L)")
		(def F p4c_idx ((L J M T Q class)) class
			#"pAdd (p4c_bs L J) (pAdd (p4c_gs L J M) (pAdd (p4c_ns L J M T) Q))")
		(def F p4c_ca ((L C class)) class #"pAdd (bk_addr (p4c_total L)) (pMul u8 C)")
		(def F p4c_xa ((L N X class)) class #"p4c_ca L (bk_slotOf N X)")
		(def F p4c_ta ((L D R class)) class #"p4c_ca L (pAdd bk_fs (pMul R (bk_ncell (p4_old D))))")
		(def F p4c_cv ((L V class)) class #"bk_addr (p4c_bs L (bk_blk L V))")))
