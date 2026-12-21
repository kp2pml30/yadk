(define-library (backend amd64 step defs)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64 layout layout) F) backend/amd64/layout/layout:)
		(prefix (only (backend amd64 layout isaRun) F) backend/amd64/layout/isaRun:)
		(prefix (only (backend amd64 layout packedWriter) F) backend/amd64/layout/packedWriter:)
		(prefix (only (backend amd64 layout refMem) F) backend/amd64/layout/refMem:)
		(prefix (only (backend amd64 layout lim64) F) backend/amd64/layout/lim64:)
		(prefix (only (backend amd64 layout refMem64) F) backend/amd64/layout/refMem64:))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/defs"))
		(import-unit F backend/amd64/layout/layout:F)
		(import-unit F backend/amd64/layout/isaRun:F)
		(import-unit F backend/amd64/layout/packedWriter:F)
		(import-unit F backend/amd64/layout/refMem:F)
		(import-unit F backend/amd64/layout/lim64:F)
		(import-unit F backend/amd64/layout/refMem64:F)
		# The backend of R3.2.3 for byte memory. Data `D = <D0, Hs>`: R3.2.3's data `D0 = p4_old D`, then the declared heaps,
		# each `<handle, <length, initial octets>>`. What a heap does not change keeps its `bk_` definition, at `p4_old D`
		# Runs with the byte instructions of `p4_ins` besides those of R3.2.3, and silent `mmap` calls
		(def F p4c_step ((dummy b d e m m2 p p2 r r2 t t2 u w z set)) class
			#"relationClass u w (E. p E. r E. m E. t E. p2 E. r2 E. m2 E. t2 ((a64_cfg p r m t u /\ a64_cfg p2 r2 m2 t2 w) /\ ((t2 = t /\ p4_ins m p r p2 r2 m2) \/ ((m2 = m /\ E. b E. z E. d E. e (x_emitStep m p r p2 r2 b z d e /\ zOp e t2 t)) \/ (t2 = t /\ x_mmapStep m p r p2 r2 m2)))))")
		(def F p4c_reach ((M class) (p r tr n w set) (dummy c m set)) wff
			#"E. m E. c ((m = M /\ a64_cfg p r m tr c) /\ foldVal c p4c_step n w)")
		# A run from the loaded image that emits exactly `tr` and then makes the Linux `exit` call with status `bit`
		(def F p4c_run ((M class) (p r tr bit set) (dummy m n q s t w set)) wff
			#"E. n E. w E. q E. s E. m E. t ((p4c_reach M p r tr n w /\ (a64_cfg q s m t w /\ zEmpty t)) /\ x_exitStep m q s bit)")
		# Static result type of an operation node, then of an index
		(def F p4c_resTy ((X T class)) wff #"bk_resTy X T \/ p4c_extraTy X T")
		(def F p4c_ty ((L J M T N Y class) (dummy i m t set)) wff
			#"E. m ((word_below M m /\ bk_isOp (bk_node L J m mz)) /\ (pAdd (pAdd (bk_en L J m mz) N) u1 = bk_en L J M T /\ p4c_resTy (bk_node L J m mz) Y)) \/ E. t ((word_below T t /\ bk_isOp (bk_node L J M t)) /\ (pAdd (pAdd (bk_en L J M t) N) u1 = bk_en L J M T /\ p4c_resTy (bk_node L J M t) Y)) \/ E. i ((word_below (bk_k L J) i /\ pAdd (bk_en L J M T) i = pAdd N (bk_k L J)) /\ bk_nth (bk_sig L J) i Y)")
		# Supported nodes at `(M, T)`: R3.2.3's operations and effects, then the byte operations. A byte access names its heap by
		# an `ir_fMem` of its block
		(def F p4c_op0 ((L D J M T class) (dummy a b e f h j k l r s v x y set)) wff
			#"E. f E. a E. k (bk_node L J M T = ir_op f a k /\ (paLT (bk_en L J M T) bk_fs /\ ( E. l ((f = ir_fConst1 l /\ a = cz) /\ word_below word_mod1 l) \/ E. l ((f = ir_fConst64 l /\ a = cz) /\ word_below word_mod64 l) \/ ((f = ir_fEq64 \/ f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fLtU64) /\ E. x E. y (a = ir_l2 x y /\ (p4c_arg L J M T x (ir_tWord ir_w64) /\ p4c_arg L J M T y (ir_tWord ir_w64)))) \/ E. v E. s ((f = ir_fAddr v s /\ a = cz) /\ E. j E. b (word_below (bk_nb L) j /\ bk_at L j = ir_block v s b)) \/ E. h E. e ((f = ir_fTable h e /\ a = cz) /\ E. r (word_below (bk_nt (p4_old D)) r /\ (bk_th (p4_old D) r = h /\ bk_te (p4_old D) r = e))) \/ E. e (f = ir_fGet e /\ E. x E. y (a = ir_l2 x y /\ (p4c_arg L J M T x (ir_tTable ir_w64 e) /\ p4c_arg L J M T y (ir_tWord ir_w64)))))))")
		(def F p4c_eff0 ((L J M T class) (dummy a e f k x y z set)) wff
			#"E. f E. a E. k (bk_node L J M T = ir_eff f a k /\ E. e (f = ir_eSet e /\ E. x E. y E. z (a = ir_l3 x y z /\ (p4c_arg L J M T x (ir_tTable ir_w64 e) /\ (p4c_arg L J M T y (ir_tWord ir_w64) /\ p4c_arg L J M T z e)))))")
		(def F p4c_op1 ((L D J M T class) (dummy a f h k r x y set)) wff
			#"E. f E. a E. k (bk_node L J M T = ir_op f a k /\ (paLT (bk_en L J M T) bk_fs /\ ( E. h ((f = ir_fMem h /\ a = cz) /\ E. r (word_below (p4_nh D) r /\ p4_handle D r = h)) \/ ((f = ir_fShr32 \/ f = ir_fShl32 \/ f = ir_fTrunc8) /\ E. x (a = ir_l1 x /\ p4c_arg L J M T x (ir_tWord ir_w64))) \/ (f = ir_fZext8 /\ E. x (a = ir_l1 x /\ p4c_arg L J M T x (ir_tWord ir_w8))) \/ (p4c_load f /\ E. x E. y (a = ir_l2 x y /\ (E. r p4c_direct L D J M T x r /\ p4c_arg L J M T y (ir_tWord ir_w64)))))))")
		# The type of the value that effect `F` stores
		(def F p4c_stTy ((F class)) class #"wr_ite (p4c_wide F) (ir_tWord ir_w64) (ir_tWord ir_w8)")
		(def F p4c_eff1 ((L D J M T class) (dummy a f k r x y z set)) wff
			#"E. f E. a E. k (bk_node L J M T = ir_eff f a k /\ (p4c_store f /\ E. x E. y E. z (a = ir_l3 x y z /\ (E. r p4c_direct L D J M T x r /\ (p4c_arg L J M T y (ir_tWord ir_w64) /\ p4c_arg L J M T z (p4c_stTy f))))))")
		(def F p4c_midOk ((L D J M T class)) wff
			#"(p4c_op0 L D J M T \/ p4c_eff0 L J M T) \/ (p4c_op1 L D J M T \/ p4c_eff1 L D J M T)")
		# Terminator
		(def F p4c_endOk ((L J M T class) (dummy a i s t u x y set)) wff
			#"E. x (bk_node L J M T = ir_exit x /\ (p4c_arg L J M T x (ir_tWord ir_w1) /\ ~ paLT bk_fs (bk_en L J M T))) \/ E. x E. a (bk_node L J M T = ir_jmp x a /\ E. s (p4c_arg L J M T x (ir_tCode s) /\ ((bk_list a (bk_len s) /\ ~ paLT bk_fs (pAdd (bk_en L J M T) (bk_len s))) /\ A. t A. i (word_below (bk_len s) t -> pAdd (pAdd i t) u1 = bk_len s -> E. y E. u ((bk_nth a t y /\ bk_nth s i u) /\ p4c_arg L J M T y u)))))")
		(def F p4c_grpOk ((L D J M class) (dummy b c g t x set)) wff
			#"p4c_midOk L D J M mz \/ E. x E. b E. c ((bk_node L J M mz = ir_br x b c /\ p4c_arg L J M mz x (ir_tWord ir_w1)) /\ (~ paLT bk_fs (bk_en L J M mz) /\ E. g (bk_glen L J M g /\ A. t (word_below g t -> paLT mz t -> (ms t = g /\ p4c_endOk L J M t) \/ (paLT (ms t) g /\ p4c_midOk L D J M t)))))")
		(def F p4c_blockOk ((L D J class) (dummy b i m n s t v set)) wff
			#"(E. v E. s E. b (bk_at L J = ir_block v s b) /\ (bk_list (bk_sig L J) (bk_k L J) /\ A. i (word_below (bk_k L J) i -> E. t (bk_nth (bk_sig L J) i t /\ bk_valTy t)))) /\ (E. n bk_chain L J n /\ (p4c_endOk L J (bk_n L J) mz /\ A. m (word_below (bk_n L J) m -> p4c_grpOk L D J m)))")
		# Declared heaps have their declared lengths and distinct handles. `p4_matches` speaks of the handle `fe_hM`, so every
		# heap has that one, which leaves at most 1
		(def F p4c_heapsOk ((D class) (dummy r set)) wff
			#"(p4_heapOk D /\ p4c_unique D) /\ A. r (word_below (p4_nh D) r -> p4_handle D r = fe_hM)")
		(def F p4c_dataOk ((L D class)) wff #"bk_dataOk L (p4_old D) /\ p4c_heapsOk D")
		# The source fragment: a nonempty list of supported blocks with distinct code values, supported data, validated
		(def F p4c_src ((L D class) (dummy i j set)) wff
			#"(bk_list L (bk_nb L) /\ paLT mz (bk_nb L)) /\ (A. j (word_below (bk_nb L) j -> p4c_blockOk L D j) /\ ((A. i A. j (word_below (bk_nb L) i -> word_below (bk_nb L) j -> bk_bv L i = bk_bv L j -> i = j) /\ p4c_dataOk L D) /\ ir_valid (bk_prog L)))")
		# Where heap `R` is in the loaded image, and the heap declared at handle `H`
		(def F p4c_ha ((L D R class)) class #"x_addr (p4_hstart (p4c_total L) D R)")
		(def F p4c_hix ((D H class) (dummy r set)) class
			#"pThe (pAb r (word_below (p4_nh D) r /\ p4_handle D r = H))")
		# Machine values: as R3.2.3's; a heap handle is the address of its first octet
		(def F p4c_enc ((L D Y X class) (dummy e s w set)) class
			#"wr_ite (E. s Y = ir_tCode s) (p4c_cv L X) (wr_ite (E. w E. e Y = ir_tTable w e) (p4c_ta L D (bk_tix (p4_old D) X)) (wr_ite (E. w Y = ir_tMem w) (p4c_ha L D (p4c_hix D X)) X))")
		# Table access prefix and jump copies, as `bk_mcode` and `bk_jcode` in the new layout
		(def F p4c_mcode ((L D N X Y Q E class)) wff
			#"(Q = mz /\ E = bk_eLd x_rcx (p4c_xa L N Y)) \/ (Q = u1 /\ E = bk_eShr (bk_dk (p4_old D))) \/ (Q = u2 /\ E = bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) \/ (Q = Tb1 u1 /\ E = bk_eMovI x_rcx mz) \/ (Q = u4 /\ E = bk_eJmp) \/ (Q = Tb1 u2 /\ E = bk_eLd x_rcx (p4c_xa L N Y)) \/ (Q = Tb0 (Tb1 u1) /\ E = bk_eLd x_rdx (p4c_xa L N X))")
		(def F p4c_jcode ((L N A Q E class) (dummy t set)) wff
			#"E. t (word_below (bk_len A) t /\ ( (Q = pAdd (pMul u2 t) u1 /\ E = bk_eLd x_rax (p4c_xa L N (bk_at A t))) \/ (Q = pAdd (pMul u2 t) u2 /\ E = bk_eSt x_rax (p4c_ca L (pAdd N t))) \/ (Q = pAdd (pMul u2 (pAdd (bk_len A) t)) u1 /\ E = bk_eLd x_rax (p4c_ca L (pAdd N t))) \/ (Q = pAdd (pMul u2 (pAdd (bk_len A) t)) u2 /\ E = bk_eSt x_rax (p4c_ca L t))))")
		# Conversion `F` of the quadword at `X`, stored at `Z`: shifts work in rcx, `zext8` and `trunc8` both keep the low octet
		(def F p4c_ureg ((F class)) class #"wr_ite (F = ir_fShr32 \/ F = ir_fShl32) x_rcx x_rax")
		(def F p4c_uop ((F class)) class
			#"wr_ite (F = ir_fShr32) (bk_eShr u20) (wr_ite (F = ir_fShl32) p4_eShl32 p4_eZx8)")
		(def F p4c_ucode ((F X Z Q E class)) wff
			#"(Q = mz /\ E = bk_eLd (p4c_ureg F) X) \/ (Q = u1 /\ E = p4c_uop F) \/ (Q = u2 /\ E = bk_eSt (p4c_ureg F) Z)")
		# Byte access prefix, phases 0 to 15: the octet address at `Y` against the length `Z` of the heap at `X`; from the length
		# on it jumps to address 0, which faults. Phases 0 to 4 send addresses from `2^63` there, so that the top bit of address
		# minus length decides in phase 8. Then rdx the base, rcx the octet address
		(def F p4c_gcode ((X Y Z Q E class)) wff
			#"((Q = mz /\ E = bk_eLd x_rcx Y) \/ (Q = u1 /\ E = bk_eShr bk_sh63) \/ (Q = u2 /\ E = bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) \/ (Q = Tb1 u1 /\ E = bk_eMovI x_rcx mz) \/ (Q = u4 /\ E = bk_eJmp)) \/ ((Q = Tb1 u2 /\ E = bk_eLd x_rcx Y) \/ (Q = Tb0 (Tb1 u1) /\ E = bk_eMovI x_rax Z) \/ (Q = Tb1 (Tb1 u1) /\ E = bk_eSub x_rax x_rcx) \/ (Q = u8 /\ E = bk_eShr bk_sh63) \/ (Q = Tb1 u4 /\ E = bk_eMovI x_rax u1) \/ (Q = Tb0 (Tb1 u2) /\ E = bk_eSub x_rax x_rcx)) \/ ((Q = Tb1 (Tb1 u2) /\ E = bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) \/ (Q = Tb0 (Tb0 (Tb1 u1)) /\ E = bk_eMovI x_rcx mz) \/ (Q = Tb1 (Tb0 (Tb1 u1)) /\ E = bk_eJmp) \/ (Q = Tb0 (Tb1 (Tb1 u1)) /\ E = bk_eLd x_rdx X) \/ (Q = Tb1 (Tb1 (Tb1 u1)) /\ E = bk_eLd x_rcx Y))")
		# The bound of the addresses of memory node `F` in a heap of length `Z`, and its access instruction
		(def F p4c_lim ((F Z class)) class #"wr_ite (p4c_wide F) (p4_lim64 Z) Z")
		(def F p4c_ldOp ((F class)) class #"wr_ite (p4c_wide F) p4_eLoad64 p4_eLoad8")
		(def F p4c_stOp ((F class)) class #"wr_ite (p4c_wide F) p4_eStore64 p4_eStore8")
		# Phase `Q` of node `(M, T)` of block `J` is the slot `E`: R3.2.3's operations, then the byte operations
		(def F p4c_ins0 ((L D J M T Q E class) (dummy a b c e f h k l s v x y z set)) wff
			#"E. f E. a E. k (bk_node L J M T = ir_op f a k /\ ( E. l ((f = ir_fConst1 l \/ f = ir_fConst64 l) /\ (Q = mz /\ E = bk_eMovI x_rax l)) \/ E. v E. s (f = ir_fAddr v s /\ (Q = mz /\ E = bk_eMovI x_rax (p4c_cv L v))) \/ E. h E. e (f = ir_fTable h e /\ (Q = mz /\ E = bk_eMovI x_rax (p4c_ta L D (bk_tix (p4_old D) h)))) \/ ((E. l (f = ir_fConst1 l \/ f = ir_fConst64 l) \/ (E. v E. s f = ir_fAddr v s \/ E. h E. e f = ir_fTable h e)) /\ (Q = u1 /\ E = bk_eSt x_rax (p4c_ca L (bk_en L J M T)))) \/ E. x E. y (a = ir_l2 x y /\ ( (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) /\ ((Q = mz /\ E = bk_eLd x_rax (p4c_xa L (bk_en L J M T) x)) \/ (Q = u1 /\ E = bk_eLd x_rcx (p4c_xa L (bk_en L J M T) y))) \/ f = ir_fAdd64 /\ (Q = u2 /\ E = bk_eAdd x_rcx x_rax) \/ f = ir_fSub64 /\ (Q = u2 /\ E = bk_eSub x_rcx x_rax) \/ (f = ir_fAdd64 \/ f = ir_fSub64) /\ (Q = Tb1 u1 /\ E = bk_eSt x_rax (p4c_ca L (bk_en L J M T))) \/ f = ir_fEq64 /\ ((Q = u2 /\ E = bk_eSub x_rax x_rcx) \/ (Q = Tb1 u1 /\ E = bk_eMovI x_rax u1) \/ (Q = u4 /\ E = bk_eJrcxz (Tb0 (Tb1 u4))) \/ (Q = Tb1 u2 /\ E = bk_eMovI x_rax mz) \/ (Q = Tb0 (Tb1 u1) /\ E = bk_eSt x_rax (p4c_ca L (bk_en L J M T)))) \/ (E. e (f = ir_fGet e /\ (p4c_mcode L D (bk_en L J M T) x y Q E \/ (Q = Tb1 (Tb1 u1) /\ E = bk_eLdx) \/ (Q = u8 /\ E = bk_eSt x_rax (p4c_ca L (bk_en L J M T))))) \/ (f = ir_fLtU64 /\ bk_ltCode (p4c_xa L (bk_en L J M T) x) (p4c_xa L (bk_en L J M T) y) (p4c_ca L (bk_en L J M T)) Q E)))))) \/ E. f E. a E. k (bk_node L J M T = ir_eff f a k /\ E. e (f = ir_eSet e /\ E. x E. y E. z (a = ir_l3 x y z /\ (p4c_mcode L D (bk_en L J M T) x y Q E \/ (Q = Tb1 (Tb1 u1) /\ E = bk_eLd x_rax (p4c_xa L (bk_en L J M T) z)) \/ (Q = u8 /\ E = bk_eStx))))) \/ E. x (bk_node L J M T = ir_exit x /\ ((Q = mz /\ E = bk_eLd x_rdi (p4c_xa L (bk_en L J M T) x)) \/ (Q = u1 /\ E = bk_eMovI x_rax x_exitNr) \/ (Q = u2 /\ E = bk_eSys))) \/ E. x E. a (bk_node L J M T = ir_jmp x a /\ ((Q = mz /\ E = bk_eLd x_rcx (p4c_xa L (bk_en L J M T) x)) \/ p4c_jcode L (bk_en L J M T) a Q E \/ (Q = pAdd (pMul u4 (bk_len a)) u1 /\ E = bk_eJmp))) \/ E. x E. b E. c (bk_node L J M T = ir_br x b c /\ ((Q = mz /\ E = bk_eLd x_rcx (p4c_xa L (bk_en L J M T) x)) \/ (Q = u1 /\ E = bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) \/ (Q = u2 /\ E = bk_eMovI x_rcx (bk_addr (p4c_idx L J M u1 mz))) \/ (Q = Tb1 u1 /\ E = bk_eJmp) \/ (Q = u4 /\ E = bk_eMovI x_rcx (bk_addr (p4c_idx L J (ms M) mz mz))) \/ (Q = Tb1 u2 /\ E = bk_eJmp)))")
		(def F p4c_ins1 ((L D J M T Q E class) (dummy a f h k r x y z set)) wff
			#"E. f E. a E. k (bk_node L J M T = ir_op f a k /\ ( E. h (f = ir_fMem h /\ ((Q = mz /\ E = bk_eMovI x_rax (p4c_ha L D (p4c_hix D h))) \/ (Q = u1 /\ E = bk_eSt x_rax (p4c_ca L (bk_en L J M T))))) \/ (p4c_unary f /\ E. x (a = ir_l1 x /\ p4c_ucode f (p4c_xa L (bk_en L J M T) x) (p4c_ca L (bk_en L J M T)) Q E)) \/ (p4c_load f /\ E. x E. y E. r (a = ir_l2 x y /\ (p4c_direct L D J M T x r /\ (p4c_gcode (p4c_xa L (bk_en L J M T) x) (p4c_xa L (bk_en L J M T) y) (p4c_lim f (p4_hlen D r)) Q E \/ (Q = u10 /\ E = p4c_ldOp f) \/ (Q = Tb1 u8 /\ E = bk_eSt x_rax (p4c_ca L (bk_en L J M T))))))))) \/ E. f E. a E. k (bk_node L J M T = ir_eff f a k /\ (p4c_store f /\ E. x E. y E. z E. r (a = ir_l3 x y z /\ (p4c_direct L D J M T x r /\ (p4c_gcode (p4c_xa L (bk_en L J M T) x) (p4c_xa L (bk_en L J M T) y) (p4c_lim f (p4_hlen D r)) Q E \/ (Q = u10 /\ E = bk_eLd x_rax (p4c_xa L (bk_en L J M T) z)) \/ (Q = Tb1 u8 /\ E = p4c_stOp f))))))")
		(def F p4c_ins ((L D J M T Q E class)) wff #"p4c_ins0 L D J M T Q E \/ p4c_ins1 L D J M T Q E")
		# The slot table, and the initial values of the frame and table cells
		(def F p4c_E ((L D class) (dummy e i j m q t set)) class
			#"relationClass i e ((word_below p4_k0 i /\ p4_st (p4c_total L) D i e) \/ E. j E. m E. t E. q ((i = p4c_idx L j m t q /\ ((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) m) /\ (word_below (bk_gl L j m) t /\ word_below (p4c_size L j m t) q))) /\ p4c_ins L D j m t q e))")
		(def F p4c_dcell ((L D C V class) (dummy i r set)) wff
			#"(paLT C bk_fs /\ (E. i ((word_below (bk_k L mz) i /\ pAdd (pAdd C i) u1 = bk_k L mz) /\ V = p4c_enc L D (bk_at (bk_sig L mz) i) (bk_at (bk_dp (p4_old D)) i)) \/ (~ paLT C (bk_k L mz) /\ V = mz))) \/ E. r E. i ((word_below (bk_nt (p4_old D)) r /\ word_below (bk_ncell (p4_old D)) i) /\ (C = pAdd bk_fs (pAdd (pMul r (bk_ncell (p4_old D))) i) /\ V = p4c_enc L D (bk_te (p4_old D) r) (bk_at (bk_tc (p4_old D) r) i)))")
		(def F p4c_DV ((L D class) (dummy c v set)) class #"relationClass c v (p4c_dcell L D c v)")
		# The ELF: the slots, the cells, then the heaps' data. Accepted: the fragment, every octet below `2^31`, and a
		# reservation that is a word and holds the commit
		(def F p4c_image ((L D class)) class #"p4_image (p4c_E L D) (p4c_total L) (p4c_DV L D) D")
		(def F p4c_ok ((L D class)) wff #"p4c_src L D /\ (paLT (x_addr (p4_extent (p4c_total L) D)) u80000000 /\ p4_resOk (p4c_total L) D)")
		(def F p4c_compile ((L D class)) class #"wr_ite (p4c_ok L D) (bk_okv (p4c_image L D)) bk_error")
		# The source start: as `bk_init`, and every declared heap holds its declared octets and no others
		(def F p4c_init ((L D class) (c0 w set) (dummy i r set)) wff
			#"bk_init L (p4_old D) c0 w /\ A. r (word_below (p4_nh D) r -> fe_heap (p4_hlen D r) w /\ A. i (word_below (p4_hlen D r) i -> fe_hb w i (x_at (p4_hbytes D r) i)))")))
