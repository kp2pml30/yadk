(define-library (R3.1.3 bk inv)
	(import (owl toplevel)
		(core file)
		(prefix (only (R3.1.3 bk defs) F) R3.1.3/bk/defs:))
	(export F)
	(begin
		(define F (unit "R3.1.3/bk/inv"))
		(import-unit F R3.1.3/bk/defs:F)
		# Memory `m` is a byte sequence of the image's length that keeps the image's octets below the data
		(def F local p4c_mem ((L D class) (m set) (dummy i set)) wff
			#"(x_seq m /\ x_len m = x_len (p4c_image L D)) /\ A. i (pNat i -> paLT i (x_offset (p4c_ca L mz)) -> x_at m i = x_at (p4c_image L D) i)")
		# `x` is a value of type `y`; a handle is a declared one, of its declared element type
		(def F local p4c_val ((L D Y X class) (dummy e r w x y set)) wff
			#"(E. y E. x ((y = Y /\ x = X) /\ ir_val word_V (bk_prog L) y x) /\ A. w A. e (Y = ir_tTable w e -> E. r (word_below (bk_nt (p4_old D)) r /\ (bk_th (p4_old D) r = X /\ bk_te (p4_old D) r = e)))) /\ A. w (Y = ir_tMem w -> E. r (word_below (p4_nh D) r /\ p4_handle D r = X))")
		# Frame: every index below the environment size of node `(M, T)` holds a value of its static type, stored encoded in
		# its frame cell
		(def F local p4c_frame ((L D J M T class) (g m set) (dummy i x y set)) wff
			#"A. i (word_below (bk_en L J M T) i -> E. x E. y ((bk_nth g i x /\ p4c_ty L J M T i y) /\ (p4c_val L D y x /\ a64_rd m (p4c_xa L (bk_en L J M T) (bk_num i)) (p4c_enc L D y x))))")
		# Tables: every declared table cell holds a value of the declared type, stored encoded in its data cell
		(def F local p4c_tabs ((L D class) (w m set) (dummy h i r x y set)) wff
			#"A. r A. i (word_below (bk_nt (p4_old D)) r -> word_below (bk_ncell (p4_old D)) i -> E. x E. h E. y ((h = bk_th (p4_old D) r /\ table_cell w h i x) /\ ((y = bk_te (p4_old D) r /\ ir_val word_V (bk_prog L) y x) /\ a64_rd m (p4c_ca L (pAdd bk_fs (pAdd (pMul r (bk_ncell (p4_old D))) i))) (p4c_enc L D y x))))")
		# Heaps: every declared heap has the octets of its place in the image
		(def F local p4c_mems ((L D class) (w m set) (dummy r set)) wff
			#"A. r (word_below (p4_nh D) r -> p4_matches (p4_extent (p4c_total L) D) (p4_hstart (p4c_total L) D r) (p4_hlen D r) w m)")
		(def F local p4c_world ((L D class) (w m set)) wff #"p4c_tabs L D w m /\ p4c_mems L D w m")
		# At node `(M, T)` of block `J`: the source state, its environment in the frame and its world in the data
		(def F local p4c_here ((L D class) (c0 set) (J M T class) (g w s m set)) wff
			#"bk_srcAt L c0 J (bk_node L J M T) g w s /\ (p4c_frame L D J M T g m /\ p4c_world L D w m)")
		# Phases of a node `(J, M, T)` at phase `Q`, bank `r`, memory `m`
		# A constant, `addr` or handle, all without arguments: rax gets the machine value `V`
		(def F local p4c_immV ((L D F V class) (dummy e h l s v set)) wff
			#"E. l ((F = ir_fConst1 l \/ F = ir_fConst64 l) /\ V = l) \/ E. v E. s (F = ir_fAddr v s /\ V = p4c_cv L v) \/ E. h E. e (F = ir_fTable h e /\ V = p4c_ta L D (bk_tix (p4_old D) h)) \/ E. h (F = ir_fMem h /\ V = p4c_ha L D (p4c_hix D h))")
		(def F local p4c_phImm ((L D class) (c0 set) (J M T Q class) (r m set) (dummy a f g k s v w set)) wff
			#"E. f E. a E. k E. g E. w E. s E. v ((bk_node L J M T = ir_op f a k /\ p4c_here L D c0 J M T g w s m) /\ ((p4c_immV L D f v /\ a = cz) /\ (Q = mz \/ (Q = u1 /\ x_reg r x_rax = v))))")
		# `add`, `sub`, `eq` of the values `va`, `vb` of arguments `x`, `y`
		(def F local p4c_phBin ((L D class) (c0 set) (J M T Q class) (r m set) (dummy f g k s va vb w x y set)) wff
			#"E. f E. x E. y E. k E. g E. w E. s E. va E. vb (((bk_node L J M T = ir_op f (ir_l2 x y) k /\ (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64)) /\ p4c_here L D c0 J M T g w s m) /\ ((ir_look g x va /\ ir_look g y vb) /\ (Q = mz \/ (Q = u1 /\ x_reg r x_rax = va) \/ (Q = u2 /\ (x_reg r x_rax = va /\ x_reg r x_rcx = vb)) \/ (Q = Tb1 u1 /\ (f = ir_fAdd64 /\ x_reg r x_rax = a64_wrap (pAdd va vb) \/ f = ir_fSub64 /\ (x_word (x_reg r x_rax) /\ a64_wrap (pAdd vb (x_reg r x_rax)) = va) \/ f = ir_fEq64 /\ (x_reg r x_rax = va /\ (x_word (x_reg r x_rcx) /\ a64_wrap (pAdd va (x_reg r x_rcx)) = vb)))) \/ (f = ir_fEq64 /\ ((Q = u4 /\ (x_reg r x_rax = u1 /\ (x_word (x_reg r x_rcx) /\ a64_wrap (pAdd va (x_reg r x_rcx)) = vb))) \/ (Q = Tb1 u2 /\ ~ va = vb) \/ (Q = Tb0 (Tb1 u1) /\ (va = vb /\ x_reg r x_rax = u1 \/ ~ va = vb /\ x_reg r x_rax = mz)))))))")
		(def F local p4c_phLt ((L D class) (c0 set) (J M T Q class) (r m set) (dummy f g k s va vb w x y set)) wff
			#"E. f E. x E. y E. k E. g E. w E. s E. va E. vb (((bk_node L J M T = ir_op f (ir_l2 x y) k /\ f = ir_fLtU64) /\ p4c_here L D c0 J M T g w s m) /\ ((ir_look g x va /\ ir_look g y vb) /\ bk_ltState va vb Q (x_reg r x_rcx) (x_reg r x_rax) (x_reg r x_rdx)))")
		# Table `get` / `set` with table value `vt` (argument `x`) and index `vi` (argument `y`); a `set` stores `vz`
		# (argument `z`). Phases 3 and 4 are the out-of-range path to address 0
		(def F local p4c_phMem ((L D class) (c0 set) (J M T Q class) (r m set) (dummy a e f g k q s t u vi vt vz w x y z set)) wff
			#"E. f E. a E. k E. e E. x E. y E. g E. w E. s E. vt E. vi (((bk_node L J M T = ir_op f a k /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L J M T = ir_eff f a k /\ (f = ir_eSet e /\ a = ir_l3 x y z))) /\ p4c_here L D c0 J M T g w s m) /\ ((ir_look g x vt /\ ir_look g y vi) /\ (Q = mz \/ (Q = u1 /\ x_reg r x_rcx = vi) \/ (Q = u2 /\ E. q E. t ((pNat q /\ (pNat t /\ paLT t (bk_ncell (p4_old D)))) /\ (vi = pAdd (pMul q (bk_ncell (p4_old D))) t /\ x_reg r x_rcx = q))) \/ Q = Tb1 u1 \/ (Q = u4 /\ x_reg r x_rcx = mz) \/ (paLT vi (bk_ncell (p4_old D)) /\ (Q = Tb1 u2 \/ (Q = Tb0 (Tb1 u1) /\ x_reg r x_rcx = vi) \/ ((x_reg r x_rcx = vi /\ x_reg r x_rdx = p4c_ta L D (bk_tix (p4_old D) vt)) /\ (Q = Tb1 (Tb1 u1) \/ (Q = u8 /\ (f = ir_fGet e /\ E. u (table_cell w vt vi u /\ x_reg r x_rax = p4c_enc L D e u) \/ E. z E. u ((a = ir_l3 x y z /\ ir_look g z u) /\ x_reg r x_rax = p4c_enc L D e u))))))))))")
		# `exit` of the bit `c`
		(def F local p4c_phExit ((L D class) (c0 set) (J M T Q class) (r m set) (dummy c g s w x set)) wff
			#"E. x E. g E. w E. s E. c ((bk_node L J M T = ir_exit x /\ p4c_here L D c0 J M T g w s m) /\ (ir_look g x c /\ (Q = mz \/ (Q = u1 /\ x_reg r x_rdi = c) \/ (Q = u2 /\ (x_reg r x_rdi = c /\ x_reg r x_rax = x_exitNr)))))")
		# Jump through the code value `v` of `x` to a block of signature `S` with arguments `a`: argument `t` of `k` (entry
		# cell `k - 1 - t`) is stored encoded at its type in frame cell `en + t`, then in frame cell `t`; rcx holds the
		# target address
		(def F local p4c_jarg ((L D S a class) (g set) (T X class) (dummy i p u y set)) wff
			#"E. y E. u E. i E. p ((bk_nth a T y /\ ir_look g y u) /\ ((pAdd (pAdd i T) u1 = bk_len S /\ bk_nth S i p) /\ X = p4c_enc L D p u))")
		(def F local p4c_phJmp ((L D class) (c0 set) (J M T Q class) (r m set) (dummy S X a g i m0 s t v w x set)) wff
			#"E. x E. a E. S E. g E. w E. s E. v (((bk_node L J M T = ir_jmp x a /\ p4c_arg L J M T x (ir_tCode S)) /\ ((bk_srcAt L c0 J (bk_node L J M T) g w s /\ E. m0 p4c_frame L D J M T g m0) /\ p4c_world L D w m)) /\ (ir_look g x v /\ ( (Q = mz /\ p4c_frame L D J M T g m) \/ (x_reg r x_rcx = p4c_cv L v /\ ( E. i ((word_below (bk_len a) i /\ (Q = pAdd (pMul u2 i) u1 \/ (Q = pAdd (pMul u2 i) u2 /\ E. X (p4c_jarg L D S a g i X /\ x_reg r x_rax = X)))) /\ (p4c_frame L D J M T g m /\ A. t A. X (word_below i t -> p4c_jarg L D S a g t X -> a64_rd m (p4c_ca L (pAdd (bk_en L J M T) t)) X))) \/ E. i (((pNat i /\ ~ paLT (bk_len a) i) /\ (Q = pAdd (pMul u2 (pAdd (bk_len a) i)) u1 \/ (paLT i (bk_len a) /\ (Q = pAdd (pMul u2 (pAdd (bk_len a) i)) u2 /\ E. X (p4c_jarg L D S a g i X /\ x_reg r x_rax = X))))) /\ A. t A. X (word_below (bk_len a) t -> p4c_jarg L D S a g t X -> (paLT t i -> a64_rd m (p4c_ca L t) X) /\ (~ paLT t i -> a64_rd m (p4c_ca L (pAdd (bk_en L J M T) t)) X))))))))")
		# Branch on the bit `c`
		(def F local p4c_phBr ((L D class) (c0 set) (J M T Q class) (r m set) (dummy b c d g s w x set)) wff
			#"E. x E. b E. d E. g E. w E. s E. c ((bk_node L J M T = ir_br x b d /\ p4c_here L D c0 J M T g w s m) /\ (ir_look g x c /\ (Q = mz \/ (Q = u1 /\ x_reg r x_rcx = c) \/ (Q = u2 /\ c = c1) \/ (Q = Tb1 u1 /\ (c = c1 /\ x_reg r x_rcx = bk_addr (p4c_idx L J M u1 mz))) \/ (Q = u4 /\ c = cz) \/ (Q = Tb1 u2 /\ (c = cz /\ x_reg r x_rcx = bk_addr (p4c_idx L J (ms M) mz mz))))))")
		# Conversion of the value `v` of argument `x`
		(def F local p4c_ures ((F V R class) (dummy q v set)) wff
			#"F = ir_fShr32 /\ E. v E. q ((v = V /\ q = R) /\ word_div v u100000000 q) \/ F = ir_fShl32 /\ R = a64_wrap (pMul V u100000000) \/ (F = ir_fZext8 \/ F = ir_fTrunc8) /\ R = wr_lo V")
		(def F local p4c_phUn ((L D class) (c0 set) (J M T Q class) (r m set) (dummy f g k s v w x set)) wff
			#"E. f E. x E. k E. g E. w E. s E. v (((bk_node L J M T = ir_op f (ir_l1 x) k /\ p4c_unary f) /\ p4c_here L D c0 J M T g w s m) /\ (ir_look g x v /\ (Q = mz \/ (Q = u1 /\ x_reg r (p4c_ureg f) = v) \/ (Q = u2 /\ p4c_ures f v (x_reg r (p4c_ureg f))))))")
		# Registers at phase `Q` of a byte access at address `A` to a heap of length `Z` based at `H`, up to the access.
		# Phases 3, 4, 12 and 13 are the out-of-range path to address 0
		(def F local p4c_gst ((A Z H Q C X B class) (dummy t set)) wff
			#"(Q = mz \/ (Q = u1 /\ C = A) \/ (Q = u2 /\ E. t bk_quot63 A C t) \/ Q = Tb1 u1 \/ (Q = u4 /\ C = mz)) \/ ((paLT A bk_half64 /\ (Q = Tb1 u2 \/ (Q = Tb0 (Tb1 u1) /\ C = A) \/ (Q = Tb1 (Tb1 u1) /\ (C = A /\ X = Z)) \/ (Q = u8 /\ bk_ltDiff A Z C))) \/ (Q = Tb1 u4 /\ bk_ltResult A Z C) \/ (Q = Tb0 (Tb1 u2) /\ (bk_ltResult A Z C /\ X = u1)) \/ (Q = Tb1 (Tb1 u2) /\ (C = mz -> paLT A Z)) \/ Q = Tb0 (Tb0 (Tb1 u1)) \/ (Q = Tb1 (Tb0 (Tb1 u1)) /\ C = mz)) \/ (paLT A Z /\ (Q = Tb0 (Tb1 (Tb1 u1)) \/ (Q = Tb1 (Tb1 (Tb1 u1)) /\ B = H) \/ (Q = u10 /\ (B = H /\ C = A))))")
		# Byte load / store with the heap declared at `i` (argument `x`) and address `va` (argument `y`); in the last phase rax
		# has the octet loaded, or the one to store, the value of argument `z`
		(def F local p4c_phByte ((L D class) (c0 set) (J M T Q class) (r m set) (dummy a f g i k s u va vm w x y z set)) wff
			#"E. f E. a E. k E. x E. y E. i E. g E. w E. s E. vm E. va (((bk_node L J M T = ir_op f a k /\ (f = ir_fLoad8 /\ a = ir_l2 x y) \/ E. z (bk_node L J M T = ir_eff f a k /\ (f = ir_eStore8 /\ a = ir_l3 x y z))) /\ p4c_here L D c0 J M T g w s m) /\ ((p4c_direct L D J M T x i /\ (ir_look g x vm /\ ir_look g y va)) /\ (p4c_gst va (p4_hlen D i) (p4c_ha L D i) Q (x_reg r x_rcx) (x_reg r x_rax) (x_reg r x_rdx) \/ (Q = Tb1 u8 /\ (paLT va (p4_hlen D i) /\ (f = ir_fLoad8 /\ fe_hb w va (x_reg r x_rax) \/ ((x_reg r x_rdx = p4c_ha L D i /\ x_reg r x_rcx = va) /\ E. z E. u ((a = ir_l3 x y z /\ ir_look g z u) /\ x_reg r x_rax = u))))))))")
		# Slot `K` with bank `r` and memory `m` is in a phase of its node
		(def F local p4c_ph ((L D class) (c0 set) (K class) (r m set) (dummy M T j q set)) wff
			#"E. j E. M E. T E. q ((K = p4c_idx L j M T q /\ ((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q))) /\ (((p4c_phImm L D c0 j M T q r m \/ (p4c_phBin L D c0 j M T q r m \/ p4c_phLt L D c0 j M T q r m)) \/ (p4c_phMem L D c0 j M T q r m \/ (p4c_phExit L D c0 j M T q r m \/ (p4c_phJmp L D c0 j M T q r m \/ p4c_phBr L D c0 j M T q r m)))) \/ (p4c_phUn L D c0 j M T q r m \/ p4c_phByte L D c0 j M T q r m)))")
		# The simulation invariant: at the entry, at address 0 (after a table index or an octet address out of range; no
		# instruction there), at a slot start in a phase, or in the NOP padding of slot `k` with the next slot's phase; the
		# remaining trace is `tr`
		(def F local p4c_inv ((L D class) (c0 tr t set) (dummy i j k m p r set)) wff
			#"E. p E. r E. m (a64_cfg p r m tr t /\ ((x_state m p r /\ p4c_mem L D m) /\ ((p = x_entry /\ p4c_ph L D c0 mz r m) \/ p = mz \/ E. k (p = bk_addr k /\ p4c_ph L D c0 k r m) \/ E. k E. j ((word_below (p4c_total L) k /\ (pNat j /\ paLT j bk_ten)) /\ (p = pAdd (bk_addr k) j /\ (bytes_seq (x_at (p4c_E L D) k) bk_ten /\ (A. i (pNat i -> ~ paLT i j -> paLT i bk_ten -> x_at (x_at (p4c_E L D) k) i = bk_nopB) /\ p4c_ph L D c0 (ms k) r m)))))))")
		# What every invariant configuration satisfies: successors keep the invariant, and an `exit` there is a source `exit`
		# with the same status
		(def F local p4c_next ((L D class) (c0 tr t set) (dummy bit m p r t2 u set)) wff
			#"A. t2 (iterEdge t t2 p4c_step -> p4c_inv L D c0 tr t2) /\ A. p A. r A. m A. u A. bit (a64_cfg p r m u t -> x_exitStep m p r bit -> bk_exits L c0 bit)")))
