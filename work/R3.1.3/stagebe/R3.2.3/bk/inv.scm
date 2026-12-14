# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/inv.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk inv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk ltPred) F) R3.1.3/stagebe/R3.2.3/bk/ltPred:))
	(export F)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/inv"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/ltPred:F)
		# The node after a straight-line node `(M, T)`: the next spine node, or the next node of the then-arm
		(def F bk_fwM ((M T class)) class #"wr_ite (T = mz) (ms M) M")
		(def F bk_fwT ((T class)) class #"wr_ite (T = mz) mz (ms T)")
		# The 10 octets of slot `E` are fetchable at `P` in memory `m`
		(def F bk_slot ((m P E class) (dummy j set)) wff
			#"A. j (word_below bk_ten j -> x_fetch m (pAdd P j) /\ x_byte m (pAdd P j) = x_at E j)")
		# The executed source program
		(def F bk_mach ((L class)) class #"ir_machine word_V (bk_prog L)")
		# The source, started at `c0`, reaches an `exit` with status `bit`
		(def F bk_exits ((L class) (c0 bit set) (dummy c o set)) wff
			#"E. c E. o ((yReach (bk_mach L) c0 c /\ yRun (bk_mach L) c o) /\ yExit word_V o bit)")
		# Source position: block `J`, entered at configuration `c` reached from `c0`, runs at state `s` on term `T` with
		# environment `g` and world `w`; every outcome from `s` is an outcome of the block
		(def F bk_srcAt ((L class) (c0 set) (J T class) (g w s set) (dummy S b c e n o s0 t v z set)) wff
			#"E. v E. e E. c E. S E. b E. s0 (((v = bk_bv L J /\ zOp v e c) /\ yReach (bk_mach L) c0 c) /\ (((S = bk_sig L J /\ ir_typed word_V (bk_prog L) e S) /\ (b = bk_body L J /\ ir_start b e s0)) /\ (E. z E. n E. t ((zEmpty z /\ zEmpty n) /\ (t = T /\ ir_state z t g w n s)) /\ A. o (ir_out word_V (bk_prog L) s o -> ir_out word_V (bk_prog L) s0 o))))")
		# Memory `m` is a byte sequence of the image's length that keeps the image's octets below the data
		(def F bk_mem ((L D class) (m set) (dummy i set)) wff
			#"(x_seq m /\ x_len m = x_len (bk_image L D)) /\ A. i (pNat i -> paLT i (x_offset (bk_ca L mz)) -> x_at m i = x_at (bk_image L D) i)")
		# `x` is a value of type `y`; a handle is a declared one, of its declared element type
		(def F bk_val ((L D Y X class) (dummy e r w x y set)) wff
			#"E. y E. x ((y = Y /\ x = X) /\ ir_val word_V (bk_prog L) y x) /\ A. w A. e (Y = ir_tTable w e -> E. r (word_below (bk_nt D) r /\ (bk_th D r = X /\ bk_te D r = e)))")
		# Frame: every index below the environment size of node `(M, T)` holds a value of its static type, stored encoded in
		# its frame cell
		(def F bk_frame ((L D J M T class) (g m set) (dummy i x y set)) wff
			#"A. i (word_below (bk_en L J M T) i -> E. x E. y ((bk_nth g i x /\ bk_ty L J M T i y) /\ (bk_val L D y x /\ a64_rd m (bk_xa L (bk_en L J M T) (bk_num i)) (bk_enc L D y x))))")
		# World: every declared table cell holds a value of the declared type, stored encoded in its data cell
		(def F bk_world ((L D class) (w m set) (dummy h i r x y set)) wff
			#"A. r A. i (word_below (bk_nt D) r -> word_below (bk_ncell D) i -> E. x E. h E. y ((h = bk_th D r /\ table_cell w h i x) /\ ((y = bk_te D r /\ ir_val word_V (bk_prog L) y x) /\ a64_rd m (bk_ca L (pAdd bk_fs (pAdd (pMul r (bk_ncell D)) i))) (bk_enc L D y x))))")
		# At node `(M, T)` of block `J`: the source state, its environment in the frame and its world in the tables
		(def F bk_here ((L D class) (c0 set) (J M T class) (g w s m set)) wff
			#"bk_srcAt L c0 J (bk_node L J M T) g w s /\ (bk_frame L D J M T g m /\ bk_world L D w m)")
		# Phases of a node `(J, M, T)` at phase `Q`, bank `r`, memory `m`
		# A constant, `addr` or handle: rax gets the machine value `V`
		(def F bk_immV ((L D F V class) (dummy e h l s v set)) wff
			#"E. l ((F = ir_fConst1 l \/ F = ir_fConst64 l) /\ V = l) \/ E. v E. s (F = ir_fAddr v s /\ V = bk_cv L v) \/ E. h E. e (F = ir_fTable h e /\ V = bk_ta L D (bk_tix D h))")
		(def F bk_phImm ((L D class) (c0 set) (J M T Q class) (r m set) (dummy a f g k s v w set)) wff
			#"E. f E. a E. k E. g E. w E. s E. v ((bk_node L J M T = ir_op f a k /\ bk_here L D c0 J M T g w s m) /\ (bk_immV L D f v /\ (Q = mz \/ (Q = u1 /\ x_reg r x_rax = v))))")
		# `add`, `sub`, `eq` of the values `va`, `vb` of arguments `x`, `y`
		(def F bk_phBin ((L D class) (c0 set) (J M T Q class) (r m set) (dummy f g k s va vb w x y set)) wff
			#"E. f E. x E. y E. k E. g E. w E. s E. va E. vb (((bk_node L J M T = ir_op f (ir_l2 x y) k /\ (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64)) /\ bk_here L D c0 J M T g w s m) /\ ((ir_look g x va /\ ir_look g y vb) /\ (Q = mz \/ (Q = u1 /\ x_reg r x_rax = va) \/ (Q = u2 /\ (x_reg r x_rax = va /\ x_reg r x_rcx = vb)) \/ (Q = Tb1 u1 /\ (f = ir_fAdd64 /\ x_reg r x_rax = a64_wrap (pAdd va vb) \/ f = ir_fSub64 /\ (x_word (x_reg r x_rax) /\ a64_wrap (pAdd vb (x_reg r x_rax)) = va) \/ f = ir_fEq64 /\ (x_reg r x_rax = va /\ (x_word (x_reg r x_rcx) /\ a64_wrap (pAdd va (x_reg r x_rcx)) = vb)))) \/ (f = ir_fEq64 /\ ((Q = u4 /\ (x_reg r x_rax = u1 /\ (x_word (x_reg r x_rcx) /\ a64_wrap (pAdd va (x_reg r x_rcx)) = vb))) \/ (Q = Tb1 u2 /\ ~ va = vb) \/ (Q = Tb0 (Tb1 u1) /\ (va = vb /\ x_reg r x_rax = u1 \/ ~ va = vb /\ x_reg r x_rax = mz)))))))")
		(def F bk_phLt ((L D class) (c0 set) (J M T Q class) (r m set) (dummy f g k s va vb w x y set)) wff
			#"E. f E. x E. y E. k E. g E. w E. s E. va E. vb (((bk_node L J M T = ir_op f (ir_l2 x y) k /\ f = ir_fLtU64) /\ bk_here L D c0 J M T g w s m) /\ ((ir_look g x va /\ ir_look g y vb) /\ bk_ltState va vb Q (x_reg r x_rcx) (x_reg r x_rax) (x_reg r x_rdx)))")
		# Table `get` / `set` with table value `vt` (argument `x`) and index `vi` (argument `y`); a `set` stores `vz`
		# (argument `z`). Phases 3 and 4 are the out-of-range path to address 0
		(def F bk_phMem ((L D class) (c0 set) (J M T Q class) (r m set) (dummy a e f g k q s t u vi vt w x y z set)) wff
			#"E. f E. a E. k E. e E. x E. y E. g E. w E. s E. vt E. vi (((bk_node L J M T = ir_op f a k /\ (f = ir_fGet e /\ a = ir_l2 x y) \/ E. z (bk_node L J M T = ir_eff f a k /\ (f = ir_eSet e /\ a = ir_l3 x y z))) /\ bk_here L D c0 J M T g w s m) /\ ((ir_look g x vt /\ ir_look g y vi) /\ (Q = mz \/ (Q = u1 /\ x_reg r x_rcx = vi) \/ (Q = u2 /\ E. q E. t ((pNat q /\ (pNat t /\ paLT t (bk_ncell D))) /\ (vi = pAdd (pMul q (bk_ncell D)) t /\ x_reg r x_rcx = q))) \/ Q = Tb1 u1 \/ (Q = u4 /\ x_reg r x_rcx = mz) \/ (paLT vi (bk_ncell D) /\ (Q = Tb1 u2 \/ (Q = Tb0 (Tb1 u1) /\ x_reg r x_rcx = vi) \/ ((x_reg r x_rcx = vi /\ x_reg r x_rdx = bk_ta L D (bk_tix D vt)) /\ (Q = Tb1 (Tb1 u1) \/ (Q = u8 /\ (f = ir_fGet e /\ E. u (table_cell w vt vi u /\ x_reg r x_rax = bk_enc L D e u) \/ E. z E. u ((a = ir_l3 x y z /\ ir_look g z u) /\ x_reg r x_rax = bk_enc L D e u))))))))))")
		# `exit` of the bit `c`
		(def F bk_phExit ((L D class) (c0 set) (J M T Q class) (r m set) (dummy c g s w x set)) wff
			#"E. x E. g E. w E. s E. c ((bk_node L J M T = ir_exit x /\ bk_here L D c0 J M T g w s m) /\ (ir_look g x c /\ (Q = mz \/ (Q = u1 /\ x_reg r x_rdi = c) \/ (Q = u2 /\ (x_reg r x_rdi = c /\ x_reg r x_rax = x_exitNr)))))")
		# Jump through the code value `v` of `x` to a block of signature `S` with arguments `a`: argument `t` of `k` (entry
		# cell `k - 1 - t`) is stored encoded at its type in frame cell `en + t`, then in frame cell `t`; rcx holds the
		# target address
		(def F bk_jarg ((L D S a class) (g set) (T X class) (dummy i p u y set)) wff
			#"E. y E. u E. i E. p ((bk_nth a T y /\ ir_look g y u) /\ ((pAdd (pAdd i T) u1 = bk_len S /\ bk_nth S i p) /\ X = bk_enc L D p u))")
		(def F bk_phJmp ((L D class) (c0 set) (J M T Q class) (r m set) (dummy S X a g i m0 s t v w x set)) wff
			#"E. x E. a E. S E. g E. w E. s E. v (((bk_node L J M T = ir_jmp x a /\ bk_arg L J M T x (ir_tCode S)) /\ ((bk_srcAt L c0 J (bk_node L J M T) g w s /\ E. m0 bk_frame L D J M T g m0) /\ bk_world L D w m)) /\ (ir_look g x v /\ ( (Q = mz /\ bk_frame L D J M T g m) \/ (x_reg r x_rcx = bk_cv L v /\ ( E. i ((word_below (bk_len a) i /\ (Q = pAdd (pMul u2 i) u1 \/ (Q = pAdd (pMul u2 i) u2 /\ E. X (bk_jarg L D S a g i X /\ x_reg r x_rax = X)))) /\ (bk_frame L D J M T g m /\ A. t A. X (word_below i t -> bk_jarg L D S a g t X -> a64_rd m (bk_ca L (pAdd (bk_en L J M T) t)) X))) \/ E. i (((pNat i /\ ~ paLT (bk_len a) i) /\ (Q = pAdd (pMul u2 (pAdd (bk_len a) i)) u1 \/ (paLT i (bk_len a) /\ (Q = pAdd (pMul u2 (pAdd (bk_len a) i)) u2 /\ E. X (bk_jarg L D S a g i X /\ x_reg r x_rax = X))))) /\ A. t A. X (word_below (bk_len a) t -> bk_jarg L D S a g t X -> (paLT t i -> a64_rd m (bk_ca L t) X) /\ (~ paLT t i -> a64_rd m (bk_ca L (pAdd (bk_en L J M T) t)) X))))))))")
		# Branch on the bit `c`
		(def F bk_phBr ((L D class) (c0 set) (J M T Q class) (r m set) (dummy b c d g s w x set)) wff
			#"E. x E. b E. d E. g E. w E. s E. c ((bk_node L J M T = ir_br x b d /\ bk_here L D c0 J M T g w s m) /\ (ir_look g x c /\ (Q = mz \/ (Q = u1 /\ x_reg r x_rcx = c) \/ (Q = u2 /\ c = c1) \/ (Q = Tb1 u1 /\ (c = c1 /\ x_reg r x_rcx = bk_addr (bk_idx L J M u1 mz))) \/ (Q = u4 /\ c = cz) \/ (Q = Tb1 u2 /\ (c = cz /\ x_reg r x_rcx = bk_addr (bk_idx L J (ms M) mz mz))))))")
		# Slot `K` with bank `r` and memory `m` is in a phase of its node
		(def F bk_ph ((L D class) (c0 set) (K class) (r m set) (dummy M T j q set)) wff
			#"E. j E. M E. T E. q ((K = bk_idx L j M T q /\ ((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (bk_size L j M T) q))) /\ ((bk_phImm L D c0 j M T q r m \/ (bk_phBin L D c0 j M T q r m \/ bk_phLt L D c0 j M T q r m)) \/ (bk_phMem L D c0 j M T q r m \/ (bk_phExit L D c0 j M T q r m \/ (bk_phJmp L D c0 j M T q r m \/ bk_phBr L D c0 j M T q r m)))))")
		# The simulation invariant: at the entry, at address 0 (after an out-of-range table index; no instruction there), at a
		# slot start in a phase, or in the NOP padding of slot `k` with the next slot's phase; the remaining trace is `tr`
		(def F bk_inv ((L D class) (c0 tr t set) (dummy i j k m p r set)) wff
			#"E. p E. r E. m (a64_cfg p r m tr t /\ ((x_state m p r /\ bk_mem L D m) /\ ((p = x_entry /\ bk_ph L D c0 mz r m) \/ p = mz \/ E. k (p = bk_addr k /\ bk_ph L D c0 k r m) \/ E. k E. j ((word_below (bk_total L) k /\ (pNat j /\ paLT j bk_ten)) /\ (p = pAdd (bk_addr k) j /\ (bytes_seq (x_at (bk_E L D) k) bk_ten /\ (A. i (pNat i -> ~ paLT i j -> paLT i bk_ten -> x_at (x_at (bk_E L D) k) i = bk_nopB) /\ bk_ph L D c0 (ms k) r m)))))))")
		# What every invariant configuration satisfies: successors keep the invariant, and an `exit` there is a source `exit`
		# with the same status
		(def F bk_next ((L D class) (c0 tr t set) (dummy bit m p r t2 u set)) wff
			#"A. t2 (iterEdge t t2 a64_step -> bk_inv L D c0 tr t2) /\ A. p A. r A. m A. u A. bit (a64_cfg p r m u t -> x_exitStep m p r bit -> bk_exits L c0 bit)")))
