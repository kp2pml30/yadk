# Transpiled once from R3.2.1/lower/defs.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 lower defs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 stage R3.3.1 writer writer) F) R3.2.1/stage/R3.3.1/writer/writer:)
		(prefix (only (R3.2.1 stage R2.1.1 slice) F) R3.2.1/stage/R2.1.1/slice:)
		(prefix (only (R2.5.1 quote quote) F) R2.5.1/quote/quote:))
	(export F)
	(begin
		(define F (unit "R3.2.1/lower/defs"))
		(import-unit F R3.2.1/stage/R3.3.1/writer/writer:F)
		(import-unit F R3.2.1/stage/R2.1.1/slice:F)
		(import-unit F R2.5.1/quote/quote:F)
		# Tail of a statement list: `<w, v>` steps to `v`
		(def F lw_tl ((dummy u v w set)) class #"relationClass u v (E. w zOp w v u)")
		# `l` is the statement list `L` after dropping its first `j` statements
		(def F lw_rest ((L class) (j l set) (dummy z set)) wff #"E. z (z = L /\ foldVal z lw_tl j l)")
		# Number of statements: the drop count that reaches the empty list
		(def F lw_len ((L class) (dummy l n set)) class #"pThe (pAb n (E. l (lw_rest L n l /\ zEmpty l)))")
		# Value of the operand `X` at type `T` (the unique one of an accepted block)
		(def F lw_val ((G X T class) (dummy v z set)) class #"{z | E. v (quote_val G X T v /\ z es. v)}")
		# Offset and count of statement `J`
		(def F lw_offset ((G L J class) (dummy h j l r w x y z set)) class
			#"{z | E. j E. l E. w E. r E. h E. x E. y ((j = J /\ lw_rest L j l) /\ (zOp w r l /\ (w = quote_write1 h x y /\ z ec. lw_val G x quote_tyWord)))}")
		(def F lw_count ((G L J class) (dummy h j l r w x y z set)) class
			#"{z | E. j E. l E. w E. r E. h E. x E. y ((j = J /\ lw_rest L j l) /\ (zOp w r l /\ (w = quote_write1 h x y /\ z ec. lw_val G y quote_tyWord)))}")
		# Exit status: the bit operand of `exit`
		(def F lw_bit ((G X class)) class #"lw_val G X quote_tyBit")
		# Instruction `Q` of segment `J` has tag `T`, value `V` and relocation flag `F`. Statement `J < k` lowers to `mov rax, 1; mov rdi, 1; mov rsi, base + offset; mov rdx, count; syscall`, the last segment `J = k` to `mov rax, 60; mov rdi, bit; syscall`
		(def F lw_ins ((G L X J Q T V F class)) wff
			#"(pNat J /\ paLT J (lw_len L)) /\ ((((Q = mz /\ T = x_movRax) /\ (V = u1 /\ F = mz)) \/ ((Q = u1 /\ T = x_movRdi) /\ (V = u1 /\ F = mz))) \/ (((Q = u2 /\ T = x_movRsi) /\ (V = lw_offset G L J /\ F = u1)) \/ ((Q = Tb1 u1 /\ T = x_movRdx) /\ (V = lw_count G L J /\ F = mz))) \/ ((Q = u4 /\ T = x_syscall) /\ (V = mz /\ F = mz))) \/ J = lw_len L /\ ((((Q = mz /\ T = x_movRax) /\ (V = x_exitNr /\ F = mz)) \/ ((Q = u1 /\ T = x_movRdi) /\ (V = lw_bit G X /\ F = mz))) \/ ((Q = u2 /\ T = x_syscall) /\ (V = mz /\ F = mz)))")
		(def F lw_five () class #"Tb1 u2")
		# Instruction `q` of segment `j` has index `5 j + q`
		(def F lw_idx ((J Q class)) class #"pAdd (pMul J lw_five) Q")
		(def F lw_T ((G L X class) (dummy f i j q t v set)) class
			#"relationClass i t (E. j E. q E. v E. f (i = lw_idx j q /\ lw_ins G L X j q t v f))")
		(def F lw_V ((G L X class) (dummy f i j q t v set)) class
			#"relationClass i v (E. j E. q E. t E. f (i = lw_idx j q /\ lw_ins G L X j q t v f))")
		(def F lw_F ((G L X class) (dummy f i j q t v set)) class
			#"relationClass i f (E. j E. q E. t E. v (i = lw_idx j q /\ lw_ins G L X j q t v f))")
		(def F lw_N ((L class)) class #"lw_idx (lw_len L) (Tb1 u1)")
		# Address and effective immediate of lowered instruction `K`; `lw_rip G L X (lw_N L)` is the data base
		(def F lw_rip ((G L X K class)) class #"wr_rip (lw_T G L X) K")
		(def F lw_imm ((G L X K class)) class #"wr_imm (lw_T G L X) (lw_V G L X) (lw_F G L X) (lw_N L) K")
		# The lowered ELF image: R3.3.1's writer on the lowered instructions and the initial octets `D`
		(def F lw_image ((D G L X class)) class #"wr_image (lw_T G L X) (lw_V G L X) (lw_F G L X) (lw_N L) D")
		# Supported input: accepted, and the file size, in natural arithmetic, within R3.3.1's bound of 2^31 octets
		(def F lw_ok ((M D G L X class)) wff
			#"quote_accepted M D G L X /\ paLT (wr_size (lw_T G L X) (lw_N L) D) (ms u80000000)")
		# One target step on configurations `<rip, <bank, remaining trace>>`: a silent `mov`, or a returning write whose event heads the remaining trace
		(def F lw_step ((Mi class) (dummy b d e i j l p p2 r r2 t t2 u v w z set)) class
			#"relationClass u w (E. p E. r E. t E. p2 E. r2 E. t2 ((u = quote_pair p (quote_pair r t) /\ w = quote_pair p2 (quote_pair r2 t2)) /\ ((t2 = t /\ E. i E. j E. v E. l x_movStep Mi p r i j v l p2 r2) \/ E. b E. z E. d E. e (x_emitStep Mi p r p2 r2 b z d e /\ zOp e t2 t))))")
		# `w` is reached in `n` steps from rip `p`, bank `r` and trace `tr`
		(def F lw_reach ((Mi class) (p r tr n w set) (dummy c set)) wff
			#"E. c (c = quote_pair p (quote_pair r tr) /\ foldVal c (lw_step Mi) n w)")
		# A run from `<p, <r, tr>>` that emits exactly `tr` and then makes the Linux `exit` call with status `bit`
		(def F lw_trun ((Mi class) (p r tr bit set) (dummy n q s t w set)) wff
			#"E. n E. w E. q E. s E. t ((lw_reach Mi p r tr n w /\ (w = quote_pair q (quote_pair s t) /\ zEmpty t)) /\ x_exitStep Mi q s bit)")
		# Some `mov` step exists at rip `q`, bank `s`
		(def F lw_movable ((Mi class) (q s set) (dummy i j l q2 s2 v set)) wff
			#"E. i E. j E. v E. l E. q2 E. s2 x_movStep Mi q s i j v l q2 s2")
		# A write request within the Linux count cap is fetched at rip `q`, bank `s`, and every admissible host response has a step
		(def F lw_writable ((Mi class) (q s set) (dummy b d e s2 z set)) wff
			#"E. b ((x_trap Mi q (pAdd q u2) /\ (x_request Mi s b /\ sys_fits (x_reg s x_rdx))) /\ A. z A. d (sys_response b (x_reg s x_rdx) z d -> E. e E. s2 x_emitStep Mi q s (pAdd q u2) s2 b z d e))")
		# Simulation invariant. Segment `J` and phase `Q` are a valid instruction position
		(def F lw_seg ((L J Q class)) wff
			#"(pNat J /\ paLT J (lw_len L)) /\ (pNat Q /\ paLT Q lw_five) \/ J = lw_len L /\ (pNat Q /\ paLT Q (Tb1 u1))")
		# Registers loaded by the phases of segment `J` before phase `Q` hold their immediates
		(def F lw_regs ((G L X J Q R class)) wff
			#"((paLT mz Q -> x_reg R x_rax = lw_imm G L X (lw_idx J mz)) /\ (paLT u1 Q -> x_reg R x_rdi = lw_imm G L X (lw_idx J u1))) /\ ((paLT u2 Q -> x_reg R x_rsi = lw_imm G L X (lw_idx J u2)) /\ (paLT (Tb1 u1) Q -> x_reg R x_rdx = lw_imm G L X (lw_idx J (Tb1 u1))))")
		# The source, run from `<L, tr>` in world `s` (handle `h` holds `D`), reaches `<l, t>` after `j` statements
		(def F lw_src ((M D G L class) (s h tr j l t set) (dummy d y z set)) wff
			#"E. d E. z E. y ((d = D /\ z = quote_pair L tr) /\ (y = quote_pair l t /\ foldVal z (quote_runStep quote_anyHost M G s h d) j y))")
		# After `n` target steps from the entry with trace `tr` the configuration is `c`
		(def F lw_inv ((M D G L X class) (s h tr n c set) (dummy j l p q r t set)) wff
			#"E. j E. q E. p E. r E. t E. l (((c = quote_pair p (quote_pair r t) /\ n = lw_idx j q) /\ (lw_seg L j q /\ p = lw_rip G L X n)) /\ ((x_state (lw_image D G L X) p r /\ lw_regs G L X j q r) /\ (lw_rest L j l /\ lw_src M D G L s h tr j l t)))")))
