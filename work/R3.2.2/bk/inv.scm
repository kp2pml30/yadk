# Transpiled once from R3.2.2/bk/inv.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 bk inv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 bk enc) F) R3.2.2/bk/enc:)
		(prefix (only (R3.2.2 a64 sem) F) R3.2.2/a64/sem:))
	(export F)
	(begin
		(define F (unit "R3.2.2/bk/inv"))
		(import-unit F R3.2.2/bk/enc:F)
		(import-unit F R3.2.2/a64/sem:F)
		# The executed source program
		(def F bk_mach ((L class)) class #"ir_machine word_V (bk_prog L)")
		# The source, started at `c0`, reaches an `exit` with status `bit`
		(def F bk_exits ((L class) (c0 bit set) (dummy c o set)) wff
			#"E. c E. o ((yReach (bk_mach L) c0 c /\ yRun (bk_mach L) c o) /\ yExit word_V o bit)")
		# Source position: block `J`, entered at configuration `c` reached from `c0`, runs at state `s` on term `T` with
		# environment `g`; every outcome from `s` is an outcome of the block
		(def F bk_srcAt ((L class) (c0 set) (J T class) (g s set) (dummy S b c e n o s0 t v w z set)) wff
			#"E. v E. e E. c E. S E. b E. s0 E. w (((v = bk_bv L J /\ zOp v e c) /\ yReach (bk_mach L) c0 c) /\ (((S = bk_sig L J /\ ir_typed word_V (bk_prog L) e S) /\ (b = bk_body L J /\ ir_start b e s0)) /\ (ir_last e w /\ (E. z E. n E. t ((zEmpty z /\ zEmpty n) /\ (t = T /\ ir_state z t g w n s)) /\ A. o (ir_out word_V (bk_prog L) s o -> ir_out word_V (bk_prog L) s0 o)))))")
		# Every index below `K + M` holds a value of its static type
		(def F bk_tyEnv ((L J M class) (g set) (dummy i t x set)) wff
			#"A. i (word_below (pAdd (bk_k L J) M) i -> E. x (bk_nth g i x /\ E. t (bk_ty L J M i t /\ ir_val word_V (bk_prog L) t x)))")
		# Every word-typed index below `K + M` is in its slot register
		(def F bk_regEnv ((L J M class) (g r set) (dummy i s t x set)) wff
			#"A. i A. x A. s (word_below (pAdd (bk_k L J) M) i -> bk_nth g i x -> pAdd (pAdd s i) u1 = pAdd (bk_k L J) M -> E. t (bk_ty L J M i t /\ bk_wordTy t) -> x_reg r (bk_reg s) = x)")
		# Every `addr` result below node `M` holds its code value (jumps are resolved statically)
		(def F bk_addrEnv ((L J M class) (g set) (dummy i k n s v set)) wff
			#"A. i A. n A. v A. s A. k (pNat i -> pAdd (pAdd n i) u1 = M -> bk_node L J n = ir_op (ir_fAddr v s) cz k -> bk_nth g i v)")
		(def F bk_env ((L class) (c0 set) (J M T class) (g s set)) wff
			#"bk_srcAt L c0 J T g s /\ (bk_tyEnv L J M g /\ bk_addrEnv L J M g)")
		# Phases of an operation node; binary operations have arguments `x`, `y` with values `va`, `vb`
		(def F bk_phOp ((L class) (c0 set) (J M Q class) (r set) (dummy a f g k s va vb x y set)) wff
			#"E. f E. a E. k E. g E. s ((bk_node L J M = ir_op f a k /\ bk_env L c0 J M (bk_node L J M) g s) /\ ( (Q = mz /\ bk_regEnv L J M g r) \/ E. x E. y E. va E. vb (((a = ir_l2 x y /\ (ir_look g x va /\ ir_look g y vb)) /\ bk_regEnv L J M g r) /\ ( (Q = u1 /\ x_reg r x_rcx = va) \/ (Q = u2 /\ (f = ir_fAdd64 /\ x_reg r x_rcx = a64_wrap (pAdd va vb) \/ (f = ir_fSub64 \/ f = ir_fEq64) /\ (x_word (x_reg r x_rcx) /\ a64_wrap (pAdd vb (x_reg r x_rcx)) = va))) \/ (Q = Tb1 u1 /\ (f = ir_fEq64 /\ ((x_word (x_reg r x_rcx) /\ a64_wrap (pAdd vb (x_reg r x_rcx)) = va) /\ x_reg r (bk_reg (pAdd (bk_k L J) M)) = u1))) \/ (Q = u4 /\ (f = ir_fEq64 /\ ~ va = vb))))))")
		# Phases of `exit x` with the value `c` of `x`
		(def F bk_phExit ((L class) (c0 set) (J M Q class) (r set) (dummy c g s x set)) wff
			#"E. x E. g E. s E. c ((bk_node L J M = ir_exit x /\ bk_env L c0 J M (bk_node L J M) g s) /\ (ir_look g x c /\ ( (Q = mz /\ bk_regEnv L J M g r) \/ (Q = u1 /\ x_reg r x_rdi = c) \/ (Q = u2 /\ (x_reg r x_rdi = c /\ x_reg r x_rax = x_exitNr)))))")
		# Phases of the jump `T` laid out at phase offset `O` of node `M`: arguments to temporaries, temporaries to the
		# parameter slots, then rcx holds the target address
		(def F bk_phJmp ((L class) (c0 set) (J M T O Q class) (r set) (dummy a g i i2 s u x y set)) wff
			#"E. x E. a E. g E. s ((T = ir_jmp x a /\ bk_env L c0 J M T g s) /\ ( E. i ((word_below (bk_len a) i /\ Q = pAdd O i) /\ (bk_regEnv L J M g r /\ A. i2 A. y A. u (word_below i i2 -> bk_nth a i2 y -> ir_look g y u -> x_reg r (bk_reg (pAdd (pAdd (bk_k L J) M) i2)) = u))) \/ E. i ((pNat i /\ (paLT i (bk_len a) \/ i = bk_len a)) /\ (Q = pAdd O (pAdd (bk_len a) i) /\ A. i2 A. y A. u (word_below (bk_len a) i2 -> bk_nth a i2 y -> ir_look g y u -> ((paLT i2 i -> x_reg r (bk_reg i2) = u) /\ (~ paLT i2 i -> x_reg r (bk_reg (pAdd (pAdd (bk_k L J) M) i2)) = u))))) \/ (Q = pAdd O (pAdd (Tb0 (bk_len a)) u1) /\ (x_reg r x_rcx = bk_addr (bk_bs L (bk_tgt L J M x)) /\ A. i2 A. y A. u (word_below (bk_len a) i2 -> bk_nth a i2 y -> ir_look g y u -> x_reg r (bk_reg i2) = u)))))")
		# The first two phases of a branch: rcx gets the condition, then `jrcxz` to the else jump
		(def F bk_phBr ((L class) (c0 set) (J M Q class) (r set) (dummy a1 a2 c g s x x1 x2 set)) wff
			#"E. x E. x1 E. a1 E. x2 E. a2 E. g E. s E. c ((bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) /\ bk_env L c0 J M (bk_node L J M) g s) /\ ((ir_look g x c /\ bk_regEnv L J M g r) /\ (Q = mz \/ (Q = u1 /\ x_reg r x_rcx = c))))")
		# Bank `r` at the start of slot `K` is in a phase
		(def F bk_ph ((L class) (c0 set) (K class) (r set) (dummy a1 a2 j m q x x1 x2 set)) wff
			#"E. j E. m E. q ((K = bk_idx L j m q /\ (word_below (bk_nb L) j /\ (word_below (ms (bk_n L j)) m /\ word_below (bk_size L j m) q))) /\ ((bk_phOp L c0 j m q r \/ bk_phExit L c0 j m q r) \/ (bk_phJmp L c0 j m (bk_node L j m) mz q r \/ (bk_phBr L c0 j m q r \/ E. x E. x1 E. a1 E. x2 E. a2 (bk_node L j m = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) /\ (bk_phJmp L c0 j m (ir_jmp x1 a1) u2 q r \/ bk_phJmp L c0 j m (ir_jmp x2 a2) (pAdd u2 (bk_jsz a1)) q r))))))")
		# The simulation invariant: before the entry `mov`, at a slot start in a phase, or in the NOP padding of slot `k`
		# with the bank already in the phase of slot `k + 1`; the remaining trace is the initial `tr`
		(def F bk_inv ((L class) (c0 tr t set) (dummy i j k p r set)) wff
			#"E. p E. r (a64_cfg p r tr t /\ (x_state (bk_image L) p r /\ (p = x_entry \/ E. k (p = bk_addr k /\ bk_ph L c0 k r) \/ E. k E. j ((pNat k /\ paLT k (bk_total L)) /\ ((pNat j /\ paLT j bk_ten) /\ (p = pAdd (bk_addr k) j /\ (bytes_seq (x_at (bk_E L) k) bk_ten /\ (A. i (pNat i -> ~ paLT i j -> paLT i bk_ten -> x_at (x_at (bk_E L) k) i = bk_nopB) /\ bk_ph L c0 (ms k) r))))))))")
		# What every invariant configuration satisfies: successors keep the invariant, it steps or exits, and an `exit`
		# there is a source `exit` with the same status
		(def F bk_next ((L class) (c0 tr t set) (dummy bit p r t2 u set)) wff
			#"(A. t2 (iterEdge t t2 (a64_step (bk_image L)) -> bk_inv L c0 tr t2) /\ (E. t2 iterEdge t t2 (a64_step (bk_image L)) \/ E. p E. r E. bit (a64_cfg p r tr t /\ x_exitStep (bk_image L) p r bit))) /\ A. p A. r A. u A. bit (a64_cfg p r u t -> x_exitStep (bk_image L) p r bit -> bk_exits L c0 bit)")))
