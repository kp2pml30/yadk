# Transpiled once from R3.2.2/bk/defs.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 bk defs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 a64 model) F) R3.2.2/a64/model:)
		(prefix (only (R3.2.2 stage R2.3.2b yair irTyping) F) R3.2.2/stage/R2.3.2b/yair/irTyping:)
		(prefix (only (R2.3.3 stage R1.1.1 laws laws) F) R2.3.3/stage/R1.1.1/laws/laws:)
		(prefix (only (R3.2.2 stage R3.3.1 writer writer) F) R3.2.2/stage/R3.3.1/writer/writer:))
	(export F)
	(begin
		(define F (unit "R3.2.2/bk/defs"))
		(import-unit F R3.2.2/a64/model:F)
		(import-unit F R3.2.2/stage/R2.3.2b/yair/irTyping:F)
		(import-unit F R2.3.3/stage/R1.1.1/laws/laws:F)
		(import-unit F R3.2.2/stage/R3.3.1/writer/writer:F)
		# Lists are `zOp` chains ending in an empty set (`ir_pair` of sets is `zOp`); `bk_tl` drops the head
		(def F bk_tl ((dummy u v w set)) class #"relationClass u v (E. w zOp w v u)")
		(def F bk_drop ((L J class) (l set) (dummy j z set)) wff
			#"E. z E. j ((z = L /\ j = J) /\ foldVal z bk_tl j l)")
		(def F bk_nth ((L J X class) (dummy l r x set)) wff
			#"E. l E. r E. x ((bk_drop L J l /\ x = X) /\ zOp x r l)")
		(def F bk_len ((L class) (dummy l n set)) class #"pThe (pAb n (E. l (bk_drop L n l /\ zEmpty l)))")
		# `L` is a list of `N` elements
		(def F bk_list ((L N class) (dummy l set)) wff #"pNat N /\ E. l (bk_drop L N l /\ zEmpty l)")
		(def F bk_at ((L J class) (dummy j x z set)) class
			#"{z | E. j E. x ((j = J /\ bk_nth L j x) /\ z es. x)}")
		(def F bk_fst ((X class) (dummy a b x z set)) class
			#"{z | E. x E. a E. b ((x = X /\ zOp a b x) /\ z es. a)}")
		(def F bk_snd ((X class) (dummy a b x z set)) class
			#"{z | E. x E. a E. b ((x = X /\ zOp a b x) /\ z es. b)}")
		# Block `J` of the block list `L`: code value, signature, body; the program is the class of the listed blocks
		(def F bk_bv ((L J class)) class #"bk_fst (bk_at L J)")
		(def F bk_sig ((L J class)) class #"bk_fst (bk_snd (bk_at L J))")
		(def F bk_body ((L J class)) class #"bk_snd (bk_snd (bk_at L J))")
		(def F bk_nb ((L class)) class #"bk_len L")
		(def F bk_k ((L J class)) class #"bk_len (bk_sig L J)")
		(def F bk_prog ((L class) (dummy b j set)) class
			#"{b | E. j (word_below (bk_nb L) j /\ bk_nth L j b)}")
		# `q` is the entry a jump with argument indices `A` builds from environment `g` and world `w`: argument `t` of `k`
		# becomes entry cell `k - 1 - t`, then the world
		(def F bk_argv ((g A w q set) (dummy i l n t u y set)) wff
			#"A. t (word_below (bk_len A) t -> E. y E. u ((bk_nth A t y /\ ir_look g y u) /\ E. i (pAdd (pAdd i t) u1 = bk_len A /\ bk_nth q i u))) /\ E. l E. n (bk_drop q (bk_len A) l /\ (zOp w n l /\ zEmpty n))")
		# De Bruijn index `N` as an `ir_s` numeral
		(def F bk_irs ((dummy u v set)) class #"relationClass u v (v = ir_s u)")
		(def F bk_num ((N class) (dummy n v y z set)) class
			#"{y | E. z E. n E. v ((z = cz /\ n = N) /\ (foldVal z bk_irs n v /\ y es. v))}")
		# Node `M` of the body of block `J`: follow the continuation of `M` operations
		(def F bk_nx ((dummy a f u v set)) class #"relationClass u v (E. f E. a u = ir_op f a v)")
		(def F bk_node ((L J M class) (dummy b m t z set)) class
			#"{z | E. b E. m E. t ((b = bk_body L J /\ m = M) /\ (foldVal b bk_nx m t /\ z es. t))}")
		(def F bk_isOp ((T class) (dummy a f k set)) wff #"E. f E. a E. k T = ir_op f a k")
		# `N` is the position of the terminator of block `J`
		(def F bk_chain ((L J N class) (dummy i set)) wff
			#"pNat N /\ (~ bk_isOp (bk_node L J N) /\ A. i (word_below N i -> bk_isOp (bk_node L J i)))")
		(def F bk_n ((L J class) (dummy m set)) class #"pThe (pAb m (bk_chain L J m))")
		# Word types; static type `T` of index `N` at node `M` of block `J`: a result, or a parameter
		(def F bk_wordTy ((T class)) wff #"T = ir_tWord ir_w1 \/ T = ir_tWord ir_w64")
		(def F bk_resTy ((X T class) (dummy a f k l s v set)) wff
			#"E. f E. a E. k (X = ir_op f a k /\ ((E. l f = ir_fConst1 l /\ T = ir_tWord ir_w1) \/ (E. l f = ir_fConst64 l /\ T = ir_tWord ir_w64) \/ (f = ir_fEq64 /\ T = ir_tWord ir_w1) \/ ((f = ir_fAdd64 \/ f = ir_fSub64) /\ T = ir_tWord ir_w64) \/ E. v E. s (f = ir_fAddr v s /\ T = ir_tCode s)))")
		(def F bk_ty ((L J M N T class) (dummy i set)) wff
			#"(paLT N M /\ E. i (pAdd (pAdd i N) u1 = M /\ bk_resTy (bk_node L J i) T)) \/ (~ paLT N M /\ E. i (pAdd M i = N /\ bk_nth (bk_sig L J) i T))")
		# `X` is an index below `K + M` of static type `T`
		(def F bk_arg ((L J M X T class) (dummy n set)) wff
			#"E. n (X = bk_num n /\ (paLT n (pAdd (bk_k L J) M) /\ bk_ty L J M n T))")
		(def F bk_argWord ((L J M X class) (dummy t set)) wff #"E. t (bk_wordTy t /\ bk_arg L J M X t)")
		# Supported operations at node `M`
		(def F bk_opOk ((L J M class) (dummy a b f j k l s v x y set)) wff
			#"E. f E. a E. k (bk_node L J M = ir_op f a k /\ ( E. l ((f = ir_fConst1 l /\ a = cz) /\ word_below word_mod1 l) \/ E. l ((f = ir_fConst64 l /\ a = cz) /\ word_below word_mod64 l) \/ ((f = ir_fEq64 \/ f = ir_fAdd64 \/ f = ir_fSub64) /\ E. x E. y (a = ir_l2 x y /\ (bk_arg L J M x (ir_tWord ir_w64) /\ bk_arg L J M y (ir_tWord ir_w64)))) \/ E. v E. s ((f = ir_fAddr v s /\ a = cz) /\ E. j E. b (word_below (bk_nb L) j /\ bk_at L j = ir_block v s b))))")
		# A direct jump at node `M`: `X` names an `addr` result of this block, at most 4 word arguments, temporaries fit
		(def F bk_jmpOk ((L J M X A class) (dummy i j k n s t v y set)) wff
			#"E. n E. i E. v E. s E. k ((X = bk_num n /\ pAdd (pAdd i n) u1 = M) /\ (bk_node L J i = ir_op (ir_fAddr v s) cz k /\ E. j (word_below (bk_nb L) j /\ bk_bv L j = v))) /\ (bk_list A (bk_len A) /\ (paLT (bk_len A) (Tb1 u2) /\ paLT (pAdd (pAdd (bk_k L J) M) (bk_len A)) (Tb0 (Tb0 (Tb1 u1))))) /\ A. t (word_below (bk_len A) t -> E. y (bk_nth A t y /\ bk_argWord L J M y))")
		# Supported terminators: `exit`, a direct jump, a branch between two direct jumps
		(def F bk_termOk ((L J class) (dummy a a1 a2 b c x x1 x2 set)) wff
			#"E. x (bk_node L J (bk_n L J) = ir_exit x /\ bk_arg L J (bk_n L J) x (ir_tWord ir_w1)) \/ E. x E. a (bk_node L J (bk_n L J) = ir_jmp x a /\ bk_jmpOk L J (bk_n L J) x a) \/ E. x E. b E. c (bk_node L J (bk_n L J) = ir_br x b c /\ (bk_arg L J (bk_n L J) x (ir_tWord ir_w1) /\ E. x1 E. a1 E. x2 E. a2 ((b = ir_jmp x1 a1 /\ c = ir_jmp x2 a2) /\ (bk_jmpOk L J (bk_n L J) x1 a1 /\ bk_jmpOk L J (bk_n L J) x2 a2))))")
		# Block `J` is supported: word parameters, supported nodes, results fit the 11 value registers
		(def F bk_blockOk ((L J class) (dummy b i m n s t v set)) wff
			#"E. v E. s E. b (bk_at L J = ir_block v s b) /\ (bk_list (bk_sig L J) (bk_k L J) /\ A. i (word_below (bk_k L J) i -> E. t (bk_nth (bk_sig L J) i t /\ bk_wordTy t))) /\ (E. n (bk_chain L J n /\ paLT (pAdd (bk_k L J) n) (Tb0 (Tb0 (Tb1 u1)))) /\ (A. m (word_below (bk_n L J) m -> bk_opOk L J m) /\ bk_termOk L J))")
		# The source fragment: a nonempty list of supported blocks with distinct code values, block 0 without parameters, validated
		(def F bk_src ((L class) (dummy i j set)) wff
			#"(bk_list L (bk_nb L) /\ paLT mz (bk_nb L)) /\ (A. j (word_below (bk_nb L) j -> bk_blockOk L j) /\ ((A. i A. j (word_below (bk_nb L) i -> word_below (bk_nb L) j -> bk_bv L i = bk_bv L j -> i = j) /\ bk_sig L mz = cz) /\ ir_valid (bk_prog L)))")
		# Value registers: slot `S` is GPR `5 + S` (rbp, rsi, rdi, r8..r15); slot of index `X` at node `M` is `K + M - 1 - X`
		(def F bk_reg ((S class)) class #"pAdd (Tb1 u2) S")
		(def F bk_slotOf ((K M X class) (dummy n s set)) class
			#"pThe (pAb s (E. n (X = bk_num n /\ pAdd (pAdd s n) u1 = pAdd K M)))")
		(def F bk_regOf ((K M X class)) class #"bk_reg (bk_slotOf K M X)")
		# Code value named by the `addr` result `X` at node `M`, and the block holding it
		(def F bk_addrOf ((L J M X class) (dummy i k n s v z set)) class
			#"{z | E. n E. i E. v E. s E. k (((X = bk_num n /\ pAdd (pAdd i n) u1 = M) /\ bk_node L J i = ir_op (ir_fAddr v s) cz k) /\ z es. v)}")
		(def F bk_tgt ((L J M X class) (dummy j set)) class
			#"pThe (pAb j (word_below (bk_nb L) j /\ bk_bv L j = bk_addrOf L J M X))")
		# Ten-octet slots: an instruction followed by `NOP`s
		(def F bk_ten () class #"x_lenMov")
		(def F bk_nopB () class #"Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u2)))))")
		(def F bk_pad ((N class) (dummy b i set)) class #"relationClass i b (word_below N i /\ b = bk_nopB)")
		(def F bk_hi ((G class)) class #"wr_ite (paLT G u8) mz u1")
		(def F bk_lo ((G class) (dummy l set)) class #"pThe (pAb l (pAdd (pMul u8 (bk_hi G)) l = G))")
		(def F bk_e2 ((B C class)) class
			#"bytes_cat (bytes_cat (bytes_one B) u1 (bytes_one C)) u2 (bk_pad u8)")
		(def F bk_e3 ((B C D class)) class
			#"bytes_cat (bytes_cat (bytes_cat (bytes_one B) u1 (bytes_one C)) u2 (bytes_one D)) (Tb1 u1) (bk_pad (Tb1 (Tb1 u1)))")
		(def F bk_eMovI ((G X class)) class
			#"bytes_cat (bytes_cat (bytes_one (a64_rex mz (bk_hi G))) u1 (bytes_one (pAdd x_movRax (bk_lo G)))) u2 (wr_le64 X)")
		(def F bk_eMovR ((S D class)) class
			#"bk_e3 (a64_rex (bk_hi S) (bk_hi D)) (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))) (a64_modrm (bk_lo S) (bk_lo D))")
		(def F bk_eAdd ((S D class)) class
			#"bk_e3 (a64_rex (bk_hi S) (bk_hi D)) u1 (a64_modrm (bk_lo S) (bk_lo D))")
		(def F bk_eSub ((S D class)) class
			#"bk_e3 (a64_rex (bk_hi S) (bk_hi D)) (Tb1 (Tb0 (Tb0 (Tb1 u2)))) (a64_modrm (bk_lo S) (bk_lo D))")
		(def F bk_eJrcxz ((B class)) class #"bk_e2 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))) B")
		(def F bk_eJmp () class
			#"bk_e2 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))) (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))))")
		(def F bk_eSys () class #"bk_e2 x_escape x_syscall")
		(def F bk_eNop () class #"bk_pad bk_ten")
		# Prefix sums `F 0 + ... + F (N - 1)` of a graph `F` over the naturals
		(def F bk_sumStep ((F class) (dummy j m o p s t set)) class
			#"relationClass s t (E. j E. o E. m E. p ((zOp j o s /\ zOp m p t) /\ (zSucc j m /\ p = pAdd o (x_at F j))))")
		(def F bk_sum ((F N class) (dummy e i n o v z set)) class
			#"{i | E. z E. e E. n E. v E. o (((zEmpty e /\ zOp e e z) /\ (n = N /\ foldVal z (bk_sumStep F) n v)) /\ (zOp n o v /\ i es. o))}")
		# Slot counts: a jump with `k` arguments takes `2 k + 2` slots
		(def F bk_jsz ((A class)) class #"pAdd (Tb0 (bk_len A)) u2")
		(def F bk_size ((L J M class) (dummy a a1 a2 f k l n s v x x1 x2 set)) class
			#"pThe (pAb n ( E. f E. a E. k (bk_node L J M = ir_op f a k /\ ( ((E. l f = ir_fConst1 l \/ E. l f = ir_fConst64 l) \/ E. v E. s f = ir_fAddr v s) /\ n = u1 \/ (f = ir_fAdd64 \/ f = ir_fSub64) /\ n = Tb1 u1 \/ f = ir_fEq64 /\ n = Tb1 u2)) \/ E. x (bk_node L J M = ir_exit x /\ n = Tb1 u1) \/ E. x E. a (bk_node L J M = ir_jmp x a /\ n = bk_jsz a) \/ E. x E. x1 E. a1 E. x2 E. a2 (bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) /\ n = pAdd u2 (pAdd (bk_jsz a1) (bk_jsz a2)))))")
		(def F bk_szG ((L J class) (dummy m s set)) class #"relationClass m s (s = bk_size L J m)")
		(def F bk_no ((L J M class)) class #"bk_sum (bk_szG L J) M")
		(def F bk_bsz ((L J class)) class #"bk_no L J (ms (bk_n L J))")
		(def F bk_bszG ((L class) (dummy j s set)) class #"relationClass j s (s = bk_bsz L j)")
		(def F bk_bs ((L J class)) class #"bk_sum (bk_bszG L) J")
		(def F bk_total ((L class)) class #"bk_bs L (bk_nb L)")
		# Slot index of phase `Q` of node `M` of block `J`, and its address after the entry `mov`
		(def F bk_idx ((L J M Q class)) class #"pAdd (bk_bs L J) (pAdd (bk_no L J M) Q)")
		(def F bk_T0 ((dummy i t set)) class #"relationClass i t (i = mz /\ t = x_movRax)")
		(def F bk_Z0 ((dummy i t set)) class #"relationClass i t (i = mz /\ t = mz)")
		(def F bk_base () class #"wr_rip bk_T0 u1")
		(def F bk_addr ((K class)) class #"pAdd bk_base (pMul bk_ten K)")
		# Jump code at phase offset `O`: copy the arguments to temporaries `D + t`, then to slots `t`, then `jmp` to the target
		(def F bk_jcode ((L J M X A O Q E class) (dummy t set)) wff
			#"E. t ((word_below (bk_len A) t /\ Q = pAdd O t) /\ E = bk_eMovR (bk_regOf (bk_k L J) M (bk_at A t)) (bk_reg (pAdd (pAdd (bk_k L J) M) t))) \/ E. t ((word_below (bk_len A) t /\ Q = pAdd O (pAdd (bk_len A) t)) /\ E = bk_eMovR (bk_reg (pAdd (pAdd (bk_k L J) M) t)) (bk_reg t)) \/ (Q = pAdd O (Tb0 (bk_len A)) /\ E = bk_eMovI x_rcx (bk_addr (bk_bs L (bk_tgt L J M X)))) \/ (Q = pAdd O (pAdd (Tb0 (bk_len A)) u1) /\ E = bk_eJmp)")
		# Phase `Q` of node `M` of block `J` is the slot `E`
		(def F bk_ins ((L J M Q E class) (dummy a a1 a2 f k l s v x x1 x2 y set)) wff
			#"E. f E. a E. k (bk_node L J M = ir_op f a k /\ ( E. l ((f = ir_fConst1 l \/ f = ir_fConst64 l) /\ (Q = mz /\ E = bk_eMovI (bk_reg (pAdd (bk_k L J) M)) l)) \/ E. v E. s (f = ir_fAddr v s /\ (Q = mz /\ E = bk_eNop)) \/ E. x E. y (a = ir_l2 x y /\ ( (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) /\ (Q = mz /\ E = bk_eMovR (bk_regOf (bk_k L J) M x) x_rcx) \/ f = ir_fAdd64 /\ (Q = u1 /\ E = bk_eAdd (bk_regOf (bk_k L J) M y) x_rcx) \/ (f = ir_fSub64 \/ f = ir_fEq64) /\ (Q = u1 /\ E = bk_eSub (bk_regOf (bk_k L J) M y) x_rcx) \/ (f = ir_fAdd64 \/ f = ir_fSub64) /\ (Q = u2 /\ E = bk_eMovR x_rcx (bk_reg (pAdd (bk_k L J) M)))) \/ f = ir_fEq64 /\ ((Q = u2 /\ E = bk_eMovI (bk_reg (pAdd (bk_k L J) M)) u1) \/ (Q = Tb1 u1 /\ E = bk_eJrcxz (Tb0 (Tb1 (Tb0 (Tb0 u1))))) \/ (Q = u4 /\ E = bk_eMovI (bk_reg (pAdd (bk_k L J) M)) mz))))) \/ E. x (bk_node L J M = ir_exit x /\ ( (Q = mz /\ E = bk_eMovR (bk_regOf (bk_k L J) M x) x_rdi) \/ (Q = u1 /\ E = bk_eMovI x_rax x_exitNr) \/ (Q = u2 /\ E = bk_eSys))) \/ E. x E. a (bk_node L J M = ir_jmp x a /\ bk_jcode L J M x a mz Q E) \/ E. x E. x1 E. a1 E. x2 E. a2 (bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) /\ ( (Q = mz /\ E = bk_eMovR (bk_regOf (bk_k L J) M x) x_rcx) \/ (Q = u1 /\ E = bk_eJrcxz (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb0 u1)))) (bk_len a1)) (Tb0 (Tb0 (Tb1 (Tb1 u1)))))) \/ bk_jcode L J M x1 a1 u2 Q E \/ bk_jcode L J M x2 a2 (pAdd u2 (bk_jsz a1)) Q E))")
		# The slot table and the code: slot `k` holds `x_at (bk_E L) k`, at octets `10 k .. 10 k + 9`
		(def F bk_E ((L class) (dummy e i j m q set)) class
			#"relationClass i e (E. j E. m E. q ((i = bk_idx L j m q /\ (word_below (bk_nb L) j /\ (word_below (ms (bk_n L j)) m /\ word_below (bk_size L j m) q))) /\ bk_ins L j m q e))")
		(def F bk_code ((L class) (dummy b i j k set)) class
			#"relationClass i b (E. k E. j ((word_below (bk_total L) k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at (bk_E L) k) j b)))")
		# The ELF: R3.3.1's writer with one `mov rax, 0` at the entry, followed by the code in its data segment
		(def F bk_image ((L class)) class #"wr_image bk_T0 bk_Z0 bk_Z0 u1 (bk_code L)")
		(def F bk_ok ((L class)) wff #"bk_src L /\ wr_ok bk_T0 bk_Z0 bk_Z0 u1 (bk_code L)")
		(def F bk_error ((dummy z set)) class #"{z | z = ir_pair mz mz}")
		(def F bk_okv ((Y class) (dummy y z set)) class #"{z | E. y (y ec. Y /\ z = ir_pair u1 y)}")
		(def F bk_compile ((L class)) class #"wr_ite (bk_ok L) (bk_okv (bk_image L)) bk_error")
		# The source start: block 0 at its code value with an entry holding only the world `w`
		(def F bk_init ((L class) (c w set) (dummy e n v set)) wff
			#"E. v E. e E. n ((zOp v e c /\ zOp w n e) /\ (zEmpty n /\ v = bk_bv L mz))")))
