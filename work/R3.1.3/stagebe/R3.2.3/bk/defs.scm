# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/defs.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk defs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.3 a64 model) F) R3.2.3/a64/model:)
		(prefix (only (R3.1.3 stage R2.3.2b yair irTyping) F) R3.1.3/stage/R2.3.2b/yair/irTyping:)
		(prefix (only (R2.3.3 stage R1.1.1 laws laws) F) R2.3.3/stage/R1.1.1/laws/laws:)
		(prefix (only (R3.2.2 stage R3.3.1 writer writer) F) R3.2.2/stage/R3.3.1/writer/writer:))
	(export F)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/defs"))
		(import-unit F R3.2.3/a64/model:F)
		(import-unit F R3.1.3/stage/R2.3.2b/yair/irTyping:F)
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
		# Node kinds
		(def F bk_isOp ((T class) (dummy a f k set)) wff #"E. f E. a E. k T = ir_op f a k")
		(def F bk_isEff ((T class) (dummy a f k set)) wff #"E. f E. a E. k T = ir_eff f a k")
		(def F bk_isBr ((T class) (dummy b c i set)) wff #"E. i E. b E. c T = ir_br i b c")
		(def F bk_isEnd ((T class) (dummy a x set)) wff #"E. x E. a T = ir_jmp x a \/ E. x T = ir_exit x")
		# Bodies: a spine of operations, effects and branches ending in a jump or `exit`. The then-arm of a spine branch is a
		# chain of operations and effects ending in a jump or `exit`; the else-arm continues the spine
		(def F bk_sx ((dummy a b f i u v set)) class
			#"relationClass u v (E. f E. a (u = ir_op f a v \/ u = ir_eff f a v) \/ E. i E. b u = ir_br i b v)")
		(def F bk_tx ((dummy a c f i u v set)) class
			#"relationClass u v (E. f E. a (u = ir_op f a v \/ u = ir_eff f a v) \/ E. i E. c u = ir_br i v c)")
		# Node `T` of group `M` of block `J`: node 0 is spine node `M`; node `T + 1` of a branch group is node `T` of its then-arm
		(def F bk_node ((L J M T class) (dummy b m s t u z set)) class
			#"{z | E. b E. m E. s E. t E. u ((b = bk_body L J /\ m = M) /\ ((foldVal b bk_sx m s /\ t = T) /\ (foldVal s bk_tx t u /\ z es. u)))}")
		# `N` is the position of the spine terminator of block `J`
		(def F bk_chain ((L J N class) (dummy i set)) wff
			#"pNat N /\ (bk_isEnd (bk_node L J N mz) /\ A. i (word_below N i -> bk_isOp (bk_node L J i mz) \/ bk_isEff (bk_node L J i mz) \/ bk_isBr (bk_node L J i mz)))")
		(def F bk_n ((L J class) (dummy m set)) class #"pThe (pAb m (bk_chain L J m))")
		# Group `M` of block `J` has `G` nodes: one, or a branch and its then-arm up to the terminator
		(def F bk_glen ((L J M G class) (dummy t set)) wff
			#"(~ bk_isBr (bk_node L J M mz) /\ G = u1) \/ (bk_isBr (bk_node L J M mz) /\ ((pNat G /\ paLT u1 G) /\ (E. t (ms t = G /\ bk_isEnd (bk_node L J M t)) /\ A. t (word_below G t -> paLT mz t -> ms t = G \/ bk_isOp (bk_node L J M t) \/ bk_isEff (bk_node L J M t)))))")
		(def F bk_gl ((L J M class) (dummy g set)) class #"pThe (pAb g (bk_glen L J M g))")
		# Prefix sums `F 0 + ... + F (N - 1)` of a graph `F` over the naturals
		(def F bk_sumStep ((F class) (dummy j m o p s t set)) class
			#"relationClass s t (E. j E. o E. m E. p ((zOp j o s /\ zOp m p t) /\ (zSucc j m /\ p = pAdd o (x_at F j))))")
		(def F bk_sum ((F N class) (dummy e i n o v z set)) class
			#"{i | E. z E. e E. n E. v E. o (((zEmpty e /\ zOp e e z) /\ (n = N /\ foldVal z (bk_sumStep F) n v)) /\ (zOp n o v /\ i es. o))}")
		# Environment size at node `(M, T)`: the parameters, the results of the spine operations before `M`, the results of
		# the group nodes before `T`
		(def F bk_op1 ((T class)) class #"wr_ite (bk_isOp T) u1 mz")
		(def F bk_sopG ((L J class) (dummy m s set)) class
			#"relationClass m s (s = bk_op1 (bk_node L J m mz))")
		(def F bk_topG ((L J M class) (dummy s t set)) class
			#"relationClass t s (s = bk_op1 (bk_node L J M t))")
		(def F bk_en ((L J M T class)) class
			#"pAdd (pAdd (bk_k L J) (bk_sum (bk_sopG L J) M)) (bk_sum (bk_topG L J M) T)")
		# Value types: words and code; static result type of an operation node
		(def F bk_valTy ((T class) (dummy s set)) wff
			#"T = ir_tWord ir_w1 \/ T = ir_tWord ir_w64 \/ E. s T = ir_tCode s")
		(def F bk_resTy ((X T class) (dummy a e f h k l s v set)) wff
			#"E. f E. a E. k (X = ir_op f a k /\ ((E. l f = ir_fConst1 l /\ T = ir_tWord ir_w1) \/ (E. l f = ir_fConst64 l /\ T = ir_tWord ir_w64) \/ ((f = ir_fEq64 \/ f = ir_fLtU64) /\ T = ir_tWord ir_w1) \/ ((f = ir_fAdd64 \/ f = ir_fSub64) /\ T = ir_tWord ir_w64) \/ E. v E. s (f = ir_fAddr v s /\ T = ir_tCode s) \/ E. h E. e (f = ir_fTable h e /\ T = ir_tTable ir_w64 e) \/ E. e (f = ir_fGet e /\ T = e)))")
		# Static type `Y` of index `N` at node `(M, T)`: a spine result, a group result, or a parameter
		(def F bk_ty ((L J M T N Y class) (dummy i m t set)) wff
			#"E. m ((word_below M m /\ bk_isOp (bk_node L J m mz)) /\ (pAdd (pAdd (bk_en L J m mz) N) u1 = bk_en L J M T /\ bk_resTy (bk_node L J m mz) Y)) \/ E. t ((word_below T t /\ bk_isOp (bk_node L J M t)) /\ (pAdd (pAdd (bk_en L J M t) N) u1 = bk_en L J M T /\ bk_resTy (bk_node L J M t) Y)) \/ E. i ((word_below (bk_k L J) i /\ pAdd (bk_en L J M T) i = pAdd N (bk_k L J)) /\ bk_nth (bk_sig L J) i Y)")
		# `X` is an index below the environment size, of static type `Y`
		(def F bk_arg ((L J M T X Y class) (dummy n set)) wff
			#"E. n (X = bk_num n /\ (paLT n (bk_en L J M T) /\ bk_ty L J M T n Y))")
		# Data `D = <K, <P, Tb>>`: tables of `2^K` cells, the entry values `P` of block 0, the table declarations, each
		# `<handle, <element type, cells>>`
		(def F bk_dk ((D class)) class #"bk_fst D")
		(def F bk_dp ((D class)) class #"bk_fst (bk_snd D)")
		(def F bk_dt ((D class)) class #"bk_snd (bk_snd D)")
		(def F bk_nt ((D class)) class #"bk_len (bk_dt D)")
		(def F bk_th ((D R class)) class #"bk_fst (bk_at (bk_dt D) R)")
		(def F bk_te ((D R class)) class #"bk_fst (bk_snd (bk_at (bk_dt D) R))")
		(def F bk_tc ((D R class)) class #"bk_snd (bk_snd (bk_at (bk_dt D) R))")
		(def F bk_ncell ((D class)) class #"a64_pow2 (bk_dk D)")
		# The table declared at handle `H`
		(def F bk_tix ((D H class) (dummy r set)) class
			#"pThe (pAb r (word_below (bk_nt D) r /\ bk_th D r = H))")
		# Frame cells; index `X` at environment size `N` is in frame cell `S` with `S + X + 1 = N`
		(def F bk_fs () class #"u40")
		(def F bk_slotOf ((N X class) (dummy n s set)) class
			#"pThe (pAb s (E. n (finiteNat n /\ (X = bk_num n /\ pAdd (pAdd s n) u1 = N))))")
		# Supported operation, effect, terminator at node `(M, T)`
		(def F bk_opOk ((L D J M T class) (dummy a b e f h j k l r s v x y set)) wff
			#"E. f E. a E. k (bk_node L J M T = ir_op f a k /\ (paLT (bk_en L J M T) bk_fs /\ ( E. l ((f = ir_fConst1 l /\ a = cz) /\ word_below word_mod1 l) \/ E. l ((f = ir_fConst64 l /\ a = cz) /\ word_below word_mod64 l) \/ ((f = ir_fEq64 \/ f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fLtU64) /\ E. x E. y (a = ir_l2 x y /\ (bk_arg L J M T x (ir_tWord ir_w64) /\ bk_arg L J M T y (ir_tWord ir_w64)))) \/ E. v E. s ((f = ir_fAddr v s /\ a = cz) /\ E. j E. b (word_below (bk_nb L) j /\ bk_at L j = ir_block v s b)) \/ E. h E. e ((f = ir_fTable h e /\ a = cz) /\ E. r (word_below (bk_nt D) r /\ (bk_th D r = h /\ bk_te D r = e))) \/ E. e (f = ir_fGet e /\ E. x E. y (a = ir_l2 x y /\ (bk_arg L J M T x (ir_tTable ir_w64 e) /\ bk_arg L J M T y (ir_tWord ir_w64)))))))")
		(def F bk_effOk ((L J M T class) (dummy a e f k x y z set)) wff
			#"E. f E. a E. k (bk_node L J M T = ir_eff f a k /\ E. e (f = ir_eSet e /\ E. x E. y E. z (a = ir_l3 x y z /\ (bk_arg L J M T x (ir_tTable ir_w64 e) /\ (bk_arg L J M T y (ir_tWord ir_w64) /\ bk_arg L J M T z e)))))")
		(def F bk_midOk ((L D J M T class)) wff #"bk_opOk L D J M T \/ bk_effOk L J M T")
		# `exit` of a bit, or a jump through a code value of signature `S` with arguments of the types of `S`: argument `t`
		# of `k` becomes entry cell `k - 1 - t`
		(def F bk_endOk ((L J M T class) (dummy a i s t u x y set)) wff
			#"E. x (bk_node L J M T = ir_exit x /\ (bk_arg L J M T x (ir_tWord ir_w1) /\ ~ paLT bk_fs (bk_en L J M T))) \/ E. x E. a (bk_node L J M T = ir_jmp x a /\ E. s (bk_arg L J M T x (ir_tCode s) /\ ((bk_list a (bk_len s) /\ ~ paLT bk_fs (pAdd (bk_en L J M T) (bk_len s))) /\ A. t A. i (word_below (bk_len s) t -> pAdd (pAdd i t) u1 = bk_len s -> E. y E. u ((bk_nth a t y /\ bk_nth s i u) /\ bk_arg L J M T y u)))))")
		# Group `M` of block `J` is supported: a supported operation or effect, or a branch on a bit whose then-arm is
		# supported up to its terminator
		(def F bk_grpOk ((L D J M class) (dummy b c g t x set)) wff
			#"bk_midOk L D J M mz \/ E. x E. b E. c ((bk_node L J M mz = ir_br x b c /\ bk_arg L J M mz x (ir_tWord ir_w1)) /\ (~ paLT bk_fs (bk_en L J M mz) /\ E. g (bk_glen L J M g /\ A. t (word_below g t -> paLT mz t -> (ms t = g /\ bk_endOk L J M t) \/ (paLT (ms t) g /\ bk_midOk L D J M t)))))")
		# Block `J` is supported: value-typed parameters, a spine of supported groups ending in a supported terminator
		(def F bk_blockOk ((L D J class) (dummy b i m n s t v set)) wff
			#"(E. v E. s E. b (bk_at L J = ir_block v s b) /\ (bk_list (bk_sig L J) (bk_k L J) /\ A. i (word_below (bk_k L J) i -> E. t (bk_nth (bk_sig L J) i t /\ bk_valTy t)))) /\ (E. n bk_chain L J n /\ (bk_endOk L J (bk_n L J) mz /\ A. m (word_below (bk_n L J) m -> bk_grpOk L D J m)))")
		# Supported data: tables of `2^K` cells, `K < 32` (`bk_ok` bounds all data below `2^31` octets), typed entry values of block 0 (at most `bk_fs`), distinct handles, value-typed
		# element types and typed cells
		(def F bk_dataOk ((L D class) (dummy i r s t x set)) wff
			#"(pNat (bk_dk D) /\ paLT (bk_dk D) u20) /\ (((bk_list (bk_dp D) (bk_k L mz) /\ ~ paLT bk_fs (bk_k L mz)) /\ A. i (word_below (bk_k L mz) i -> E. t E. x ((bk_nth (bk_sig L mz) i t /\ bk_nth (bk_dp D) i x) /\ ir_val word_V (bk_prog L) t x))) /\ (bk_list (bk_dt D) (bk_nt D) /\ A. r (word_below (bk_nt D) r -> ((bk_valTy (bk_te D r) /\ bk_list (bk_tc D r) (bk_ncell D)) /\ (A. s (word_below (bk_nt D) s -> bk_th D r = bk_th D s -> r = s) /\ A. i (word_below (bk_ncell D) i -> E. x E. t ((bk_nth (bk_tc D r) i x /\ t = bk_te D r) /\ ir_val word_V (bk_prog L) t x)))))))")
		# The source fragment: a nonempty list of supported blocks with distinct code values, supported data, validated
		(def F bk_src ((L D class) (dummy i j set)) wff
			#"(bk_list L (bk_nb L) /\ paLT mz (bk_nb L)) /\ (A. j (word_below (bk_nb L) j -> bk_blockOk L D j) /\ ((A. i A. j (word_below (bk_nb L) i -> word_below (bk_nb L) j -> bk_bv L i = bk_bv L j -> i = j) /\ bk_dataOk L D) /\ ir_valid (bk_prog L)))")
		(def F bk_ltN () class #"Tb0 (Tb1 (Tb1 u1))")
		# Slot counts: constants, `addr`, handles 2; `add`, `sub` 4; `eq` 7; `ltu` 14; table `get` and `set` 9; `exit` 3; a jump with
		# `k` arguments `4 k + 2`; a branch 6
		(def F bk_size ((L J M T class) (dummy a e f h k l n s v x set)) class
			#"pThe (pAb n ( E. f E. a E. k (bk_node L J M T = ir_op f a k /\ ( ((E. l f = ir_fConst1 l \/ E. l f = ir_fConst64 l) \/ (E. v E. s f = ir_fAddr v s \/ E. h E. e f = ir_fTable h e)) /\ n = u2 \/ (f = ir_fAdd64 \/ f = ir_fSub64) /\ n = u4 \/ f = ir_fEq64 /\ n = Tb1 (Tb1 u1) \/ E. e f = ir_fGet e /\ n = Tb1 u4 \/ (f = ir_fLtU64 /\ n = bk_ltN))) \/ bk_isEff (bk_node L J M T) /\ n = Tb1 u4 \/ E. x (bk_node L J M T = ir_exit x /\ n = Tb1 u1) \/ E. x E. a (bk_node L J M T = ir_jmp x a /\ n = pAdd (pMul u4 (bk_len a)) u2) \/ bk_isBr (bk_node L J M T) /\ n = Tb0 (Tb1 u1)))")
		# Slot `bk_idx L J M T Q`: phase `Q` of node `(M, T)` of block `J`, after the blocks before `J`, the groups before `M`,
		# the group nodes before `T`
		(def F bk_szG ((L J M class) (dummy s t set)) class #"relationClass t s (s = bk_size L J M t)")
		(def F bk_ns ((L J M T class)) class #"bk_sum (bk_szG L J M) T")
		(def F bk_gsz ((L J M class)) class #"bk_ns L J M (bk_gl L J M)")
		(def F bk_gszG ((L J class) (dummy m s set)) class #"relationClass m s (s = bk_gsz L J m)")
		(def F bk_gs ((L J M class)) class #"bk_sum (bk_gszG L J) M")
		(def F bk_bsz ((L J class)) class #"bk_gs L J (ms (bk_n L J))")
		(def F bk_bszG ((L class) (dummy j s set)) class #"relationClass j s (s = bk_bsz L j)")
		(def F bk_bs ((L J class)) class #"bk_sum (bk_bszG L) J")
		(def F bk_total ((L class)) class #"bk_bs L (bk_nb L)")
		(def F bk_idx ((L J M T Q class)) class
			#"pAdd (bk_bs L J) (pAdd (bk_gs L J M) (pAdd (bk_ns L J M T) Q))")
		# Slot `K` is at `bk_addr K`, after the entry `mov rax, 0`; the data follow the code: cell `C` at `bk_ca L C`
		(def F bk_T0 ((dummy i t set)) class #"relationClass i t (i = mz /\ t = x_movRax)")
		(def F bk_Z0 ((dummy i t set)) class #"relationClass i t (i = mz /\ t = mz)")
		(def F bk_ten () class #"x_lenMov")
		(def F bk_base () class #"wr_rip bk_T0 u1")
		(def F bk_addr ((K class)) class #"pAdd bk_base (pMul bk_ten K)")
		(def F bk_ca ((L C class)) class #"pAdd (bk_addr (bk_total L)) (pMul u8 C)")
		# Data cells: the frame, then table `R` at `bk_fs + R 2^K`
		(def F bk_ncells ((D class)) class #"pAdd bk_fs (pMul (bk_nt D) (bk_ncell D))")
		(def F bk_xa ((L N X class)) class #"bk_ca L (bk_slotOf N X)")
		(def F bk_ta ((L D R class)) class #"bk_ca L (pAdd bk_fs (pMul R (bk_ncell D)))")
		# Machine values: a code value is the address of its block, a handle the address of its table, a word itself
		(def F bk_blk ((L V class) (dummy j set)) class
			#"pThe (pAb j (word_below (bk_nb L) j /\ bk_bv L j = V))")
		(def F bk_cv ((L V class)) class #"bk_addr (bk_bs L (bk_blk L V))")
		(def F bk_enc ((L D Y X class) (dummy e s w set)) class
			#"wr_ite (E. s Y = ir_tCode s) (bk_cv L X) (wr_ite (E. w E. e Y = ir_tTable w e) (bk_ta L D (bk_tix D X)) X)")
		# Ten-octet slots: an instruction followed by `NOP`s
		(def F bk_nopB () class #"Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 u2)))))")
		(def F bk_pad ((N class) (dummy b i set)) class #"relationClass i b (word_below N i /\ b = bk_nopB)")
		(def F bk_hi ((G class)) class #"wr_ite (paLT G u8) mz u1")
		(def F bk_lo ((G class) (dummy l set)) class #"pThe (pAb l (pAdd (pMul u8 (bk_hi G)) l = G))")
		(def F bk_e2 ((B C class)) class
			#"bytes_cat (bytes_cat (bytes_one B) u1 (bytes_one C)) u2 (bk_pad u8)")
		(def F bk_e3 ((B C D class)) class
			#"bytes_cat (bytes_cat (bytes_cat (bytes_one B) u1 (bytes_one C)) u2 (bytes_one D)) (Tb1 u1) (bk_pad (Tb1 (Tb1 u1)))")
		(def F bk_4 ((B C D E class)) class
			#"bytes_cat (bytes_cat (bytes_one B) u1 (bytes_one C)) u2 (bytes_cat (bytes_one D) u1 (bytes_one E))")
		(def F bk_e4 ((B C D E class)) class #"bytes_cat (bk_4 B C D E) u4 (bk_pad (Tb0 (Tb1 u1)))")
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
		# Four little-endian octets of `A`
		(def F bk_le32 ((A class)) class
			#"bk_4 (wr_lo A) (wr_lo (wr_hi A)) (wr_lo (wr_hi (wr_hi A))) (wr_lo (wr_hi (wr_hi (wr_hi A))))")
		# `MOV r64, [disp32]` (`8B`) and `MOV [disp32], r64` (`89`) for GPR `G` below 8
		(def F bk_oLd () class #"Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))")
		(def F bk_oSt () class #"Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u2)))))")
		(def F bk_eAbs ((O G A class)) class
			#"bytes_cat (bytes_cat (bk_4 x_rexW O (pAdd (pMul u8 G) u4) (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 u1)))))) u4 (bk_le32 A)) u8 (bk_pad u2)")
		(def F bk_eLd ((G A class)) class #"bk_eAbs bk_oLd G A")
		(def F bk_eSt ((G A class)) class #"bk_eAbs bk_oSt G A")
		# `MOV RAX, [RDX + 8 RCX]`, `MOV [RDX + 8 RCX], RAX`, `SHR RCX, K`
		(def F bk_eLdx () class #"bk_e4 x_rexW bk_oLd u4 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))))")
		(def F bk_eStx () class #"bk_e4 x_rexW bk_oSt u4 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))))")
		(def F bk_eShr ((K class)) class
			#"bk_e4 x_rexW (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1))))))) K")
		# Unsigned compare, two frame operand addresses and one fresh result address. All branches test RCX, not flags.
		(def F bk_sh63 () class #"Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))")
		(def F bk_ltCode ((X Y Z Q E class)) wff
			#"(Q = mz /\ E = bk_eLd x_rcx X) \/ (Q = u1 /\ E = bk_eLd x_rax Y) \/ (Q = u2 /\ E = bk_eSub x_rax x_rcx) \/ (Q = Tb1 u1 /\ E = bk_eShr bk_sh63) \/ (Q = u4 /\ E = bk_eMovR x_rcx x_rdx) \/ (Q = Tb1 u2 /\ E = bk_eMovR x_rax x_rcx) \/ (Q = Tb0 (Tb1 u1) /\ E = bk_eShr bk_sh63) \/ (Q = Tb1 (Tb1 u1) /\ E = bk_eMovR x_rcx x_rax) \/ (Q = u8 /\ E = bk_eLd x_rcx X) \/ (Q = Tb1 u4 /\ E = bk_eShr bk_sh63) \/ (Q = Tb0 (Tb1 u2) /\ E = bk_eSub x_rax x_rcx) \/ (Q = Tb1 (Tb1 u2) /\ E = bk_eJrcxz (Tb0 (Tb1 u4))) \/ (Q = Tb0 (Tb0 (Tb1 u1)) /\ E = bk_eMovR x_rax x_rdx) \/ (Q = Tb1 (Tb0 (Tb1 u1)) /\ E = bk_eSt x_rdx Z)")
		# Table access prefix, phases 0 to 6: bounds check of index `Y` (out of range jumps to address 0, which faults), then
		# rcx the index, rdx the table address of `X`
		(def F bk_mcode ((L D N X Y Q E class)) wff
			#"(Q = mz /\ E = bk_eLd x_rcx (bk_xa L N Y)) \/ (Q = u1 /\ E = bk_eShr (bk_dk D)) \/ (Q = u2 /\ E = bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) \/ (Q = Tb1 u1 /\ E = bk_eMovI x_rcx mz) \/ (Q = u4 /\ E = bk_eJmp) \/ (Q = Tb1 u2 /\ E = bk_eLd x_rcx (bk_xa L N Y)) \/ (Q = Tb0 (Tb1 u1) /\ E = bk_eLd x_rdx (bk_xa L N X))")
		# Jump argument copies at environment size `N`: argument `t` to frame cell `N + t`, then to frame cell `t`
		(def F bk_jcode ((L N A Q E class) (dummy t set)) wff
			#"E. t (word_below (bk_len A) t /\ ( (Q = pAdd (pMul u2 t) u1 /\ E = bk_eLd x_rax (bk_xa L N (bk_at A t))) \/ (Q = pAdd (pMul u2 t) u2 /\ E = bk_eSt x_rax (bk_ca L (pAdd N t))) \/ (Q = pAdd (pMul u2 (pAdd (bk_len A) t)) u1 /\ E = bk_eLd x_rax (bk_ca L (pAdd N t))) \/ (Q = pAdd (pMul u2 (pAdd (bk_len A) t)) u2 /\ E = bk_eSt x_rax (bk_ca L t))))")
		# Phase `Q` of node `(M, T)` of block `J` is the slot `E`
		(def F bk_ins ((L D J M T Q E class) (dummy a b c e f h k l s v x y z set)) wff
			#"E. f E. a E. k (bk_node L J M T = ir_op f a k /\ ( E. l ((f = ir_fConst1 l \/ f = ir_fConst64 l) /\ (Q = mz /\ E = bk_eMovI x_rax l)) \/ E. v E. s (f = ir_fAddr v s /\ (Q = mz /\ E = bk_eMovI x_rax (bk_cv L v))) \/ E. h E. e (f = ir_fTable h e /\ (Q = mz /\ E = bk_eMovI x_rax (bk_ta L D (bk_tix D h)))) \/ ((E. l (f = ir_fConst1 l \/ f = ir_fConst64 l) \/ (E. v E. s f = ir_fAddr v s \/ E. h E. e f = ir_fTable h e)) /\ (Q = u1 /\ E = bk_eSt x_rax (bk_ca L (bk_en L J M T)))) \/ E. x E. y (a = ir_l2 x y /\ ( (f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fEq64) /\ ((Q = mz /\ E = bk_eLd x_rax (bk_xa L (bk_en L J M T) x)) \/ (Q = u1 /\ E = bk_eLd x_rcx (bk_xa L (bk_en L J M T) y))) \/ f = ir_fAdd64 /\ (Q = u2 /\ E = bk_eAdd x_rcx x_rax) \/ f = ir_fSub64 /\ (Q = u2 /\ E = bk_eSub x_rcx x_rax) \/ (f = ir_fAdd64 \/ f = ir_fSub64) /\ (Q = Tb1 u1 /\ E = bk_eSt x_rax (bk_ca L (bk_en L J M T))) \/ f = ir_fEq64 /\ ((Q = u2 /\ E = bk_eSub x_rax x_rcx) \/ (Q = Tb1 u1 /\ E = bk_eMovI x_rax u1) \/ (Q = u4 /\ E = bk_eJrcxz (Tb0 (Tb1 u4))) \/ (Q = Tb1 u2 /\ E = bk_eMovI x_rax mz) \/ (Q = Tb0 (Tb1 u1) /\ E = bk_eSt x_rax (bk_ca L (bk_en L J M T)))) \/ (E. e (f = ir_fGet e /\ (bk_mcode L D (bk_en L J M T) x y Q E \/ (Q = Tb1 (Tb1 u1) /\ E = bk_eLdx) \/ (Q = u8 /\ E = bk_eSt x_rax (bk_ca L (bk_en L J M T))))) \/ (f = ir_fLtU64 /\ bk_ltCode (bk_xa L (bk_en L J M T) x) (bk_xa L (bk_en L J M T) y) (bk_ca L (bk_en L J M T)) Q E)))))) \/ E. f E. a E. k (bk_node L J M T = ir_eff f a k /\ E. e (f = ir_eSet e /\ E. x E. y E. z (a = ir_l3 x y z /\ (bk_mcode L D (bk_en L J M T) x y Q E \/ (Q = Tb1 (Tb1 u1) /\ E = bk_eLd x_rax (bk_xa L (bk_en L J M T) z)) \/ (Q = u8 /\ E = bk_eStx))))) \/ E. x (bk_node L J M T = ir_exit x /\ ((Q = mz /\ E = bk_eLd x_rdi (bk_xa L (bk_en L J M T) x)) \/ (Q = u1 /\ E = bk_eMovI x_rax x_exitNr) \/ (Q = u2 /\ E = bk_eSys))) \/ E. x E. a (bk_node L J M T = ir_jmp x a /\ ((Q = mz /\ E = bk_eLd x_rcx (bk_xa L (bk_en L J M T) x)) \/ bk_jcode L (bk_en L J M T) a Q E \/ (Q = pAdd (pMul u4 (bk_len a)) u1 /\ E = bk_eJmp))) \/ E. x E. b E. c (bk_node L J M T = ir_br x b c /\ ((Q = mz /\ E = bk_eLd x_rcx (bk_xa L (bk_en L J M T) x)) \/ (Q = u1 /\ E = bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) \/ (Q = u2 /\ E = bk_eMovI x_rcx (bk_addr (bk_idx L J M u1 mz))) \/ (Q = Tb1 u1 /\ E = bk_eJmp) \/ (Q = u4 /\ E = bk_eMovI x_rcx (bk_addr (bk_idx L J (ms M) mz mz))) \/ (Q = Tb1 u2 /\ E = bk_eJmp)))")
		# The slot table and the code: slot `k` holds `x_at (bk_E L D) k`, at octets `10 k .. 10 k + 9`
		(def F bk_E ((L D class) (dummy e i j m q t set)) class
			#"relationClass i e (E. j E. m E. t E. q ((i = bk_idx L j m t q /\ ((word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) m) /\ (word_below (bk_gl L j m) t /\ word_below (bk_size L j m t) q))) /\ bk_ins L D j m t q e))")
		# Data cell values: frame cell `C` below the parameter count of block 0 holds its entry index `K - 1 - C`, the other
		# frame cells 0; table cells hold their declared values
		(def F bk_dcell ((L D C V class) (dummy i r set)) wff
			#"(paLT C bk_fs /\ (E. i ((word_below (bk_k L mz) i /\ pAdd (pAdd C i) u1 = bk_k L mz) /\ V = bk_enc L D (bk_at (bk_sig L mz) i) (bk_at (bk_dp D) i)) \/ (~ paLT C (bk_k L mz) /\ V = mz))) \/ E. r E. i ((word_below (bk_nt D) r /\ word_below (bk_ncell D) i) /\ (C = pAdd bk_fs (pAdd (pMul r (bk_ncell D)) i) /\ V = bk_enc L D (bk_te D r) (bk_at (bk_tc D r) i)))")
		(def F bk_DV ((L D class) (dummy c v set)) class #"relationClass c v (bk_dcell L D c v)")
		(def F bk_code ((L D class) (dummy b c i j k set)) class
			#"relationClass i b ( E. k E. j ((word_below (bk_total L) k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at (bk_E L D) k) j b)) \/ E. c E. j ((word_below (bk_ncells D) c /\ word_below u8 j) /\ (pAdd (pMul bk_ten (bk_total L)) (pAdd (pMul u8 c) j) = i /\ bytes_at (wr_le64 (x_at (bk_DV L D) c)) j b)))")
		# The ELF: R3.3.1's writer with one `mov rax, 0` at the entry, followed by the code and the data, its segment flags
		# (octet `0x44`) set to RWX
		(def F bk_patch ((M class) (dummy b i set)) class
			#"relationClass i b ((i = Tb0 (Tb0 (Tb1 u8)) /\ b = Tb1 (Tb1 u1)) \/ (~ i = Tb0 (Tb0 (Tb1 u8)) /\ bytes_at M i b))")
		(def F bk_image ((L D class)) class #"bk_patch (wr_image bk_T0 bk_Z0 bk_Z0 u1 (bk_code L D))")
		# Accepted: the fragment, the writer's bounds, and every data address below `2^31` (disp32 operands)
		(def F bk_ok ((L D class)) wff
			#"bk_src L D /\ (wr_ok bk_T0 bk_Z0 bk_Z0 u1 (bk_code L D) /\ paLT (bk_ca L (bk_ncells D)) u80000000)")
		(def F bk_error ((dummy z set)) class #"{z | z = ir_pair mz mz}")
		(def F bk_okv ((Y class) (dummy y z set)) class #"{z | E. y (y ec. Y /\ z = ir_pair u1 y)}")
		(def F bk_compile ((L D class)) class #"wr_ite (bk_ok L D) (bk_okv (bk_image L D)) bk_error")
		# The source start: block 0 at its code value with entry `bk_dp D` followed by the world `w`, whose declared tables hold
		# the declared cells
		(def F bk_init ((L D class) (c w set) (dummy e h i l n r v x set)) wff
			#"E. v E. e ((zOp v e c /\ v = bk_bv L mz) /\ (A. i (word_below (bk_k L mz) i -> E. x (bk_nth (bk_dp D) i x /\ bk_nth e i x)) /\ E. l E. n (bk_drop e (bk_k L mz) l /\ (zOp w n l /\ zEmpty n)))) /\ A. r A. i A. h A. x (word_below (bk_nt D) r -> word_below (bk_ncell D) i -> h = bk_th D r -> bk_nth (bk_tc D r) i x -> table_cell w h i x)")))
