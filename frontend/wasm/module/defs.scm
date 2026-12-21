# Transpiled once from R3.1.3/fg/defs.mm1 at 53d8059; this is the source
(define-library (frontend wasm module defs)
	(import (owl toplevel)
		(core file)
		(prefix (only (frontend wasm instr run) F) frontend/wasm/instr/run:)
		(prefix (only (frontend wasm module hz) F) frontend/wasm/module/hz:))
	(export F)
	(begin
		(define F (unit "frontend/wasm/module/defs"))
		(import-unit F frontend/wasm/instr/run:F)
		(import-unit F frontend/wasm/module/hz:F)
		# Value `X` has WASM type `T`: i32 (`mz`) below `2^32`, i64 (`ms mz`) below `2^64`
		(def F fg_vt ((T X class)) wff #"(T = mz /\ ws_w32 X) \/ (T = ms mz /\ ws_w64 X)")
		(def F fg_vrel ((dummy t x set)) class #"relationClass t x (fg_vt t x)")
		# Values `K` have the types `A`, position by position
		(def F fg_stk ((A K class) (dummy n set)) wff #"E. n seq_all2 fg_vrel A K n")
		(def F fg_isSeq ((S class) (dummy n set)) wff #"E. n seq_of S n seq_univ")
		# Certificate `T` has label contexts of at most `D + 1` entries: label depth at most `D`
		(def F fg_capped ((D T class) (dummy i r set)) wff
			#"A. i A. r (bytes_at T i r -> ws_le (ws_len (ws_fst (ws_fst r))) (ms D))")
		# `J` is a row of a certificate of label depth at most `D` over functions `F`, locals `L` and results `R`
		(def F fg_der ((F L R D J class) (dummy i r t set)) wff
			#"E. t (ws_cert F L R t /\ fg_capped D t /\ E. i E. r (bytes_at t i r /\ ws_fst r = J))")
		# Running code `C` maps operands `A` to `Z` with peak `P`: a derived judgment, or the `br` / `return` that a taken
		# `br_if` or bubbling leaves behind (its continuation never runs)
		(def F fg_ct ((F L R D G C A Z P class) (dummy d f k x set)) wff
			#"fg_der F L R D (ws_jdg G C A Z P) \/ (E. d E. x E. f E. k (C = fe_brCode d x /\ ws_nth G d f /\ A = ws_app f k /\ ws_tys k) /\ P = ws_len A) \/ (C = fe_cRet /\ E. k (A = ws_app R k /\ ws_tys k) /\ P = ws_len A)")
		# Locals types of function `Fn` (parameters, then declared locals); its frame top when its locals start at `Fp`
		(def F fg_lt ((Fn class)) class #"ws_app (ws_params Fn) (ws_locals Fn)")
		(def F fg_tb ((Fn Fp class)) class #"pAdd (pAdd Fp (ws_len (fg_lt Fn))) (ws_peak Fn)")
		(def F fg_fnOf ((M Fn class) (dummy f i set)) wff #"E. i E. f (bytes_at (ws_funcs M) i f /\ f = Fn)")
		# Module `M` validates with certificates of label depth at most `D`
		(def F fg_deep ((M D class) (dummy f i set)) wff
			#"A. i A. f (bytes_at (ws_funcs M) i f -> fg_der (ws_funcs M) (fg_lt f) (ws_results f) D (ws_jdg (seq_cons (ws_results f) bytes_empty) (ws_body f) bytes_empty (ws_results f) (ws_peak f)))")
		# 64-bit room: `D + 1` control slots per used slot of budget `B`, and every frame cost above the budget
		(def F fg_room ((M B D class) (dummy f i set)) wff
			#"pNat B /\ pNat D /\ paLT (pMul (ms D) B) word_mod64 /\ A. i A. f (bytes_at (ws_funcs M) i f -> paLT (pAdd B (ws_cost f)) word_mod64)")
		# Some set is closed under the reachable-code rules, so `fe_sub M` is a set (true for every set `M`; not derived)
		(def F fg_bnd ((M class) (dummy x set)) wff #"E. x fe_closed M x")
		# The heap size literal of a valid module is its memory size (`fg_hzMem` derives it)
		(def F fg_hyp ((M B D class)) wff
			#"ws_valid M /\ fe_hz M = ws_memSize M /\ fg_deep M D /\ fg_room M B D /\ fg_bnd M")
		# The heap of `w` is the prefix of `M` holding memory `Mem`
		(def F fg_hr ((M Mem class) (w set) (dummy i set)) wff
			#"fe_heap (fe_hz M) w /\ A. i (word_below (fe_hz M) i -> fe_hb w i (ws_at Mem i))")
		# YAIR word of a WASM value of type `T`
		(def F fg_word ((T X class)) class #"ws_if (T = mz) (pMul X u100000000) X")
		# Operands `K` (top first) of types `A` fill the stack table from `Bs` up: `K[i]` at `Bs + |K| - 1 - i`
		(def F fg_seg ((w set) (A K Bs class) (dummy i j set)) wff
			#"fg_stk A K /\ A. i A. j (finiteNat i -> finiteNat j -> pAdd (ms i) j = ws_len K -> fe_cl w fe_hOS (pAdd Bs j) (fg_word (ws_at A i) (ws_at K i)))")
		# Locals `V` of types `L` from `Fp` up: `V[i]` at `Fp + i`
		(def F fg_locs ((w set) (L V Fp class) (dummy i set)) wff
			#"fg_stk L V /\ A. i (word_below (ws_len V) i -> fe_cl w fe_hOS (pAdd Fp i) (fg_word (ws_at L i) (ws_at V i)))")
		# Label and frame records at control slot `J`
		(def F fg_lrec ((w set) (J Kd N Bs C1 C2 class)) wff
			#"fe_cl w fe_hK J Kd /\ fe_cl w fe_hN J N /\ fe_cl w fe_hB J Bs /\ fe_cl w fe_hC1 J C1 /\ fe_cl w fe_hC2 J C2")
		(def F fg_frec ((w set) (J N Bs Fp U C1 class)) wff
			#"fe_cl w fe_hK J c2 /\ fe_cl w fe_hN J N /\ fe_cl w fe_hB J Bs /\ fe_cl w fe_hF J Fp /\ fe_cl w fe_hU J U /\ fe_cl w fe_hC1 J C1")
		# Label context: labels, label types (innermost first), end type of the innermost code, control top, base of the
		# innermost operands
		(def F fg_lc ((Ls G Z Cp Bt class)) class #"ws_pr Ls (ws_pr G (ws_pr Z (ws_pr Cp Bt)))")
		# Label `X` (kind 0 block, 1 loop) may sit on context `G Z Cp Bt` of function `Fn` with frame top `Tb`, control
		# slots below `Cm`: types as zf.3 `ws_lok` (a loop body re-entered with peak `H`), the outer operands of types `O`
		# at the old base, the continuation typed with peak `Q`, the record at the old control top
		(def F fg_lok ((M D Fn Tb Cm class) (w set) (G Z Cp Bt X T Zi O H Q class)) wff
			#"fg_isSeq G /\ ws_tys T /\ ws_tys Zi /\ ws_sig Zi /\ ws_lN X = ws_len Zi /\ ((ws_lKind X = mz /\ T = Zi) \/ (ws_lKind X = ms mz /\ T = bytes_empty /\ fg_der (ws_funcs M) (fg_lt Fn) (ws_results Fn) D (ws_jdg (seq_cons T G) (ws_lBody X) bytes_empty Zi H) /\ ws_le (pAdd (pAdd Bt (ws_len (ws_lOuter X))) H) Tb /\ ws_lBody X e. fe_sub M)) /\ fg_seg w O (ws_lOuter X) Bt /\ fg_der (ws_funcs M) (fg_lt Fn) (ws_results Fn) D (ws_jdg G (ws_lAfter X) (ws_app Zi O) Z Q) /\ ws_le (pAdd Bt Q) Tb /\ ws_lAfter X e. fe_sub M /\ fg_lrec w Cp (ws_lKind X) (ws_lN X) (pAdd Bt (ws_len (ws_lOuter X))) (ws_lBody X) (ws_lAfter X) /\ ws_le (ms Cp) Cm")
		(def F fg_lstep ((M D Fn Tb Cm class) (w a b set) (dummy bt cp g h ls o q t x z zi set)) wff
			#"E. ls E. g E. z E. cp E. bt E. x E. t E. zi E. o E. h E. q (a = fg_lc ls g z cp bt /\ b = fg_lc (ws_cons x ls) (seq_cons t g) zi (ms cp) (pAdd bt (ws_len (ws_lOuter x))) /\ fg_lok M D Fn Tb Cm w g z cp bt x t zi o h q)")
		(def F fg_lrel ((M D Fn Tb Cm class) (w set) (dummy a b set)) class
			#"relationClass a b (fg_lstep M D Fn Tb Cm w a b)")
		# Label context of an activation of `Fn` with control base `Cpb`, operands from `B0` (its locals end)
		(def F fg_lctx ((M D Fn Tb Cm class) (w set) (Cpb B0 Ls G Z Cp Bt class) (dummy k s t set)) wff
			#"E. s E. t E. k (s = fg_lc mz (seq_cons (ws_results Fn) bytes_empty) (ws_results Fn) Cpb B0 /\ t = fg_lc Ls G Z Cp Bt /\ foldVal s (fg_lrel M D Fn Tb Cm w) k t)")
		# Frame context: frames, and the function, locals base, control base and used slots of the activation above them
		(def F fg_fr ((Fs Fn Fp Cpb U class)) class #"ws_pr Fs (ws_pr Fn (ws_pr Fp (ws_pr Cpb U)))")
		# Frame `X` may sit on frames `Fs` (activation of `Fn` at `Fp Cpb`, `U` used) for a call of `Gn` whose activation
		# is at `Gp Gc` with `Gu` used: budget and 64-bit room, and either the root caller (no frames) or a suspended caller
		# activation: locals, labels, the outer operands of types `o`, the resume code typed for the results of `Gn` above
		# them, the frame record at its control top
		(def F fg_fok ((M B D class) (w set) (Fs Fn Fp Cpb U X Gn Gp Gc Gu class) (dummy bt cp g o q z set)) wff
			#"fg_fnOf M Gn /\ ws_fN X = ws_len (ws_results Gn) /\ ws_fUsed X = U /\ Gu = pAdd U (ws_cost Gn) /\ ws_le Gu B /\ ws_le (pAdd Gp (ws_cost Gn)) Gu /\ ws_le (pAdd Gc D) (pMul (ms D) Gu) /\ ( (Fs = mz /\ Gn = fe_fn M mz /\ ws_fResume X = mz /\ ws_fOuter X = bytes_empty /\ ws_fVars X = bytes_empty /\ ws_fLabels X = mz /\ Gp = mz /\ Gc = ms mz /\ U = mz /\ fg_frec w mz (ws_fN X) mz mz mz mz) \/ (~ Fs = mz /\ E. g E. z E. cp E. bt E. o E. q (fg_locs w (fg_lt Fn) (ws_fVars X) Fp /\ fg_lctx M D Fn (fg_tb Fn Fp) (pAdd Cpb D) w Cpb (pAdd Fp (ws_len (fg_lt Fn))) (ws_fLabels X) g z cp bt /\ fg_seg w o (ws_fOuter X) bt /\ fg_der (ws_funcs M) (fg_lt Fn) (ws_results Fn) D (ws_jdg g (ws_fResume X) (ws_app (ws_results Gn) o) z q) /\ ws_le (pAdd bt q) (fg_tb Fn Fp) /\ ws_fResume X e. fe_sub M /\ Gp = pAdd bt (ws_len (ws_fOuter X)) /\ Gc = ms cp /\ fg_frec w cp (ws_fN X) Gp Fp U (ws_fResume X))))")
		(def F fg_fstep ((M B D class) (w a b set) (dummy cb fn fp fs gc gn gp gu u x set)) wff
			#"E. fs E. fn E. fp E. cb E. u E. x E. gn E. gp E. gc E. gu (a = fg_fr fs fn fp cb u /\ b = fg_fr (ws_cons x fs) gn gp gc gu /\ fg_fok M B D w fs fn fp cb u x gn gp gc gu)")
		(def F fg_frel ((M B D class) (w set) (dummy a b set)) class
			#"relationClass a b (fg_fstep M B D w a b)")
		(def F fg_fctx ((M B D class) (w set) (Fs Fn Fp Cpb U class) (dummy k s t set)) wff
			#"E. s E. t E. k (s = fg_fr mz mz mz mz mz /\ t = fg_fr Fs Fn Fp Cpb U /\ foldVal s (fg_frel M B D w) k t)")
		# A function activation: frames, locals, labels, and the operands `K` of the running code `C`, typed with its
		# peak within the frame top; registers `Sp Fp Cp`, used slots `U`
		(def F fg_act ((M B D class) (w set) (C K V Ls Fs U Sp Fp Cp class) (dummy a bt cb fn g p z set)) wff
			#"~ Fs = mz /\ E. fn E. cb E. g E. z E. bt E. a E. p (fg_fctx M B D w Fs fn Fp cb U /\ fg_locs w (fg_lt fn) V Fp /\ fg_lctx M D fn (fg_tb fn Fp) (pAdd cb D) w cb (pAdd Fp (ws_len (fg_lt fn))) Ls g z Cp bt /\ fg_ct (ws_funcs M) (fg_lt fn) (ws_results fn) D g C a z p /\ ws_le (pAdd bt p) (fg_tb fn Fp) /\ fg_seg w a K bt /\ Sp = pAdd bt (ws_len K) /\ C e. fe_sub M)")
		# The root, before the call of function 0 (its arguments) and after it (its results)
		(def F fg_root ((M class) (w set) (C K V Ls Fs U Sp Fp Cp class)) wff
			#"Ls = mz /\ Fs = mz /\ V = bytes_empty /\ U = mz /\ Fp = mz /\ Cp = mz /\ ((C = fe_cInvoke /\ fg_seg w (ws_params (fe_fn M mz)) K mz) \/ (C = mz /\ fg_seg w (ws_results (fe_fn M mz)) K mz)) /\ Sp = ws_len K")
		# Configuration `d` runs the code of WASM state `S`
		(def F fg_rel ((M B D S d class) (dummy c cp fp fs k ls m sp u v w set)) wff
			#"E. c E. k E. v E. ls E. fs E. u E. m E. sp E. fp E. cp E. w (S = ws_run c k v ls fs u m /\ d = fe_cfg c sp fp cp u w /\ (fe_world word_V (fe_prog M) B w /\ fg_hr M m w) /\ fe_regs sp fp cp u /\ (fg_root M w c k v ls fs u sp fp cp \/ fg_act M B D w c k v ls fs u sp fp cp))")
		# Worlds `w` and `e` agree except on the stack table cells `[P, P + N)`; their heaps are the same
		(def F fg_same ((w e set) (P N class) (dummy h i x set)) wff
			#"A. h A. i A. x (~ (h = fe_hOS /\ seq_win P N i) -> (table_cell w h i x <-> table_cell e h i x)) /\ fem_msame w e")
		# Control tables (label and frame records)
		(def F fg_ctl ((H class)) wff
			#"H = fe_hK \/ H = fe_hN \/ H = fe_hB \/ H = fe_hF \/ H = fe_hU \/ H = fe_hC1 \/ H = fe_hC2")
		# Worlds `w` and `e` agree on the stack table cells `[Lo, Hi)` and the control cells `[Clo, Chi)`
		(def F fg_agr ((w e set) (Lo Hi Clo Chi class) (dummy h i x set)) wff
			#"A. h A. i A. x (((h = fe_hOS /\ ws_le Lo i /\ paLT i Hi) \/ (fg_ctl h /\ ws_le Clo i /\ paLT i Chi)) -> (table_cell w h i x <-> table_cell e h i x))")
		# Zero fill pending: `d` zeroes `[p, p + n)`, then enters `k`, which runs `S` once the cells are zero
		(def F fg_zf ((M B D S d class) (dummy cp e fp j k n p sp u w set)) wff
			#"ws_isSet S /\ ws_live S /\ E. p E. n E. sp E. fp E. cp E. u E. k E. w (d = fe_cfgZ fe_aZf p n sp fp cp u k w /\ fe_world word_V (fe_prog M) B w /\ fe_regs sp fp cp u /\ ws_w64 p /\ ws_w64 n /\ ws_w64 (pAdd p n) /\ A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e p n /\ A. j (word_below n j -> fe_cl e fe_hOS (pAdd p j) mz)) -> fg_rel M B D S (fe_cfg k sp fp cp u e)))")
		# Copy pending: `d` copies `[s, s + n)` down to `[t, t + n)`, then enters `k`, which runs `S` once copied
		(def F fg_cpy ((M B D S d class) (dummy cp e fp j k n s sp t u w x set)) wff
			#"ws_isSet S /\ ws_live S /\ E. s E. t E. n E. sp E. fp E. cp E. u E. k E. w (d = fe_cfgC fe_aCp s t n sp fp cp u k w /\ fe_world word_V (fe_prog M) B w /\ fe_regs sp fp cp u /\ ws_w64 s /\ ws_w64 t /\ ws_w64 n /\ ws_w64 (pAdd s n) /\ ws_le t s /\ A. e ((fe_world word_V (fe_prog M) B e /\ fg_same w e t n /\ A. j A. x (word_below n j -> fe_cl w fe_hOS (pAdd s j) x -> fe_cl e fe_hOS (pAdd t j) x)) -> fg_rel M B D S (fe_cfg k sp fp cp u e)))")
		# Return pending: `d` is the return helper on the activation of `S` (no labels), whose operands start with the
		# results of its function, and `S` returns through its top frame
		(def F fg_ar ((M B D S d class) (dummy c cp fn fp fs k m sp u v w x set)) wff
			#"E. c E. k E. v E. fs E. u E. m E. sp E. fp E. cp E. w E. fn E. x (S = ws_run c k v mz fs u m /\ d = fe_cfg fe_aRet sp fp cp u w /\ (fe_world word_V (fe_prog M) B w /\ fg_hr M m w) /\ fe_regs sp fp cp u /\ ~ fs = mz /\ fg_fctx M B D w fs fn fp cp u /\ fg_locs w (fg_lt fn) v fp /\ fg_seg w (ws_app (ws_results fn) x) k (pAdd fp (ws_len (fg_lt fn))) /\ ws_tys x /\ sp = pAdd (pAdd fp (ws_len (fg_lt fn))) (ws_len k) /\ ws_next M B S = ws_return k fs m)")
		# Configurations the simulation tracks for WASM state `S`
		(def F fg_in ((M B D S d class)) wff
			#"fg_rel M B D S d \/ fg_zf M B D S d \/ fg_cpy M B D S d \/ fg_ar M B D S d")
		# Rank `N` of a configuration with code value `V` and entry `R`: 0 at the return helper, 1 at any other code but the
		# zero-fill and copy helpers, `n + 2` at those with `n` cells pending
		(def F fg_rkAt ((V R N class) (dummy a b n q set)) wff
			#"(V = fe_aRet /\ N = mz) \/ (~ V = fe_aRet /\ ~ V = fe_aZf /\ ~ V = fe_aCp /\ N = ms mz) \/ (V = fe_aZf /\ E. a E. n E. q (R = ir_pair a (ir_pair n q) /\ N = ms (ms n))) \/ (V = fe_aCp /\ E. a E. b E. n E. q (R = ir_pair a (ir_pair b (ir_pair n q)) /\ N = ms (ms n)))")
		# Phase rank of configuration `D` inside one WASM step
		(def F fg_rk ((D N class) (dummy r v set)) wff #"E. v E. r (D = ir_pair v r /\ fg_rkAt v r N)")
		# `E` is one phase rank below `D`
		(def F fg_dn ((E D class) (dummy r set)) wff #"E. r (fg_rk E r /\ fg_rk D (ms r))")
		# Obligation of `d` tracked for `S`: no UB and an outcome; each outcome jumps to a configuration tracked for `S` one
		# phase rank lower or for its successor, or exits as the successor ends: bit 1 on a trap, bit 0 on a return of results
		# held at `d`
		(def F fg_ok ((M B D S class) (d set) (dummy e k m o set)) wff
			#"~ yBad (ir_machine word_V (fe_prog M)) (ir_dom (fe_prog M)) d /\ A. o (yRun (ir_machine word_V (fe_prog M)) d o -> (E. e (yJc o e /\ ((fg_in M B D S e /\ fg_dn e d) \/ fg_in M B D (ws_next M B S) e))) \/ (fe_exit word_V c1 o /\ E. m (ws_next M B S = ws_budget m \/ ws_next M B S = ws_bounds m)) \/ (fe_exit word_V cz o /\ E. k E. m (ws_next M B S = ws_ok k m /\ fe_res M k d)))")
		# The general simulation from `c`: no UB or stuck configuration is reachable, and every exit is a WASM outcome of
		# the same input (bit 1 a trap, bit 0 a return whose results are in the stack table)
		(def F fe_simAll ((V M P B Args class) (c set) (dummy d k o set)) wff
			#"ySafeAt (ir_machine V P) (ir_dom P) c /\ A. d A. o (yReach (ir_machine V P) c d -> yRun (ir_machine V P) d o -> (fe_exit V c1 o -> fe_wTrap M B Args) /\ (fe_exit V cz o -> E. k (fe_res M k d /\ fe_wRet M B Args k)))")))
