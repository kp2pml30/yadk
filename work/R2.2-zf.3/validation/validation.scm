# Transpiled once from R2.2-zf.3/validation/validation.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.3 validation validation)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.3 control ctrl) F) R2.2-zf.3/control/ctrl:)
		(only (R2.2-zf.3 core cong) ws-cc ws-cw ws-subst))
	(export F ws-proj ws-mcwk ws-mcw ws-item ws-andsR ws-ands ws-orn ws-disj ws-ruleI ws-effI ws-cat ws-sndn ws-fstName ws-sndName ws-field ws-upto ws-iansR ws-exps ws-ccw)
	(begin
		(define F (unit "R2.2-zf.3/validation/validation"))
		(import-unit F R2.2-zf.3/control/ctrl:F)
		# Value types `mz` (i32) and `ms mz` (i64); a type list is a finite sequence of them
		(def F ws_types ((dummy x set)) class #"{x | x = mz \/ x = ms mz}")
		(def F ws_tys ((X class) (dummy n set)) wff #"E. n seq_of X n ws_types")
		# `L[V]` is `X`; unlike `ws_at` this separates a missing entry from the value `mz`
		(def F ws_nth ((L V X class) (dummy b i set)) wff #"E. i E. b (i = V /\ bytes_at L i b /\ b = X)")
		(def F ws_max ((A B class)) class #"ws_if (paLT A B) B A")
		(def F ws_w32 ((V class)) wff #"pNat V /\ paLT V wasm_mod32")
		(def F ws_w64 ((V class)) wff #"pNat V /\ paLT V word_mod64")
		# Operand stack `A` (top first) pops the types `N` (stack order) and keeps `K`. Under the dead flag `D = ms mz`
		# (code after an unconditional branch) `A` may be a prefix of `N`: the missing slots are polymorphic, nothing is kept
		(def F ws_popd ((D A N K class) (dummy x set)) wff
			#"A = ws_app N K \/ (D = ms mz /\ K = bytes_empty /\ E. x N = ws_app A x)")
		# Peak contribution of a stack of height `N`: none in dead code
		(def F ws_height ((D N class)) class #"ws_if (D = mz) N mz")
		# Judgment: in label context `G` (innermost first, label types in stack order), code `C` under dead flag `D` maps
		# operand stack `A` to `Z` (top first) with static peak `P`
		(def F ws_jdg ((G C D A Z P class)) class #"ws_pr G (ws_pr C (ws_pr D (ws_pr A (ws_pr Z P))))")
		# Row annotation: tag, immediate, tail, kept stack, popped and pushed types (blocktype parameters and results for
		# `block` / `loop` / `if`), tail peak, nested peaks, indexed type, function or body
		(def F ws_aux ((O V Bc K N U Q H J Fl class)) class
			#"ws_pr O (ws_pr V (ws_pr Bc (ws_pr K (ws_pr N (ws_pr U (ws_pr Q (ws_pr H (ws_pr J Fl))))))))")
		# wg-3.0 2.3-validation.instructions: a non-control instruction pops `N` and pushes `U` (stack order)
		(def F ws_effect ((F L G O V N U Fl class)) wff
			#"(O = ws_tC32 /\ ws_w32 V /\ N = bytes_empty /\ U = seq_cons mz bytes_empty) \/ (O = ws_tC64 /\ ws_w64 V /\ N = bytes_empty /\ U = seq_cons (ms mz) bytes_empty) \/ (O = ws_tA32 /\ V = mz /\ N = seq_cons mz (seq_cons mz bytes_empty) /\ U = seq_cons mz bytes_empty) \/ (O = ws_tA64 /\ V = mz /\ N = seq_cons (ms mz) (seq_cons (ms mz) bytes_empty) /\ U = seq_cons (ms mz) bytes_empty) \/ (O = ws_tS32 /\ V = mz /\ N = seq_cons mz (seq_cons mz bytes_empty) /\ U = seq_cons mz bytes_empty) \/ (O = ws_tS64 /\ V = mz /\ N = seq_cons (ms mz) (seq_cons (ms mz) bytes_empty) /\ U = seq_cons (ms mz) bytes_empty) \/ (O = ws_tE32 /\ V = mz /\ N = seq_cons mz (seq_cons mz bytes_empty) /\ U = seq_cons mz bytes_empty) \/ (O = ws_tE64 /\ V = mz /\ N = seq_cons (ms mz) (seq_cons (ms mz) bytes_empty) /\ U = seq_cons mz bytes_empty) \/ (O = ws_tZ32 /\ V = mz /\ N = seq_cons mz bytes_empty /\ U = seq_cons mz bytes_empty) \/ (O = ws_tZ64 /\ V = mz /\ N = seq_cons (ms mz) bytes_empty /\ U = seq_cons mz bytes_empty) \/ (O = ws_tGet /\ ws_nth L V Fl /\ N = bytes_empty /\ U = seq_cons Fl bytes_empty) \/ (O = ws_tSet /\ ws_nth L V Fl /\ N = seq_cons Fl bytes_empty /\ U = bytes_empty) \/ (O = ws_tBrIf /\ ws_nth G V Fl /\ N = seq_cons mz Fl /\ U = Fl) \/ (O = ws_tCall /\ ws_nth F V Fl /\ N = ws_rev (ws_params Fl) /\ U = ws_rev (ws_results Fl)) \/ (O = ws_tLoad /\ ws_fst V = mz /\ ws_w32 (ws_snd V) /\ N = seq_cons mz bytes_empty /\ U = seq_cons mz bytes_empty) \/ (O = ws_tStore /\ ws_fst V = mz /\ ws_w32 (ws_snd V) /\ N = seq_cons mz (seq_cons mz bytes_empty) /\ U = bytes_empty) \/ (O = ws_tSize /\ V = mz /\ N = bytes_empty /\ U = seq_cons mz bytes_empty) \/ (O = ws_tGrow /\ V = mz /\ N = seq_cons mz bytes_empty /\ U = seq_cons mz bytes_empty)")
		# `J` is the judgment of a row of certificate `T` at an index below `I`
		(def F ws_before ((T I J class) (dummy j r set)) wff
			#"E. j E. r (paLT j I /\ bytes_at T j r /\ ws_fst r = J)")
		# R2.2-slice2 `pRule`: end, simple effect, `return`, `br`, `return_call`, `block`, `loop`, `if`; premises from
		# earlier rows. Branches make the rest dead; a nested body counts on top of the kept stack `K`
		(def F ws_rule ((F L R T I G C D A Z P O V Bc K N U Q H J Fl class)) wff
			#"ws_tys A /\ ws_tys Z /\ ws_tys K /\ ( (C = mz /\ ws_popd D A Z bytes_empty /\ P = ws_height D (ws_len A)) \/ (C = ws_cons (ws_inst O V) Bc /\ ws_effect F L G O V N U Fl /\ ws_popd D A N K /\ ws_before T I (ws_jdg G Bc D (ws_app U K) Z Q) /\ P = ws_max (ws_height D (ws_len A)) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tRet /\ V = mz /\ ws_popd D A R K /\ ws_before T I (ws_jdg G Bc (ms mz) bytes_empty Z Q) /\ P = ws_max (ws_height D (ws_len A)) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tBr /\ ws_nth G V Fl /\ ws_popd D A Fl K /\ ws_before T I (ws_jdg G Bc (ms mz) bytes_empty Z Q) /\ P = ws_max (ws_height D (ws_len A)) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tTail /\ ws_nth F V Fl /\ ws_rev (ws_results Fl) = R /\ ws_popd D A (ws_rev (ws_params Fl)) K /\ ws_before T I (ws_jdg G Bc (ms mz) bytes_empty Z Q) /\ P = ws_max (ws_height D (ws_len A)) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tBlock /\ V = ws_pr (ws_pr N U) Fl /\ ws_tys N /\ ws_tys U /\ ws_popd D A (ws_rev N) K /\ ws_before T I (ws_jdg (seq_cons (ws_rev U) G) Fl mz (ws_rev N) (ws_rev U) H) /\ ws_before T I (ws_jdg G Bc D (ws_app (ws_rev U) K) Z Q) /\ P = ws_max (ws_height D (ws_max (ws_len A) (pAdd (ws_len K) H))) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tLoop /\ V = ws_pr (ws_pr N U) Fl /\ ws_tys N /\ ws_tys U /\ ws_popd D A (ws_rev N) K /\ ws_before T I (ws_jdg (seq_cons (ws_rev N) G) Fl mz (ws_rev N) (ws_rev U) H) /\ ws_before T I (ws_jdg G Bc D (ws_app (ws_rev U) K) Z Q) /\ P = ws_max (ws_height D (ws_max (ws_len A) (pAdd (ws_len K) H))) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tIf /\ V = ws_pr (ws_pr N U) Fl /\ ws_tys N /\ ws_tys U /\ ws_popd D A (seq_cons mz (ws_rev N)) K /\ ws_before T I (ws_jdg (seq_cons (ws_rev U) G) (ws_fst Fl) mz (ws_rev N) (ws_rev U) H) /\ ws_before T I (ws_jdg (seq_cons (ws_rev U) G) (ws_snd Fl) mz (ws_rev N) (ws_rev U) J) /\ ws_before T I (ws_jdg G Bc D (ws_app (ws_rev U) K) Z Q) /\ P = ws_max (ws_height D (ws_max (ws_len A) (pAdd (ws_len K) (ws_max H J)))) Q))")
		# Row `Y = ws_pr (ws_jdg ...) (ws_aux ...)` at index `I` follows a rule
		(def F ws_rowOk ((F L R T I Y class)) wff
			#"ws_rule F L R T I (ws_fst (ws_fst Y)) (ws_fst (ws_snd (ws_fst Y))) (ws_fst (ws_snd (ws_snd (ws_fst Y)))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_fst Y))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst Y)))))) (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst Y)))))) (ws_fst (ws_snd Y)) (ws_fst (ws_snd (ws_snd Y))) (ws_fst (ws_snd (ws_snd (ws_snd Y)))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd Y))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd Y)))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd Y))))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd Y)))))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd Y))))))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd Y)))))))))) (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd Y))))))))))")
		# Typing certificate: a finite sequence of rows, each checked against the earlier ones (no depth cap)
		(def F ws_cert ((F L R T class) (dummy i n r set)) wff
			#"(E. n seq_of T n seq_univ) /\ A. i A. r (bytes_at T i r -> ws_rowOk F L R T i r)")
		# Function typing: locals are parameters then declared locals; results return top first (`ws_rev Rs`). The
		# certificate derives the body, live, under the implicit function label from an empty operand stack to the results,
		# with exactly the annotated peak
		(def F ws_typed ((F Ps Rs Vs Body P class) (dummy d i r set)) wff
			#"ws_tys Ps /\ ws_tys Rs /\ ws_tys Vs /\ E. d (ws_cert F (ws_app Ps Vs) (ws_rev Rs) d /\ E. i E. r (bytes_at d i r /\ ws_fst r = ws_jdg (seq_cons (ws_rev Rs) bytes_empty) Body mz bytes_empty (ws_rev Rs) P))")
		# A table entry is a nonempty record (as `ws_cCall` tests `mz` for a missing entry) with a typed body
		(def F ws_funcOk ((F Fn class)) wff
			#"~ Fn = mz /\ ws_typed F (ws_params Fn) (ws_results Fn) (ws_locals Fn) (ws_body Fn) (ws_peak Fn)")
		# Module validation: export 0 exists, initial pages at most the maximum, at most 65536, octet data, every function typed
		(def F ws_valid ((M class) (dummy f i n set)) wff
			#"~ ws_funcs M = bytes_empty /\ ws_le (ws_pages M) (ws_maxPages M) /\ ws_le (ws_maxPages M) u10000 /\ (E. n bytes_seq (ws_data M) n) /\ (E. n seq_of (ws_funcs M) n seq_univ) /\ A. i A. f (bytes_at (ws_funcs M) i f -> ws_funcOk (ws_funcs M) f)")
		(define (ws-proj k n) (if (= k n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (ws-proj k (- n 1)) 'anl)))
		(define (ws-mcwk p vs ws k n)
			(mm1-lazy
				(tac-bind
					(tac-bind (ws-cw p (car vs)) (lambda (%v3) (tac-return (list 'Lsyl %v3 (ws-proj k n)))))
					(lambda (s)
						(if (null? (cdr vs)) (tac-return s)
							(tac-bind
								(ws-mcwk (ws-subst p (list (car vs)) (list (car ws))) (cdr vs) (cdr ws) (+ k 1) n)
								(lambda (%v4) (tac-return (list 'bitrd s %v4)))))))))
		(define (ws-mcw p vs ws n) (mm1-lazy (ws-mcwk p vs ws 1 n)))
		(define (ws-item x) (if (equal? x 'e) 'mEqId x))
		(define (ws-andsR acc xs) (if (null? xs) acc (ws-andsR (list 'iani acc (ws-item (car xs))) (cdr xs))))
		(define (ws-ands xs) (ws-andsR (ws-item (car xs)) (cdr xs)))
		(define (ws-orn k p) (if (= k 0) p (list 'orl (ws-orn (- k 1) p))))
		(define (ws-disj k n p) (ws-orn (- n k) (if (= k 1) p (list 'orr p))))
		(define (ws-ruleI k xs)
			(mm1-lazy (fresh (list 'iani '(iani (iani ha hz) hk) (ws-disj k 8 (ws-ands xs))))))
		(define (ws-effI k xs) (mm1-lazy (fresh (ws-disj k 18 (ws-ands xs)))))
		(define (ws-cat xs ys) (if (null? xs) ys (cons (car xs) (ws-cat (cdr xs) ys))))
		(define (ws-sndn k x) (if (= k 0) x (list 'ws_sndEq (ws-sndn (- k 1) x))))
		(define (ws-fstName k) (if (= k 0) 'ws_fstPr (string->symbol (string-append "ws_fst" (mm1-string k)))))
		(define (ws-sndName k) (if (= k 1) 'ws_sndPr (string->symbol (string-append "ws_snd" (mm1-string k)))))
		(define (ws-field k n base)
			(if (= k (- n 1)) (list 'mEqTr (ws-sndn k base) (ws-sndName k))
				(list 'mEqTr (list 'ws_fstEq (ws-sndn k base)) (ws-fstName k))))
		(define (ws-upto a b) (if (< a b) (cons a (ws-upto (+ a 1) b)) '()))
		(define (ws-iansR acc xs) (if (null? xs) acc (ws-iansR (list 'ian acc (car xs)) (cdr xs))))
		(theorem F ws_fst7 ((A B C D E F G H I class))
			#"ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C (ws_pr D (ws_pr E (ws_pr F (ws_pr G (ws_pr H I))))))))))))))) = H"
			'(mEqTr (ws_fstEq ws_snd7) ws_fstPr))
		(theorem F ws_snd8 ((A B C D E F G H I class))
			#"ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C (ws_pr D (ws_pr E (ws_pr F (ws_pr G (ws_pr H I))))))))))))))) = I"
			'(mEqTr (ws_sndEq ws_snd7) ws_sndPr))
		(theorem F ws_fst8 ((A B C D E F G H I J class))
			#"ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C (ws_pr D (ws_pr E (ws_pr F (ws_pr G (ws_pr H (ws_pr I J))))))))))))))))) = I"
			'(mEqTr (ws_fstEq ws_snd8) ws_fstPr))
		(theorem F ws_snd9 ((A B C D E F G H I J class))
			#"ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_pr A (ws_pr B (ws_pr C (ws_pr D (ws_pr E (ws_pr F (ws_pr G (ws_pr H (ws_pr I J))))))))))))))))) = J"
			'(mEqTr (ws_sndEq ws_snd8) ws_sndPr))
		(define (ws-exps m p) (if (= m 1) p (list 'exp (ws-exps (- m 1) p))))
		(define (ws-ccw p vs ws n)
			(mm1-lazy (tac-bind (ws-mcw p vs ws n) (lambda (%v6) (tac-return (ws-exps n %v6))))))
		(theorem F pub ws_jdgEq ((G C D A Z P G2 C2 D2 A2 Z2 P2 class))
			#"G = G2 -> C = C2 -> D = D2 -> A = A2 -> Z = Z2 -> P = P2 -> ws_jdg G C D A Z P = ws_jdg G2 C2 D2 A2 Z2 P2"
			'(exp @ exp @ exp @ exp @ exp @ ws_prEqd an5l @ ws_prEqd (Lsyl anr an4l) @ ws_prEqd
				(Lsyl anr an3l) @ ws_prEqd (Lsyl anr anll) @ ws_prEqd anlr anr))
		(theorem F pub ws_maxEq ((A B C D class)) #"A = C -> B = D -> ws_max A B = ws_max C D"
			'(exp @ ws_ifEqd (bitrd (Lsyl word_ltCongL anl) (Lsyl ordLtCongR anr)) anr anl))
		(theorem F pub ws_heightEq ((D N E M class)) #"D = E -> N = M -> ws_height D N = ws_height E M"
			'(exp @ ws_ifEqd (Lsyl Teqeq1 anl) anr (La1i mEqId)))
		(theorem F ws_tysCong ((X X2 class)) #"X = X2 -> (ws_tys X <-> ws_tys X2)"
			(mm1-proof (tac-bind (ws-cw '(ws_tys X) 'X) (lambda (%v7) (fresh %v7)))))
		(theorem F ws_w32Cong ((X X2 class)) #"X = X2 -> (ws_w32 X <-> ws_w32 X2)"
			(mm1-proof (tac-bind (ws-cw '(ws_w32 X) 'X) (lambda (%v8) (fresh %v8)))))
		(theorem F ws_w64Cong ((X X2 class)) #"X = X2 -> (ws_w64 X <-> ws_w64 X2)"
			(mm1-proof (tac-bind (ws-cw '(ws_w64 X) 'X) (lambda (%v9) (fresh %v9)))))
		(theorem F ws_nthCong ((L V X L2 V2 X2 class))
			#"L = L2 -> V = V2 -> X = X2 -> (ws_nth L V X <-> ws_nth L2 V2 X2)"
			(mm1-proof (tac-bind (ws-ccw '(ws_nth L V X) '(L V X) '(L2 V2 X2) 3) (lambda (%v10) (fresh %v10)))))
		(theorem F ws_popdCong ((D A N K D2 A2 N2 K2 class))
			#"D = D2 -> A = A2 -> N = N2 -> K = K2 -> (ws_popd D A N K <-> ws_popd D2 A2 N2 K2)"
			(mm1-proof
				(tac-bind (ws-ccw '(ws_popd D A N K) '(D A N K) '(D2 A2 N2 K2) 4) (lambda (%v11) (fresh %v11)))))
		(theorem F ws_beforeCong ((T I J T2 I2 J2 class))
			#"T = T2 -> I = I2 -> J = J2 -> (ws_before T I J <-> ws_before T2 I2 J2)"
			(mm1-proof
				(tac-bind (ws-ccw '(ws_before T I J) '(T I J) '(T2 I2 J2) 3) (lambda (%v12) (fresh %v12)))))
		# Congruence rules for `ws-cong` (`ws_cong_f` for head `f`)
		(theorem F ws_cong_ws_tys ((X X2 class)) #"X = X2 -> (ws_tys X <-> ws_tys X2)"
			'ws_tysCong)
		(theorem F ws_cong_ws_w32 ((X X2 class)) #"X = X2 -> (ws_w32 X <-> ws_w32 X2)"
			'ws_w32Cong)
		(theorem F ws_cong_ws_w64 ((X X2 class)) #"X = X2 -> (ws_w64 X <-> ws_w64 X2)"
			'ws_w64Cong)
		(theorem F ws_cong_ws_nth ((L V X L2 V2 X2 class))
			#"L = L2 -> V = V2 -> X = X2 -> (ws_nth L V X <-> ws_nth L2 V2 X2)"
			'ws_nthCong)
		(theorem F ws_cong_ws_popd ((D A N K D2 A2 N2 K2 class))
			#"D = D2 -> A = A2 -> N = N2 -> K = K2 -> (ws_popd D A N K <-> ws_popd D2 A2 N2 K2)"
			'ws_popdCong)
		(theorem F ws_cong_ws_before ((T I J T2 I2 J2 class))
			#"T = T2 -> I = I2 -> J = J2 -> (ws_before T I J <-> ws_before T2 I2 J2)"
			'ws_beforeCong)
		(theorem F ws_cong_ws_jdg ((G C D A Z P G2 C2 D2 A2 Z2 P2 class))
			#"G = G2 -> C = C2 -> D = D2 -> A = A2 -> Z = Z2 -> P = P2 -> ws_jdg G C D A Z P = ws_jdg G2 C2 D2 A2 Z2 P2"
			'ws_jdgEq)
		(theorem F ws_cong_ws_max ((A B C D class)) #"A = C -> B = D -> ws_max A B = ws_max C D"
			'ws_maxEq)
		(theorem F ws_cong_ws_height ((D N E M class)) #"D = E -> N = M -> ws_height D N = ws_height E M"
			'ws_heightEq)
		# Rewrite an effect, e.g. a call's `ws_rev (ws_params Fl)` to a literal stack
		(theorem F pub ws_effectCong ((F L G O V N U Fl F2 L2 G2 O2 V2 N2 U2 Fl2 class))
			#"F = F2 -> L = L2 -> G = G2 -> O = O2 -> V = V2 -> N = N2 -> U = U2 -> Fl = Fl2 -> (ws_effect F L G O V N U Fl <-> ws_effect F2 L2 G2 O2 V2 N2 U2 Fl2)"
			(mm1-proof
				(tac-bind
					(ws-ccw '(ws_effect F L G O V N U Fl) '(F L G O V N U Fl) '(F2 L2 G2 O2 V2 N2 U2 Fl2) 8)
					(lambda (%v13) (fresh %v13)))))
		(theorem F ws_cong_ws_effect ((F L G O V N U Fl F2 L2 G2 O2 V2 N2 U2 Fl2 class))
			#"F = F2 -> L = L2 -> G = G2 -> O = O2 -> V = V2 -> N = N2 -> U = U2 -> Fl = Fl2 -> (ws_effect F L G O V N U Fl <-> ws_effect F2 L2 G2 O2 V2 N2 U2 Fl2)"
			'ws_effectCong)
		(theorem F ws_ruleCong
			((F L R T I G C D A Z P O V Bc K N U Q H J Fl F2 L2 R2 T2 I2 G2 C2 D2 A2 Z2 P2 O2 V2 Bc2 K2 N2 U2
					Q2 H2 J2 Fl2 class))
			#"F = F2 -> L = L2 -> R = R2 -> T = T2 -> I = I2 -> G = G2 -> C = C2 -> D = D2 -> A = A2 -> Z = Z2 -> P = P2 -> O = O2 -> V = V2 -> Bc = Bc2 -> K = K2 -> N = N2 -> U = U2 -> Q = Q2 -> H = H2 -> J = J2 -> Fl = Fl2 -> (ws_rule F L R T I G C D A Z P O V Bc K N U Q H J Fl <-> ws_rule F2 L2 R2 T2 I2 G2 C2 D2 A2 Z2 P2 O2 V2 Bc2 K2 N2 U2 Q2 H2 J2 Fl2)"
			(mm1-proof
				(tac-bind
					(ws-ccw '(ws_rule F L R T I G C D A Z P O V Bc K N U Q H J Fl)
						'(F L R T I G C D A Z P O V Bc K N U Q H J Fl)
						'(F2 L2 R2 T2 I2 G2 C2 D2 A2 Z2 P2 O2 V2 Bc2 K2 N2 U2 Q2 H2 J2 Fl2) 21)
					(lambda (%v14) (fresh %v14)))))
		(theorem F ws_cong_ws_rule
			((F L R T I G C D A Z P O V Bc K N U Q H J Fl F2 L2 R2 T2 I2 G2 C2 D2 A2 Z2 P2 O2 V2 Bc2 K2 N2 U2
					Q2 H2 J2 Fl2 class))
			#"F = F2 -> L = L2 -> R = R2 -> T = T2 -> I = I2 -> G = G2 -> C = C2 -> D = D2 -> A = A2 -> Z = Z2 -> P = P2 -> O = O2 -> V = V2 -> Bc = Bc2 -> K = K2 -> N = N2 -> U = U2 -> Q = Q2 -> H = H2 -> J = J2 -> Fl = Fl2 -> (ws_rule F L R T I G C D A Z P O V Bc K N U Q H J Fl <-> ws_rule F2 L2 R2 T2 I2 G2 C2 D2 A2 Z2 P2 O2 V2 Bc2 K2 N2 U2 Q2 H2 J2 Fl2)"
			'ws_ruleCong)
		(theorem F ws_rowOkCong ((F L R T I Y F2 L2 R2 T2 I2 Y2 class))
			#"F = F2 -> L = L2 -> R = R2 -> T = T2 -> I = I2 -> Y = Y2 -> (ws_rowOk F L R T I Y <-> ws_rowOk F2 L2 R2 T2 I2 Y2)"
			(mm1-proof
				(tac-bind (ws-ccw '(ws_rowOk F L R T I Y) '(F L R T I Y) '(F2 L2 R2 T2 I2 Y2) 6)
					(lambda (%v15) (fresh %v15)))))
		(theorem F ws_cong_ws_rowOk ((F L R T I Y F2 L2 R2 T2 I2 Y2 class))
			#"F = F2 -> L = L2 -> R = R2 -> T = T2 -> I = I2 -> Y = Y2 -> (ws_rowOk F L R T I Y <-> ws_rowOk F2 L2 R2 T2 I2 Y2)"
			'ws_rowOkCong)
		(theorem F ws_rowOkCongY ((F L R T I Y Z class))
			#"Y = Z -> (ws_rowOk F L R T I Y <-> ws_rowOk F L R T I Z)"
			(mm1-proof (tac-bind (ws-cw '(ws_rowOk F L R T I Y) 'Y) (lambda (%v16) (fresh %v16)))))
		(theorem F ws_rowOkCongI ((F L R T I J Y class))
			#"I = J -> (ws_rowOk F L R T I Y <-> ws_rowOk F L R T J Y)"
			(mm1-proof (tac-bind (ws-cw '(ws_rowOk F L R T I Y) 'I) (lambda (%v17) (fresh %v17)))))
		(theorem F ws_ruleEq
			((F L R T I G C D A Z P O V Bc K N U Q H J Fl G2 C2 D2 A2 Z2 P2 O2 V2 Bc2 K2 N2 U2 Q2 H2 J2 Fl2
					class))
			#"G = G2 /\ C = C2 /\ D = D2 /\ A = A2 /\ Z = Z2 /\ P = P2 /\ O = O2 /\ V = V2 /\ Bc = Bc2 /\ K = K2 /\ N = N2 /\ U = U2 /\ Q = Q2 /\ H = H2 /\ J = J2 /\ Fl = Fl2 -> (ws_rule F L R T I G C D A Z P O V Bc K N U Q H J Fl <-> ws_rule F L R T I G2 C2 D2 A2 Z2 P2 O2 V2 Bc2 K2 N2 U2 Q2 H2 J2 Fl2)"
			(mm1-proof
				(tac-bind
					(ws-mcw '(ws_rule F L R T I G C D A Z P O V Bc K N U Q H J Fl)
						'(G C D A Z P O V Bc K N U Q H J Fl)
						'(G2 C2 D2 A2 Z2 P2 O2 V2 Bc2 K2 N2 U2 Q2 H2 J2 Fl2) 16) (lambda (%v18) (fresh %v18)))))
		# A row is checked by its rule instance
		(theorem F pub ws_rowOkI ((F L R T I G C D A Z P O V Bc K N U Q H J Fl class))
			#"ws_rule F L R T I G C D A Z P O V Bc K N U Q H J Fl -> ws_rowOk F L R T I (ws_pr (ws_jdg G C D A Z P) (ws_aux O V Bc K N U Q H J Fl))"
			(let*
				((fs
						(ws-cat (map (lambda (k) (ws-field k 6 'ws_fstPr)) (ws-upto 0 6))
							(map (lambda (k) (ws-field k 10 'ws_sndPr)) (ws-upto 0 10)))))
				(list 'bi2i (list 'ws_ruleEq (ws-iansR (car fs) (cdr fs))))))
		(theorem F ws_beforeEq ((T I J J2 class)) #"J = J2 -> (ws_before T I J <-> ws_before T I J2)"
			'(Lsyl (ws_beforeCong mEqId mEqId) Lid))
		# Rule introductions, one per rule; `ws_rowOkI` turns each into a checked row
		(theorem F pub ws_ruleEndI
			((F L R T I G D A Z P O V Bc K N U Q H J Fl class) (ha #"ws_tys A") (hz #"ws_tys Z")
				(hk #"ws_tys K") (hp #"ws_popd D A Z bytes_empty") (hq #"P = ws_height D (ws_len A)"))
			#"ws_rule F L R T I G mz D A Z P O V Bc K N U Q H J Fl"
			(mm1-proof (ws-ruleI 1 '(e hp hq))))
		(theorem F pub ws_ruleSimpleI
			((F L R T I G O V Bc D A Z P K N U Q H J Fl class) (ha #"ws_tys A") (hz #"ws_tys Z")
				(hk #"ws_tys K") (he #"ws_effect F L G O V N U Fl") (hp #"ws_popd D A N K")
				(hb #"ws_before T I (ws_jdg G Bc D (ws_app U K) Z Q)")
				(hq #"P = ws_max (ws_height D (ws_len A)) Q"))
			#"ws_rule F L R T I G (ws_cons (ws_inst O V) Bc) D A Z P O V Bc K N U Q H J Fl"
			(mm1-proof (ws-ruleI 2 '(e he hp hb hq))))
		(theorem F pub ws_ruleRetI
			((F L R T I G Bc D A Z P K N U Q H J Fl class) (ha #"ws_tys A") (hz #"ws_tys Z") (hk #"ws_tys K")
				(hp #"ws_popd D A R K") (hb #"ws_before T I (ws_jdg G Bc (ms mz) bytes_empty Z Q)")
				(hq #"P = ws_max (ws_height D (ws_len A)) Q"))
			#"ws_rule F L R T I G (ws_cons (ws_inst ws_tRet mz) Bc) D A Z P ws_tRet mz Bc K N U Q H J Fl"
			(mm1-proof (ws-ruleI 3 '(e e e hp hb hq))))
		(theorem F pub ws_ruleBrI
			((F L R T I G V Bc D A Z P K N U Q H J Fl class) (ha #"ws_tys A") (hz #"ws_tys Z")
				(hk #"ws_tys K") (hl #"ws_nth G V Fl") (hp #"ws_popd D A Fl K")
				(hb #"ws_before T I (ws_jdg G Bc (ms mz) bytes_empty Z Q)")
				(hq #"P = ws_max (ws_height D (ws_len A)) Q"))
			#"ws_rule F L R T I G (ws_cons (ws_inst ws_tBr V) Bc) D A Z P ws_tBr V Bc K N U Q H J Fl"
			(mm1-proof (ws-ruleI 4 '(e e hl hp hb hq))))
		(theorem F pub ws_ruleTailI
			((F L R T I G V Bc D A Z P K N U Q H J Fl class) (ha #"ws_tys A") (hz #"ws_tys Z")
				(hk #"ws_tys K") (hl #"ws_nth F V Fl") (hr #"ws_rev (ws_results Fl) = R")
				(hp #"ws_popd D A (ws_rev (ws_params Fl)) K")
				(hb #"ws_before T I (ws_jdg G Bc (ms mz) bytes_empty Z Q)")
				(hq #"P = ws_max (ws_height D (ws_len A)) Q"))
			#"ws_rule F L R T I G (ws_cons (ws_inst ws_tTail V) Bc) D A Z P ws_tTail V Bc K N U Q H J Fl"
			(mm1-proof (ws-ruleI 5 '(e e hl hr hp hb hq))))
		(theorem F pub ws_ruleBlockI
			((F L R T I G Ps Rs Body Bc D A Z P K Q H J class) (ha #"ws_tys A") (hz #"ws_tys Z")
				(hk #"ws_tys K") (hn #"ws_tys Ps") (hu #"ws_tys Rs") (hp #"ws_popd D A (ws_rev Ps) K")
				(hh #"ws_before T I (ws_jdg (seq_cons (ws_rev Rs) G) Body mz (ws_rev Ps) (ws_rev Rs) H)")
				(hb #"ws_before T I (ws_jdg G Bc D (ws_app (ws_rev Rs) K) Z Q)")
				(hq #"P = ws_max (ws_height D (ws_max (ws_len A) (pAdd (ws_len K) H))) Q"))
			#"ws_rule F L R T I G (ws_cons (ws_inst ws_tBlock (ws_pr (ws_pr Ps Rs) Body)) Bc) D A Z P ws_tBlock (ws_pr (ws_pr Ps Rs) Body) Bc K Ps Rs Q H J Body"
			(mm1-proof (ws-ruleI 6 '(e e e hn hu hp hh hb hq))))
		(theorem F pub ws_ruleLoopI
			((F L R T I G Ps Rs Body Bc D A Z P K Q H J class) (ha #"ws_tys A") (hz #"ws_tys Z")
				(hk #"ws_tys K") (hn #"ws_tys Ps") (hu #"ws_tys Rs") (hp #"ws_popd D A (ws_rev Ps) K")
				(hh #"ws_before T I (ws_jdg (seq_cons (ws_rev Ps) G) Body mz (ws_rev Ps) (ws_rev Rs) H)")
				(hb #"ws_before T I (ws_jdg G Bc D (ws_app (ws_rev Rs) K) Z Q)")
				(hq #"P = ws_max (ws_height D (ws_max (ws_len A) (pAdd (ws_len K) H))) Q"))
			#"ws_rule F L R T I G (ws_cons (ws_inst ws_tLoop (ws_pr (ws_pr Ps Rs) Body)) Bc) D A Z P ws_tLoop (ws_pr (ws_pr Ps Rs) Body) Bc K Ps Rs Q H J Body"
			(mm1-proof (ws-ruleI 7 '(e e e hn hu hp hh hb hq))))
		(theorem F pub ws_ruleIfI
			((F L R T I G Ps Rs Th El Bc D A Z P K Q H J class) (ha #"ws_tys A") (hz #"ws_tys Z")
				(hk #"ws_tys K") (hn #"ws_tys Ps") (hu #"ws_tys Rs")
				(hp #"ws_popd D A (seq_cons mz (ws_rev Ps)) K")
				(hh #"ws_before T I (ws_jdg (seq_cons (ws_rev Rs) G) Th mz (ws_rev Ps) (ws_rev Rs) H)")
				(hj #"ws_before T I (ws_jdg (seq_cons (ws_rev Rs) G) El mz (ws_rev Ps) (ws_rev Rs) J)")
				(hb #"ws_before T I (ws_jdg G Bc D (ws_app (ws_rev Rs) K) Z Q)")
				(hq #"P = ws_max (ws_height D (ws_max (ws_len A) (pAdd (ws_len K) (ws_max H J)))) Q"))
			#"ws_rule F L R T I G (ws_cons (ws_inst ws_tIf (ws_pr (ws_pr Ps Rs) (ws_pr Th El))) Bc) D A Z P ws_tIf (ws_pr (ws_pr Ps Rs) (ws_pr Th El)) Bc K Ps Rs Q H J (ws_pr Th El)"
			(mm1-proof
				(ws-ruleI 8
					'(e e e hn hu hp
						(mpbir (ws_beforeEq (ws_jdgEq mEqId ws_fstPr mEqId mEqId mEqId mEqId)) hh)
						(mpbir (ws_beforeEq (ws_jdgEq mEqId ws_sndPr mEqId mEqId mEqId mEqId)) hj) hb hq))))
		# Effect introductions, one per non-control instruction
		(theorem F pub ws_effC32I ((F L G V Fl class) (h #"ws_w32 V"))
			#"ws_effect F L G ws_tC32 V bytes_empty (seq_cons mz bytes_empty) Fl"
			(mm1-proof (ws-effI 1 '(e h e e))))
		(theorem F pub ws_effC64I ((F L G V Fl class) (h #"ws_w64 V"))
			#"ws_effect F L G ws_tC64 V bytes_empty (seq_cons (ms mz) bytes_empty) Fl"
			(mm1-proof (ws-effI 2 '(e h e e))))
		(theorem F pub ws_effA32I ((F L G Fl class))
			#"ws_effect F L G ws_tA32 mz (seq_cons mz (seq_cons mz bytes_empty)) (seq_cons mz bytes_empty) Fl"
			(mm1-proof (ws-effI 3 '(e e e e))))
		(theorem F pub ws_effA64I ((F L G Fl class))
			#"ws_effect F L G ws_tA64 mz (seq_cons (ms mz) (seq_cons (ms mz) bytes_empty)) (seq_cons (ms mz) bytes_empty) Fl"
			(mm1-proof (ws-effI 4 '(e e e e))))
		(theorem F pub ws_effS32I ((F L G Fl class))
			#"ws_effect F L G ws_tS32 mz (seq_cons mz (seq_cons mz bytes_empty)) (seq_cons mz bytes_empty) Fl"
			(mm1-proof (ws-effI 5 '(e e e e))))
		(theorem F pub ws_effS64I ((F L G Fl class))
			#"ws_effect F L G ws_tS64 mz (seq_cons (ms mz) (seq_cons (ms mz) bytes_empty)) (seq_cons (ms mz) bytes_empty) Fl"
			(mm1-proof (ws-effI 6 '(e e e e))))
		(theorem F pub ws_effE32I ((F L G Fl class))
			#"ws_effect F L G ws_tE32 mz (seq_cons mz (seq_cons mz bytes_empty)) (seq_cons mz bytes_empty) Fl"
			(mm1-proof (ws-effI 7 '(e e e e))))
		(theorem F pub ws_effE64I ((F L G Fl class))
			#"ws_effect F L G ws_tE64 mz (seq_cons (ms mz) (seq_cons (ms mz) bytes_empty)) (seq_cons mz bytes_empty) Fl"
			(mm1-proof (ws-effI 8 '(e e e e))))
		(theorem F pub ws_effZ32I ((F L G Fl class))
			#"ws_effect F L G ws_tZ32 mz (seq_cons mz bytes_empty) (seq_cons mz bytes_empty) Fl"
			(mm1-proof (ws-effI 9 '(e e e e))))
		(theorem F pub ws_effZ64I ((F L G Fl class))
			#"ws_effect F L G ws_tZ64 mz (seq_cons (ms mz) bytes_empty) (seq_cons mz bytes_empty) Fl"
			(mm1-proof (ws-effI 10 '(e e e e))))
		(theorem F pub ws_effGetI ((F L G V Fl class) (h #"ws_nth L V Fl"))
			#"ws_effect F L G ws_tGet V bytes_empty (seq_cons Fl bytes_empty) Fl"
			(mm1-proof (ws-effI 11 '(e h e e))))
		(theorem F pub ws_effSetI ((F L G V Fl class) (h #"ws_nth L V Fl"))
			#"ws_effect F L G ws_tSet V (seq_cons Fl bytes_empty) bytes_empty Fl"
			(mm1-proof (ws-effI 12 '(e h e e))))
		(theorem F pub ws_effBrIfI ((F L G V Fl class) (h #"ws_nth G V Fl"))
			#"ws_effect F L G ws_tBrIf V (seq_cons mz Fl) Fl Fl"
			(mm1-proof (ws-effI 13 '(e h e e))))
		(theorem F pub ws_effCallI ((F L G V Fl class) (h #"ws_nth F V Fl"))
			#"ws_effect F L G ws_tCall V (ws_rev (ws_params Fl)) (ws_rev (ws_results Fl)) Fl"
			(mm1-proof (ws-effI 14 '(e h e e))))
		(theorem F pub ws_effLoadI ((F L G V Fl class) (h1 #"ws_fst V = mz") (h2 #"ws_w32 (ws_snd V)"))
			#"ws_effect F L G ws_tLoad V (seq_cons mz bytes_empty) (seq_cons mz bytes_empty) Fl"
			(mm1-proof (ws-effI 15 '(e h1 h2 e e))))
		(theorem F pub ws_effStoreI ((F L G V Fl class) (h1 #"ws_fst V = mz") (h2 #"ws_w32 (ws_snd V)"))
			#"ws_effect F L G ws_tStore V (seq_cons mz (seq_cons mz bytes_empty)) bytes_empty Fl"
			(mm1-proof (ws-effI 16 '(e h1 h2 e e))))
		(theorem F pub ws_effSizeI ((F L G Fl class))
			#"ws_effect F L G ws_tSize mz bytes_empty (seq_cons mz bytes_empty) Fl"
			(mm1-proof (ws-effI 17 '(e e e e))))
		(theorem F pub ws_effGrowI ((F L G Fl class))
			#"ws_effect F L G ws_tGrow mz (seq_cons mz bytes_empty) (seq_cons mz bytes_empty) Fl"
			(mm1-proof (ws-effI 18 '(e e e e))))
		# Pops: an exact split `A = N ++ K`; a dead prefix (`N = A ++ X`); popping nothing; popping everything
		(theorem F pub ws_popdI ((D A N K class) (h #"A = ws_app N K")) #"ws_popd D A N K"
			(fresh '(orl h)))
		(theorem F pub ws_popdDead ((A N X class) (h #"N = ws_app A X") (hx #"ws_isSet X"))
			#"ws_popd (ms mz) A N bytes_empty"
			(fresh
				'(orr @ iani (iani mEqId mEqId) @ ax_mp hx @ !! eex y @ ! put x y _ _ @ exp @ mEqTrd (La1i h)
					(Lsyl (ws_appEq mEqId) @ opsSym @ mEqTrd (Lsyl (bi2i mSetEq) anl) anr))))
		(theorem F pub ws_popdNone ((D A M V class) (h #"seq_of A M V")) #"ws_popd D A bytes_empty A"
			(fresh '(orl @ Teqcom @ ws_appEmptyL h)))
		(theorem F pub ws_popdAll ((D A M V class) (h #"seq_of A M V")) #"ws_popd D A A bytes_empty"
			(fresh '(orl @ Teqcom @ ws_appEmptyR h)))
		# Heights and maxima of closed numerals
		(theorem F pub ws_heightLive ((N class)) #"ws_height mz N = N"
			'(ws_ifT mEqId))
		(theorem F pub ws_heightDead ((N class)) #"ws_height (ms mz) N = mz"
			'(ws_ifF (pPeano1 pZeroNat)))
		(theorem F pub ws_maxR ((A B class) (h #"paLT A B")) #"ws_max A B = B"
			'(ws_ifT h))
		(theorem F pub ws_maxL ((A B class) (h #"~ paLT A B")) #"ws_max A B = A"
			'(ws_ifF h))
		(theorem F pub ws_maxSame ((A class) (h #"pNat A")) #"ws_max A A = A"
			'(ws_ifF (ordIrrefl h)))
		# Type lists: the empty reversal, singleton append
		(theorem F pub ws_revEmpty () #"ws_rev bytes_empty = bytes_empty"
			'(mEqTr (ws_revEqN mEqId ws_lenEmpty) @ mEqTr
				(Teqcom @ ws_takeAll @ seq_revSeq (! seq_emptySeq seq_univ)) ws_takeZero))
		(theorem F ws_oneSeqX ((X class) (h #"ws_isSet X")) #"seq_of (bytes_one X) (ms mz) seq_univ"
			(fresh
				'(ax_mp h @ !! eex x @ mpbid (Lsyl seq_ofCong (Lsyl seq_oneCong Lid))
					(La1i (seq_oneSeq seq_univAt)))))
		(theorem F ws_consOne ((X class) (h #"ws_isSet X")) #"seq_cons X bytes_empty = bytes_one X"
			'(mEqTr (ws_catEq mEqId (Teqcom @ ws_lenOf @ ws_oneSeqX h) mEqId) (ws_appEmptyR (ws_oneSeqX h))))
		(theorem F pub ws_appSingle ((X S class) (h #"ws_isSet X"))
			#"ws_app (seq_cons X bytes_empty) S = seq_cons X S"
			'(ws_catEq (ws_consOne h) (ws_lenOf @ ws_consSeq (ws_univ h) (! seq_emptySeq seq_univ)) mEqId))
		(theorem F ws_typesAt ((x set)) #"x ec. ws_types <-> x = mz \/ x = ms mz"
			(fresh '(mBeta @ oreqd bEqSet1 bEqSet1)))
		(theorem F pub ws_tyI32 () #"mz e. ws_types"
			'(!! eximi a (iand Lid (Lsyl (bi2i ws_typesAt) orl)) (ws_natSet pZeroNat)))
		(theorem F pub ws_tyI64 () #"ms mz e. ws_types"
			'(!! eximi a (iand Lid (Lsyl (bi2i ws_typesAt) orr)) (ws_natSet (pSuccNat pZeroNat))))
		(theorem F ws_seqEx ((bound n set) (S N V class)) #"seq_of S N V -> E. n seq_of S n V"
			(fresh
				'(!! opsUseNat m seq_nat @ Lsyl
					(! put n m _ _ (exp @ mpbird (Lsyl seq_lenCong (Lsyl (bi2i mSetEq) anl)) anr)) @ mpbird
					(Lsyl seq_lenCong (Lsyl anr anr)) anl)))
		(theorem F pub ws_nthCons0 ((X S N V class))
			#"ws_isSet X -> seq_of S N V -> ws_nth (seq_cons X S) mz X"
			(fresh
				'(exp @ !! opsUse b anl @ !! opsUse i (La1i emptySet) @ Lsyl (!! iex i) @ Lsyl (!! iex b) @
					iand
					(iand (Lsyl mZeroBridge anr)
						(mpbird (sylc seq_consHead (Lsyl anlr anl) (Lsyl mZeroBridge anr)) (Lsyl anr anl)))
					(Lsyl anr anl))))
		(theorem F pub ws_nthConsS ((Y S N V I X class))
			#"seq_of S N V -> ws_nth S I X -> ws_nth (seq_cons Y S) (ms I) X"
			(fresh
				'(Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ !! opsUse j (La1i successorExists) @ Lsyl
					(!! iex j) @ Lsyl (!! iex b) @ iand
					(iand (mEqTrd (Lsyl mSuccBridge anr) (Tsuceqd (Lsyl anll (Lsyl anr anl))))
						(mpbird
							(Lmpd (Lsyl mSuccBridge anr) @ sylc ws_consTail (Lsyl anl anl)
								(Lsyl anl @ Lsyl anl @ sylc seq_bound (Lsyl anl anl) (Lsyl anlr (Lsyl anr anl))))
							(Lsyl anlr (Lsyl anr anl)))) (Lsyl anr (Lsyl anr anl)))))
		(theorem F pub ws_nthCongL ((L L2 V X class)) #"L = L2 -> (ws_nth L V X <-> ws_nth L2 V X)"
			(mm1-proof (tac-bind (ws-cw '(ws_nth L V X) 'L) (lambda (%v19) (fresh %v19)))))
		(theorem F ws_nthAt ((D N V K Y class) (i r set))
			#"ws_nth D K Y -> seq_of D N V -> bytes_at D i r -> i = K -> r = Y"
			(fresh
				'(!! eex j @ !! eex b @ exp @ exp @ exp @ mEqTrd
					(Lsyl (bi2i mSetEq) @ Lmpd
						(mpbid (Lsyl edgeL @ sylc labelUnique (Lsyl anll (Lsyl anl anll)) anr)
							(Lsyl anlr (Lsyl anl anll))) @ sylc seq_unique (Lsyl anr anll) anlr)
					(Lsyl anr (Lsyl anl anll)))))
		# `ws_before` from the row at index `K` below `I`
		(theorem F pub ws_beforeI ((T I J K Y class))
			#"ws_nth T K Y -> paLT K I -> ws_fst Y = J -> ws_before T I J"
			(fresh
				'(!! eex i @ !! eex b @ exp @ exp @ Lsyl (!! iex i) @ Lsyl (!! iex b) @ iand
					(iand (mpbird (Lsyl word_ltCongL (Lsyl anll anll)) anlr) (Lsyl anlr anll))
					(mEqTrd (Lsyl ws_fstEq (Lsyl anr anll)) anr))))
		(theorem F pub ws_rowOkAt ((F L R T N V K Y class) (i r set))
			#"seq_of T N V -> ws_nth T K Y -> ws_rowOk F L R T K Y -> bytes_at T i r -> i = K -> ws_rowOk F L R T i r"
			`(exp @ exp @ exp @ exp @ mpbird
				(bitrd (Lsyl ws_rowOkCongI ,(ws-proj 5 5))
					(Lsyl ws_rowOkCongY @ Lmpd ,(ws-proj 5 5) @ Lmpd ,(ws-proj 4 5) @ sylc ws_nthAt
						,(ws-proj 2 5) ,(ws-proj 1 5))) ,(ws-proj 3 5)))
		(theorem F ws_belowSucc ((N class) (i set))
			#"pNat N -> word_below (ms N) i -> i = N \/ word_below N i"
			'(exp @ Lmpd (sylc ordSuccBound (Lsyl indNatCv (Lsyl anl anr)) (Lsyl anr anr)) @ eord
				(exp @ orld @ mpbid (sylc pPeano2 (Lsyl indNatCv (Lsyl anl (Lsyl anr anl))) anll) anr)
				(exp @ orrd @ iand (Lsyl anl (Lsyl anr anl))
					(mpbid (sylc ordSucc (Lsyl indNatCv (Lsyl anl (Lsyl anr anl))) anll) anr))))
		# Case split on an index below `ms N`
		(theorem F pub ws_caseStep
			((G P wff) (N class) (i set) (n #"pNat N") (h1 #"G -> i = N -> P")
				(h2 #"G -> word_below N i -> P"))
			#"G -> word_below (ms N) i -> P"
			'(exp @ Lmpd (Lsyl (ws_belowSucc n) anr) @ eord (Lsyl h1 anl) (Lsyl h2 anl)))
		(theorem F ws_certCong ((F L R T T2 class)) #"T = T2 -> (ws_cert F L R T <-> ws_cert F L R T2)"
			(mm1-proof (tac-bind (ws-cw '(ws_cert F L R T) 'T) (lambda (%v20) (fresh %v20)))))
		(theorem F ws_certCong2 ((F L R T L2 R2 class))
			#"L = L2 /\ R = R2 -> (ws_cert F L R T <-> ws_cert F L2 R2 T)"
			(mm1-proof (tac-bind (ws-mcw '(ws_cert F L R T) '(L R) '(L2 R2) 2) (lambda (%v21) (fresh %v21)))))
		(theorem F ws_certEx ((bound d i r set) (F L R D N V K Y J class))
			#"seq_of D N V -> ws_cert F L R D -> ws_nth D K Y -> ws_fst Y = J -> E. d (ws_cert F L R d /\ E. i E. r (bytes_at d i r /\ ws_fst r = J))"
			(fresh
				`(exp @ exp @ exp @ !! opsUse s (Lsyl ws_seqSet ,(ws-proj 1 4)) @ ! put d s _ _ @ exp @ iand
					(mpbird (Lsyl ws_certCong @ mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr))
						(Lsyl ,(ws-proj 2 4) (Lsyl anl anr))) @ Lmpd (Lsyl ,(ws-proj 3 4) (Lsyl anl anr)) @ !!
					eximd i @ !! eximd r @ exp @ iand
					(mpbird (Lsyl seq_edgeCong @ Lsyl (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr)) anl)
						(Lsyl anlr anr))
					(mEqTrd (Lsyl ws_fstEq (Lsyl anr anr)) (Lsyl ,(ws-proj 4 4) (Lsyl anl (Lsyl anr anl)))))))
		(theorem F ws_fnJdgEq ((R R2 C P class))
			#"R = R2 -> ws_jdg (seq_cons R bytes_empty) C mz bytes_empty R P = ws_jdg (seq_cons R2 bytes_empty) C mz bytes_empty R2 P"
			(mm1-proof
				(tac-bind (ws-cc '(ws_jdg (seq_cons R bytes_empty) C mz bytes_empty R P) 'R)
					(lambda (%v22) (fresh %v22)))))
		# Function typing from a certificate `T` over locals `L` and stack-order results `R`, with the body's row at `K`
		(theorem F pub ws_typedI
			((F Ps Rs Vs Body P L R T N V K Y class) (hp #"ws_tys Ps") (hr #"ws_tys Rs") (hv #"ws_tys Vs")
				(hl #"ws_app Ps Vs = L") (hR #"ws_rev Rs = R") (hs #"seq_of T N V") (hc #"ws_cert F L R T")
				(hn #"ws_nth T K Y")
				(hy #"ws_fst Y = ws_jdg (seq_cons R bytes_empty) Body mz bytes_empty R P"))
			#"ws_typed F Ps Rs Vs Body P"
			(fresh
				'(iani (iani (iani hp hr) hv) @ ws_certEx hs
					(mpbi (ws_certCong2 @ iani (Teqcom hl) (Teqcom hR)) hc) hn
					(mEqTr hy (ws_fnJdgEq (Teqcom hR))))))
		(theorem F ws_typedEq ((F Ps Rs Vs Body P Ps2 Rs2 Vs2 Body2 P2 class))
			#"Ps = Ps2 /\ Rs = Rs2 /\ Vs = Vs2 /\ Body = Body2 /\ P = P2 -> (ws_typed F Ps Rs Vs Body P <-> ws_typed F Ps2 Rs2 Vs2 Body2 P2)"
			(mm1-proof
				(tac-bind (ws-mcw '(ws_typed F Ps Rs Vs Body P) '(Ps Rs Vs Body P) '(Ps2 Rs2 Vs2 Body2 P2) 5)
					(lambda (%v23) (fresh %v23)))))
		(theorem F ws_funcOkEq ((F F2 X X2 class)) #"F = F2 /\ X = X2 -> (ws_funcOk F X <-> ws_funcOk F2 X2)"
			(mm1-proof (tac-bind (ws-mcw '(ws_funcOk F X) '(F X) '(F2 X2) 2) (lambda (%v24) (fresh %v24)))))
		(theorem F pub ws_funcOkI ((F Ps Rs Vs Body P class))
			#"ws_typed F Ps Rs Vs Body P -> ws_funcOk F (ws_func Ps Rs Vs Body P)"
			'(Lsyl (ian ws_prNe) @ bi2i @ ws_typedEq @ ian
				(ian (ian (ian ws_getParams ws_getResults) ws_getLocals) ws_getBody) ws_getPeak))
		(theorem F ws_bytesEx ((bound n set) (B C N class)) #"B = C -> bytes_seq C N -> E. n bytes_seq B n"
			'(exp @ Lsyl (!! eximi n (bi2i seq_bytes)) @ Lsyl ws_seqEx @ mpbird (Lsyl seq_ofCong anl)
				(Lsyl (bi1i seq_bytes) anr)))
		(theorem F ws_allOkCong ((bound f i set) (Fs Gs class))
			#"Fs = Gs -> (A. i A. f (bytes_at Fs i f -> ws_funcOk Fs f) <-> A. i A. f (bytes_at Gs i f -> ws_funcOk Gs f))"
			(mm1-proof
				(tac-bind
					(tac-bind (mm1-formula #"A. i A. f (bytes_at Fs i f -> ws_funcOk Fs f)")
						(lambda (%v25) (ws-cw %v25 'Fs))) (lambda (%v26) (fresh %v26)))))
		# Module validity from its parts, the function table checked entrywise
		(theorem F pub ws_validI
			((Fs Pg Mx Dt N K class) (bound i f set) (h1 #"~ Fs = bytes_empty") (h2 #"ws_le Pg Mx")
				(h3 #"ws_le Mx u10000") (h4 #"bytes_seq Dt N") (h5 #"seq_of Fs K seq_univ")
				(h6 #"A. i A. f (bytes_at Fs i f -> ws_funcOk Fs f)"))
			#"ws_valid (ws_module Fs Pg Mx Dt)"
			(fresh
				'(iani
					(iani
						(iani
							(iani
								(iani (mtbir (Teqeq1 ws_getFuncs) h1) (mpbir (ws_leCong ws_getPages ws_getMax) h2))
								(mpbir (ws_leCong ws_getMax mEqId) h3)) (ws_bytesEx ws_getData h4))
						(ws_seqEx (mpbir (seq_ofCong ws_getFuncs) h5))) (mpbir (ws_allOkCong ws_getFuncs) h6))))
		# Table entry `i` is the `K`-th function `X`
		(theorem F pub ws_funcAt ((Fs N V K X class) (i f set))
			#"seq_of Fs N V -> ws_nth Fs K X -> ws_funcOk Fs X -> bytes_at Fs i f -> i = K -> ws_funcOk Fs f"
			`(exp @ exp @ exp @ exp @ mpbird
				(Lsyl ws_funcOkEq @ iand (La1i mEqId) @ Lmpd ,(ws-proj 5 5) @ Lmpd ,(ws-proj 4 5) @ sylc
					ws_nthAt ,(ws-proj 2 5) ,(ws-proj 1 5)) ,(ws-proj 3 5)))
		(theorem F ws_oneSeqT ((X class) (h #"ws_isSet X"))
			#"seq_of (seq_cons X bytes_empty) (ms mz) seq_univ"
			'(ws_consSeq (ws_univ h) (! seq_emptySeq seq_univ)))
		(theorem F ws_twoSeqT ((X Y class) (hx #"ws_isSet X") (hy #"ws_isSet Y"))
			#"seq_of (seq_cons X (seq_cons Y bytes_empty)) (ms (ms mz)) seq_univ"
			'(ws_consSeq (ws_univ hx) (ws_oneSeqT hy)))
		# A one-function module is valid when its function is typed
		(theorem F pub ws_validOne
			((X Pg Mx Dt N class) (hx #"ws_isSet X") (hp #"ws_le Pg Mx") (hm #"ws_le Mx u10000")
				(hd #"bytes_seq Dt N") (hf #"ws_funcOk (seq_cons X bytes_empty) X"))
			#"ws_valid (ws_module (seq_cons X bytes_empty) Pg Mx Dt)"
			(fresh
				'(ws_validI (ws_consNe hx) hp hm hd (ws_oneSeqT hx) @ !! ax_gen i @ !! ax_gen f @ Lmpd
					(Lsyl lit_zeroIndex @ Lsyl anl @ seq_bound @ ws_oneSeqT hx) @ ws_funcAt (ws_oneSeqT hx)
					(ws_nthCons0 hx (! seq_emptySeq seq_univ)) hf)))
		# A two-function module is valid when both functions are typed
		(theorem F pub ws_validTwo
			((X Y Pg Mx Dt N class) (hx #"ws_isSet X") (hy #"ws_isSet Y") (hp #"ws_le Pg Mx")
				(hm #"ws_le Mx u10000") (hd #"bytes_seq Dt N")
				(fx #"ws_funcOk (seq_cons X (seq_cons Y bytes_empty)) X")
				(fy #"ws_funcOk (seq_cons X (seq_cons Y bytes_empty)) Y"))
			#"ws_valid (ws_module (seq_cons X (seq_cons Y bytes_empty)) Pg Mx Dt)"
			(fresh
				'(ws_validI (ws_consNe hx) hp hm hd (ws_twoSeqT hx hy) @ !! ax_gen i @ !! ax_gen f @ Lmpd
					(Lsyl anl @ seq_bound @ ws_twoSeqT hx hy) @ ws_caseStep (pSuccNat pZeroNat)
					(ws_funcAt (ws_twoSeqT hx hy)
						(ws_nthConsS (ws_oneSeqT hy) (ws_nthCons0 hy (! seq_emptySeq seq_univ))) fy) @
					ws_caseStep pZeroNat (ws_funcAt (ws_twoSeqT hx hy) (ws_nthCons0 hx (ws_oneSeqT hy)) fx)
					(La1i (absurd bytes_noZeroIndex)))))
		(theorem F ws_ltSelfDbl ((B class)) #"pNat B -> paLT mz B -> paLT B (Tb0 B)"
			(fresh
				'(!! eximd d @ exp @ iand (Lsyl anl anr) @ mEqTrd
					(DaddSass anl (Lsyl indNatCv (Lsyl anl anr)))
					(Taddeq2d @ mEqTrd (opsSym (Dadd11 (Lsyl indNatCv (Lsyl anl anr)))) (Lsyl anr anr)))))
		(theorem F pub ws_ltDbl ((A B class)) #"pNat A -> pNat B -> paLT A B -> paLT A (Tb0 B)"
			'(exp @ exp @ Lmpd (sylc ws_ltSelfDbl anlr (word_posFromBound anll anr)) @ sylc ordTrans anll anr))))
