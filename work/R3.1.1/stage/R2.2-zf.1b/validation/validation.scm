# Transpiled once from R3.1.1/stage/R2.2-zf.1b/validation/validation.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1b validation validation)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1b control ctrl) F) R3.1.1/stage/R2.2-zf.1b/control/ctrl:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cw ws-subst))
	(export F ws-proj ws-mcwk ws-mcw)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1b/validation/validation"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/control/ctrl:F)
		# Value types `mz` (i32) and `ms mz` (i64); a type list is a finite sequence of them, top or first element first
		(def F ws_types ((dummy x set)) class #"{x | x = mz \/ x = ms mz}")
		(def F ws_tys ((X class) (dummy n set)) wff #"E. n seq_of X n ws_types")
		# Block and function signatures have at most one result (or parameter)
		(def F ws_sig ((X class)) wff
			#"X = bytes_empty \/ X = seq_cons mz bytes_empty \/ X = seq_cons (ms mz) bytes_empty")
		# `L[V]` is `X`; unlike `ws_at` this separates a missing entry from the value `mz`
		(def F ws_nth ((L V X class) (dummy b i set)) wff #"E. i E. b (i = V /\ bytes_at L i b /\ b = X)")
		(def F ws_max ((A B class)) class #"ws_if (paLT A B) B A")
		(def F ws_w32 ((V class)) wff #"pNat V /\ paLT V wasm_mod32")
		(def F ws_w64 ((V class)) wff #"pNat V /\ paLT V word_mod64")
		# Judgment: in label context `G` (innermost first), code `C` maps operand types `A` to `Z`; static peak `P`
		(def F ws_jdg ((G C A Z P class)) class #"ws_pr G (ws_pr C (ws_pr A (ws_pr Z P)))")
		# Row annotation: tag, immediate, tail, untouched suffix, post-stack, tail peak, nested peak, indexed type or function
		(def F ws_aux ((O V Bc K U Q H Fl class)) class
			#"ws_pr O (ws_pr V (ws_pr Bc (ws_pr K (ws_pr U (ws_pr Q (ws_pr H Fl))))))")
		# wg-3.0 2.3-validation.instructions: one non-structured, non-terminal instruction, `A` before and `U` after
		(def F ws_simple ((F L G O V K A U Fl class)) wff
			#"(O = ws_tC32 /\ ws_w32 V /\ A = K /\ U = seq_cons mz K) \/ (O = ws_tC64 /\ ws_w64 V /\ A = K /\ U = seq_cons (ms mz) K) \/ (O = ws_tA32 /\ V = mz /\ A = seq_cons mz (seq_cons mz K) /\ U = seq_cons mz K) \/ (O = ws_tA64 /\ V = mz /\ A = seq_cons (ms mz) (seq_cons (ms mz) K) /\ U = seq_cons (ms mz) K) \/ (O = ws_tS32 /\ V = mz /\ A = seq_cons mz (seq_cons mz K) /\ U = seq_cons mz K) \/ (O = ws_tS64 /\ V = mz /\ A = seq_cons (ms mz) (seq_cons (ms mz) K) /\ U = seq_cons (ms mz) K) \/ (O = ws_tE32 /\ V = mz /\ A = seq_cons mz (seq_cons mz K) /\ U = seq_cons mz K) \/ (O = ws_tE64 /\ V = mz /\ A = seq_cons (ms mz) (seq_cons (ms mz) K) /\ U = seq_cons mz K) \/ (O = ws_tZ32 /\ V = mz /\ A = seq_cons mz K /\ U = seq_cons mz K) \/ (O = ws_tZ64 /\ V = mz /\ A = seq_cons (ms mz) K /\ U = seq_cons mz K) \/ (O = ws_tGet /\ ws_nth L V Fl /\ A = K /\ U = seq_cons Fl K) \/ (O = ws_tSet /\ ws_nth L V Fl /\ A = seq_cons Fl K /\ U = K) \/ (O = ws_tBrIf /\ ws_nth G V Fl /\ A = seq_cons mz (ws_app Fl K) /\ U = ws_app Fl K) \/ (O = ws_tCall /\ ws_nth F V Fl /\ A = ws_app (ws_params Fl) K /\ U = ws_app (ws_results Fl) K) \/ (O = ws_tLoad /\ ws_fst V = mz /\ ws_w32 (ws_snd V) /\ A = seq_cons mz K /\ U = seq_cons mz K) \/ (O = ws_tStore /\ ws_fst V = mz /\ ws_w32 (ws_snd V) /\ A = seq_cons mz (seq_cons mz K) /\ U = K) \/ (O = ws_tSize /\ V = mz /\ A = K /\ U = seq_cons mz K)")
		# `J` is the judgment of a row of certificate `D` at an index below `I`
		(def F ws_before ((D I J class) (dummy j r set)) wff
			#"E. j E. r (paLT j I /\ bytes_at D j r /\ ws_fst r = J)")
		# R2.2-slice `svRule`: empty code, terminal `return` / `br`, sequencing, `block`, `loop`; premises from earlier rows
		(def F ws_rule ((F L R D I G C A Z P O V Bc K U Q H Fl class)) wff
			#"ws_tys A /\ ws_tys Z /\ ws_tys K /\ ( (C = mz /\ A = Z /\ P = ws_len A) \/ (C = ws_cons (ws_inst O V) Bc /\ Bc = mz /\ O = ws_tRet /\ V = mz /\ A = ws_app R K /\ P = ws_len A) \/ (C = ws_cons (ws_inst O V) Bc /\ Bc = mz /\ O = ws_tBr /\ ws_nth G V Fl /\ A = ws_app Fl K /\ P = ws_len A) \/ (C = ws_cons (ws_inst O V) Bc /\ ws_simple F L G O V K A U Fl /\ ws_before D I (ws_jdg G Bc U Z Q) /\ P = ws_max (ws_len A) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tBlock /\ ws_sig (ws_fst V) /\ ws_before D I (ws_jdg (seq_cons (ws_fst V) G) (ws_snd V) bytes_empty (ws_fst V) H) /\ ws_before D I (ws_jdg G Bc (ws_app (ws_fst V) A) Z Q) /\ P = ws_max (pAdd (ws_len A) H) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tLoop /\ ws_sig (ws_fst V) /\ ws_before D I (ws_jdg (seq_cons bytes_empty G) (ws_snd V) bytes_empty (ws_fst V) H) /\ ws_before D I (ws_jdg G Bc (ws_app (ws_fst V) A) Z Q) /\ P = ws_max (pAdd (ws_len A) H) Q))")
		# Row `Y = ws_pr (ws_jdg ...) (ws_aux ...)` at index `I` follows a rule
		(def F ws_rowOk ((F L R D I Y class)) wff
			#"ws_rule F L R D I (ws_fst (ws_fst Y)) (ws_fst (ws_snd (ws_fst Y))) (ws_fst (ws_snd (ws_snd (ws_fst Y)))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_fst Y))))) (ws_snd (ws_snd (ws_snd (ws_snd (ws_fst Y))))) (ws_fst (ws_snd Y)) (ws_fst (ws_snd (ws_snd Y))) (ws_fst (ws_snd (ws_snd (ws_snd Y)))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd Y))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd Y)))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd Y))))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd Y)))))))) (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd Y))))))))")
		# Typing certificate: a finite sequence of rows, each checked against the earlier ones (no depth cap)
		(def F ws_cert ((F L R D class) (dummy i n r set)) wff
			#"(E. n seq_of D n seq_univ) /\ A. i A. r (bytes_at D i r -> ws_rowOk F L R D i r)")
		# Function typing: locals are parameters then declared locals; the certificate derives the body under the implicit
		# function label from an empty operand stack to the results, with exactly the annotated peak
		(def F ws_typed ((F Ps Rs Vs Body P class) (dummy d i r set)) wff
			#"ws_sig Ps /\ ws_sig Rs /\ ws_tys Vs /\ E. d (ws_cert F (ws_app Ps Vs) Rs d /\ E. i E. r (bytes_at d i r /\ ws_fst r = ws_jdg (seq_cons Rs bytes_empty) Body bytes_empty Rs P))")
		# A table entry is a nonempty record (as `ws_cCall` tests `mz` for a missing entry) with a typed body
		(def F ws_funcOk ((F Fn class)) wff
			#"~ Fn = mz /\ ws_typed F (ws_params Fn) (ws_results Fn) (ws_locals Fn) (ws_body Fn) (ws_peak Fn)")
		# Module validation: export 0 exists, at most 65536 pages, octet data, every function typed
		(def F ws_valid ((M class) (dummy f i n set)) wff
			#"~ ws_funcs M = bytes_empty /\ ws_le (ws_pages M) u10000 /\ (E. n bytes_seq (ws_data M) n) /\ (E. n seq_of (ws_funcs M) n seq_univ) /\ A. i A. f (bytes_at (ws_funcs M) i f -> ws_funcOk (ws_funcs M) f)")
		(define (ws-proj k n) (if (= k n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (ws-proj k (- n 1)) 'anl)))
		(define (ws-mcwk p vs ws k n)
			(mm1-lazy
				(tac-bind
					(tac-bind (ws-cw p (car vs)) (lambda (%v3) (tac-return (list 'Lsyl %v3 (ws-proj k n)))))
					(lambda (s)
						(if (mm1-null? (cdr vs)) (tac-return s)
							(tac-bind
								(ws-mcwk (ws-subst p (list (car vs)) (list (car ws))) (cdr vs) (cdr ws) (+ k 1) n)
								(lambda (%v4) (tac-return (list 'bitrd s %v4)))))))))
		(define (ws-mcw p vs ws n) (mm1-lazy (ws-mcwk p vs ws 1 n)))
		(theorem F ws_rowOkCongY ((F L R D I Y Z class))
			#"Y = Z -> (ws_rowOk F L R D I Y <-> ws_rowOk F L R D I Z)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34) (ws-cw '(ws_rowOk F L R D I Y) 'Y))))
		(theorem F ws_rowOkCongI ((F L R D I J Y class))
			#"I = J -> (ws_rowOk F L R D I Y <-> ws_rowOk F L R D J Y)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15) (ws-cw '(ws_rowOk F L R D I Y) 'I))))
		(theorem F ws_ruleEq
			((F L R D I G C A Z P O V Bc K U Q H Fl G2 C2 A2 Z2 P2 O2 V2 Bc2 K2 U2 Q2 H2 Fl2 class))
			#"G = G2 /\ C = C2 /\ A = A2 /\ Z = Z2 /\ P = P2 /\ O = O2 /\ V = V2 /\ Bc = Bc2 /\ K = K2 /\ U = U2 /\ Q = Q2 /\ H = H2 /\ Fl = Fl2 -> (ws_rule F L R D I G C A Z P O V Bc K U Q H Fl <-> ws_rule F L R D I G2 C2 A2 Z2 P2 O2 V2 Bc2 K2 U2 Q2 H2 Fl2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34)
					(ws-mcw '(ws_rule F L R D I G C A Z P O V Bc K U Q H Fl) '(G C A Z P O V Bc K U Q H Fl)
						'(G2 C2 A2 Z2 P2 O2 V2 Bc2 K2 U2 Q2 H2 Fl2) 13))))
		(theorem F pub ws_rowOkI ((F L R D I G C A Z P O V Bc K U Q H Fl class))
			#"ws_rule F L R D I G C A Z P O V Bc K U Q H Fl -> ws_rowOk F L R D I (ws_pr (ws_jdg G C A Z P) (ws_aux O V Bc K U Q H Fl))"
			'(bi2i @ ws_ruleEq @ ian
				(ian
					(ian
						(ian
							(ian
								(ian (ian (ian (ian (ian (ian (ian (mEqTr (ws_fstEq ws_fstPr) ws_fstPr) (mEqTr (ws_fstEq (ws_sndEq ws_fstPr)) ws_fst1)) (mEqTr (ws_fstEq (ws_sndEq (ws_sndEq ws_fstPr))) ws_fst2)) (mEqTr (ws_fstEq (ws_sndEq (ws_sndEq (ws_sndEq ws_fstPr)))) ws_fst3)) (mEqTr (ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq ws_fstPr)))) ws_snd4)) (mEqTr (ws_fstEq ws_sndPr) ws_fstPr)) (mEqTr (ws_fstEq (ws_sndEq ws_sndPr)) ws_fst1)) (mEqTr (ws_fstEq (ws_sndEq (ws_sndEq ws_sndPr))) ws_fst2))
								(mEqTr (ws_fstEq (ws_sndEq (ws_sndEq (ws_sndEq ws_sndPr)))) ws_fst3))
							(mEqTr (ws_fstEq (ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq ws_sndPr))))) ws_fst4))
						(mEqTr (ws_fstEq (ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq ws_sndPr))))))
							ws_fst5))
					(mEqTr
						(ws_fstEq (ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq ws_sndPr)))))))
						ws_fst6))
				(mEqTr (ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq (ws_sndEq ws_sndPr)))))))
					ws_snd7)))
		# Rule introductions: `return`, a simple instruction, `block`
		(theorem F ws_ruleRetI ((F L R D I G A Z P K U Q H Fl class))
			#"ws_tys A -> ws_tys Z -> ws_tys K -> A = ws_app R K -> P = ws_len A -> ws_rule F L R D I G (ws_cons (ws_inst ws_tRet mz) mz) A Z P ws_tRet mz mz K U Q H Fl"
			`(exp @ exp @ exp @ exp @ iand (iand (iand ,(ws-proj 1 5) ,(ws-proj 2 5)) ,(ws-proj 3 5)) @ orld @
				orld @ orld @ orld @ orrd @ iand
				(iand (iand (iand (iand (La1i mEqId) (La1i mEqId)) (La1i mEqId)) (La1i mEqId)) ,(ws-proj 4 5))
				,(ws-proj 5 5)))
		(theorem F ws_ruleSimpleI ((F L R D I G O V Bc A Z P K U Q H Fl class))
			#"ws_tys A -> ws_tys Z -> ws_tys K -> ws_simple F L G O V K A U Fl -> ws_before D I (ws_jdg G Bc U Z Q) -> P = ws_max (ws_len A) Q -> ws_rule F L R D I G (ws_cons (ws_inst O V) Bc) A Z P O V Bc K U Q H Fl"
			`(exp @ exp @ exp @ exp @ exp @ iand (iand (iand ,(ws-proj 1 6) ,(ws-proj 2 6)) ,(ws-proj 3 6)) @
				orld @ orld @ orrd @ iand (iand (iand (La1i mEqId) ,(ws-proj 4 6)) ,(ws-proj 5 6))
				,(ws-proj 6 6)))
		(theorem F ws_ruleBlockI ((F L R D I G V Bc A Z P K U Q H Fl class))
			#"ws_tys A -> ws_tys Z -> ws_tys K -> ws_sig (ws_fst V) -> ws_before D I (ws_jdg (seq_cons (ws_fst V) G) (ws_snd V) bytes_empty (ws_fst V) H) -> ws_before D I (ws_jdg G Bc (ws_app (ws_fst V) A) Z Q) -> P = ws_max (pAdd (ws_len A) H) Q -> ws_rule F L R D I G (ws_cons (ws_inst ws_tBlock V) Bc) A Z P ws_tBlock V Bc K U Q H Fl"
			`(exp @ exp @ exp @ exp @ exp @ exp @ iand
				(iand (iand ,(ws-proj 1 7) ,(ws-proj 2 7)) ,(ws-proj 3 7)) @ orld @ orrd @ iand
				(iand (iand (iand (iand (La1i mEqId) (La1i mEqId)) ,(ws-proj 4 7)) ,(ws-proj 5 7))
					,(ws-proj 6 7)) ,(ws-proj 7 7)))
		(theorem F ws_typesAt ((x set)) #"x ec. ws_types <-> x = mz \/ x = ms mz"
			'(!! mBeta aux1 @ oreqd bEqSet1 bEqSet1))
		(theorem F ws_tyI32 () #"mz e. ws_types"
			'(!! eximi a (iand Lid (Lsyl (bi2i ws_typesAt) orl)) (ws_natSet pZeroNat)))
		(theorem F ws_seqEx ((bound n set) (S N V class)) #"seq_of S N V -> E. n seq_of S n V"
			'(!! opsUseNat m seq_nat @ Lsyl
				(! put n m _ _ (exp @ mpbird (Lsyl seq_lenCong (Lsyl (bi2i mSetEq) anl)) anr)) @ mpbird
				(Lsyl seq_lenCong (Lsyl anr anr)) anl))
		(theorem F ws_nthCons0 ((X S N V class)) #"ws_isSet X -> seq_of S N V -> ws_nth (seq_cons X S) mz X"
			'(exp @ !! opsUse b anl @ !! opsUse i (La1i emptySet) @ Lsyl (!! iex i) @ Lsyl (!! iex b) @
				iand
				(iand (Lsyl mZeroBridge anr)
					(mpbird (sylc seq_consHead (Lsyl anlr anl) (Lsyl mZeroBridge anr)) (Lsyl anr anl)))
				(Lsyl anr anl)))
		(theorem F ws_nthConsS ((Y S N V I X class))
			#"seq_of S N V -> ws_nth S I X -> ws_nth (seq_cons Y S) (ms I) X"
			'(Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ !! opsUse j (La1i successorExists) @ Lsyl
				(!! iex j) @ Lsyl (!! iex b) @ iand
				(iand (mEqTrd (Lsyl mSuccBridge anr) (Tsuceqd (Lsyl anll (Lsyl anr anl))))
					(mpbird
						(Lmpd (Lsyl mSuccBridge anr) @ sylc ws_consTail (Lsyl anl anl)
							(Lsyl anl @ Lsyl anl @ sylc seq_bound (Lsyl anl anl) (Lsyl anlr (Lsyl anr anl))))
						(Lsyl anlr (Lsyl anr anl)))) (Lsyl anr (Lsyl anr anl))))
		(theorem F ws_nthAt ((D N V K Y class) (i r set))
			#"ws_nth D K Y -> seq_of D N V -> bytes_at D i r -> i = K -> r = Y"
			'(!! eex j @ !! eex b @ exp @ exp @ exp @ mEqTrd
				(Lsyl (bi2i mSetEq) @ Lmpd
					(mpbid (Lsyl edgeL @ sylc labelUnique (Lsyl anll (Lsyl anl anll)) anr)
						(Lsyl anlr (Lsyl anl anll))) @ sylc seq_unique (Lsyl anr anll) anlr)
				(Lsyl anr (Lsyl anl anll))))
		(theorem F ws_beforeI ((D I J K Y class))
			#"ws_nth D K Y -> paLT K I -> ws_fst Y = J -> ws_before D I J"
			'(!! eex i @ !! eex b @ exp @ exp @ Lsyl (!! iex i) @ Lsyl (!! iex b) @ iand
				(iand (mpbird (Lsyl word_ltCongL (Lsyl anll anll)) anlr) (Lsyl anlr anll))
				(mEqTrd (Lsyl ws_fstEq (Lsyl anr anll)) anr)))
		(theorem F ws_rowOkAt ((F L R D N V K Y class) (i r set))
			#"seq_of D N V -> ws_nth D K Y -> ws_rowOk F L R D K Y -> bytes_at D i r -> i = K -> ws_rowOk F L R D i r"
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
		(theorem F ws_caseStep
			((G P wff) (N class) (i set) (n #"pNat N") (h1 #"G -> i = N -> P")
				(h2 #"G -> word_below N i -> P"))
			#"G -> word_below (ms N) i -> P"
			'(exp @ Lmpd (Lsyl (ws_belowSucc n) anr) @ eord (Lsyl h1 anl) (Lsyl h2 anl)))
		(theorem F ws_jdgEq ((G C A Z P G2 C2 A2 Z2 P2 class))
			#"G = G2 -> C = C2 -> A = A2 -> Z = Z2 -> P = P2 -> ws_jdg G C A Z P = ws_jdg G2 C2 A2 Z2 P2"
			'(exp @ exp @ exp @ exp @ ws_prEqd an4l @ ws_prEqd (Lsyl anr an3l) @ ws_prEqd (Lsyl anr anll) @
				ws_prEqd anlr anr))
		(theorem F ws_maxEq ((A B C D class)) #"A = C -> B = D -> ws_max A B = ws_max C D"
			'(exp @ ws_ifEqd (bitrd (Lsyl word_ltCongL anl) (Lsyl ordLtCongR anr)) anr anl))
		(theorem F ws_nthCongL ((L L2 V X class)) #"L = L2 -> (ws_nth L V X <-> ws_nth L2 V X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(ws_nth L V X) 'L))))
		(theorem F ws_certCong ((F L R D D2 class)) #"D = D2 -> (ws_cert F L R D <-> ws_cert F L R D2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (ws-cw '(ws_cert F L R D) 'D))))
		(theorem F ws_certEx ((bound d i r set) (F L R D N V K Y J class))
			#"seq_of D N V -> ws_cert F L R D -> ws_nth D K Y -> ws_fst Y = J -> E. d (ws_cert F L R d /\ E. i E. r (bytes_at d i r /\ ws_fst r = J))"
			`(exp @ exp @ exp @ !! opsUse s (Lsyl ws_seqSet ,(ws-proj 1 4)) @ ! put d s _ _ @ exp @ iand
				(mpbird (Lsyl ws_certCong @ mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr))
					(Lsyl ,(ws-proj 2 4) (Lsyl anl anr))) @ Lmpd (Lsyl ,(ws-proj 3 4) (Lsyl anl anr)) @ !!
				eximd i @ !! eximd r @ exp @ iand
				(mpbird (Lsyl seq_edgeCong @ Lsyl (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr)) anl)
					(Lsyl anlr anr))
				(mEqTrd (Lsyl ws_fstEq (Lsyl anr anr)) (Lsyl ,(ws-proj 4 4) (Lsyl anl (Lsyl anr anl))))))
		(theorem F pub ws_typedI ((F Ps Rs Vs Body P D N V K Y class))
			#"ws_sig Ps -> ws_sig Rs -> ws_tys Vs -> seq_of D N V -> ws_cert F (ws_app Ps Vs) Rs D -> ws_nth D K Y -> ws_fst Y = ws_jdg (seq_cons Rs bytes_empty) Body bytes_empty Rs P -> ws_typed F Ps Rs Vs Body P"
			`(exp @ exp @ exp @ exp @ exp @ exp @ iand
				(iand (iand ,(ws-proj 1 7) ,(ws-proj 2 7)) ,(ws-proj 3 7)) @ Lmpd ,(ws-proj 7 7) @ Lmpd
				,(ws-proj 6 7) @ sylc (!! ws_certEx aux1 aux2 aux3) ,(ws-proj 4 7) ,(ws-proj 5 7)))
		(theorem F ws_typedEq ((F Ps Rs Vs Body P Ps2 Rs2 Vs2 Body2 P2 class))
			#"Ps = Ps2 /\ Rs = Rs2 /\ Vs = Vs2 /\ Body = Body2 /\ P = P2 -> (ws_typed F Ps Rs Vs Body P <-> ws_typed F Ps2 Rs2 Vs2 Body2 P2)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (ws-mcw '(ws_typed F Ps Rs Vs Body P) '(Ps Rs Vs Body P) '(Ps2 Rs2 Vs2 Body2 P2) 5))))
		(theorem F ws_funcOkEq ((F F2 X X2 class)) #"F = F2 /\ X = X2 -> (ws_funcOk F X <-> ws_funcOk F2 X2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (ws-mcw '(ws_funcOk F X) '(F X) '(F2 X2) 2))))
		(theorem F pub ws_funcOkI ((F Ps Rs Vs Body P class))
			#"ws_typed F Ps Rs Vs Body P -> ws_funcOk F (ws_func Ps Rs Vs Body P)"
			'(Lsyl (ian ws_prNe) @ bi2i @ ws_typedEq @ ian
				(ian (ian (ian ws_getParams ws_getResults) ws_getLocals) ws_getBody) ws_getPeak))
		(theorem F ws_bytesEx ((bound n set) (B C N class)) #"B = C -> bytes_seq C N -> E. n bytes_seq B n"
			'(exp @ Lsyl (!! eximi n (bi2i seq_bytes)) @ Lsyl ws_seqEx @ mpbird (Lsyl seq_ofCong anl)
				(Lsyl (bi1i seq_bytes) anr)))
		# A one-function module is valid when its function is typed
		(theorem F pub ws_validOne ((X Pg Dt N class))
			#"ws_isSet X -> ws_le Pg u10000 -> bytes_seq Dt N -> ws_funcOk (seq_cons X bytes_empty) X -> ws_valid (ws_module (seq_cons X bytes_empty) Pg Dt)"
			(with-dummies (aux1)
				(let*
					((h (lambda (k) (ws-proj k 4))) (g (lambda (k) (list 'Lsyl (ws-proj k 4) 'anl)))
						(sq
							(lambda (p)
								(list 'sylc 'ws_consSeq (list 'Lsyl 'ws_univ p) '(La1i (! seq_emptySeq seq_univ))))))
					(let* ((at '(mpbid (La1i (seq_edgeCong ws_getFuncs)) anr)))
						`(exp
							(exp
								(exp (iand (iand (iand (iand (mpbird (noteqd (La1i (Teqeq1 ws_getFuncs))) (Lsyl ws_consNe ,(h 1))) (mpbird (La1i (ws_leCong ws_getPages mEqId)) ,(h 2))) (Lsyl (ws_bytesEx ws_getData) ,(h 3))) (Lsyl ws_seqEx (mpbird (La1i (seq_ofCong ws_getFuncs)) ,(sq (h 1))))) (!! iald i (!! iald f (exp (mpbird (Lsyl ws_funcOkEq (iand (La1i ws_getFuncs) (Lmpd (Lsyl lit_zeroIndex (Lsyl anl (sylc seq_bound ,(sq (g 1)) ,at))) (Lmpd ,at (sylc ws_nthAt (sylc ws_nthCons0 ,(g 1) (La1i (! seq_emptySeq seq_univ))) ,(sq (g 1))))))) ,(g 4)))))))))))))
		(theorem F ws_ltSelfDbl ((B class)) #"pNat B -> paLT mz B -> paLT B (Tb0 B)"
			'(!! eximd d @ exp @ iand (Lsyl anl anr) @ mEqTrd
				(DaddSass anl (Lsyl indNatCv (Lsyl anl anr)))
				(Taddeq2d @ mEqTrd (opsSym (Dadd11 (Lsyl indNatCv (Lsyl anl anr)))) (Lsyl anr anr))))
		(theorem F ws_ltDbl ((A B class)) #"pNat A -> pNat B -> paLT A B -> paLT A (Tb0 B)"
			'(exp @ exp @ Lmpd (sylc ws_ltSelfDbl anlr (word_posFromBound anll anr)) @ sylc ordTrans anll anr))))
