# Transpiled once from R2.2-zf.3/sound/defs.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended sound defs)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm extended all) F) model/wasm/extended/all:))
	(export F)
	(begin
		(define F (unit "model/wasm/extended/sound/defs"))
		(import-unit F model/wasm/extended/all:F)
		# Value `X` has value type `T`: i32 (`mz`) below `2^32`, i64 (`ms mz`) below `2^64`
		(def F ws_vt ((T X class)) wff #"(T = mz /\ ws_w32 X) \/ (T = ms mz /\ ws_w64 X)")
		(def F ws_vrel ((dummy t x set)) class #"relationClass t x (ws_vt t x)")
		# Operand stack or locals `K` hold values of the types `A`, position by position
		(def F ws_stk ((A K class) (dummy n set)) wff #"E. n seq_all2 ws_vrel A K n")
		# Judgment `J` is a row of some typing certificate over functions `F`, locals `L` and results `R`
		(def F ws_der ((F L R J class) (dummy i r t set)) wff
			#"E. t (ws_cert F L R t /\ E. i E. r (bytes_at t i r /\ ws_fst r = J))")
		# `ws_rule` with derived premises in place of earlier rows
		(def F ws_ruleD ((F L R G C D A Z P O V Bc K N U Q H J Fl class)) wff
			#"ws_tys A /\ ws_tys Z /\ ws_tys K /\ ( (C = mz /\ ws_popd D A Z bytes_empty /\ P = ws_height D (ws_len A)) \/ (C = ws_cons (ws_inst O V) Bc /\ ws_effect F L G O V N U Fl /\ ws_popd D A N K /\ ws_der F L R (ws_jdg G Bc D (ws_app U K) Z Q) /\ P = ws_max (ws_height D (ws_len A)) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tRet /\ V = mz /\ ws_popd D A R K /\ ws_der F L R (ws_jdg G Bc (ms mz) bytes_empty Z Q) /\ P = ws_max (ws_height D (ws_len A)) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tBr /\ ws_nth G V Fl /\ ws_popd D A Fl K /\ ws_der F L R (ws_jdg G Bc (ms mz) bytes_empty Z Q) /\ P = ws_max (ws_height D (ws_len A)) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tTail /\ ws_nth F V Fl /\ ws_rev (ws_results Fl) = R /\ ws_popd D A (ws_rev (ws_params Fl)) K /\ ws_der F L R (ws_jdg G Bc (ms mz) bytes_empty Z Q) /\ P = ws_max (ws_height D (ws_len A)) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tBlock /\ V = ws_pr (ws_pr N U) Fl /\ ws_tys N /\ ws_tys U /\ ws_popd D A (ws_rev N) K /\ ws_der F L R (ws_jdg (seq_cons (ws_rev U) G) Fl mz (ws_rev N) (ws_rev U) H) /\ ws_der F L R (ws_jdg G Bc D (ws_app (ws_rev U) K) Z Q) /\ P = ws_max (ws_height D (ws_max (ws_len A) (pAdd (ws_len K) H))) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tLoop /\ V = ws_pr (ws_pr N U) Fl /\ ws_tys N /\ ws_tys U /\ ws_popd D A (ws_rev N) K /\ ws_der F L R (ws_jdg (seq_cons (ws_rev N) G) Fl mz (ws_rev N) (ws_rev U) H) /\ ws_der F L R (ws_jdg G Bc D (ws_app (ws_rev U) K) Z Q) /\ P = ws_max (ws_height D (ws_max (ws_len A) (pAdd (ws_len K) H))) Q) \/ (C = ws_cons (ws_inst O V) Bc /\ O = ws_tIf /\ V = ws_pr (ws_pr N U) Fl /\ ws_tys N /\ ws_tys U /\ ws_popd D A (seq_cons mz (ws_rev N)) K /\ ws_der F L R (ws_jdg (seq_cons (ws_rev U) G) (ws_fst Fl) mz (ws_rev N) (ws_rev U) H) /\ ws_der F L R (ws_jdg (seq_cons (ws_rev U) G) (ws_snd Fl) mz (ws_rev N) (ws_rev U) J) /\ ws_der F L R (ws_jdg G Bc D (ws_app (ws_rev U) K) Z Q) /\ P = ws_max (ws_height D (ws_max (ws_len A) (pAdd (ws_len K) (ws_max H J)))) Q))")
		# `ws_ruleD` with the annotation fields read from the record `X` (the layout of `ws_aux`)
		(def F ws_ruleX ((F L R G C D A Z P X class)) wff
			#"ws_ruleD F L R G C D A Z P (ws_fst X) (ws_fst (ws_snd X)) (ws_fst (ws_snd (ws_snd X))) (ws_fst (ws_snd (ws_snd (ws_snd X)))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd X))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd X)))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd X))))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd X)))))))) (ws_fst (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd X))))))))) (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd (ws_snd X)))))))))")
		# Running code `C` maps operand types `A` to `Z`: a live derived judgment, or a `br` / `return` whose
		# continuation never runs (the code `br` bubbling and `br_if` leave behind)
		(def F ws_ctype ((F L R G C A Z class) (dummy d f k p x set)) wff
			#"(E. p ws_der F L R (ws_jdg G C mz A Z p)) \/ (E. d E. x E. f E. k (C = ws_cons (ws_inst ws_tBr d) x /\ ws_nth G d f /\ A = ws_app f k /\ ws_tys k)) \/ (E. x E. k (C = ws_cons (ws_inst ws_tRet mz) x /\ A = ws_app R k /\ ws_tys k))")
		# Label context record: labels, label types (innermost first), end type of the innermost code
		(def F ws_lc ((Ls G Z class)) class #"ws_pr Ls (ws_pr G Z)")
		# Label `X` may sit on top of a context of label types `G` and end type `Z`: its code ends with `Zi`, a branch
		# to it takes `T` (`Zi` for a block, the parameters of a loop, whose body is typed), its outer operands
		# have types `O` and its continuation maps `Zi ++ O` to `Z`
		(def F ws_lok ((F L R G Z X T Zi O class) (dummy h set)) wff
			#"ws_tys T /\ ws_tys Zi /\ ws_lN X = ws_len Zi /\ ((ws_lKind X = mz /\ T = Zi) \/ (ws_lKind X = ms (ws_len T) /\ E. h ws_der F L R (ws_jdg (seq_cons T G) (ws_lBody X) mz T Zi h))) /\ ws_stk O (ws_lOuter X) /\ ws_ctype F L R G (ws_lAfter X) (ws_app Zi O) Z")
		(def F ws_isSeq ((S class) (dummy n set)) wff #"E. n seq_of S n seq_univ")
		(def F ws_lstep ((F L R A B class) (dummy o t x z set)) wff
			#"E. x E. t E. z E. o ( B = ws_lc (ws_cons x (ws_fst A)) (seq_cons t (ws_fst (ws_snd A))) z /\ ws_isSeq (ws_fst (ws_snd A)) /\ ws_lok F L R (ws_fst (ws_snd A)) (ws_snd (ws_snd A)) x t z o)")
		(def F ws_lrel ((F L R class) (dummy a b set)) class #"relationClass a b (ws_lstep F L R a b)")
		# Label context derived by label pushes from the function base: no labels, the implicit function label `R`
		(def F ws_lctx ((F L R Ls G Z class) (dummy k s t set)) wff
			#"E. s E. t E. k (s = ws_lc mz (seq_cons R bytes_empty) R /\ t = ws_lc Ls G Z /\ foldVal s (ws_lrel F L R) k t)")
		# Frame context record: caller frames and the return types of the running function
		(def F ws_fc ((Fs R class)) class #"ws_pr Fs R")
		# Frame `X` may sit on frames `Fs` whose function returns `R`, for a callee returning `Rn`: either `Fs` is the
		# root (`Rn` is the root result type, nothing to resume), or the caller's labels, code, operands and locals typed
		(def F ws_fok ((M Root Fs R X Rn class) (dummy g l o z set)) wff
			#"ws_tys Rn /\ ws_fN X = ws_len Rn /\ ( (Fs = mz /\ R = Root /\ Rn = Root /\ ws_fResume X = mz /\ ws_fLabels X = mz /\ ws_fOuter X = bytes_empty) \/ (~ Fs = mz /\ E. l E. g E. z E. o (ws_lctx (ws_funcs M) l R (ws_fLabels X) g z /\ ws_ctype (ws_funcs M) l R g (ws_fResume X) (ws_app Rn o) z /\ ws_stk o (ws_fOuter X) /\ ws_stk l (ws_fVars X))))")
		(def F ws_fstep ((M Root A B class) (dummy r x set)) wff
			#"E. x E. r (B = ws_fc (ws_cons x (ws_fst A)) r /\ ws_fok M Root (ws_fst A) (ws_snd A) x r)")
		(def F ws_frel ((M Root class) (dummy a b set)) class #"relationClass a b (ws_fstep M Root a b)")
		# Frame context derived by frame pushes from the root (no frames, results `Root`)
		(def F ws_fctx ((M Root Fs R class) (dummy k s t set)) wff
			#"E. s E. t E. k (s = ws_fc mz Root /\ t = ws_fc Fs R /\ foldVal s (ws_frel M Root) k t)")
		# Memory invariant: exactly `pages * 65536` octets, a natural page count within the declared maximum
		(def F ws_memInv ((M Mem class)) wff
			#"ws_memOk Mem /\ pNat (ws_mPages Mem) /\ ws_le (ws_mPages Mem) (ws_maxPages M)")
		# The exported function 0
		(def F ws_f0 ((M class)) class #"ws_at (ws_funcs M) mz")
		# A function is running: module valid, typed frames and labels, typed locals `W`, memory invariant
		(def F ws_guest ((M Root L R G Z W Ls Fs Mem class)) wff
			#"ws_valid M /\ ~ Fs = mz /\ ws_fctx M Root Fs R /\ ws_lctx (ws_funcs M) L R Ls G Z /\ ws_stk L W /\ ws_memInv M Mem")
		# Well-typed state of module `M` whose invocation returns `Root`: the root before and after the call of
		# function 0, a running function, success with results of type `Root`, or a budget or bounds trap
		(def F ws_sty ((M Root S class) (dummy a c fs g k l ls m r u v z set)) wff
			#"(E. k E. v E. u E. m (S = ws_run (ws_cons (ws_inst ws_tCall mz) mz) k v mz mz u m /\ ws_valid M /\ ws_stk (ws_rev (ws_params (ws_f0 M))) k /\ Root = ws_rev (ws_results (ws_f0 M)) /\ ws_memInv M m)) \/ (E. k E. v E. u E. m (S = ws_run mz k v mz mz u m /\ ws_stk Root k /\ ws_memInv M m)) \/ (E. c E. k E. v E. ls E. fs E. u E. m E. l E. r E. g E. z E. a (S = ws_run c k v ls fs u m /\ ws_guest M Root l r g z v ls fs m /\ ws_ctype (ws_funcs M) l r g c a z /\ ws_stk a k)) \/ (E. k E. m (S = ws_ok k m /\ ws_stk Root k /\ ws_memInv M m)) \/ (E. m ((S = ws_budget m \/ S = ws_bounds m) /\ ws_memInv M m))")
		# Common premises of a non-control instruction popping `N` above `K` and pushing `U`, continuing with `Bc`
		(def F ws_simple ((M Root L R G Z W Ls Fs Mem Kr K N U Bc class) (dummy q set)) wff
			#"ws_guest M Root L R G Z W Ls Fs Mem /\ ws_stk (ws_app N K) Kr /\ ws_tys K /\ E. q ws_der (ws_funcs M) L R (ws_jdg G Bc mz (ws_app U K) Z q)")))
