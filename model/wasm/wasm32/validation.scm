(define-library (model wasm wasm32 validation)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 typing) F) model/wasm/wasm32/typing:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/validation"))
		(import-unit F model/wasm/wasm32/typing:F)

		# Imports and definitions are separate bounded sections sharing one index space.
		(def F w32_funcsOk ((M Y F class) (dummy a b i f m n j y p r l c set)) wff
			#"E. a E. b (F = w32_cat a b /\ w32_list a /\ w32_list b /\ (A. i A. f (bytes_at a i f -> E. m E. n E. j E. y ( f = w32_import m n j /\ yb_bits u20 j /\ w32_hasAt Y j y))) /\ A. i A. f (bytes_at b i f -> E. j E. p E. r E. l E. c ( f = w32_defined j l c /\ yb_bits u20 j /\ w32_hasAt Y j (w32_sig p r) /\ w32_bodyOk M p r l c)))")
		# Every normalized global has a legal mutability flag and integer value.
		(def F w32_globalsOk ((G class) (dummy i g m v t x set)) wff
			#"w32_list G /\ A. i A. g (bytes_at G i g -> E. m E. v E. t E. x ( g = w32_global m v /\ (m = mz \/ m = u1) /\ w32_valRel v t x))")
		# Optional table and memory declarations satisfy the represented limits.
		(def F w32_resourcesOk ((T M class) (dummy n l h set)) wff
			#"(T = mz \/ E. n (T = w32_some n /\ yb_bits u20 n)) /\ (M = mz \/ E. l E. h (M = w32_limits l h /\ w32_limitsOk l h))")
		# An element is null or a reference to a present function, including an import.
		(def F w32_elemOk ((F V class) (dummy i f set)) wff
			#"V = mz \/ E. i E. f (V = w32_some i /\ yb_bits u20 i /\ w32_hasAt F i f)")
		# Active elements require a declared table; fit is checked only at boot.
		(def F w32_elemsOk ((T F E class) (dummy i s a p j v set)) wff
			#"w32_list E /\ (E = mz \/ ~ T = mz) /\ A. i A. s (bytes_at E i s -> E. a E. p ( s = w32_segment a p /\ yb_bits u20 a /\ w32_list p /\ A. j A. v (bytes_at p j v -> w32_elemOk F v)))")
		# Active data requires a declared memory; fit is checked only at boot.
		(def F w32_dataOk ((M D class) (dummy i s a p set)) wff
			#"w32_list D /\ (D = mz \/ ~ M = mz) /\ A. i A. s (bytes_at D i s -> E. a E. p ( s = w32_segment a p /\ yb_bits u20 a /\ seq_of p (w32_len p) seq_octets /\ yb_bits u20 (w32_len p)))")
		# An export index resolves in the given validated resource space.
		(def F w32_exportIndexOk ((F T M G K I class) (dummy v set)) wff
			#"yb_bits u20 I /\ ( (K = mz /\ E. v w32_hasAt F I v) \/ (K = u1 /\ I = mz /\ ~ T = mz) \/ (K = u2 /\ I = mz /\ ~ M = mz) \/ (K = ms u2 /\ E. v w32_hasAt G I v))")
		# Exports are well-formed and names are unique across all kinds.
		(def F w32_exportsOk ((F T M G X class) (dummy i x n k j b h d set)) wff
			#"w32_list X /\ A. i A. x (bytes_at X i x -> E. n E. k E. j ( x = w32_export n k j /\ w32_exportIndexOk F T M G k j /\ A. b A. h A. d (w32_hasAt X b (w32_export n h d) -> b = i)))")
		# The optional start resolves to a function without parameters or results.
		(def F w32_startOk ((M S class) (dummy i f set)) wff
			#"S = mz \/ E. i E. f (S = w32_some i /\ yb_bits u20 i /\ w32_funcAt M i f (w32_sig mz mz))")
		# Validate a normalized module with singleton final function types without supertypes.
		(def F wasm32_valid ((M class) (dummy y f t m g e d x s i v set)) wff
			#"E. y E. f E. t E. m E. g E. e E. d E. x E. s ( M = w32_module y f t m g e d x s /\ w32_list y /\ (A. i A. v (bytes_at y i v -> w32_sigOk v)) /\ w32_funcsOk M y f /\ w32_resourcesOk t m /\ w32_globalsOk g /\ w32_elemsOk t f e /\ w32_dataOk m d /\ w32_exportsOk f t m g x /\ w32_startOk M s)")
		# A host offer matches opaque names and the structural final function signature.
		(def F w32_offer ((M N Y class)) class #"pr M (pr N Y)")
		# Each imported function has a matching offer in O, independently of replies.
		(def F w32_linked ((M O class) (dummy y f t m g e d x s i a b j v set)) wff
			#"E. y E. f E. t E. m E. g E. e E. d E. x E. s ( M = w32_module y f t m g e d x s /\ A. i A. a A. b A. j (w32_hasAt f i (w32_import a b j) -> E. v ( w32_hasAt y j v /\ w32_sigOk v /\ w32_offer a b v e. O)))")
		# No request, or a function export request with arguments of its parameter types.
		(def F w32_requestOk ((M Q class) (dummy y f t m g e d x s r i a v p w set)) wff
			#"E. y E. f E. t E. m E. g E. e E. d E. x E. s E. r ( M = w32_module y f t m g e d x s /\ w32_resolveRequest x Q r /\ ( r = mz \/ E. i E. a E. v E. p E. w ( r = w32_request i a /\ w32_funcAt M i v (w32_sig p w) /\ w32_typed a p)))")
		# Admit boot only for a valid module with matched imports and a valid optional request.
		(def F wasm32_starts ((M O Q class) (dummy s set)) class
			#"{s | s = w32_boot Q mz /\ wasm32_valid M /\ w32_linked M O /\ w32_requestOk M Q}")
		# Histories of admitted boots, with raw steps and no host progress premise.
		(def F wasm32_traces ((M O H Q class)) class #"traces (wasm32_starts M O Q) (w32_steps M H)")
	))
