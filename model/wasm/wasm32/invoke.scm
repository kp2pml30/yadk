(define-library (model wasm wasm32 invoke)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 control) F) model/wasm/wasm32/control:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/invoke"))
		(import-unit F model/wasm/wasm32/control:F)

		# Call a function by module function index I.
		(def F w32_call ((I class)) class #"pr u4 (pr mz I)")
		# Call through table zero with expected module type index Y.
		(def F w32_callIndirect ((Y class)) class #"pr u4 (pr u1 Y)")
		# Tail call a function by module function index I.
		(def F w32_returnCall ((I class)) class #"pr u4 (pr u2 I)")
		# Tail call through table zero with expected module type index Y.
		(def F w32_returnCallIndirect ((Y class)) class #"pr u4 (pr (ms u2) Y)")
		# Return to saved code, top-first operands, locals, labels and outer continuation.
		(def F w32_toCaller ((C V L B R class)) class #"pr mz (pr C (pr V (pr L (pr B R))))")
		# Requested invocation of function I with declaration-order arguments A.
		(def F w32_request ((I A class)) class #"w32_some (pr I A)")
		# Return from start, then run optional request Q or complete.
		(def F w32_afterStart ((Q class)) class #"pr u1 Q")
		# Complete with the requested invocation's results.
		(def F w32_afterRequest () class #"pr u2 mz")
		# Completed command awaiting emission of declaration-order results A.
		(def F w32_done ((A class)) class #"pr (ms u2) A")
		# Import identity: module function index I and opaque module and field names.
		(def F w32_importId ((I M N class)) class #"pr I (pr M N)")
		# Pending host state: identity, signature, declaration-order args, token, store and return target.
		(def F w32_pending ((I Y A O G R class)) class #"pr u1 (pr I (pr Y (pr A (pr O (pr G R)))))")
		# Normal invocation enters a defined frame or hands a fresh token mz to the host.
		(def F w32_enterFunc ((M I A G R T class) (dummy f p w j l c m n set)) wff
			#"E. f E. p E. w E. j (w32_funcAt M I f (w32_sig p w) /\ w32_typed A p /\ ( E. l E. c (f = w32_defined j l c /\ T = w32_run G c mz (w32_cat A (w32_zeros l)) (bytes_one (w32_funcLabel w)) R) \/ E. m E. n (f = w32_import m n j /\ T = w32_pending (w32_importId I m n) (w32_sig p w) A mz G R)))")
		# Admitted non-tail entries and imports may end silently due to resource exhaustion.
		(def F w32_invoke ((M I A G R H T class) (dummy s i y set)) wff
			#"(H = mz \/ H = u1) /\ E. s (w32_enterFunc M I A G R s /\ ( T = s \/ (T = mz /\ (H = u1 \/ E. i E. y s = w32_pending i y A mz G R))))")
		# Deliver checked results to a caller, finish, or enter the request after a successful start.
		(def F w32_resume ((M G R A T class) (dummy k v l b r i a set)) wff
			#"E. k E. v E. l E. b E. r (R = w32_toCaller k v l b r /\ T = w32_run G k (w32_cat (w32_rev A) v) l b r) \/ (R = w32_afterRequest /\ T = w32_done A) \/ (A = mz /\ ( (R = w32_afterStart mz /\ T = w32_done mz) \/ E. i E. a (R = w32_afterStart (w32_request i a) /\ w32_invoke M i a G w32_afterRequest u1 T)))")
		# Silent return from a defined function, including an implicit function-label exit.
		(def F w32_returnStep ((M S E T class) (dummy a g r set)) wff
			#"E = mz /\ E. a E. g E. r (w32_frameDone S a g r /\ w32_resume M g r a T)")
		# Expected structural signature Y at module type index I.
		(def F w32_typeAt ((M I Y class) (dummy ys f t m g e d x s set)) wff
			#"E. ys E. f E. t E. m E. g E. e E. d E. x E. s ( M = w32_module ys f t m g e d x s /\ w32_hasAt ys I Y)")
		# Indirect lookup returns boxed function index Z, or mz for OOB, null or signature mismatch.
		(def F w32_indirect ((M G J X Z class) (dummy m t g n y i f w set)) wff
			#"E. m E. t E. g E. n E. y (G = w32_store m t g /\ w32_tableSize M n /\ seq_of t n seq_univ /\ w32_typeAt M J y /\ ( (Z = mz /\ (~ paLT X n \/ w32_hasAt t X mz)) \/ E. i E. f E. w (paLT X n /\ w32_hasAt t X (w32_some i) /\ w32_funcAt M i f w /\ ( (w = y /\ Z = w32_some i) \/ (~ w = y /\ Z = mz)))))")
		# Capture the caller for an ordinary call, or reuse its return target for a tail call.
		(def F w32_callApply ((M I G K V L B R H T class) (dummy f p w a j set)) wff
			#"E. f E. p E. w E. a (w32_funcAt M I f (w32_sig p w) /\ w32_takeTyped V p a /\ ( (H = u1 /\ w32_invoke M I a G (w32_toCaller K (seq_drop V (w32_len p)) L B R) u1 T) \/ (H = mz /\ E. j (finiteNat j /\ ms j = w32_len B /\ w32_hasAt B j (w32_funcLabel w) /\ w32_invoke M I a G R mz T))))")
		# Raw call step; failed indirect resolution traps before any exhaustion choice.
		(def F w32_callStep ((M S E T class) (dummy o g k v l b r i h j x z set)) wff
			#"E. o E. g E. k E. v E. l E. b E. r E. h (w32_fetch S o g k v l b r /\ ( E. i (((o = w32_call i /\ h = u1) \/ (o = w32_returnCall i /\ h = mz)) /\ E = mz /\ w32_callApply M i g k v l b r h T) \/ E. j E. x E. z (((o = w32_callIndirect j /\ h = u1) \/ (o = w32_returnCallIndirect j /\ h = mz)) /\ w32_i32At v mz x /\ w32_indirect M g j x z /\ ( (z = mz /\ w32_trap E T) \/ E. i (z = w32_some i /\ E = mz /\ w32_callApply M i g k (seq_drop v u1) l b r h T)))))")
	))
