(define-library (model wasm wasm32 init)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 invoke) F) model/wasm/wasm32/invoke:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/init"))
		(import-unit F model/wasm/wasm32/invoke:F)

		# Allocate zero memory, a null table and the normalized global cells once.
		(def F w32_allocStore ((M G class) (dummy y f t m g e d x s b r l h n set)) wff
			#"E. y E. f E. t E. m E. g E. e E. d E. x E. s E. b E. r ( M = w32_module y f t m g e d x s /\ G = w32_store b r g /\ (m = mz /\ b = mz \/ E. l E. h (m = w32_limits l h /\ w32_limitsOk l h /\ b = seq_rep mz (pMul l u10000))) /\ (t = mz /\ r = mz \/ E. n (t = w32_some n /\ yb_bits u20 n /\ r = seq_rep mz n)))")
		# Optional external request by name, with declaration-order arguments; mz means no request.
		(def F w32_exportRequest ((N A class)) class #"w32_some (pr N A)")
		# Resolve the named function export to an internal invocation request.
		(def F w32_resolveRequest ((X Q R class) (dummy n a i j set)) wff
			#"(Q = mz /\ R = mz) \/ E. n E. a E. i E. j ( Q = w32_exportRequest n a /\ w32_hasAt X j (w32_export n mz i) /\ R = w32_request i a)")
		# Enter start before the optional resolved request; either invocation may exhaust.
		(def F w32_bootInvoke ((M X A Q G T class) (dummy r i a f set)) wff
			#"E. r (w32_resolveRequest X Q r /\ ( E. i E. f (A = w32_some i /\ w32_funcAt M i f (w32_sig mz mz) /\ w32_invoke M i mz G (w32_afterStart r) u1 T) \/ (A = mz /\ ((r = mz /\ T = w32_done mz) \/ E. i E. a ( r = w32_request i a /\ w32_invoke M i a G w32_afterRequest u1 T)))))")
		# Boot phase B with optional external request Q; mz phase means unallocated.
		(def F w32_boot ((Q B class)) class #"pr u2 (pr Q B)")
		# Element phase holds the store and remaining element and data segments.
		(def F w32_bootElems ((G E D class)) class #"pr mz (pr G (pr E D))")
		# Data phase holds the store and remaining data segments.
		(def F w32_bootData ((G D class)) class #"pr u1 (pr G D)")
		# Initialize one segment or signal OOB, including an empty segment beyond the end.
		(def F w32_initSegment ((B X V E C class) (dummy a p n set)) wff
			#"E. a E. p E. n (X = w32_segment a p /\ yb_bits u20 a /\ seq_of p n V /\ seq_of B (w32_len B) V /\ ( (~ paLT (w32_len B) (pAdd a n) /\ E = mz /\ C = seq_write B a p n) \/ (paLT (w32_len B) (pAdd a n) /\ E = w32_trapEvent)))")
		# Apply the first element segment, or advance to data when none remain.
		(def F w32_bootElemStep ((M Q G L D E T class) (dummy b t v i n c set)) wff
			#"(L = mz /\ E = mz /\ T = w32_boot Q (w32_bootData G D)) \/ E. b E. t E. v E. i E. n E. c (G = w32_store b t v /\ w32_tableSize M n /\ w32_hasAt L mz i /\ w32_initSegment t i seq_univ E c /\ ( (E = mz /\ T = w32_boot Q (w32_bootElems (w32_store b c v) (seq_drop L u1) D)) \/ w32_trap E T))")
		# Apply the first data segment, or start invocation when none remain.
		(def F w32_bootDataStep ((M Q G D E T class) (dummy y f t m v l k x a b i n h c set)) wff
			#"E. y E. f E. t E. m E. v E. l E. k E. x E. a ( D = mz /\ E = mz /\ M = w32_module y f t m v l k x a /\ w32_bootInvoke M x a Q G T) \/ E. b E. t E. v E. i E. n E. h E. c (G = w32_store b t v /\ w32_memLimits M n h /\ w32_hasAt D mz i /\ w32_initSegment b i seq_octets E c /\ ( (E = mz /\ T = w32_boot Q (w32_bootData (w32_store c t v) (seq_drop D u1))) \/ w32_trap E T))")
		# Allocate, then apply active elements before active data, each in declaration order.
		(def F w32_bootStep ((M S E T class) (dummy q g y f t m v l d x a set)) wff
			#"E. q E. g ( (S = w32_boot q mz /\ E = mz /\ w32_allocStore M g /\ E. y E. f E. t E. m E. v E. l E. d E. x E. a ( M = w32_module y f t m v l d x a /\ T = w32_boot q (w32_bootElems g l d))) \/ E. l E. d (S = w32_boot q (w32_bootElems g l d) /\ w32_bootElemStep M q g l d E T) \/ E. d (S = w32_boot q (w32_bootData g d) /\ w32_bootDataStep M q g d E T))")
	))
