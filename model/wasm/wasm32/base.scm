(define-library (model wasm wasm32 base)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair bottom linux_amd64) F) model/yair/bottom/linux_amd64:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/base"))
		(import-unit F model/yair/bottom/linux_amd64:F)

		# Vectors are zero-based `seq_of` graphs, empty `mz`. Length is `mz` on non-vectors.
		(def F w32_len ((S class) (dummy x n set)) class #"{x | E. n (seq_of S n seq_univ /\ x es. n)}")
		# Value at index `I`; `mz` if absent, so guard with `w32_hasAt` when presence matters.
		(def F w32_at ((S I class) (dummy x i b set)) class #"{x | E. i E. b (i = I /\ bytes_at S i b /\ x es. b)}")
		# Match a present entry, including an entry whose value is `mz`.
		(def F w32_hasAt ((S I X class) (dummy i x set)) wff #"E. i E. x (i = I /\ x = X /\ bytes_at S i x)")
		# The half-open window `[A, A + N)` fits in `S`; addition does not wrap.
		(def F w32_fits ((S A N class)) wff
			#"seq_of S (w32_len S) seq_univ /\ (pNat A /\ pNat N /\ ~ paLT (w32_len S) (pAdd A N))")
		# Append vectors, shifting the indices of `B` by the length of `A`.
		(def F w32_cat ((A B class)) class #"bytes_cat A (w32_len A) B")
		# Reverse a vector, e.g. between declaration order and stack order.
		(def F w32_rev ((S class)) class #"seq_rev S (w32_len S)")
		# Replace a single entry; callers check the index is in bounds.
		(def F w32_put ((S I X class)) class #"seq_write S I (bytes_one X) u1")
		# Only the widths 32 (`u20`) and 64 (`u40`) are in this fragment.
		(def F w32_width ((N class)) wff #"N = u20 \/ N = u40")
		# An integer value with width `N` and unsigned bit pattern `X`.
		(def F w32_val ((N X class)) class #"pr N X")
		# Match a value with a given width and a legal bit pattern.
		(def F w32_valRel ((V N X class)) wff #"w32_width N /\ yb_bits N X /\ V = w32_val N X")
		# Structural signature (also a resolved block type), with widths in declaration order.
		(def F w32_sig ((P R class)) class #"pr P R")
		# Values `V` have the widths of `W` in the same order and the same length.
		(def F w32_typed ((V W class) (dummy n i v w x set)) wff
			#"E. n ( (seq_of V n seq_univ /\ seq_of W n seq_univ) /\ A. i A. v A. w (bytes_at V i v /\ bytes_at W i w -> E. x w32_valRel v w x))")
		# Zero values for the vector `W` of local widths, in declaration order.
		(def F w32_zeros ((W class) (dummy i v w set)) class
			#"relationClass i v (E. w (bytes_at W i w /\ v = w32_val w mz))")
		# A present optional field or a non-null table entry; `mz` denotes none/null, even when index 0 is legal.
		(def F w32_some ((X class)) class #"pr mz X")
		# Imported function: opaque module/field names and a module type index.
		(def F w32_import ((M N I class)) class #"pr mz (pr I (pr M N))")
		# Defined function: type index, extra local widths (not parameters), and instruction vector.
		(def F w32_defined ((I L C class)) class #"pr u1 (pr I (pr L C))")
		# Global declaration and runtime cell; `M` is `mz` immutable or `u1` mutable, `V` is a typed value.
		(def F w32_global ((M V class)) class #"pr M V")
		# Active segment with evaluated unsigned offset and vector payload (boxed function indices or octets).
		(def F w32_segment ((A P class)) class #"pr A P")
		# Opaque export name, kind (0 function, 1 table, 2 memory, 3 global), and index.
		(def F w32_export ((N K I class)) class #"pr N (pr K I)")
		# Memory limits in 65536-octet pages. Omitted maximum is normalized to `u10000` pages.
		(def F w32_limits ((L H class)) class #"pr L H")
		# Legal memory32 page limits, including a maximum of exactly 65536 pages.
		(def F w32_limitsOk ((L H class)) wff #"pNat L /\ pNat H /\ ~ paLT H L /\ ~ paLT u10000 H")
		# Decoded types, functions (imports first), optional table/memory, globals, active segments, exports, optional start.
		(def F w32_module ((Y F T M G E D X S class)) class
			#"pr Y (pr F (pr T (pr M (pr G (pr E (pr D (pr X S)))))))")
		# Both kinds of function record reference the type vector by index.
		(def F w32_funcType ((F I class) (dummy m n l c set)) wff
			#"(E. m E. n F = w32_import m n I) \/ (E. l E. c F = w32_defined I l c)")
		# Look up function `F` at index `I` and its structural signature `Y` in module `M`.
		(def F w32_funcAt ((M I F Y class) (dummy ys fs t m g e d x s j set)) wff
			#"E. ys E. fs E. t E. m E. g E. e E. d E. x E. s E. j ( M = w32_module ys fs t m g e d x s /\ (w32_hasAt fs I F /\ w32_funcType F j /\ w32_hasAt ys j Y))")
		# Match the page limits of a module that has memory.
		(def F w32_memLimits ((M L H class) (dummy y f t g e d x s set)) wff
			#"E. y E. f E. t E. g E. e E. d E. x E. s M = w32_module y f t (w32_limits L H) g e d x s")
		# Match the fixed length of a module that has a table.
		(def F w32_tableSize ((M N class) (dummy y f m g e d x s set)) wff
			#"E. y E. f E. m E. g E. e E. d E. x E. s M = w32_module y f (w32_some N) m g e d x s")
		# Memory octets, table entries and global cells; check resource presence in the module, not the store.
		(def F w32_store ((M T G class)) class #"pr M (pr T G)")
		# Runnable: store, next-first code, top-first operands, parameters-first locals, innermost-first labels, continuation.
		(def F w32_run ((M C V L B R class)) class #"pr mz (pr M (pr C (pr V (pr L (pr B R)))))")
		# Fetch from pr Family (pr Op Payload) code: families 0 numeric, 1 memory, 2 control, 3 variable, 4 call.
		(def F w32_fetch ((S O M K V L B R class) (dummy c set)) wff
			#"E. c (S = w32_run M c V L B R /\ w32_hasAt c mz O /\ K = seq_drop c u1)")
		# Visible semantic trap, disjoint from Linux read/write/exit events.
		(def F w32_trapEvent () class #"pr u2 mz")
		# Emit a visible semantic trap and end at mz; missing rules are stuck, not implicit traps.
		(def F w32_trap ((E T class)) wff #"E = w32_trapEvent /\ T = mz")
	))
