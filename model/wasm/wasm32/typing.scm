(define-library (model wasm wasm32 typing)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 effects) F) model/wasm/wasm32/effects:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/typing"))
		(import-unit F model/wasm/wasm32/effects:F)

		# Pop a top-first vector compatible with N, leaving K.
		(def F w32_pop ((A N K class) (dummy p set)) wff #"E. p (w32_sub p N /\ w32_stack K /\ A = w32_cat p K)")
		# Match the concrete types of a present label at a u32 depth.
		(def F w32_labelAt ((B D W class)) wff #"yb_bits u20 D /\ w32_hasAt B D W")
		# Each br_table target accepts the same top-first argument vector P.
		(def F w32_tableArgs ((B J D P class) (dummy i d w set)) wff
			#"w32_list J /\ E. w (w32_labelAt B D w /\ w32_sub P w) /\ A. i A. d (bytes_at J i d -> E. w (w32_labelAt B d w /\ w32_sub P w))")
		# Type-check the operands of a transfer that has no fallthrough.
		(def F w32_transferOk ((M R I B A class) (dummy d j n p k set)) wff
			#"I = w32_unreachable \/ E. n E. k (w32_pop A n k /\ ( (I = w32_return /\ n = R) \/ w32_callEffect M I mz n R \/ E. d (I = w32_br d /\ w32_labelAt B d n))) \/ E. j E. d E. p E. k (I = w32_brTable j d /\ w32_tableArgs B j d p /\ w32_pop A (seq_cons u20 p) k)")
		# One fallthrough instruction pops N and pushes U, both in stack order.
		(def F w32_effect ((M L B I N U class) (dummy d set)) wff
			#"w32_stack N /\ w32_stack U /\ ( w32_numEffect I N U \/ w32_memEffect M I N U \/ w32_varEffect M L I N U \/ w32_callEffect M I u1 N U \/ E. d (I = w32_brIf d /\ w32_labelAt B d U /\ N = seq_cons u20 U))")
		# A resolved block type is inline empty/single-result or present in the type section.
		(def F w32_blockType ((M P R class) (dummy i t set)) wff
			#"w32_sigOk (w32_sig P R) /\ ( (P = mz /\ (R = mz \/ E. t (w32_width t /\ R = bytes_one t))) \/ E. i (yb_bits u20 i /\ w32_typeAt M i (w32_sig P R)))")
		# Judgment: label context, code, input stack and required result stack.
		(def F w32_jdg ((B C A Z class)) class #"pr B (pr C (pr A Z))")
		# A premise must occur as an actual judgment in a strictly earlier row.
		(def F w32_prior ((W H B C A Z class) (dummy j set)) wff
			#"E. j (pNat j /\ paLT j H /\ w32_hasAt W j (w32_jdg B C A Z))")
		# Frame a preserved bottom vector and allow instruction-type subtyping.
		(def F w32_frameOk ((W H B C A Z class) (dummy p q k set)) wff
			#"E. p E. q E. k (w32_stack k /\ w32_prior W H B C p q /\ w32_sub A (w32_cat p k) /\ w32_sub (w32_cat q k) Z)")
		# Type isolated structured bodies under a new label, then the outer suffix.
		(def F w32_structured ((M W H I B C A Z class) (dummy p r n u k q c d y set)) wff
			#"E. p E. r E. n E. u E. k E. q E. c E. y (y = w32_sig p r /\ w32_blockType M p r /\ u = w32_rev r /\ w32_prior W H (seq_cons q B) c (w32_rev p) u /\ w32_pop A n k /\ w32_prior W H B C (w32_cat u k) Z /\ ( (I = w32_block y c /\ q = u /\ n = w32_rev p) \/ (I = w32_loop y c /\ q = w32_rev p /\ n = q) \/ E. d (I = w32_if y c d /\ q = u /\ n = seq_cons u20 (w32_rev p) /\ w32_prior W H (seq_cons q B) d (w32_rev p) u)))")
		# After a transfer, any bounded type vector may supply the next suffix.
		(def F w32_suffixOk ((M L R W H B I C A Z class) (dummy n u k set)) wff
			#"E. n E. u E. k (w32_effect M L B I n u /\ w32_pop A n k /\ w32_prior W H B C (w32_cat u k) Z) \/ (w32_transferOk M R I B A /\ E. u (w32_stack u /\ w32_prior W H B C u Z)) \/ w32_structured M W H I B C A Z")
		# Check a certificate row, including its code and operand/result vectors.
		(def F w32_rowOk ((M L R W H J class) (dummy b c a z i set)) wff
			#"E. b E. c E. a E. z (J = w32_jdg b c a z /\ w32_vec b /\ w32_vec c /\ w32_stack a /\ w32_stack z /\ ( (c = mz /\ w32_sub a z) \/ w32_frameOk W H b c a z \/ E. i (w32_hasAt c mz i /\ w32_suffixOk M L R W H b i (seq_drop c u1) a z)))")
		# Check a body in full module context with declaration-order params, results and extra locals.
		(def F w32_bodyOk ((M P R L C class) (dummy w r l i j set)) wff
			#"w32_widths P /\ w32_widths R /\ w32_widths L /\ E. w E. r E. l (r = w32_rev R /\ l = w32_cat P L /\ w32_vec w /\ E. i (w32_hasAt w i (w32_jdg (bytes_one r) C mz r)) /\ A. i A. j (bytes_at w i j -> w32_rowOk M l r w i j))")
	))
