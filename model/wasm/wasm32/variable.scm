(define-library (model wasm wasm32 variable)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm wasm32 numeric) F) model/wasm/wasm32/numeric:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/variable"))
		(import-unit F model/wasm/wasm32/numeric:F)

		# Drop the top integer value.
		(def F w32_drop () class #"pr (ms u2) (pr mz mz)")
		# Select with optional integer width A (mz or w32_some N).
		(def F w32_select ((A class)) class #"pr (ms u2) (pr u1 A)")
		# Read local I.
		(def F w32_localGet ((I class)) class #"pr (ms u2) (pr u2 I)")
		# Write local I and consume the operand.
		(def F w32_localSet ((I class)) class #"pr (ms u2) (pr (ms u2) I)")
		# Write local I and leave the operand on the stack.
		(def F w32_localTee ((I class)) class #"pr (ms u2) (pr u4 I)")
		# Read global I.
		(def F w32_globalGet ((I class)) class #"pr (ms u2) (pr (ms u4) I)")
		# Write mutable global I and consume the operand.
		(def F w32_globalSet ((I class)) class #"pr (ms u2) (pr (Tb0 (ms u2)) I)")
		# Select consumes condition, false value, true value in top-first order.
		(def F w32_selectRun ((A V W class) (dummy n c y x z set)) wff
			#"E. n E. c E. y E. x E. z ( (A = mz \/ A = w32_some n) /\ w32_numAt V mz u20 c /\ w32_numAt V u1 n y /\ w32_numAt V u2 n x /\ (c = mz /\ z = y \/ ~ c = mz /\ z = x) /\ W = seq_cons (w32_val n z) (seq_drop V (ms u2)))")
		# Local get/set/tee use a present local and preserve its integer width.
		(def F w32_localRun ((I V L W D class) (dummy j n x y set)) wff
			#"E. j E. n E. x (pNat j /\ w32_numAt L j n x /\ ( (I = w32_localGet j /\ D = L /\ W = seq_cons (w32_val n x) V) \/ (E. y (w32_numAt V mz n y /\ D = w32_put L j (w32_val n y) /\ ( (I = w32_localSet j /\ W = seq_drop V u1) \/ (I = w32_localTee j /\ W = V))))))")
		# Global get/set use a present cell, with matching width and mutability for writes.
		(def F w32_globalRun ((I V G W H class) (dummy j m n x y set)) wff
			#"E. j E. m E. n E. x (pNat j /\ (m = mz \/ m = u1) /\ w32_width n /\ yb_bits n x /\ w32_hasAt G j (w32_global m (w32_val n x)) /\ ( (I = w32_globalGet j /\ H = G /\ W = seq_cons (w32_val n x) V) \/ (I = w32_globalSet j /\ m = u1 /\ E. y (w32_numAt V mz n y /\ H = w32_put G j (w32_global m (w32_val n y)) /\ W = seq_drop V u1))))")
		# Silent variable/parametric step; global cells are resolved in the store.
		(def F w32_variableStep ((M S E T class) (dummy i g k v l b r w d h a n x m j q z set)) wff
			#"E. i E. g E. k E. v E. l E. b E. r E. w E. d E. h ( w32_fetch S i g k v l b r /\ E = mz /\ ( (h = g /\ d = l /\ ( (i = w32_drop /\ E. n E. x (w32_numAt v mz n x /\ w = seq_drop v u1)) \/ (E. a (i = w32_select a /\ w32_selectRun a v w)))) \/ (h = g /\ w32_localRun i v l w d) \/ (d = l /\ E. m E. j E. q E. z (g = w32_store m j q /\ w32_globalRun i v q w z /\ h = w32_store m j z))) /\ T = w32_run h k w d b r)")
	))
