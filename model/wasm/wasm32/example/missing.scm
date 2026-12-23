(define-library (model wasm wasm32 example missing)
	(import (owl toplevel)
		(core file)
		(prefix (only (model wasm wasm32 example refusal) F) model/wasm/wasm32/example/refusal:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/missing"))
		(import-unit F model/wasm/wasm32/example/refusal:F)

		# One empty signature, one import, and no other declarations.
		(def F w32ex_missing () class
			#"w32_module (bytes_one (w32_sig mz mz)) (bytes_one (w32_import mz mz mz)) mz mz mz mz mz mz mz")

		(define (fst p) `(Lsyl anl ,p))
		(define (snd p) `(Lsyl anr ,p))
		(define (up p k) (if (= k 0) p (up (fst p) (- k 1))))
		(define (pair-set a b) `(xSetP ,a ,b))
		(define zero-set '(xSetN pZeroNat))
		(define sig-set (pair-set zero-set zero-set))
		(define import-set (pair-set zero-set (pair-set zero-set sig-set)))
		(define (pair-tail-set n leaf)
			(if (= n 0) leaf (pair-set leaf (pair-tail-set (- n 1) leaf))))

		# The function vector is the first component after the type vector.
		(theorem F w32ex_missingFuncs ((y f t m g e d x s set))
			#"w32ex_missing = w32_module y f t m g e d x s -> f = bytes_one (w32_import mz mz mz)"
			(let ((rest-zero (pair-tail-set 6 zero-set)) (rest-set (pair-tail-set 6 'xSetS))
					(types `(xOneSet ,sig-set)) (funcs `(xOneSet ,import-set)))
				`(opsSym ,(fst `(xInjD ,funcs ,rest-zero xSetS ,rest-set
					,(snd `(xInjD ,types ,(pair-set funcs rest-zero) xSetS ,(pair-set 'xSetS rest-set) Lid)))))))

		# The universal linkage premise ranges over sets. Materialize the import record for its bytes_at premise.
		(theorem F w32ex_missingAt ((f class) (i a b j set))
			#"f = bytes_one (w32_import mz mz mz) /\ i = mz /\ a = mz /\ b = mz /\ j = mz -> w32_hasAt f i (w32_import a b j)"
			(let* ((base (lambda (k) (up 'anl (+ k 1))))
					(eq-f (base 4)) (eq-i (snd (base 3))) (eq-a (snd (base 2)))
					(eq-b (snd (base 1))) (eq-j (snd (base 0))))
				`(!! xPut i0 (! xSetS i) @ !! xPut v ,import-set @ iand
					(iand anlr
						(mEqTrd anr @ opsSym @ sylc xPairEq (La1i (! mEqId mz)) @ sylc xPairEq ,eq-j @ sylc xPairEq ,eq-a ,eq-b))
					(mpbird (Lsyl seq_edgeCong ,eq-f) (Lsyl (bi2i bytes_oneAt) (iand (mEqTrd anlr ,eq-i) anr))))))

		# Specialize a set universal at the empty set without naming a global set constant.
		(theorem F w32ex_allZero ((bound z set) (P (wff z)) (R wff) (h #"P -> z = mz -> R"))
			#"(A. z P) -> R"
			`(Lmpd (La1i ,zero-set) (exp @ Lsyl (!! eex z (imp h)) alanex)))

		(theorem F w32ex_missingOffer ((f y class) (bound i a b j v set))
			#"f = bytes_one (w32_import mz mz mz) /\ (A. i A. a A. b A. j (w32_hasAt f i (w32_import a b j) -> E. v (w32_hasAt y j v /\ w32_sigOk v /\ w32_offer a b v e. mz))) -> ~ T."
			# After specialization the premises are the offer implication, then j, b, a, i, f.
			(let* ((from (lambda (k) (snd (up 'Lid k))))
					(leaf `(Lsyl (!! eex v @ Lsyl xNone @ iand (La1i (! mEqId mz)) anr)
						@ Lmpd
						(Lsyl w32ex_missingAt @ iand (iand (iand (iand anr ,(from 1)) ,(from 2)) ,(from 3)) ,(from 4))
						,(up 'Lid 5)))
					(curried (fold (lambda (p _) `(exp ,p)) leaf (iota 0 1 5))))
				`(imp @ Lcom12 ,(foldr (lambda (z p) `(!! w32ex_allZero ,z ,p)) curried '(i a b j)))))

		(theorem F pub w32ex_missingNotLinked () #"~ w32_linked w32ex_missing mz"
			`(mt ,(foldr (lambda (z p) `(!! eex ,z ,p))
				'(Lsyl (!! w32ex_missingOffer i a b j v) @ iand (Lsyl w32ex_missingFuncs anl) anr)
				'(y f t m g e d x s)) (notnot1 tru)))
		(theorem F pub w32ex_missingNoStarts () #"wasm32_starts w32ex_missing mz mz = mz"
			'(ax_mp w32ex_missingNotLinked w32ex_unlinkedNoStarts))
		(theorem F pub w32ex_missingNoTraces () #"wasm32_traces w32ex_missing mz mz mz = mz"
			'(ax_mp w32ex_missingNoStarts w32ex_noStartsNoTraces))))
