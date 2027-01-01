# What stays when the end of a body writes `body`, by the generators of `loop-loose.scm` and `loop-calm.scm` for a 3rd set
#
#   lc_ending                  the set: lc_ending_body: the field is in it
#   lc_ending_keeps_RANGE, lc_past_ending what stays
(define-library (backend baseline proof loop-ending)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-loose) tables kit set-text)
		(only (backend baseline proof loop-calm) kept)
		(only (backend baseline proof loop-past) past-of)
		(prefix (only (backend baseline proof loop-after) F) backend/baseline/proof/loop-after:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loop-ending"))
		(import-unit F backend/baseline/proof/loop-after:F)
		(define cat string-append)
		(define ending '(("body" "last_block")))
		(define ranges (append '(("below" "blocks" "body") ("above" "last_block" "change") ("out" "out" "pos") ("order" "out_end" "order") ("count" "entry_count" "next_entry")) tables))
		(def F lc_ending ((A G class) (dummy a set)) class (set-text ending))
		(define window "(ym_window (pAdd A #12584) #8)")
		(define F
			(add-decls F
				(append (kit "ending" ending ranges)
					(append (kept "ending" "ending" ending ranges #false)
						(list (past-of 'lc_past_ending '() "(lc_ending A (yp_field M A blf_change))" "ending" '() '() '())
							(lemma 'lc_ending_body 'local '((Q wff) (A G class) (bound a set) (n "Q → pNat A ∧ pNat G")) (cat "Q → " window " ⊆ lc_ending A G")
								(list 'nl "pNat #12584" (bkM-nat 12584)) (list 'ns "pNat #8" (bkM-nat 8)) '(na "pNat A → pNat #12584 → pNat (pAdd A #12584)" pAddNat) '(n1 "Q → (pNat A ∧ pNat G) ∧ (pNat (pAdd A #12584) ∧ pNat #8)" (by taut n nl ns na))
								'(x "pNat A → ¬ paLT (pAdd A #12584) (pAdd A #12584) ∧ ¬ paLT (pAdd A #12592) (pAdd (pAdd A #12584) #8)" (iand (by lia) (by lia)))
								'(h "Q → ¬ paLT (pAdd A #12488) (pAdd (pAdd A #12584) #8) ∨ ((¬ paLT (pAdd A #12584) (pAdd A #12584) ∧ ¬ paLT (pAdd A #12592) (pAdd (pAdd A #12584) #8)) ∨ ¬ paLT (pAdd A #12584) G)" (by taut n x))
								'(!! lc_ending_in a n1 h)))))))
		))
