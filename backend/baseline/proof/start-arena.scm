# What the tables of the registers and of the places hold at the first `next`. Without the invariant or the proofs on registers, so that those of both can use it
(define-library (backend baseline proof start-arena)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) def-text)
		(only (backend baseline proof facts) field)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof record-forms) in-arena at)
		(only (backend baseline proof formulas) all-of add-decls decls-text)
		(prefix (only (backend baseline proof rows) F) backend/baseline/proof/rows:))
	(export F mm0 entry-words none-words)
	(begin
		(define F (unit "backend/baseline/proof/start-arena"))
		(import-unit F backend/baseline/proof/rows:F)
		# the registers in the order in which they are taken
		(define order '(3 5 13 14 15 6 7 2 8 9 10 11))
		(define entry-words (map (λ (k) (list 'wceq (at 'M (+ (field "order") (* 8 k))) (num (list-ref order k)))) (iota 0 1 12)))
		# the generation 0, and no word for any name
		(define none-words (list (list 'wceq (at 'M (field "gen")) '(mz)) (list 'yv_table 'M (in-arena (field "places")) (in-arena (field "known")) '(mz))))
		(define F
			(add-decls F
				(list (list 'def 'ys_arena 'pub (def-text 'ys_arena '((M A class)) 'wff (term->text (list 'wa (all-of (cons '(pNat A) entry-words)) (all-of none-words)))) #false))))
		(define mm0
			(decls-text F '("rows.mm0") "Written by `../tests/safe.sh`: what the tables of the registers and of the places hold at the first `next`"))
))
