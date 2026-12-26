# What `compile` does from the end of the loop `fill-order` up to `lift-used`, as 1 way with each word that it writes into the tables of the rows and of what an op uses
(define-library (backend baseline proof fillway)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof code) baseline-numbers baseline-rows baseline-code)
		(only (backend baseline proof blocks) table-rows)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-steps)
		(only (backend baseline proof used) used-words)
		(prefix (only (backend baseline proof startkeeps) F) backend/baseline/proof/startkeeps:)
		(prefix (only (backend baseline proof clearnames) F) backend/baseline/proof/clearnames:))
	(export F fill-steps fill-items lifted used-all row-entries used-entries fill-loads)
	(begin
		(define F (unit "backend/baseline/proof/fillway"))
		(import-unit F backend/baseline/proof/startkeeps:F)
		(import-unit F backend/baseline/proof/clearnames:F)
		# the ops of `used` that are stored one by one here
		(define lifted (offset "blc_up"))

		# --The tables: an entry (K X V) says that the word at the place K is V, and X is what the def of the table has for K
		(define row-entries (map (λ (r) (list (car r) (cdr r) (list 'word (cdr r)))) (table-rows "rows" baseline-rows)))
		(define used-all (map (λ (w) (list (car w) (cdr w) (cdr w))) (used-words baseline-numbers baseline-code)))
		(define used-entries (filter (λ (e) (< (car e) lifted)) used-all))
		(define (loads name entries) (map (λ (e) (list 'load 'A (+ (field name) (* 8 (car e))) (caddr e))) entries))
		(define fill-loads (append (loads "rows" row-entries) (loads "used" used-entries)))
		(define fill-items '((word Tv) (word Ov)))
		(define fill-way
			(list "blr_fillWay" '("fill-order" startkeeps) fill-items '(12 0 (at A 0) Tv Ov) '() '(spans (A "rows" "head-frame")) (take fill-loads 1)
				(ok-goal "compile-lift-used+635" '("mz" "A" "Tv" "Ov"))))
		(define fill-steps (apply way-steps fill-way))
		(define F (apply way (cons F fill-way)))
))
