# The ways of `row-variable` before and behind the loop over its words, and that loop
(define-library (backend baseline proof variables)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof ways) way way-steps)
		(only (backend baseline proof zeros) zeros-loop zeros-goal many-steps)
		(only (backend baseline proof headways) current names at-work free a-lisp-name named-way)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:))
	(export F variable-start variable-end variable-items start-steps turn-steps end-steps many)
	(begin
		(define F (unit "backend/baseline/proof/variables"))
		(import-unit F backend/baseline/proof/zeros:F)
		(define many (expt 2 27))
		(define variable-start
			(list "blr_variable_start" "row-variable"
				(append (list at-work (list 'below 'Nn names) '(load A "wide" Nn)) (append (a-lisp-name 'Bv "b")
					(list (list 'load 'A (current "c") 'Cv) (list 'fact (list 'ltu 'Cv many) 'yes (string-append "paLT Cv " (number-text many))))))
				'((at A 0)) '() '(none) '() (zeros-goal "row-variable-zeros+23" "mz" "m")))
		(define start-steps (apply way-steps variable-start))
		(define F (apply way (cons F variable-start)))
		(define F (zeros-loop F "variable" "-zeros+23" "+42" 'En))
		(define turn-steps (many-steps "variable" "-zeros+23" "+42"))

		# 1 item, with as many words of the same list
		(define variable-items (list (list "op-outwards" 0 (free 'Nn 0) (free 'Bv 0) 'Cv (free 'Nn 1) 0 'En 'Lk 0)))
		(define variable-end
			(named-way "blr_variable_end" "row-variable-zeros+23" '(En (at A 0) Nn)
				(list (list 'load 'A (current "e") 'En) '(fact (ltu En En) no "~ paLT En En") (list 'below 'Bv names) (list 'load 'A (current "b") 'Bv) (list 'load 'A (current "c") 'Cv)
					(list 'load 'A (current "list") 'Lk))
				(offset "blc_any-type") variable-items))
		(define end-steps (apply way-steps variable-end))
		(define F (apply way (cons F variable-end)))
	))
