# The ways of `row-group` before and behind the loop over its words, and that loop
(define-library (backend baseline proof groups)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof ways) way)
		(only (backend baseline proof zeros) zeros-loop zeros-goal current at-work)
		(only (backend baseline proof cutways) end-way x-name any-of put-slot tag split)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:))
	(export F group-start group-end group-items many)
	(begin
		(define F (unit "backend/baseline/proof/groups"))
		(import-unit F backend/baseline/proof/zeros:F)
		(define names (offset "blc_names"))
		# a group has fewer lambdas
		(define many (expt 2 27))

		# --The start: the environment is a name, and the list has as many words as there are names
		(define group-start
			(list "blr_group_start" "row-group"
				(list at-work (list 'below 'Nn names) '(load A "wide" Nn) (list 'below 'Bv names) (list 'load 'A (current "b") 'Bv) '(fact (ltu Bv Nn) yes "paLT Bv Nn")
					(list 'below 'Vv many) (list 'load 'A (current "v") 'Vv) (list 'load 'A (current "e") 'Nn) (list 'fact (list 'ltu 'Vv many) 'yes (string-append "paLT Vv " (number-text many)))
					'(fact (ltu Nn 0) no "~ paLT Nn mz") '(fact (sub Nn 0) Nn "(pAdd Nn mz = Nn /\\ (yb_bits u40 Nn /\\ yb_bits u40 Nn))") '(fact (eq Nn Nn) yes "Nn = Nn"))
				'((at A 0)) '("row-group-saved+23") '(none) '() (zeros-goal "row-group-zeros+79" "mz" "m")))
		(define F (apply way (cons F group-start)))

		(define F (zeros-loop F "group" "-zeros+79" "+97" 'Nn))

		# --The end, from the last word on: the lambdas to come are those from 1 to `Vv`
		(define more '(lin 1 (1 Vv)))
		(define group-items (append (list (any-of x-name 1)) (append (put-slot 1 0 x-name '(lin 3 (1 Bv))) (append (tag (+ (expt 2 31) 11)) (split more)))))
		(define group-end
			(end-way "group" "-zeros+79" #true
				(list (list 'below 'Vv many) (list 'load 'A (current "v") 'Vv) (list 'below 'Bv names) (list 'load 'A (current "b") 'Bv))
				group-items '((A "lambda" "body")) (list '(load A "lambda" 1) (list 'load 'A "lambda-end" more))))
		(define F (apply way (cons F group-end)))
	))
