# The ways of `row-closure` before and behind the loop over its words
(define-library (backend baseline proof closures)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof ways) way)
		(only (backend baseline proof zeros) zeros-goal current at-work)
		(only (backend baseline proof cutways) end-way x-name any-of put-slot put-code tag split)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:))
	(export F closure-start closure-end closure-items)
	(begin
		(define F (unit "backend/baseline/proof/closures"))
		(import-unit F backend/baseline/proof/zeros:F)
		(define str string-append)
		(define names (offset "blc_names"))
		(define small (expt 2 28))

		# --The start: the list has as many words as there are names
		(define closure-start
			(list "blr_closure_start" "row-closure"
				(list at-work (list 'below 'Nn names) '(load A "wide" Nn) (list 'below 'Cv names) (list 'load 'A (current "c") 'Cv) '(fact (ltu Cv Nn) yes "paLT Cv Nn")
					(list 'below 'Vv small) (list 'load 'A (current "v") 'Vv) (list 'load 'A (current "e") 'Nn) (list 'fact (list 'ltu 'Vv small) 'yes (str "paLT Vv " (number-text small)))
					'(fact (ltu Nn 0) no "~ paLT Nn mz") '(fact (sub Nn 0) Nn "(pAdd Nn mz = Nn /\\ (yb_bits u40 Nn /\\ yb_bits u40 Nn))") '(fact (eq Nn Nn) yes "Nn = Nn"))
				'((at A 0)) '("row-closure-saved+22") '(none) '() (zeros-goal "row-closure-zeros+78" "mz" "m")))
		(define F (apply way (cons F closure-start)))

		# --The end, from the last word on
		(define closure-items (append (list (any-of x-name 1)) (append (put-slot 1 1 x-name '(lin 3 (1 Cv))) (append (put-code 'Bv) (append (tag '(lin 2147483651 (16 Vv))) (split 2))))))
		(define closure-end
			(end-way "closure" "-zeros+78" #true
				(list (list 'below 'Vv small) (list 'load 'A (current "v") 'Vv) (list 'below 'Cv names) (list 'load 'A (current "c") 'Cv) (list 'load 'A (current "b") 'Bv))
				closure-items '() '()))
		(define F (apply way (cons F closure-end)))
	))
