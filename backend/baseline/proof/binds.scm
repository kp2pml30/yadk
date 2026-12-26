# The ways of `row-bind` before and behind the loop over its words, and that loop
(define-library (backend baseline proof binds)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof ways) way)
		(only (backend baseline proof zeros) zeros-loop zeros-goal current at-work)
		(only (backend baseline proof cutways) end-way x-name any-of put-slot tag split)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:))
	(export F bind-start bind-end bind-items)
	(begin
		(define F (unit "backend/baseline/proof/binds"))
		(import-unit F backend/baseline/proof/zeros:F)
		(define names (offset "blc_names"))

		# --The start: the environment and the value are names, and the list has as many words as there are names
		(define bind-start
			(list "blr_bind_start" "row-bind"
				(list at-work (list 'below 'Nn names) '(load A "wide" Nn)
					(list 'below 'Bv names) (list 'load 'A (current "b") 'Bv) '(fact (ltu Bv Nn) yes "paLT Bv Nn")
					(list 'below 'Cv names) (list 'load 'A (current "c") 'Cv) '(fact (ltu Cv Nn) yes "paLT Cv Nn") (list 'load 'A (current "e") 'Nn)
					'(fact (ltu Nn 0) no "~ paLT Nn mz") '(fact (sub Nn 0) Nn "(pAdd Nn mz = Nn /\\ (yb_bits u40 Nn /\\ yb_bits u40 Nn))") '(fact (eq Nn Nn) yes "Nn = Nn"))
				'((at A 0)) '("row-bind-saved+24") '(none) '() (zeros-goal "row-bind-zeros+80" "mz" "m")))
		(define F (apply way (cons F bind-start)))

		(define F (zeros-loop F "bind" "-zeros+80" "+98" 'Nn))

		# --The end, from the last word on: the frame has the environment in slot 0 and the value in slot 1
		(define bind-items
			(append (list (any-of x-name 1)) (append (put-slot 1 1 x-name '(lin 3 (1 Cv))) (append (put-slot 1 0 x-name '(lin 3 (1 Bv))) (append (tag (+ (expt 2 31) (+ 16 9))) (split 2))))))
		(define bind-end
			(end-way "bind" "-zeros+80" #true
				(list (list 'below 'Cv names) (list 'load 'A (current "c") 'Cv) (list 'below 'Bv names) (list 'load 'A (current "b") 'Bv))
				bind-items '() '()))
		(define F (apply way (cons F bind-end)))
	))
