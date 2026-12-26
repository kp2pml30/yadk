# The ways of `row-lambda` before and behind the loop over its words, and that loop
(define-library (backend baseline proof lambdas)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof ways) way)
		(only (backend baseline proof zeros) zeros-loop zeros-goal current at-work)
		(only (backend baseline proof cutways) end-way x-name put-slot put-code tag split)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:))
	(export F lambda-start lambda-end lambda-items slots)
	(begin
		(define F (unit "backend/baseline/proof/lambdas"))
		(import-unit F backend/baseline/proof/zeros:F)
		(define str string-append)
		(define names (offset "blc_names"))
		(define small (expt 2 28))
		# a frame has fewer
		(define slots (expt 2 40))

		# --The start: the frame is the last name, and it is the turn of this slot
		(define lambda-start
			(list "blr_lambda_start" "row-lambda"
				(list at-work (list 'below 'Nn names) '(load A "wide" Nn) (list 'below 'Cv names) (list 'load 'A (current "c") 'Cv) '(fact (sub Nn 1) Cv "(pAdd Cv u1 = Nn /\\ (yb_bits u40 Nn /\\ yb_bits u40 Cv))")
					'(fact (eq Cv Cv) yes "Cv = Cv") (list 'below 'Dn slots) (list 'load 'A (current "d") 'Dn) '(load A "lambda" Dn) '(fact (eq Dn Dn) yes "Dn = Dn")
					(list 'below 'Vv small) (list 'load 'A (current "v") 'Vv) (list 'load 'A (current "e") 'Nn) (list 'fact (list 'ltu 'Vv small) 'yes (str "paLT Vv " (number-text small)))
					'(fact (ltu Nn 0) no "~ paLT Nn mz") '(fact (sub Nn 0) Nn "(pAdd Nn mz = Nn /\\ (yb_bits u40 Nn /\\ yb_bits u40 Nn))") '(fact (eq Nn Nn) yes "Nn = Nn"))
				'((at A 0)) '("row-lambda-saved+31") '(none) '() (zeros-goal "row-lambda-zeros+86" "mz" "m")))
		(define F (apply way (cons F lambda-start)))

		(define F (zeros-loop F "lambda" "-zeros+86" "+103" 'Nn))

		# --The end, from the last word on
		(define frame '(lin 3 (1 Cv)))
		(define lambda-items (append (put-slot frame 'Dn x-name 1) (append (put-slot 1 1 x-name frame) (append (put-code 'Bv) (append (tag '(lin 2147483651 (16 Vv))) (split 2))))))
		(define lambda-end
			(end-way "lambda" "-zeros+86" #false
				(list (list 'below 'Vv small) (list 'load 'A (current "v") 'Vv) (list 'below 'Cv names) (list 'load 'A (current "c") 'Cv) (list 'load 'A (current "b") 'Bv)
					(list 'below 'Dn slots) (list 'load 'A (current "d") 'Dn) '(load A "lambda-end" Le))
				lambda-items '((A "lambda" "lambda-end")) '((load A "lambda" (lin 1 (1 Dn))) (load A "lambda-end" Le))))
		(define F (apply way (cons F lambda-end)))
	))
