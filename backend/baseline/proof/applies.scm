# The ways of `row-apply`: as those of `row-frame`, and what the runtime is called with goes to `args`
(define-library (backend baseline proof applies)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof ways) way)
		(only (backend baseline proof zeros) current zeros-goal)
		(only (backend baseline proof cutways) end-way tag split)
		(only (backend baseline proof frames) both-loops counts)
		(only (backend baseline proof framing) counted-by names-of kept-words)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:))
	(export F apply-start apply-end apply-items apply-saved apply-zeros handed)
	(begin
		(define F (unit "backend/baseline/proof/applies"))
		(import-unit F backend/baseline/proof/zeros:F)
		(define names (offset "blc_names"))

		(define both-names (list (list 'below 'Bv names) (list 'load 'A (current "b") 'Bv) (list 'below 'Cv names) (list 'load 'A (current "c") 'Cv)))
		(define apply-start
			(list "blr_apply_start" "row-apply"
				(append counts (append both-names '((fact (ltu Bv Nn) yes "paLT Bv Nn") (fact (ltu Cv Nn) yes "paLT Cv Nn"))))
				'((at A 0)) '() '(none) '() (zeros-goal "row-apply-saved+33" "mz" "m")))
		(define F (apply way (cons F apply-start)))

		(define apply-saved '("-saved+33" "+74"))
		(define apply-zeros '("-zeros+101" "+123"))
		(define F (both-loops F "apply" apply-saved apply-zeros))

		# the closure, the frame of the arguments, the continuation and `rt`
		(define handed '((lin 3 (1 Bv)) 1 (lin 3 (1 Cv)) 2))
		(define jump (list "any-jump" 0 0 (offset "blc_run-apply") 0 0 0 (length handed) (list 'at 'A (field "args")) 0))
		(define apply-items (append (list jump names-of) (append (tag (list 'lin (+ (expt 2 31) 9) '(16 Vv))) (split '(lin 2 (1 Vv))))))
		(define apply-end
			(counted-by (end-way "apply" "-zeros+101" #false (append kept-words (append both-names (list (list 'apart 'A "blocks" "numbers" 'Pv 0 (* (offset "blc_size_work") (length apply-items))))))
				apply-items '((A "args" "numbers")) (zip (λ (k w) (list 'load 'A (+ (field "args") (* 8 k)) w)) (iota 0 1 (length handed)) handed))))
		(define F (apply way (cons F apply-end)))
	))
