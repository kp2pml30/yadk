# The ways of a row whose list starts with names, before words of 0: 1 loop over each, and what is in between. Those of `row-frame`
(define-library (backend baseline proof frames)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof ways) way way-steps)
		(only (backend baseline proof zeros) zeros-goal current at-work)
		(prefix (only (backend baseline proof zeros) F) backend/baseline/proof/zeros:))
	(export F both-loops loop-ways frame-start many most counts)
	(begin
		(define F (unit "backend/baseline/proof/frames"))
		(import-unit F backend/baseline/proof/zeros:F)
		(define str string-append)
		(define names (offset "blc_names"))
		# a frame keeps fewer names, and any list has fewer words
		(define many (expt 2 27))
		(define most (expt 2 48))

		# the words are the `Vv` names and 1 of 0 for each name there is
		(define counts
			(list at-work (list 'below 'Nn names) '(load A "wide" Nn) (list 'below 'Vv many) (list 'load 'A (current "v") 'Vv) (list 'below 'En most) (list 'load 'A (current "e") 'En)
				(list 'fact (list 'ltu 'Vv many) 'yes (str "paLT Vv " (number-text many))) '(fact (ltu En Vv) no "~ paLT En Vv")
				'(fact (sub En Vv) Nn "(pAdd Nn Vv = En /\\ (yb_bits u40 En /\\ yb_bits u40 Nn))") '(fact (eq Nn Nn) yes "Nn = Nn")))
		(define frame-start (list "blr_frame_start" "row-frame" counts '((at A 0)) '() '(none) '() (zeros-goal "row-frame-saved+13" "mz" "m")))

		# --1 turn of a loop over the words up to COUNT, below LIMIT. The word I lies at Qv and is WORD, and TOLD is what the row asks of it
		(define (turn name block next count limit word told)
			(list name block
				(append (list at-work (list 'below 'Iv most) (list 'below 'Jv most) (list 'below 'Nn names) (list 'below count limit) (list 'load 'A (current (if (eq? count 'Vv) "v" "e")) count)
						(list 'load 'A (current "front") 0) (list 'load 'A (current "list") 'Lk) (list 'load 'A (current "shift") 0))
					told
					(list '(base Qv 8) (list 'load 'Qv 0 word) (list 'fact (list 'ltu 'Iv count) 'yes (str "paLT Iv " (symbol->string count))) '(fact (ltu Iv 0) no "~ paLT Iv mz")
						'(fact (sub Iv 0) Iv "(pAdd Iv mz = Iv /\\ (yb_bits u40 Iv /\\ yb_bits u40 Iv))")
						'(fact (add Lk (lin 0 (8 Iv))) (at Qv 0) "cgr_sum Lk (pAdd mz (pMul u8 Iv)) Qv") '(fact (add Iv 1) Jv "cgr_sum Iv u1 Jv")))
				'(Iv (at A 0) Nn) (list next) '(none) '() (zeros-goal block "Jv" "m")))
		# SAVED ZEROS are the blocks of the 2 loops, each (LOOP NEXT). The ways: a turn of the first, from there to the second, and a turn of that
		(define (loop-ways row saved zeros)
			(let ((block (λ (at) (str "row-" row at))) (name (λ (s) (str "blr_" row s))))
				(list
					(turn (name "_saved") (block (car saved)) (block (cadr saved)) 'Vv many 'Wv (list (list 'below 'Wv names) '(fact (ltu Wv Nn) yes "paLT Wv Nn")))
					(list (name "_between") (block (car saved)) (list at-work (list 'below 'Nn names) (list 'below 'Vv many) (list 'load 'A (current "v") 'Vv) '(fact (ltu Vv Vv) no "~ paLT Vv Vv"))
						'(Vv (at A 0) Nn) '() '(none) '() (zeros-goal (block (car zeros)) "Vv" "m"))
					(turn (name "_zeros") (block (car zeros)) (block (cadr zeros)) 'En most 0 '()))))
		(define (both-loops F row saved zeros) (fold (λ (F w) (apply way (cons F w))) F (loop-ways row saved zeros)))

		(define F (apply way (cons F frame-start)))
		(define F (both-loops F "frame" '("-saved+13" "+54") '("-zeros+81" "+103")))
	))
