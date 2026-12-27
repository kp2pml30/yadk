# The ways of the rows that give a new name from no other: `row-const`, `row-empty` and `row-addr`
(define-library (backend baseline proof newfew)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof ways) way way-steps)
		(only (backend baseline proof objects) nothing lifted closed)
		(only (backend baseline proof names) asks asks-way new-name any-word one plain row-of load-field up closed-as a)
		(prefix (only (backend baseline proof names) F) backend/baseline/proof/names:))
	(export F rows addr-behind)
	(begin
		(define F (unit "backend/baseline/proof/newfew"))
		(import-unit F backend/baseline/proof/names:F)
		(define str string-append)

		(define made
			(lets
				((F rows (plain F '() 'blr_liftConst '(Fo Fn Ax Fb Fc Fd Fv) (list new-name (any-word 'Fv)) "row-const" "row-const+65" 2 'Fv
						(list (closed-as "blc_op_const" (offset "blc_op-const")) 'Fn (lifted 'Ax) nothing nothing nothing 'Fv)
						(list (load-field "v" 'Fv)) (append a (list (load-field "n" 'Fn) (load-field "v" 'Fv))) (list (offset "blc_op-const") 'Fn 0 (up 'Ax) 0 0 0 'Fv)))
					(F rows (plain F rows 'blr_liftEmpty '(Fo Fn Ax Fb Fc Fd Fv) (list new-name) "row-empty" "row-empty+55" 1 0
						(list (closed-as "blc_op_const" (offset "blc_op-const")) (closed 64) (lifted 'Ax) nothing nothing nothing nothing)
						'() a (list (offset "blc_op-const") 64 0 (up 'Ax) 0 0 0 0))))
				(cons F rows)))
		(define rows (cdr made))

		# `row-addr` also looks at how many blocks there are
		(define under-count (list #"(mem_raw_loadRel M (pAdd A blf_block_count) u8 Tk /\ paLT Bx Tk)"
			(λ (p at) (list (cons '(load A "block-count") (fst p)) (cons '(fact (ltu Bx Tk)) (snd p)))) #false))
		(define most-block (- (expt 2 64) 1))
		(define next-block
			(let ((given (cons (str #"(pNat Bx /\ paLT Bx " (number-text most-block) ")") (λ (p op) (list (cons (list 'below 'Bx most-block) p))))))
				(list (car given) (λ (p at) '()) (cons given (λ (p) p)))))
		(define addr-head '(Fo Fn Ax Bx Fc Fd Fv))
		(define addr-pushed (list (closed-as "blc_op_addr" (offset "blc_op-addr")) nothing (lifted 'Ax) (cons "(pAdd u1 Bx)" 'blm_addSet) nothing nothing nothing))
		(define addr-way (asks-way "blr_liftAddr_ask" "row-addr" '() (list (load-field "b" 'Bx) '(load A "block-count" Tk) '(fact (ltu Bx Tk) yes "paLT Bx Tk")) 0 0 "row-addr+68" '()))
		(define F (asks (apply way (cons (car made) addr-way)) 'blr_liftAddr_asks addr-way addr-head (list new-name under-count) 0 0 "row-addr+68" '() '(Tk)))
		(define addr-made
			(lets ((F steps (one F 'blr_liftAddr addr-head (list new-name next-block) "row-addr" "row-addr+68" 0 0 addr-pushed
					(append a (list (load-field "b" 'Bx) (list 'below 'Bx most-block))) (list (offset "blc_op-addr") 0 0 (up 'Ax) '(lin 1 (1 Bx)) 0 0 0))))
				(cons F steps)))
		(define F (car addr-made))
		(define addr-behind (row-of 'blr_liftAddr addr-head '() "row-addr" "row-addr+68" 0 0 addr-pushed (apply way-steps addr-way) (cdr addr-made)))
	))
