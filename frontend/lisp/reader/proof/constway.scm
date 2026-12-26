# The ways of `constant` for a record without words: I is the op, B, H and V its words, D the place, S the slot and C the count before it
(define-library (frontend lisp reader proof constway)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) leads-goal ok-goal)
		(only (backend baseline proof ways) way)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:))
	(export F const-way beyond-way room-way most)
	(begin
		(define F (unit "frontend/lisp/reader/proof/constway"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(define most 2000000)
		(define str string-append)

		(define given `((in "lrw_ready" "reader") (below C ,(+ most 1)) (word I) (word B) (word H) (word V) (load A "reader_count" C)))
		(define args '((at A 0) I 0 B H V))
		(define fits `(fact (ltu ,most (lin 1 (1 C))) no ,(str "~ paLT " (number-text most) " (pAdd u1 C)")))
		(define const-way
			(list "lrw_const" "constant"
				(append given
					`((below S ,(+ most 1)) (word E) (base D 64) (apart A 0 "reader_primitives" D 0 64) (apart A "reader_const-frame" "reader_slot-frame" D 0 64)
						(load A "reader_const" (at D 0)) (load A "reader_const-end" E) (load A "reader_slots" S) (load A "reader_const-frame" W) ,fits
						(fact (ltu E (at D 64)) no "~ paLT E (pAdd D u40)")))
				args '("constant-no-words+31")
				'(spans (A "reader_count" "reader_made") (A "reader_const" "reader_consts") (A "reader_slots" "reader_blocks") (D 0 64))
				'((load D 0 I) (load D 8 0) (load D 16 0) (load D 24 0) (load D 32 B) (load D 40 S) (load D 48 H) (load D 56 V)
					(load A "reader_count" (lin 1 (1 C))) (load A "reader_const" (at D 64)) (load A "reader_slots" (lin 1 (1 S))))
				(leads-goal '("A" "S"))))
		(define F (apply way (cons F const-way)))
		(define (refused n) (ok-goal "unreadable" (list "A" (number-text n))))
		(define beyond-way
			(list "lrw_beyond" "constant" (append given `((fact (ltu ,most (lin 1 (1 C))) yes ,(str "paLT " (number-text most) " (pAdd u1 C)")))) args '() '(span A "reader_count" "reader_made") '() (refused 40)))
		(define F (apply way (cons F beyond-way)))
		# D is any place here, as the records may end next to it
		(define room-way
			(list "lrw_noRoom" "constant" (append given `((word E) (word T) (base D 0) (load A "reader_const" (at D 0)) (load A "reader_const-end" E) ,fits (fact (add (at D 0) 64) T "cgr_sum D u40 T") (fact (add T 0) T "cgr_sum T mz T")
				(fact (ltu E T) yes "paLT E T"))) args '() '(span A "reader_count" "reader_made") '() (refused 41)))
		(define F (apply way (cons F room-way)))
))
