# The ways of `octets-slot`: F octets at X go to Q, the list of E words of the constant at D in the slot S; H says where they come from. I of them are there, and W is where it goes on
(define-library (frontend lisp reader proof octetways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) leads-goal ok-goal)
		(only (backend baseline proof ways) way)
		(only (frontend lisp reader proof constway) most)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:)
		(prefix (only (backend baseline proof octetput) F) backend/baseline/proof/octetput:))
	(export F start-way const-way many-way room-way zero-way zeroed-way back-way text-way node-way copied-way)
	(begin
		(define F (unit "frontend/lisp/reader/proof/octetways"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(import-unit F backend/baseline/proof/octetput:F)
		(define str string-append)
		(define ready '(in "lrw_ready" "reader"))
		(define size (expt 2 29))
		(define const-frame '(A "reader_const-frame" "reader_slot-frame"))

		(define start-way
			(list "lrw_octetsStart" "octets-slot"
				`(,ready (below F ,size) (below J ,size) (word X) (word H) (fact (shr 3 F) J "cgr_shr u8 F J"))
				'((at A 0) F X H) '() (cons 'span const-frame)
				'((load A "reader_const-frame" (word "octets-slot+33")) (load A 3768 F) (load A 3776 X) (load A 3784 H) (load A 3792 (lin 1 (1 J))))
				(ok-goal "constant" (list "A" (number-text 88) "(pAdd u1 J)" "mz" "mz" "F"))))
		(define F (apply way (cons F start-way)))

		# -- `constant` with a list of E words, up to the first of them
		(define counted `(,ready (below C ,(+ most 1)) (below E ,size) (word V) (load A "reader_count" C)))
		(define too-many (str "paLT " (number-text most) " (pAdd u1 (pAdd C E))"))
		(define counts (append counted `((fact (ltu ,most (lin 1 (1 C) (1 E))) no ,(str "~ " too-many)))))
		(define ends
			`((word Z) (base T 0) (load A "reader_const" (at D 0)) (load A "reader_const-end" Z) (fact (add (at D 64) (lin 0 (8 E))) (at T 0) "cgr_sum (pAdd D u40) (pAdd mz (pMul u8 E)) T")))
		(define args '((at A 0) 88 E 0 0 V))
		(define const-way
			(list "lrw_octetsConst" "constant"
				(append counts `((below S ,(+ most 1)) (base D 64) (apart A 0 "reader_primitives" D 0 64) (apart A "reader_const-frame" "reader_slot-frame" D 0 64)) ends
					'((load A "reader_slots" S) (fact (ltu Z (at T 0)) no "~ paLT Z T")))
				args '()
				'(spans (A "reader_count" "reader_made") (A "reader_const" "reader_consts") (A "reader_slots" "reader_blocks") (D 0 64))
				'((load D 0 88) (load D 8 0) (load D 16 E) (load D 24 0) (load D 32 0) (load D 40 S) (load D 48 0) (load D 56 V)
					(load A "reader_count" (lin 1 (1 C) (1 E))) (load A "reader_const" (at T 0)) (load A "reader_slots" (lin 1 (1 S))))
				(ok-goal "constant-no-words+31" '("mz" "A" "E" "D" "S"))))
		(define F (apply way (cons F const-way)))
		(define (refused n) (ok-goal "unreadable" (list "A" (number-text n))))
		(define many-way
			(list "lrw_octetsMany" "constant" (append counted `((base D 0) (fact (ltu ,most (lin 1 (1 C) (1 E))) yes ,too-many))) args '() '(span A "reader_count" "reader_made") '() (refused 40)))
		(define F (apply way (cons F many-way)))
		# D is any place here, as the records may end next to it
		(define room-way
			(list "lrw_octetsRoom" "constant"
				(append counts '((word Z) (word T) (word O) (base D 0) (load A "reader_const" (at D 0)) (load A "reader_const-end" Z) (fact (add (at D 0) 64) O "cgr_sum D u40 O")
					(fact (add O (lin 0 (8 E))) T "cgr_sum O (pAdd mz (pMul u8 E)) T") (fact (ltu Z T) yes "paLT Z T"))) args '() '(span A "reader_count" "reader_made") '() (refused 41)))
		(define F (apply way (cons F room-way)))
		(define zeros `(,ready (below I ,size) (below E ,size) (word S)))
		(define zero-way
			(list "lrw_octetsZero" "constant-no-words+31"
				(append zeros '((base D 64) (base Z 8) (fact (ltu I E) yes "paLT I E") (fact (add (at D 64) (lin 0 (8 I))) (at Z 0) "cgr_sum (pAdd D u40) (pAdd mz (pMul u8 I)) Z")))
				'(I (at A 0) E (at D 0) S) '() '(span Z 0 8) '((load Z 0 0)) (ok-goal "constant-no-words+31" '("(pAdd u1 I)" "A" "E" "D" "S"))))
		(define F (apply way (cons F zero-way)))
		(define zeroed-way
			(list "lrw_octetsZeroed" "constant-no-words+31" (append zeros '((word D) (fact (ltu I E) no "~ paLT I E") (load A "reader_const-frame" W)))
				'(I (at A 0) E D S) '() '(none) '() (leads-goal '("A" "S"))))
		(define F (apply way (cons F zeroed-way)))

		# -- The octets
		(define back-way
			(list "lrw_octetsBack" "octets-slot+33"
				`(,ready (below E ,size) (word S) (word F) (word X) (word H) (base T 0) (base Q 0) (load A 3768 F) (load A 3776 X) (load A 3784 H) (load A 3792 E) (load A "reader_const" (at T 0))
					(fact (sub (at T 0) (lin 0 (8 E))) (at Q 0) #"(pAdd Q (pAdd mz (pMul u8 E)) = T /\ (yb_bits u40 T /\ yb_bits u40 Q))"))
				'((at A 0) S) '() '(none) '() (ok-goal "copy-octets" '("mz" "X" "F" "H" "A" "S" "Q"))))
		(define F (apply way (cons F back-way)))
		(define copies
			`(,ready (below I ,size) (word F) (word S) (base Q 0) (base O 1) (below C 256) (fact (ltu I F) yes "paLT I F") (fact (add (at Q 0) I) (at O 0) "cgr_sum Q I O")))
		(define to '(span O 0 1))
		(define (next x h) (ok-goal "copy-octets" (list "(pAdd u1 I)" x "F" h "A" "S" "Q")))
		(define turn '("octets-slot+22" "octets-slot+17"))
		(define text-way
			(list "lrw_octetsText" "copy-octets" (append copies '((base X 1) (octet X 0 C))) '(I (at X 0) F 0(at A 0) S (at Q 0)) turn to '((octet O 0 C)) (next "(pAdd X u1)" "mz")))
		(define F (apply way (cons F text-way)))
		# X is a node with the number C
		(define node-way
			(list "lrw_octetsNode" "copy-octets" (append copies '((base X 32) (word Y) (load X 8 (lin 0 (2 C))) (load X 16 Y) (apart X 0 32 O 0 1))) '(I (at X 0) F 1(at A 0) S (at Q 0)) turn to
				'((octet O 0 C)) (next "Y" "u1")))
		(define F (apply way (cons F node-way)))
		(define copied-way
			(list "lrw_octetsCopied" "copy-octets" `(,ready (word I) (word F) (word S) (word X) (word H) (word Q) (fact (ltu I F) no "~ paLT I F") (load A "reader_octets-frame" W))
				'(I X F H (at A 0) S Q) '() '(none) '() (leads-goal '("A" "S"))))
		(define F (apply way (cons F copied-way)))
))
