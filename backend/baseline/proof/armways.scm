# The ways of the start of a 2nd arm: to `undo`, and from its end by `sink-arm` and all of `restore` on, with a comparison fused into the jump or without one
#
# Z is the open branch, whose words are the mark K, the block G with its scope X and width Y, the hole at Q and the ring R0 .. R11
(define-library (backend baseline proof armways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-go sum-text)
		(prefix (only (backend baseline proof turncalls) F) backend/baseline/proof/turncalls:))
	(export F arm-start arm-plain arm-fused arm-back arm-kind ring-names)
	(begin
		(define F (unit "backend/baseline/proof/armways"))
		(import-unit F backend/baseline/proof/turncalls:F)
		(define str string-append)
		(define arena (offset "blc_size_arena"))
		(define branch (offset "blc_size_branch"))
		(define ring (field "ring"))
		(define turns (iota 0 1 12))
		(define ring-names (map (λ (i) (string->symbol (str "R" (number->string i)))) turns))
		# the word of `rows` for `op-arm`
		(define row (+ (field "rows") (* 8 (offset "blc_op-arm"))))
		(define bits (λ (x y) (str "(yb_bits u40 " x #" /\ yb_bits u40 " y ")")))

		(define arm-start
			(list "blw_secondArm" "second-arm"
				`((base Z ,branch) (load A "open" (at Z ,branch)) (fact (sub (at Z ,branch) ,branch) (at Z 0) ,(let ((end (str "(pAdd Z " (number-text branch) ")"))) (str "pAdd Z " (number-text branch) " = " end #" /\ " (bits end "Z"))))
					(load Z 0 K) (load A "change" E))
				'((at A 0)) '() '(still) '() (ok-goal "undo" '("E" "A" "Z" "K"))))

		# --From the end of `undo`: the word Od at the hole gets the distance D to Ps, the end of the output, and is then T
		(define saved
			`((base Z ,branch) (base Q 8) (apart A 0 ,arena Z 0 ,branch) (apart A 0 ,arena Q 0 8) (apart Z 0 ,branch Q 0 8) (word K) (fact (eq K K) yes)
				(load Z 16 X) (load Z 24 Y) (load A ,row (word "sink-arm")) (load Z 32 (at Q 0)) (load Q 0 Od) (load A "pos" Ps)
				(word D) (fact (sub Ps (at Q 4)) D ,(str #"pAdd D (pAdd Q u4) = Ps /\ " (bits "Ps" "D"))) (word T) (fact (add Od D) T "cgr_sum Od D T")
				,@(zip (λ (i r) (list 'load 'Z (+ 48 (* 8 i)) r)) turns ring-names)))
		(define spans '((A "body" "last-block") (A "gen" "opens") (A "change" "changes-end") (A "open" "opens-end") (A "head" "spare") (Q 0 8)))
		(define ends
			`((load A "body" 1) (load A "gen" G) (load A "scope" X) (load A "wide" Y) (load A "change" K) (load A "open" (at Z 0)) (load A "head" 0) (load Q 0 T)
				,@(zip (λ (i r) (list 'load 'A (+ ring (* 8 i)) r)) turns ring-names)))
		(define (arm-way name items through spans ends goal)
			(list name "undo" (append saved items) '(K (at A 0) (at Z 0) K) (append '("sink-arm" "restore") through) (cons 'spans spans) ends goal))
		(define arm-plain (arm-way "blw_armPlain" '((load Z 8 G) (load Z 40 0)) '("sink-arm+34") spans ends (ok-goal "go" '("A"))))
		# the name V of the comparison is 0 in this arm: a constant of 1 bit, in the block G
		(define arm-kind (sum-text 258 '(65536 G)))
		(define arm-fused
			(arm-way "blw_armFused"
				`((below G ,(expt 2 40)) (below V 4096) (load Z 8 G) (load Z 40 (lin 1 (1 V))) (fact (eq (lin 1 (1 V)) 0) no "~ pAdd u1 V = mz")
					(fact (sub (lin 1 (1 V)) 1) V ,(str #"pAdd V u1 = pAdd u1 V /\ " (bits "(pAdd u1 V)" "V"))) (name V Nm))
				'() (append spans '((A "head-frame" "args"))) (append ends '((load A "assign-frame" (word "sink-arm+48")))) (ok-goal "assign" (list "A" "Nm" arm-kind "mz"))))
		(define arm-back (list "blw_armBack" "sink-arm+48" '((load A "body" 1)) '((at A 0)) '("sink-arm+34") '(still) '() (ok-goal "go" '("A"))))
		(define F (fold (λ (F w) (apply way (cons F w))) F (list arm-start arm-back arm-plain arm-fused)))
		(define F (apply way-go (cons F arm-back)))
))
