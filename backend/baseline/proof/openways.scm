# The ways of `first-arm`: to `save`, 1 turn of it for the entry of the ring with the number I, and from its end on, with a comparison fused into the jump or without one
#
# Z is the new open branch, whose words are the mark K, the block G with its scope X and width Y, the hole behind the 2 octets of the jump, and Fu
(define-library (backend baseline proof openways)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way way-go sum-text)
		(prefix (only (backend baseline proof turncalls) F) backend/baseline/proof/turncalls:))
	(export F open-start open-here open-round open-plain open-fused open-back open-kind)
	(begin
		(define F (unit "backend/baseline/proof/openways"))
		(import-unit F backend/baseline/proof/turncalls:F)
		(define str string-append)
		(define arena (offset "blc_size_arena"))
		(define branch (offset "blc_size_branch"))
		(define ring-at (offset "blf_branch_ring"))
		(define twelve (number-text 12))
		(define bits (λ (x y) (str "(yb_bits u40 " x #" /\ yb_bits u40 " y ")")))

		(define jump-text (str "(blo_four " (number-text 15) " Jc mz mz)"))
		(theorem F blw_jumpText ((Jc class)) (str "pNat Jc -> " (sum-text 15 '(256 Jc)) " = " jump-text) (proof (by lia)))
		(define open-start
			(list "blw_openStart" "first-arm"
				`((below Jc 256) (word Fu) (base Z ,branch) (load A "open" (at Z 0)) (load A "opens-end" Oe)
					(fact (ltu Oe (at Z ,branch)) no ,(str "~ paLT Oe (pAdd Z " (number-text branch) ")")) (load A "change" K) (load A "gen" G) (load A "scope" X) (load A "wide" Y)
					(here 16) (apart A 0 ,arena Z 0 ,branch) (apart Z 0 ,branch O 0 16))
				'((at A 0) Jc Fu) '() `(out 16 (Z 0 ,branch) (A "open" "opens-end"))
				`((low 0 2 ,jump-text blw_jumpText (Jc)) (load A "pos" (at O 2)) (load A "open" (at Z ,branch)) (load Z 0 K) (load Z 8 G) (load Z 16 X) (load Z 24 Y)
					(load Z 32 (at O 2)) (load Z 40 Fu))
				(ok-goal "save" '("mz" "A" "Fu" "Z"))))

		# --A turn: the entry J of the ring, at Qr, goes to the place I of the branch, at Qz
		(define (turn-way name round? items)
			(list name "save"
				`((below I 12) (fact (ltu I 12) yes ,(str "paLT I " twelve)) (below H 12) (below J 12) (word Fu) (base Z ,branch) (load A "head" H) ,@items
					(base Qz 8) (fact (add (at Z ,ring-at) (lin 0 (8 I))) (at Qz 0) ,(str "cgr_sum (pAdd Z " (number-text ring-at) ") (pAdd mz (pMul u8 I)) Qz"))
					(base Qr 8) (fact (add (at A ,(field "ring")) (lin 0 (8 J))) (at Qr 0) "cgr_sum (pAdd A blf_ring) (pAdd mz (pMul u8 J)) Qr") (load Qr 0 Ro))
				'(I (at A 0) Fu (at Z 0)) '("first-arm+72") '(span Qz 0 8) '((load Qz 0 Ro)) (ok-goal "save" '("(pAdd u1 I)" "A" "Fu" "Z"))))
		(define open-here (turn-way "blw_openHere" #false `((fact (add H I) J "cgr_sum H I J") (fact (ltu J 12) yes ,(str "paLT J " twelve)))))
		(define open-round
			(turn-way "blw_openRound" #true
				`((below T 24) (fact (add H I) T "cgr_sum H I T") (fact (ltu T 12) no ,(str "~ paLT T " twelve))
					(fact (sub T 12) J ,(str "pAdd J " twelve #" = T /\ " (bits "T" "J"))))))

		# --Behind the 12 turns: 4 octets of 0 at the hole
		(define (end-way name fused items through ends goal)
			(list name "save" (append '((here 16) (word Z)) items) `(12 (at A 0) ,fused Z) through
				(if (null? ends) '(out 16) '(out 16 (A "head-frame" "args"))) (append '((low 0 8 "mz" #false ()) (load A "pos" (at O 4))) ends) goal))
		(define open-plain (end-way "blw_openPlain" 0 '() '("first-arm+90") '() (ok-goal "next" '("A"))))
		# the name V of the comparison is 1 in this arm: a constant of 1 bit, in the block G
		(define open-kind (sum-text 258 '(65536 G)))
		(define open-fused
			(end-way "blw_openFused" '(lin 1 (1 V))
				`((below G ,(expt 2 40)) (below V 4096) (load A "gen" G) (fact (eq (lin 1 (1 V)) 0) no "~ pAdd u1 V = mz")
					(fact (sub (lin 1 (1 V)) 1) V ,(str #"pAdd V u1 = pAdd u1 V /\ " (bits "(pAdd u1 V)" "V"))) (name V Nm))
				'() '((load A "assign-frame" (word "first-arm+103"))) (ok-goal "assign" (list "A" "Nm" open-kind "u1"))))
		(define open-back (list "blw_openBack" "first-arm+103" '((load A "pos" Ps)) '((at A 0)) '("first-arm+90") '(still) '() (ok-goal "next" '("A"))))
		(define F (fold (λ (F w) (apply way (cons F w))) F (list open-start open-here open-round open-plain open-fused)))
))
