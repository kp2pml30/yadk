# The bodies and the blocks of rank 0 that items are, without their code: the same table of rules as in `bodies`, with the terms of the bottom machine
(define-library (backend baseline proof bottoms)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend baseline proof terms) V)
		(only (backend baseline proof bodies) is zero node sets shown-by)
		(prefix (only (backend baseline proof bodies) F) backend/baseline/proof/bodies:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/bottoms"))
		(import-unit F backend/baseline/proof/bodies:F)
		(define F (congr-lemmas F '((blt_end 4 #t) (blt_branch 2 #t) (blt_starts 2 #t) (blt_params 4 #t))))
		# as in `bodies`, but in the place of what is known of the names of rank 2 a member has a pair: the widths of the names, and what is known of all of them
		(define (is-set q dh r x) `(xSetP (xSetP ,q (xSetP ,dh ,r)) (xSetP ,x ,V)))
		(define both `(xSetP ,V ,V))
		(define item "(pr (blt_with f e x) r)")
		(define item-set `(xSetP ,(pS V V V) ,V))
		(define test "(pr (blt_with f mz mz) r)")
		(define test-set `(xSetP ,(pS V zero zero) ,V))
		(define bottom-rules
			(list
				(list "End" '(h f e x r t k) '() "blt_end f e x t" (is "mz" "(pr k h)" item "(pr t mz)" "r") (is-set zero both item-set `(xSetP ,V ,zero)))
				(list "Let" '(h f e x r t g n o j k c) (list (is "mz" "(pr (yb_set k (natv n) c) h)" "r" "(pr t g)" "j")) "blt_let k f n o c"
					(is "mz" "(pr k h)" item "(pr (sx_bLet n o t) g)" "j") (is-set zero both item-set `(xSetP ,(node 'sx_bLet_set 3) ,V)))
				(list "Do" '(h f e x r t g o j k) (list (is "mz" "(pr k h)" "r" "(pr t g)" "j")) "blt_do f o"
					(is "mz" "(pr k h)" item "(pr (sx_bDo o t) g)" "j") (is-set zero both item-set `(xSetP ,(node 'sx_bDo_set 2) ,V)))
				# a branch has no words, as it may be one with the comparison in front of it
				(list "Branch" '(h f r t g n j u q m k) (list (is "mz" "(pr k h)" "r" "(pr t g)" "j") (is "u2" "(pr k h)" "j" "(pr u q)" "m")) "blt_branch f n"
					(is "mz" "(pr k h)" test "(pr (sx_bBranch n t u) (blm_and g q))" "m") (is-set zero both test-set `(xSetP ,(node 'sx_bBranch_set 3) ,(sets V V))))
				(list "Arm" '(h r j u q m v k) (list (is "u1" "(pr k h)" "r" "q" "j") (is "mz" "(pr k h)" "j" "(pr u v)" "m")) "T."
					(is "u2" "(pr k h)" "r" "(pr u (blm_and q v))" "m") (is-set (num 2) both V `(xSetP ,V ,(sets V V))))
				(list "Lift" '(h f x r j q k c u) (list (is "q" "(pr u k)" "c" "x" "j")) #"(pr (pr h (pr f r)) (pr k c) e. Rr /\ (q = u1 <-> blt_opens f))"
					(is "q" "(pr u h)" "(pr f r)" "x" "j") (is-set V both `(xSetP ,V ,V) V))
				(list "None" '(h r k) '() "T." (is "u1" "(pr k h)" "r" "mz" "r") (is-set (num 1) both V zero))
				# the widths C at the start of a block are those of its parameters, which have the types K
				(list "Block" '(h f e x r t g n o j u m v k c) (list (is "mz" "(pr c v)" "r" "(pr t g)" "j") (is "u1" "(pr u h)" "j" "m" "n"))
					#"((blt_starts f o /\ blt_params k e x c) /\ pr (pr h (blt_with f e x)) v e. En)"
					(is "u1" "(pr u h)" item "(blm_and (blz_block o k t) (blm_and g m))" "n") (is-set (num 1) both item-set (sets `(blz_oneSet ,V ,V ,V) V V)))))
		(define F (shown-by F "blu" bottom-rules))
	))
