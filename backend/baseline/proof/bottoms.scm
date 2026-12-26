# The bodies and the blocks of rank 0 that items are, without their code: the same table of rules as in `bodies`, with the terms of the bottom machine
(define-library (backend baseline proof bottoms)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend baseline proof terms) V)
		(only (backend baseline proof bodies) is is-set item item-set zero node sets rules shown-by)
		(prefix (only (backend baseline proof bodies) F) backend/baseline/proof/bodies:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/bottoms"))
		(import-unit F backend/baseline/proof/bodies:F)
		(define F (congr-lemmas F '((blt_end 4 #t) (blt_branch 2 #t) (blt_starts 2 #t) (blt_params 4 #t))))
		(define (as-objects name) (assoc name rules))
		# in `blt_let` the widths are K, and that of the result is C: any will do
		(define bottom-rules
			(list
				(list "End" '(h f e x r t) '() "blt_end f e x t" (is "mz" "h" item "(pr t mz)" "r") (is-set zero item-set `(xSetP ,V ,zero)))
				(list "Let" '(h f e x r t g n o j k c) (list (is "mz" "h" "r" "(pr t g)" "j")) "blt_let k f n o c"
					(is "mz" "h" item "(pr (sx_bLet n o t) g)" "j") (is-set zero item-set `(xSetP ,(node 'sx_bLet_set 3) ,V)))
				(list "Do" '(h f e x r t g o j) (list (is "mz" "h" "r" "(pr t g)" "j")) "blt_do f o"
					(is "mz" "h" item "(pr (sx_bDo o t) g)" "j") (is-set zero item-set `(xSetP ,(node 'sx_bDo_set 2) ,V)))
				(list "Branch" '(h f e x r t g n j u q m) (list (is "mz" "h" "r" "(pr t g)" "j") (is "u2" "h" "j" "(pr u q)" "m")) "blt_branch f n"
					(is "mz" "h" item "(pr (sx_bBranch n t u) (blm_and g q))" "m") (is-set zero item-set `(xSetP ,(node 'sx_bBranch_set 3) ,(sets V V))))
				(as-objects "Arm") (as-objects "Lift") (as-objects "None")
				(list "Block" '(h f e x r t g n o j m v k) (list (is "mz" "v" "r" "(pr t g)" "j") (is "u1" "h" "j" "m" "n"))
					#"((blt_starts f o /\ E. l blt_params k e x l) /\ pr (pr h (blt_with f e x)) v e. En)"
					(is "u1" "h" item "(blm_and (blz_block o k t) (blm_and g m))" "n") (is-set (num 1) item-set (sets `(blz_oneSet ,V ,V ,V) V V)))))
		(define F (shown-by F "blu" bottom-rules))
	))
