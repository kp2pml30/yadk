# The pairs of the rows of rank 2 that split a block off with names have their lifts with `blp_lo`: `closure`, `group`, `lambda`, `frame`, `apply` and `bind`
(define-library (backend baseline proof liftcuts)
	(import (owl toplevel)
		(core file)
		(only (frontend sx text terms) open)
		(backend object proof tac)
		(only (backend baseline proof made) on)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof liftlo) lo-lift cnd base work was plain counted no-an counted-label names-next)
		(prefix (only (backend baseline proof liftlo) F) backend/baseline/proof/liftlo:)
		(prefix (only (backend baseline proof lispsplits) F) backend/baseline/proof/lispsplits:)
		(prefix (only (backend baseline proof lispkeeps) F) backend/baseline/proof/lispkeeps:)
		(prefix (only (backend baseline proof splitrows) F) backend/baseline/proof/splitrows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/liftcuts"))
		(import-unit F backend/baseline/proof/liftlo:F)
		(import-unit F backend/baseline/proof/lispsplits:F)
		(import-unit F backend/baseline/proof/lispkeeps:F)
		(import-unit F backend/baseline/proof/splitrows:F)
		(define same '(La1i mEqId))
		(define V 'xSetS)
		(define free 'blm_addSet)
		(define split (list (cons 'Xt V) (cons 'Bc free) (cons 'Lv V)))
		(define any-type (num (offset "blc_any-type")))

		# The condition of the case has N parts, the last ones the label and the names of the new block: 1 more than before where MORE?. WORDS is `filled` where the item has a
		# word for each name, all 0, and `saved` where it has those that the row keeps, too. KEPT? says that the item has no name of its own, OWN is for the names of its lift
		# and that of `Lo`, and GIVEN proves what the row asks of the item itself
		(define (cut F name lift op-name n words kept? more? from-lo given)
			(let* ((c (cnd n)) (filled? (eq? words 'filled)) (lambda? (equal? name "Lambda")) (choices (if lambda? '(end lambdas) '(end))) (C (length choices))
					(fs (if kept? plain (counted (if filled? (c 0 1 'anl) (c 0 1))))) (e (if filled? (list "n" V (c 0 1 'anr 'anl)) (list "E" 'hE same)))
					(label (- n 2)) (entry (- n 1)) (D (+ C 1)) (yn (on 'anr 'anr 'anr 'anr 'anl))
					(nx (if more? free V)) (tx (if more? `(blz_typedSet ,V ,free ,any-type) V)) (saved (if filled? '() (list V)))
					(sets (append (map cadr fs) (append (list (cadr e) 'hX V V) (append saved (append (list V) (if lambda? (list V) '()))))))
					(ends `(iand ,(counted-label op-name fs e (+ D 1) (work C (+ D 1)) (c (+ D 1) label)) ,(was C (+ D 1) 0)))
					(room (base (+ D 1) 'anl))
					(cut-off (open (if more? `(Lsyl (!! bpl_entryMore s1) (iand ,(c D entry) ,(c D 0 'anr 'anl))) `(Lsyl (!! bpl_entryAll s1) ,(c D entry))) (list '(s1)
						`(Lsyl (,from-lo hM ,free hUn hIs ,nx ,tx ,V ,@sets)
							(iand (iand (iand ,(if lambda? `(iand ,room ,(was C (+ D 1) 1)) room)
								(iand (iand (Lsyl ,(if more? 'bpl_roomNext 'bpl_roomHere) ,(c (+ D 1) 0 'anr)) ,(c (+ D 1) label 'anl)) ,ends)) anr) ,(work C (+ D 1))))))))
				(lo-lift F name lift '() op-name "(blr_lispGrows A)" fs e (append (if kept? (list (cons 'Nn V)) no-an) (append (if filled? '() (list (cons 'Kp V))) split)) choices
					(if more? (names-next yn (c 0 0 'anr 'anl)) yn)
					`(iand ,(c C 0 'anl) (iand ,(given (λ (i . steps) (apply c (cons C (cons i steps)))))
						(iand ,(if filled? (c C 1 'anr 'anr) (c C (- n 3)))
							(exp ,(if lambda? `(iand (iand (Lsyl (blp_lambdaTurn hM hUn hIs ,@(map cadr fs) ,(cadr e) hX) ,(work C D)) ,(was C D 1)) ,cut-off) cut-off))))))))
		(define F (cut F "Closure" 'bpl_liftClosure "op-closure" 6 'filled #false #true 'blp_closureSplits (λ (c) `(iand (iand ,(c 2) ,(c 0 'anr)) ,(c 3)))))
		(define F (cut F "Group" 'bpl_liftGroup "op-group" 6 'filled #false #true 'blp_groupSplits (λ (c) `(iand (iand ,(c 2) ,(c 0 'anr)) ,(c 3)))))
		(define F
			(cut F "Lambda" 'bpl_liftLambda "op-lambda" 7 'filled #true #false 'blp_lambdaSplits
				(λ (c) `(iand (iand (iand (iand ,(c 2) ,(c 0 'anr)) ,(c 4)) ,(c 3)) ,(c 1 'anl)))))
		(define F
			(cut F "Frame" 'bpl_liftFrame "op-frame" 7 'saved #false #true 'blp_frameSplits (λ (c) `(iand (iand (iand ,(c 2) ,(c 0 'anr)) ,(c 3 'anl)) ,(c 3 'anr)))))
		(define F
			(cut F "Apply" 'bpl_liftApply "op-apply" 8 'saved #true #false 'blp_applySplits
				(λ (c) `(iand (iand (iand (iand (iand ,(c 1) ,(c 2)) ,(c 3)) ,(c 0 'anr)) ,(c 4 'anl)) ,(c 4 'anr)))))
		(define F (cut F "Bind" 'bpl_liftBind "op-bind" 6 'filled #false #true 'blp_bindSplits (λ (c) `(iand (iand ,(c 2) ,(c 3)) ,(c 0 'anr)))))
	))
