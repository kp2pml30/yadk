# The row of `load` of an object, by what is known of the place
(define-library (backend baseline proof loadrow)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt bkM-ne)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof objects) current a-name field-hyp operand)
		(only (backend baseline proof names) new-name octets plain-name)
		(only (backend baseline proof several) known-as known-at here elsewhere)
		(only (backend baseline proof assigns) assign-steps)
		(only (backend baseline proof recalls) on head-hyps b c d a up octets-item asked pushing most-steps add-pushing add-ways stash-item stashed fact-given given-at behind pushes-many known-many looking row known-of words-at of-kind not-of-kind fact-other is has new-text new-known here-is stash-in)
		(prefix (only (backend baseline proof recalls) F) backend/baseline/proof/recalls:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loadrow"))
		(import-unit F backend/baseline/proof/recalls:F)
		(define str string-append)
		(define load-block "row-load")
		(define load-back "row-load+152")
		(define (load-ask name kind value facts stash) (λ (n)
			(asked (str name (number->string n)) load-block '("row-load+192" "row-load+176" "row-load+163") (list new-name (octets n) (plain-name 'Bx)) (append (list (list 'load 'A (current "n") n)) (append b c))
				(known-at 'Qb #true 'Cx kind value facts) 0 load-back stash)))
		(define load-cases
			(list (load-ask "blr_loadStart" 2 0 (list here) '(1)) (load-ask "blr_loadBeyond" 'Rk 'Vk (list here '((eq Rk 2) yes "Rk = u2") '((eq Vk 0) no "~ Vk = mz")) '(0))
				(load-ask "blr_loadUnlike" 'Rk 'Vk (list here (fact-other 2)) '(0)) (load-ask "blr_loadUnknown" 'Rk 'Vk (list elsewhere) '(0))))
		(define load-asks (map (λ (x) (list (x 1) (x 8))) load-cases))
		(define start-items (list (list "load" 'Fn (up 'Ax) (up 'Bx) 0 0 0)))
		(define place-items (list (list "load" 'Fn (up 'Ax) 0 0 0 0) (list "add" 64 0 (up 'Bx) (up 'Cx) 0 0)))
		(define load-pushes
			(list (pushing "blr_loadStart" load-back '() (append (list octets-item) (append a (append b (list (stash-item 0 1))))) start-items (list (operand 'Ax) (operand 'Bx) (stashed 0 1)) '())
				(pushing "blr_loadPlace" load-back '() (append (list octets-item) (append a (append b (append c (list (stash-item 0 0)))))) place-items
					(list (operand 'Ax) (operand 'Bx) (operand 'Cx) (stashed 0 0)) '())))
		(define all-load-asks (foldr append '() load-asks))
		(define F (add-ways F all-load-asks load-pushes))
		(define load-total (+ (most-steps all-load-asks) (+ assign-steps (most-steps load-pushes))))
		# WS are the ways for 1 and 8 octets, KNOWN is at depth K
		(define (load-leaf count k ws stash sets known push more)
			(let ((case-of (λ (w) `(exp ,(known-many w (most-steps all-load-asks) (most-steps load-pushes) count (+ k 1) (list (num stash)) (append head-hyps sets)
					(list (given-at count (+ k 2) 0) (on 'anl 'anr) (given-at count (+ k 2) 2) (behind 2 known)) (list-ref push 3) (car push) head-hyps
					(append (list (new-known count (+ k 3))) (append (map (λ (i) (given-at count (+ k 3) i)) more) (list stash-in))))))))
				`(Lmpd ,(given-at count k 1) (eord ,(case-of (car ws)) ,(case-of (cadr ws))))))
		(define load-given (list new-text "blt_isSize Fn" (is 'Bx) (is 'Cx)))
		(define F (row F 'blr_liftLoadStart '() (append load-given (list (has "Cx" "(pr u2 mz)"))) start-items 0 load-total load-block
			(looking 'Cx (pS (num 2) (num 0)) 5 3 (given-at 5 0 4)
				(of-kind 2 (num 0) (λ (words) (load-leaf 5 2 (car load-asks) 1 '(xSetS xSetS) (known-of 2 (given-at 5 2 3) words #false (list here-is)) (car load-pushes) '(2)))))))
		(define F (row F 'blr_liftLoad '(Kv) (append load-given (list (has "Cx" "Kv") "~ Kv = pr u2 mz")) place-items 0 load-total load-block
			(let ((leaf (λ (i k facts) (load-leaf 6 k (list-ref load-asks i) 0 '(xSetS xSetS xSetS xSetS) (known-of k (given-at 6 k 3) (words-at k) #true facts) (cadr load-pushes) '(2 3)))))
				(looking 'Cx 'hKv 6 3 (given-at 6 0 4)
					`(Lmpd ,(on 'anr 'anr) (eord
						(exp (Lmpd (La1i em) (eord
							(exp (Lmpd (La1i em) (eord
								(exp (sylc absurd ,(given-at 6 4 5) (mEqTrd ,(on 'anl 'anl 'anr 'anr) (Lsyl congr_pr (iand anlr anr)))))
								(exp ,(leaf 1 4 (list (on 'anl 'anl 'anr 'anl) 'anlr 'anr))))))
							(exp ,(leaf 2 3 (list (on 'anl 'anr 'anl) 'anr))))))
						(exp ,(leaf 3 2 (list here-is)))))))))
	))
