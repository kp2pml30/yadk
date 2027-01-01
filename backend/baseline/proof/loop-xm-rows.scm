# Join walk and done, then enter that row from go with the record already read.
(define-library (backend baseline proof loop-xm-rows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-gone) state-hyps)
		(only (backend baseline proof loop-codes) wide?)
		(only (backend baseline proof loop-sum) goal at)
		(only (backend baseline proof loop-go) go-facts rename)
		(only (backend baseline proof loop-add) at-go at-hyps bl inn item-classes known-of next program row-facts run-classes start-steps to-row zs)
		(only (backend baseline proof loop-xm-codes) xm-rows)
		(only (backend baseline proof loop-xm-calls) path)
		(only (backend baseline proof loop-xm-walk) xm-walk)
		(only (backend baseline proof loop-xm-done) xm-done used names ran-text here-hyps done-hyps words-of nat-y nat-w nat-a nat-b open-rl open-rr)
		(prefix (only (backend baseline proof loop-xm-done) F) backend/baseline/proof/loop-xm-done:))
	(export F xm-at number-of)
	(begin
		(define F (unit "backend/baseline/proof/loop-xm-rows"))
		(import-unit F backend/baseline/proof/loop-xm-done:F)
		(define cat string-append)
		(define (sym . s) (string->symbol (apply cat s)))
		(define (xm-at o) (sym "lco_" (car o) "_at"))
		(define (number-of o) (list-ref o 2))
		(define (here o m) (at (cat "sink_" (car o)) "(yp_1 A)" m))
		(define (of s p) (list 'Lsyl s p))
		(define (lift s) (list 'yz_lift s))
		(define to (list 'to (cat "Q ∧ (" (known-of "q") " ∧ (lc_next O W Y F Z In A H B C U J q ∧ " (next "q") " ∈ All)) → " (next "q") " ∈ " goal)))
		(define (words-hyps o) (append (if (wide? o) '() '((e1 "Q → V1 = natv w"))) '((e3 "Q → V3 = natv y") (e4 "Q → V4 = natv a") (e5 "Q → V5 = natv b0"))))
		# to-row looks up the local lemma by its lc_NAME_row spelling.
		(define (row-theorem o)
			(define name (car o))
			(define ctx (cat "(Q ∧ (" names " ∧ (" (known-of "q") " ∧ (" (rename '(("E" "q")) (ran-text o)) " ∧ " (next "q") " ∈ All))))"))
			(apply lemma
				(append
					(list (sym "lc_" name "_row") 'local
						(append (list (append run-classes '(M class)) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) item-classes (append '(bound q o j) (append zs '(set))))
							(append program (append (state-hyps "M") (cons bl (cons inn (append (here-hyps o) (append (row-facts name) (append (words-hyps o) (list to)))))))))
						(cat "Q → " (here o "M") " ∈ " goal))
					(append start-steps
						(list
							(list 'xr "Q → abl_num (sx_arg1 (rl_head_of r))" (list 'Lsyl '(Lsyl anr anl) (list 'lc_head_facts 'm 'ar open-rl open-rr)))
							(list 'dd (cat ctx " → lc_next O W Y F Z In A H B C U J q")
								(append (ilist '!! (xm-done o) (append used (ilist 'o 'j zs)))
									(map (λ (h) (case (car h) ((me) (path 'anl 'anl 'anr 'anr)) ((se) (path 'anr 'anl 'anr 'anr)) ((rn) (path 'anl 'anr 'anr 'anr)) ((nm) (path 'anl 'anr)) (else (lift (car h))))) (done-hyps o))))
							(list 'tt (cat ctx " → " (next "q") " ∈ " goal) (list 'Lsyl 'to (list 'iand 'anl (list 'iand (path 'anl 'anr 'anr) (list 'iand 'dd (path 'anr 'anr 'anr 'anr))))))
							(append (list '!! (xm-walk o) 'q 'has 'keeps 'links 'alone 'refuses 'sh 'l 'b 'dn 'om 'nc 'ls 'it)
								(append (if (wide? o) '() '(e1))
									(append (list 'e3 'e4 'e5 (list 'iand (list 'iand nat-w nat-y) (list 'iand nat-a nat-b)))
										(append (if (wide? o) (list (of (path 'anr 'anl 'anl) words-of)) '()) '(su m s rn xr kn tt))))))))))
		(define (at-theorem o)
			(define name (car o))
			(apply lemma
				(append
					(list (xm-at o) 'local
						(append (list (append run-classes '(M class)) (append '(bound) (append used '(set))) (list 'Q (cons 'wff used)) (append '(bound q o j) (append zs '(set))))
							(append (at-hyps (number-of o) (here-hyps o)) (list to)))
						(cat "Q → " at-go " ∈ " goal))
					(append go-facts
						(list
							(to-row name (append used (ilist 'q 'o 'j zs))
								(append (if (wide? o) '() (list (of (path 'anr 'anl 'anl) words-of))) (list (of (path 'anl 'anl 'anl) words-of) (of (path 'anl 'anr 'anl) words-of) (of (path 'anr 'anr 'anl) words-of)))))))))
		(define F (add-decls F (append (map row-theorem xm-rows) (map at-theorem xm-rows))))
		))
