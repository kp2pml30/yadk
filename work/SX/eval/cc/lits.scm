# Goals on the exported compiler (work/SX/cc/full): each claims the value of the untrusted Lisp run of
# the same function, as MM0 terms; the options for the evaluator over a unit exporting programs
#   (cc-goal NAME PREFIX F CODE ARG ..)  (NAME CALL VALUE), CALL PREFIX_F on the args' terms
#   (cc-options ENV PREFIXES PROGRAMS)   the options with the facts of every recursive function of PROGRAMS
#                                        and their deps exported under one of PREFIXES
#   (cc-mm0 IMPORTS GOALS)               the .mm0: the imports, then theorem NAME: $ CALL = VALUE $;
(define-library (SX eval cc lits)
	(import (owl toplevel) (mm0 env) (only (SX lisp sx) sx-mangle sx-program-fns sx-program-deps sx-program-types sx-type-shapes sx-fn-name))
	(export cc-goal cc-options cc-mm0 cc-term)
	(begin
		(define (sym . parts) (string->symbol (string-concatenate (map (λ (p) (if (symbol? p) (symbol->string p) p)) parts))))

		# a value of the Lisp run: Nats are Z, (B0 X), (B1 X)
		(define (cc-term v)
			(if (pair? v) (cons (sym "sx_" (sx-mangle (car v))) (map cc-term (cdr v))) (list (sym "sx_" (sx-mangle v)))))

		(define (cc-goal name prefix f code . args)
			(list name (cons (sym prefix (sx-mangle f)) (map cc-term args)) (cc-term (apply code args))))

		# the programs of ps and their deps, each once
		(define (closure ps)
			(let loop ((ps ps) (seen '()))
				(cond
					((null? ps) (reverse seen))
					((memq (car ps) seen) (loop (cdr ps) seen))
					(else (loop (append (sx-program-deps (car ps)) (cdr ps)) (cons (car ps) seen))))))

		(define (uniq xs) (fold (λ (acc x) (if (memq x acc) acc (append acc (list x)))) '() xs))

		(define (cc-options env prefixes programs)
			(let* ((ps (closure programs))
					(fs (apply append (map sx-program-fns ps)))
					(ns (apply append (map (λ (p) (map (λ (f) (sym p (sx-mangle (sx-fn-name f)))) fs)) prefixes)))
					(rec (filter (λ (n) (env-thm env (sym n "__rc_app"))) ns))
					(each (λ (s) (map (λ (n) (sym n s)) rec)))
					# sx_C_set of every constructor C of the programs' types
					(cs (map car (apply append (map sx-type-shapes (apply append (map sx-program-types ps))))))
					(sets (filter (λ (n) (env-thm env n)) (map (λ (c) (sym "sx_" (sx-mangle c) "_set")) (uniq cs)))))
				(list
					(cons 'intros
						(append (uniq (append '(sx_Z_set sx_B0_set sx_B1_set) sets))
							'(sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el ws_prSet)
							# sx_sized of values, (SX eval sized)
							'(sx_natSized sxe_sized sxe_lsized sx_lsizedZ ws_natSet pZeroNat sxe_tb0Nat sxe_tb1Nat)
							(each "__rc_set") (each "__rc_stepSet")))
					(cons 'rules (append '(ws_fstPr ws_sndPr) (each "__rc_app")))
					(cons 'congs (append '(sx_indCong rec_appEqA) (each "__rcEq")))
					'(ctors ws_pr))))

		# in linear time: the pieces are joined once
		(define (text e)
			(string-concatenate
				(reverse
					(let walk ((e e) (out '()))
						(if (null? (cdr e))
							(cons (symbol->string (car e)) out)
							(fold
								(λ (out x) (if (pair? (cdr x)) (cons ")" (walk x (cons " (" out))) (walk x (cons " " out))))
								(cons (symbol->string (car e)) out)
								(cdr e)))))))

		(define (cc-mm0 imports goals)
			(string-concatenate
				(append
					(map (λ (i) (string-append "import \"" i "\";\n")) imports)
					(map (λ (g) (string-append "theorem " (symbol->string (car g)) ": $ " (text (cadr g)) " = " (text (caddr g)) " $;\n")) goals))))))
