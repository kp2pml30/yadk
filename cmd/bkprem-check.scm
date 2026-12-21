# The read-back of yaircc.sh's premises step: whether the .mm0 mm0-c judged states sxc_bkPrem at the blocks and
# data of the backend theorem:
#   ya-elab -I RUNTIME -I ROOT cmd/bkprem-check.scm SPEC.mm0 CLAIM.mm0 ROOT BK.mm0
# SPEC's declarations must be CLAIM's and the shipped files' under ROOT ((cmd driver trust): ZF's axioms, the pinned
# defs), CLAIM's own the defs sxy_L, sxy_D and the theorems sxy_*, closed, the last sxy_premises: sxc_bkPrem L D
# (at the literal L D, so not by the defs). BK is the .mm0 that `ya-prove sx` judged, its sx_cmd_result:
# p4c_compile_cv L D = sx_ok O at the same L D. Independent of bkprem.scm and of the proof. Exit status 1 on any
# mismatch, 2 bad usage
(import (mm0 env) (mm0 error) (mm0 load) (only (mm0 lex) empty-atoms) (cmd driver trust))

(define (say sys . parts)
	(write-stdout sys (string-append (string-concatenate (map (λ (x) (if (string? x) x (str x))) parts)) "\n")))

(define (closed? d) (and (eq? (decl-kind d) 'theorem) (null? (caddr d)) (null? (cadddr d))))

# the abbreviations sxy_L, sxy_D: nullary class defs with a value, conservative, which sxy_premises does not name
(define (abbrev? d)
	(and (eq? (decl-kind d) 'def) (memq (decl-name d) '(sxy_L sxy_D)) (null? (caddr d)) (equal? (cadddr d) '(class ()))
		(list-ref d 5)))

(define (names? e x) (or (eq? e x) (and (pair? e) (or (names? (car e) x) (names? (cdr e) x)))))

(define (own? ds)
	(and (pair? ds) (eq? (decl-name (last ds #f)) 'sxy_premises)
		(all (λ (d) (or (abbrev? d) (and (closed? d) (prefix? "sxy_" (symbol->string (decl-name d)))))) ds)))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)))
		(if (not (= (length args) 4))
			(begin (write-stderr sys "usage: ya-elab -I RUNTIME -I ROOT cmd/bkprem-check.scm SPEC.mm0 CLAIM.mm0 ROOT BK.mm0\n") 2)
			(call/cc
				(λ (ret)
					(define (fail . parts) (apply say (cons sys (cons "bkprem check: " parts))) (ret 1))
					(define (the name ds)
						(let ((d (filter (λ (d) (and (eq? (decl-kind d) 'theorem) (eq? (decl-name d) name))) ds)))
							(if (and (= (length d) 1) (closed? (car d))) (list-ref (car d) 4) (fail "not 1 closed theorem " name))))
					(lets ((decls (trusted-decls fs (car args) (cadr args) (caddr args) own?))
							(_ (if (string? decls) (fail decls)))
							(bk cache atoms (load-file fs empty-cache empty-atoms (list-ref args 3)))
							(_ (if (or (mm0-error? bk) (not (pair? bk))) (fail "cannot read " (list-ref args 3))))
							(result (the 'sx_cmd_result (cdr bk)))
							(premises (the 'sxy_premises decls)))
						(cond
							((not (and (list? result) (= (length result) 3) (eq? (car result) 'wceq) (list? (cadr result))
									(= (length (cadr result)) 3) (eq? (car (cadr result)) 'p4c_compile_cv)))
								(fail "sx_cmd_result is not p4c_compile_cv L D = O"))
							((or (names? premises 'sxy_L) (names? premises 'sxy_D)) (fail "sxy_premises names sxy_L or sxy_D"))
							((not (equal? premises (cons 'sxc_bkPrem (cdr (cadr result)))))
								(fail "sxy_premises is not sxc_bkPrem at sx_cmd_result's blocks and data"))
							(else (say sys "bkprem check: sxy_premises is sxc_bkPrem at sx_cmd_result's L D") 0))))))))
