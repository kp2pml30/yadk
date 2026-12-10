# The primitives a .mm0 trusts (work/R3.2.1/audit.py): its sorts, terms and axioms, 1 per line, terms
# applied by name, in order; and whether a theorem or def mentions sorry or ax_ac. The hello gate
# diffs them against hello/primitives.allow, which is set.mm0's without ax_ac
#   ya-lisp ya-elab/hello-audit.scm SPEC.mm0 [--without NAME]
# SPEC must have no imports (mm0-rs join it first). Exit status 1 on a mention or an error

(import (mm0 error) (mm0 lex) (mm0 load) (mm0 env) (out mmu))

(define (mentions? e names) (if (pair? e) (any (λ (x) (mentions? x names)) e) (memq e names)))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)))
		(if (not (or (= (length args) 1) (and (= (length args) 3) (equal? (cadr args) "--without"))))
			(begin (write-stderr sys "usage: ya-lisp ya-elab/hello-audit.scm SPEC.mm0 [--without NAME]\n") 2)
			(lets ((without (and (pair? (cdr args)) (string->symbol (caddr args))))
					(loaded cache atoms (load-file fs empty-cache empty-atoms (car args))))
				(cond
					((mm0-error? loaded) (write-stdout sys (string-append (format-error loaded) "\n")) 1)
					((not (pair? loaded)) (write-stdout sys (string-append "cannot read " (car args) "\n")) 1)
					((any (λ (d) (eq? (decl-kind d) 'import)) (cdr loaded)) (write-stdout sys "join it first\n") 1)
					(else
						(lets ((decls (cdr loaded))
								(prims (filter (λ (d) (and (memq (decl-kind d) '(sort term axiom)) (not (eq? (decl-name d) without)))) decls))
								(bad (filter (λ (d) (and (memq (decl-kind d) '(def theorem)) (mentions? (cddr d) '(sorry ax_ac)))) decls)))
							(write-stdout sys (string-concatenate (map (λ (d) (decl-mm0 d (λ (x) #f))) prims)))
							(for-each (λ (d) (write-stdout sys (string-append "mentions sorry or ax_ac: " (symbol->string (decl-name d)) "\n"))) bad)
							(if (null? bad) 0 1))))))))
