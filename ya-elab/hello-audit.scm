# The primitives a .mm0 trusts (work/R3.2.1/audit.py): its sorts, terms and axioms, the defs an axiom
# is stated with (through the values of such defs too) and every def without a value, 1 per line,
# terms applied by name, in order; and whether a theorem or def mentions sorry or ax_ac. The gates
# diff them against an allowlist, set.mm0's without ax_ac: a redefined wa or wex would change an
# axiom's meaning while its text stays
#   ya-lisp ya-elab/hello-audit.scm SPEC.mm0 [--without NAME]
# SPEC must have no imports (mm0-rs join it first). Exit status 1 on a mention or an error

(import (mm0 error) (mm0 lex) (mm0 load) (mm0 env) (out mmu))

(define (mentions? e names) (if (pair? e) (any (λ (x) (mentions? x names)) e) (memq e names)))

(define (symbols e acc) (if (pair? e) (fold (λ (acc x) (symbols x acc)) acc e) (if (symbol? e) (put acc e #t) acc)))

# the defs the kept axioms are stated with, through def values, and the defs without a value
(define (trusted-defs decls axioms)
	(let loop ((ds (reverse decls)) (need (fold (λ (acc a) (symbols (cdddr a) acc)) empty axioms)) (out '()))
		(cond
			((null? ds) out)
			((and (eq? (decl-kind (car ds)) 'def) (or (get need (decl-name (car ds)) #f) (not (list-ref (car ds) 5))))
				(loop (cdr ds) (symbols (list-ref (car ds) 5) need) (cons (decl-name (car ds)) out)))
			(else (loop (cdr ds) need out)))))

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
								(axioms (filter (λ (d) (and (eq? (decl-kind d) 'axiom) (not (eq? (decl-name d) without)))) decls))
								(defs (trusted-defs decls axioms))
								(prims (filter (λ (d) (or (memq (decl-kind d) '(sort term)) (memq d axioms) (and (eq? (decl-kind d) 'def) (memq (decl-name d) defs)))) decls))
								(bad (filter (λ (d) (and (memq (decl-kind d) '(def theorem)) (mentions? (cddr d) '(sorry ax_ac)))) decls)))
							(write-stdout sys (string-concatenate (map (λ (d) (decl-mm0 d (λ (x) #f))) prims)))
							(for-each (λ (d) (write-stdout sys (string-append "mentions sorry or ax_ac: " (symbol->string (decl-name d)) "\n"))) bad)
							(if (null? bad) 0 1))))))))
