# What the read-backs of `ya-prove sx` and `sx-prem` (extract.scm, prem-check.scm) take from the .mm0 mm0-c
# judged, SPEC, which they do not trust to be the claim's: (trusted-decls fs SPEC CLAIM ROOT OWN?) → SPEC's
# declarations, or a message. SPEC must be the declarations of CLAIM and of the files it imports, all under
# a root (ya-elab/roots) of ROOT, the tree of the shipped .mm0 files, as read here, in their joined order with
# some left out; OWN? accepts CLAIM's own declarations; SPEC's axioms must be ZF's below, and mz, ms, Tb0, Tb1,
# ws_pr, sx_node and wceq the defs below where SPEC has them. Trusted: the ya-lisp runtime and (mm0 load)'s parser, which must read SPEC as
# mm0-c does
(define-library (sx-cmd trust)
	(import (owl toplevel) (only (ya sys) read-file-string) (only (core text) split-char) (mm0 error) (mm0 load) (mm0 env) (only (mm0 lex) empty-atoms))
	(export trusted-decls prefix?)
	(begin
		(define axioms '(ax_1 ax_2 ax_3 ax_mp tru ax_gen ax_4 ax_5 ax_6 ax_7 ax_8 ax_9 ax_10 ax_11 ax_12 ax_ext ax_rep ax_pow ax_un ax_reg ax_inf ax_8b ax_clab))

		(define pinned
			'((def mz () (class ()) ((x set)) (cab x (wn (weq x x))))
				(def ms ((reg A class ())) (class ()) ((x set)) (cab x (or (welc x A) (wceq (cv x) A))))
				(def Tb0 ((reg A class ())) (class ()) () (pAdd A A))
				(def Tb1 ((reg A class ())) (class ()) () (ms (Tb0 A)))
				(def ws_pr ((reg A class ()) (reg B class ())) (class ()) ((p set) (t set) (a set))
					(cab p (or (zEmpty p) (wex t (wex a (wa (zOp t a p) (or (wa (wceq (cv t) (mz)) (welc a A)) (wa (wceq (cv t) (ms (mz))) (welc a B)))))))))
				(def sx_node ((reg S class ()) (reg A class ())) (class ()) () (ws_pr S A))
				(def wceq ((reg A class ()) (reg B class ())) (wff ()) ((x set)) (wal x (wb (welc x A) (welc x B))))))

		(define (prefix? p s) (and (<= (string-length p) (string-length s)) (equal? (substring s 0 (string-length p)) p)))

		# whether a are b's in order, some of b left out
		(define (subsequence? a b)
			(cond ((null? a) #t) ((null? b) #f) ((equal? (car a) (car b)) (subsequence? (cdr a) (cdr b))) (else (subsequence? a (cdr b)))))

		# CLAIM's declarations and those of the files it imports, in their joined order, each file once: (values
		# DECLS OWN) or (values MESSAGE #f), OWN CLAIM's own
		(define (closure fs cache claim root)
			(define roots
				(map (λ (r) (string-append root "/" r "/"))
					(filter (λ (r) (not (equal? r ""))) (split-char (or (read-file-string fs (string-append root "/ya-elab/roots")) "") #\newline))))
			(define (decls-of path) (let ((r (get cache (string->symbol path) #f))) (and (pair? r) (cdr r))))
			(let walk ((path claim) (seen (list claim)) (acc '())
					(k (λ (acc seen) (values (reverse acc) (filter (λ (d) (not (eq? (decl-kind d) 'import))) (decls-of claim))))))
				(let loop ((ds (or (decls-of path) '())) (seen seen) (acc acc))
					(cond
						((null? ds) (k acc seen))
						((eq? (decl-kind (car ds)) 'import)
							(let ((target (resolve-import path (decl-name (car ds)))))
								(cond
									((not (any (λ (r) (prefix? r target)) roots)) (values (string-append path " imports " target ", not under a root of " root) #f))
									((member target seen) (loop (cdr ds) seen acc))
									(else (walk target (cons target seen) acc (λ (acc seen) (loop (cdr ds) seen acc)))))))
						(else (loop (cdr ds) seen (cons (car ds) acc)))))))

		(define (load fs path)
			(lets ((loaded cache _ (load-file fs empty-cache empty-atoms path)))
				(cond
					((mm0-error? loaded) (values (format-error loaded) #f))
					((not (pair? loaded)) (values (string-append "cannot read " path ": " (symbol->string loaded)) #f))
					(else (values (cdr loaded) cache)))))

		(define (trusted-decls fs spec claim root own?)
			(lets ((claim (normalize-path claim)) (root (normalize-path root))
					(decls _ (load fs spec))
					(claimed cache (load fs claim)))
				(cond
					((string? decls) decls)
					((string? claimed) claimed)
					((any (λ (d) (eq? (decl-kind d) 'import)) decls) (string-append spec " has imports: join it first"))
					(else
						(lets ((trusted own (closure fs cache claim root)))
							(cond
								((string? trusted) trusted)
								((not (own? own)) (string-append claim ": its own declarations are not a claim's"))
								((not (subsequence? decls trusted))
									(string-append spec ": not declarations of " claim " and the files under " root " it imports, in order"))
								((find (λ (d) (and (eq? (decl-kind d) 'axiom) (not (memq (decl-name d) axioms)))) decls)
									=> (λ (d) (string-append spec ": axiom " (symbol->string (decl-name d)) " is not 1 of ZF's")))
								((find (λ (p) (let ((d (find (λ (d) (and (eq? (decl-kind d) 'def) (eq? (decl-name d) (cadr p)))) decls))) (and d (not (equal? d p))))) pinned)
									=> (λ (p) (string-append spec ": def " (symbol->string (cadr p)) " is not the expected one")))
								(else decls)))))))))
