# The part of an SX program the export takes: its types and the functions that reach none of BLOCKED (functions the
# export cannot take yet), its deps cut the same way; instances only of such functions; best-effort typing
#   (sx-cc-slice PROGRAM [PREFIX [((DEP-PROGRAM . PREFIX) ...) [BLOCKED]]])   the arguments of sx-export for that part
#   (sx-cc-blocked PROGRAM)                                                  ((F . RECURSIVE-CALLEES) ...)
(define-library (SX cc export slice)
	(import (owl toplevel)
		(only (SX lisp sx) sx-program-deps sx-program-types sx-program-fns sx-program-instances sx-fn-name sx-fn-body))
	(export sx-cc-slice sx-cc-blocked)
	(begin
		(define (append-map f l) (foldr (λ (x acc) (append (f x) acc)) '() l))

		(define (calls e)
			(cond
				((not (pair? e)) '())
				((eq? (car e) 'call)
					(cons (cadr e) (append-map (λ (a) (if (eq? (car a) 'fn) (list (cadr a)) (calls a))) (cddr e))))
				((eq? (car e) 'match) (append (calls (cadr e)) (append-map (λ (arm) (calls (cadr arm))) (cdddr e))))
				((eq? (car e) 'let) (append (calls (list-ref e 3)) (calls (list-ref e 4))))
				((memq (car e) '(con pcall)) (append-map calls (cddr e)))
				((memq (car e) '(if equal)) (append-map calls (cdr e)))
				(else '())))

		# the functions F reaches through calls, F only if it recurs
		(define (reach graph f)
			(let loop ((todo (cond ((assq f graph) => cdr) (else '()))) (seen '()))
				(cond
					((null? todo) seen)
					((memq (car todo) seen) (loop (cdr todo) seen))
					(else (loop (append (cond ((assq (car todo) graph) => cdr) (else '())) (cdr todo)) (cons (car todo) seen))))))

		(define (call-graph prog)
			(map (λ (f) (cons (sx-fn-name f) (calls (sx-fn-body f))))
				(append-map sx-program-fns (append (sx-program-deps prog) (list prog)))))

		(define (recursive graph) (filter (λ (f) (memq f (reach graph f))) (map car graph)))

		(define (blocked graph)
			(let ((rec (recursive graph)))
				(filter (λ (e) (pair? (cdr e)))
					(map (λ (f) (cons f (filter (λ (g) (memq g rec)) (if (memq f rec) (cons f (reach graph f)) (reach graph f)))))
						(map car graph)))))

		(define (sx-cc-blocked prog)
			(let ((own (map sx-fn-name (sx-program-fns prog))))
				(filter (λ (e) (memq (car e) own)) (blocked (call-graph prog)))))

		(define (sx-cc-slice prog . opts)
			(lets ((graph (call-graph prog))
					(roots (if (and (pair? opts) (pair? (cdr opts)) (pair? (cddr opts))) (caddr opts) '()))
					(out (filter (λ (f) (or (memq f roots) (any (λ (g) (memq g roots)) (reach graph f)))) (map car graph)))
					(keep? (λ (f) (not (memq (sx-fn-name f) out))))
					(cut1 (λ (p deps)
						(list 'sx-program deps (sx-program-types p) (filter keep? (sx-program-fns p))
							(filter (λ (i) (and (not (memq (cadr i) out)) (all (λ (b) (not (memq (cdr b) out))) (caddr i))))
								(sx-program-instances p)))))
					# each dep cut once, so that the export finds it in DEP-PREFIXES by eq?
					(deps (map (λ (p) (cons p (cut1 p '()))) (sx-program-deps prog)))
					(prefix (if (pair? opts) (car opts) ""))
					(dep-prefixes (if (and (pair? opts) (pair? (cdr opts))) (cadr opts) '())))
				(list (cut1 prog (map cdr deps)) prefix
					(map (λ (e) (cons (cond ((assoc (car e) deps) => cdr) (else (car e))) (cdr e))) dep-prefixes)
					'best)))))
