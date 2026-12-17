# Elaboration errors (ELABORATOR.md E7): a record first, text second. An error is an ff of fields:
#   kind      one of error-kinds
#   file line decl                      where: the proof file, the line of the form, the declaration
#   path      child indices into the proof term, from its root; in a step of a proof form (core
#             steps) the step's name is before them
#   proof     the proof term, printed with the failing subterm between >> <<
#   message   1 line
#   expected actual                     statements, as math
#   goal hyps                           the goal and the hypotheses (name . statement) at the failure
#   metas                               what metavariables it shows stand for, ("?5: argument x of T" ...)
#   holes vars                          goals left: (hole (name N) (path P) (type T) (hyps NAMES))
#                                       each, and the declaration's variables as MM0 binders
#   clash     ((x path) (y path)): the pair that did not unify, with paths into expected and actual;
#             a path step (unfold D) enters the unfolding of definition D
#   trace     tactic frames, outermost first, each (name arg ...)
#   fuel      unification steps the declaration took
#   tactic    the tactic that the source gives no certificate or a stale one
#   cert      the certificate that tactic found, if it did
# and not printed
#   item      the index of the failing step or last item in the proof form
#   more      the errors after this one in the declaration
#   types     the statements of holes as expressions, in order
#   fixable   whether `ya-prove fix` may write what the source lacks
# Terms are elided past a depth and width; an elided subterm prints as a handle FIELD@PATH, which
# --expand FIELD@PATH prints in full. Both prints are deterministic

(define-library (core error)
	(import (owl toplevel) (mm0 env) (mm0 print))
	(export
		error-kinds make-error make-error* error? error-get error-put error-kind
		math-text marked-proof show-path
		error-line error-sexp sexp-text
		elide expand-handle)
	(begin
		(define error-kinds
			'(unify     # 2 statements do not unify
				occurs    # a metavariable would contain itself
				fuel      # unification ran out of fuel
				unknown   # a theorem, hypothesis, variable or term not in scope
				unknown-name # a name in a term that is no variable or term, where no dummy can be
				arity     # too many explicit arguments, or extra arguments without refine-extra-args
				sort      # a term argument of the wrong sort, or not a variable for a bound binder
				dv        # arguments that break a disjoint-variable condition of the theorem applied
				goals     # goals left at the end of a declaration
				unsolved  # a metavariable without a value at the end, or in the goal of a closing tactic
				syntax    # a malformed form or proof term
				statement # a statement that does not parse or differs from the .mm0
				tactic    # a tactic gave up
				uncertified # a closing tactic found a certificate the source does not have
				stale     # a closing tactic's certificate in the source is not one for the goal
				replay    # the checker rejected an elaborated proof
				io))      # a file cannot be read

		(define-record-type elab-error
			(wrap-error fields)
			error?
			(fields error-fields))

		# fields: KEY VALUE ..., later ones win
		(define (make-error* kind message fields)
			(if (not (memq kind error-kinds))
				(error "make-error: not an error kind:" kind))
			(let loop ((fs fields) (e (put (put empty 'kind kind) 'message message)))
				(if (null? fs) (wrap-error e) (loop (cddr fs) (put e (car fs) (cadr fs))))))

		(define (make-error kind message . fields) (make-error* kind message fields))

		(define (error-get e k) (get (error-fields e) k #f))
		(define (error-put e k v) (wrap-error (put (error-fields e) k v)))
		(define (error-kind e) (error-get e 'kind))

		(define max-depth 8)
		(define max-width 12)

		(define (join sep xs)
			(if (null? xs) "" (fold (λ (acc x) (string-append acc sep x)) (car xs) (cdr xs))))

		(define (show-step s)
			(cond
				((pair? s) (string-append "(" (symbol->string (car s)) " " (symbol->string (cadr s)) ")"))
				((symbol? s) (symbol->string s))
				(else (number->string s))))

		(define (show-path path)
			(if (null? path)
				"root"
				(fold (λ (acc s) (string-append acc "." (show-step s))) (show-step (car path)) (cdr path))))

		# e with subterms past max-depth or max-width replaced by handles FIELD@PATH
		(define (elide field e)
			(let walk ((e e) (path '()) (depth 0))
				(cond
					((not (pair? e)) e)
					((= depth max-depth) (string->symbol (string-append (symbol->string field) "@" (show-path (reverse path)))))
					(else
						(let loop ((xs (cdr e)) (i 1) (out (list (car e))))
							(cond
								((null? xs) (reverse out))
								((not (pair? xs)) (append (reverse out) xs))
								((> i max-width) (reverse (cons '... out)))
								(else (loop (cdr xs) (+ i 1) (cons (walk (car xs) (cons i path) (+ depth 1)) out)))))))))

		# the subterm of e at path (indices as in elide), or #false
		(define (expand-handle e path)
			(cond
				((null? path) e)
				((and (pair? e) (< (car path) (length e))) (expand-handle (list-ref e (car path)) (cdr path)))
				(else #f)))

		# statement as MM0 math, without the $ $
		(define (math-text env e)
			(let ((s (print-expr env e)))
				(substring s 2 (- (string-length s) 2))))

		(define (atom-text x)
			(cond
				((symbol? x) (symbol->string x))
				((number? x) (number->string x))
				((string? x) (string-append "#\"" x "\""))
				((null? x) "()")
				((boolean? x) (if x "#true" "#false"))
				(else "#<value>")))

		# a proof term as text, the subterm at path between >> <<, wide lists elided
		(define (marked-proof p path)
			(let walk ((p p) (path path) (depth 0))
				(define (body)
					(cond
						((and (pair? p) (eq? (car p) 'quote) (pair? (cdr p))) (string-append "'" (walk (cadr p) '() depth)))
						((list? p)
							(let loop ((xs p) (i 0) (out '()))
								(cond
									((null? xs) (string-append "(" (join " " (reverse out)) ")"))
									((and (> i max-width) (not (and (pair? path) (>= (car path) i)))) (loop '() i (cons "..." out)))
									(else
										(loop (cdr xs) (+ i 1)
											(cons (walk (car xs) (if (and (pair? path) (eq? (car path) i)) (cdr path) #f) (+ depth 1)) out))))))
						(else (atom-text p))))
				(if (null? path) (string-append ">>" (body) "<<") (body))))

		(define (field-text e k) (or (error-get e k) "?"))

		# under an error with holes, 1 line per hole, then the variables and the hypotheses:
		#   NAME at PATH: TYPE[ (hyps: H ...)]   the hyps part when it may use fewer than all
		#   vars: BINDER ...
		#   hyp NAME: STATEMENT
		(define (holes-text e)
			(let ((hyps (or (error-get e 'hyps) '())))
				(define (field h k) (cadr (assq k (cdr h))))
				(define (hole h)
					(string-append "\n\t" (symbol->string (field h 'name)) " at " (show-path (field h 'path)) ": " (field h 'type)
						(let ((names (field h 'hyps)))
							(cond
								((= (length names) (length hyps)) "")
								((null? names) " (hyps: none)")
								(else (string-append " (hyps: " (join " " (map symbol->string names)) ")"))))))
				(string-append
					(string-concatenate (map hole (error-get e 'holes)))
					(if (pair? (error-get e 'vars)) (string-append "\n\tvars: " (join " " (error-get e 'vars))) "")
					(string-concatenate (map (λ (h) (string-append "\n\thyp " (symbol->string (car h)) ": " (cadr h))) hyps)))))

		# x as an s-expression text: strings quoted with \" and \\ escaped
		(define (sexp-text x)
			(cond
				((string? x)
					(list->string
						(append (list #\")
							(foldr (λ (c acc) (if (memq c '(#\" #\\)) (cons #\\ (cons c acc)) (cons c acc))) (list #\") (string->list x)))))
				((pair? x)
					(let loop ((xs x) (out '()))
						(cond
							((null? xs) (string-append "(" (join " " (reverse out)) ")"))
							((pair? xs) (loop (cdr xs) (cons (sexp-text (car xs)) out)))
							(else (string-append "(" (join " " (reverse out)) " . " (sexp-text xs) ")")))))
				(else (atom-text x))))

		# the longest certificate a line has
		(define max-cert 400)

		# the certificate a tactic found, to be copied into the source
		(define (cert-text cert)
			(let* ((text (sexp-text cert)) (n (string-length text)))
				(if (> n max-cert)
					(string-append "; the one found has " (number->string n) " characters, which --errors sexp prints")
					(string-append "; the one found is :cert " text))))

		# the metavariables a line explains at most
		(define max-metas 6)

		(define (metas-text notes)
			(string-append " ("
				(join "; " (if (> (length notes) max-metas) (append (take notes max-metas) (list "...")) notes))
				")"))

		# FILE:LINE: error[KIND] in DECL at PATH: MESSAGE, the certificate found and the holes' lines
		(define (error-line e)
			(string-append
				(field-text e 'file) ":" (number->string (or (error-get e 'line) 0)) ": error[" (symbol->string (error-kind e)) "]"
				(if (error-get e 'decl) (string-append " in " (symbol->string (error-get e 'decl))) "")
				(if (error-get e 'path) (string-append " at " (show-path (error-get e 'path))) "")
				": " (error-get e 'message)
				(if (error-get e 'expected)
					(string-append "; expected " (error-get e 'expected) ", got " (or (error-get e 'actual) "?"))
					"")
				(if (error-get e 'metas) (metas-text (error-get e 'metas)) "")
				(if (error-get e 'cert) (cert-text (error-get e 'cert)) "")
				(if (error-get e 'holes) (holes-text e) "")))

		(define field-order '(kind file line decl path proof message tactic cert expected actual metas goal hyps vars holes clash trace fuel))

		(define (error-sexp e)
			(sexp-text
				(cons 'error
					(foldr
						(λ (k acc)
							(let ((v (error-get e k)))
								(if v (cons (list k v) acc) acc)))
						'() field-order))))))
