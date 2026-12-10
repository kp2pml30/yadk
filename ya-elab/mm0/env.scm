# The environment: an immutable map of field -> ff; adding a declaration returns a new one or a
# fault. Declarations (decl) are lists, the elaborated form of statements, without positions:
#   (sort NAME MODS)                     MODS a sublist of (pure strict provable free)
#   (term NAME ARGS RET)                 ARGS (bound|reg NAME SORT DEPS) ..., RET (SORT DEPS)
#   (def NAME ARGS RET DUMMIES VALUE)    DUMMIES (NAME SORT) ..., VALUE an expression or #false
#   (axiom|theorem NAME ARGS HYPS CONCL) HYPS (NAME EXPR) ...
#   (delimiter LEFT RIGHT)               lists of byte values; RIGHT #false for both
#   (prefix|infixl|infixr TERM TOKEN PREC)
#   (coercion TERM FROM TO)
#   (notation TERM ARGS RET LITS)        LITS (const TOKEN PREC) or (var NAME)
#   (input|output KIND ITEMS)            ITEMS identifiers or (math EXPR)
#   (import PATH)
# An expression is a variable (a symbol) or (TERM EXPR ...). PREC is an integer or max

(define-library (mm0 env)
	(import (owl toplevel) (mm0 error) (mm0 lex))
	(export
		env-empty env-add
		env-sort env-term env-term-rank env-thm env-prefix env-infix env-delims env-nota env-token-prec
		env-coercion env-provable-path
		env-names env-has-file? env-add-file env-files
		decl-kind decl-name
		binder-kind binder-name binder-sort binder-deps
		term-args term-ret
		prec<? prec+1 app-prec)
	(begin
		(define app-prec 1024)
		(define (prec<? a b) (and (not (eq? a 'max)) (or (eq? b 'max) (< a b))))
		(define (prec+1 p) (if (eq? p 'max) p (+ p 1)))

		(define (decl-kind d) (car d))
		(define (decl-name d) (cadr d))
		(define (binder-kind b) (car b))
		(define (binder-name b) (cadr b))
		(define (binder-sort b) (caddr b))
		(define (binder-deps b) (cadddr b))
		(define (term-args d) (caddr d))
		(define (term-ret d) (cadddr d))

		(define env-empty
			(list->ff
				(list
					(cons 'sorts empty) (cons 'terms empty) (cons 'thms empty)
					(cons 'tokens empty) (cons 'prefix empty) (cons 'infix empty) (cons 'assoc empty)
					(cons 'coe empty) (cons 'prov empty) (cons 'nota empty) (cons 'delims delims-empty)
					(cons 'sort-order '()) (cons 'term-order '()) (cons 'thm-order '())
					(cons 'files empty) (cons 'file-order '()) (cons 'term-rank empty) (cons 'nterms 0))))

		(define (field env f) (get env f #f))
		(define (field-get env f k) (get (get env f #f) k #f))
		(define (field-put env f k v) (put env f (put (get env f #f) k v)))
		(define (field-cons env f x) (put env f (cons x (get env f #f))))

		(define (env-sort env name) (field-get env 'sorts name))
		(define (env-term env name) (field-get env 'terms name))
		# a term's or def's number in the order this environment added them, from 1, as mm0-rs numbers
		# the terms of a file's environment
		(define (env-term-rank env name) (field-get env 'term-rank name))
		(define (env-thm env name) (field-get env 'thms name))
		# Parsing information of a token: prefix (TERM PREC LITS), LITS from the first constant on;
		# infix (TERM PREC RASSOC). A literal is (const . TOKEN) or (var INDEX . PREC)
		(define (env-prefix env tok) (field-get env 'prefix tok))
		(define (env-infix env tok) (field-get env 'infix tok))
		(define (env-token-prec env tok) (field-get env 'tokens tok))
		(define (env-delims env) (field env 'delims))
		# The first notation of a term for printing: coercion, or (PREC LITS) with all literals
		(define (env-nota env term) (field-get env 'nota term))
		# The terms that coerce FROM into TO, innermost first, or #false; '() when equal
		(define (env-coercion env from to)
			(if (eq? from to) '() (get (field-get env 'coe from) to #f)))
		# The coercions from SORT to a provable sort, or #false
		(define (env-provable-path env sort) (field-get env 'prov sort))

		(define (env-names env)
			(map (lambda (f) (reverse (field env f))) '(sort-order term-order thm-order)))
		(define (env-has-file? env path) (field-get env 'files path))
		(define (env-add-file env path)
			(field-cons (field-put env 'files path #t) 'file-order path))
		(define (env-files env) (reverse (field env 'file-order)))

		(define (fail kind name . parts)
			(make-fault kind #f name (string-concatenate (map show parts))))

		# Each step is env -> env | fault
		(define (run env steps)
			(fold (lambda (env step) (if (fault? env) env (step env))) env steps))
		(define (chain env . steps) (run env steps))

		# Terms and theorems share 1 namespace, as in mm0-rs
		(define (add-name env name table order what)
			(if (or (env-term env name) (env-thm env name))
				(fail 'duplicate name what " " name " is already declared")
				(field-cons (field-put env table name #t) order name)))

		(define (set-token-prec name tok prec)
			(lambda (env)
				(let ((old (env-token-prec env tok)))
					(cond
						((not old) (field-put env 'tokens tok prec))
						((equal? old prec) env)
						(else (fail 'notation name "token " tok " has precedence " old ", not " prec))))))

		(define (set-assoc name prec rassoc)
			(lambda (env)
				(let ((old (field-get env 'assoc prec)) (dir (if rassoc 'right 'left)))
					(cond
						((not old) (field-put env 'assoc prec dir))
						((eq? old dir) env)
						(else (fail 'notation name "precedence " prec " is both left and right associative"))))))

		(define (claim-token name tok)
			(lambda (env)
				(if (or (env-prefix env tok) (env-infix env tok))
					(fail 'notation name "token " tok " already has a notation")
					env)))

		(define (set-nota term nota)
			(lambda (env)
				(if (env-nota env term) env (field-put env 'nota term nota))))

		(define (put-prefix name tok info)
			(lambda (env) (field-put env 'prefix tok info)))

		(define (nargs env term) (length (term-args (env-term env term))))

		(define (add-prefix env name term tok prec)
			(let* ((n (nargs env term))
					(vars (map (lambda (i) (cons 'var (cons i (if (= i (- n 1)) prec 'max)))) (iota 0 1 n)))
					(lits (cons (cons 'const tok) vars)))
				(chain env
					(set-token-prec name tok prec)
					(claim-token name tok)
					(lambda (env) (if (> n 0) ((set-assoc name prec #t) env) env))
					(put-prefix name tok (list term prec vars))
					(set-nota term (list prec lits)))))

		(define (add-infix env name term tok prec rassoc)
			(chain env
				(lambda (env)
					(cond
						((not (= (nargs env term) 2)) (fail 'notation name "an infix term takes 2 arguments, " term " takes " (nargs env term)))
						((eq? prec 'max) (fail 'notation name "an infix notation needs a precedence below max"))
						(else env)))
				(set-token-prec name tok prec)
				(claim-token name tok)
				(set-assoc name prec rassoc)
				(lambda (env) (field-put env 'infix tok (list term prec rassoc)))
				# built once prec is known to be a number
				(lambda (env)
					((set-nota term
						(list prec
							(list (cons 'var (cons 0 (if rassoc (+ prec 1) prec)))
								(cons 'const tok)
								(cons 'var (cons 1 (if rassoc prec (+ prec 1)))))))
						env))))

		# Literals of a general notation with precedences resolved as in mm0-c: a variable before a
		# constant (c: q) parses at q + 1, before a variable at max, and last at the notation's
		(define (notation-lits env term-args lits prec)
			(let ((index (lambda (x) (let loop ((as term-args) (i 0)) (if (eq? (binder-name (car as)) x) i (loop (cdr as) (+ i 1)))))))
				(let loop ((ls lits) (out '()))
					(if (null? ls)
						(reverse out)
						(let ((l (car ls)) (next (if (null? (cdr ls)) #f (cadr ls))))
							(if (eq? (car l) 'const)
								(loop (cdr ls) (cons (cons 'const (cadr l)) out))
								(loop (cdr ls)
									(cons (cons 'var (cons (index (cadr l))
										(cond
											((not next) prec)
											((eq? (car next) 'var) 'max)
											(else (prec+1 (caddr next))))))
										out))))))))

		(define (add-notation env name term args lits)
			(let* ((first (car lits)) (tok (cadr first)) (prec (caddr first))
					(resolved (notation-lits env args lits prec)))
				(run env
					(append
						(list (claim-token name tok))
						(map (lambda (l) (set-token-prec name (cadr l) (caddr l))) (filter (lambda (l) (eq? (car l) 'const)) lits))
						(list
							(lambda (env)
								(let loop ((ls lits))
									(cond
										((or (null? ls) (null? (cdr ls))) env)
										((and (eq? (car (car ls)) 'var) (eq? (car (cadr ls)) 'const) (eq? (caddr (cadr ls)) 'max))
											(fail 'notation name "a constant after a variable needs a precedence below max"))
										(else (loop (cdr ls))))))
							(lambda (env)
								(if (eq? (car (last lits #f)) 'var) ((set-assoc name prec #t) env) env))
							(put-prefix name tok (list term prec (cdr resolved)))
							(set-nota term (list prec resolved)))))))

		# Every sort that coerces into s, with the path
		(define (coercions-into env s)
			(ff-fold
				(lambda (acc from tos)
					(let ((p (get tos s #f))) (if p (cons (cons from p) acc) acc)))
				'() (field env 'coe)))

		(define (coercions-from env s)
			(ff-fold (lambda (acc to p) (cons (cons to p) acc)) '() (get (field env 'coe) s empty)))

		(define (coercion-paths env name term from to)
			(let ((lefts (cons (cons from '()) (coercions-into env from)))
					(rights (cons (cons to '()) (coercions-from env to)))
					(prov (env-provable-path env to)))
				(let loop ((pairs (foldr append '() (map (lambda (l) (map (lambda (r) (cons l r)) rights)) lefts))) (env env))
					(if (null? pairs)
						(if prov
							(fold
								(lambda (env l)
									(cond
										((fault? env) env)
										((env-provable-path env (car l))
											(fail 'coercion name "sort " (car l) " gets a second coercion to a provable sort"))
										(else (field-put env 'prov (car l) (append (cdr l) (list term) prov)))))
								env lefts)
							env)
						(let* ((lp (caar pairs)) (rp (cdar pairs)) (l (car lp)) (r (car rp))
								(path (append (cdr lp) (list term) (cdr rp))))
							(cond
								((eq? l r) (fail 'coercion name "coercion cycle at sort " l))
								((env-coercion env l r) (fail 'coercion name "coercion diamond from " l " to " r))
								(else
									(loop (cdr pairs)
										(put env 'coe (put (field env 'coe) l (put (get (field env 'coe) l empty) r path)))))))))))

		(define (add-coercion env name term from to)
			(chain env
				(lambda (env)
					(if (equal? (map binder-sort (term-args (env-term env term))) (list from))
						env
						(fail 'coercion name "coercion " term " does not take 1 argument of sort " from)))
				(lambda (env)
					(if (eq? (car (term-ret (env-term env term))) to)
						env
						(fail 'coercion name "coercion " term " does not return sort " to)))
				(lambda (env) (coercion-paths env name term from to))
				(set-nota term 'coercion)))

		(define (env-add env d)
			(let ((name (decl-name d)))
				(case (decl-kind d)
					# mm0-rs accepts a sort declared again with the same modifiers
					((sort)
						(let ((old (env-sort env name)) (mods (caddr d)))
							(cond
								((equal? old mods) env)
								(old (fail 'duplicate name "sort " name " is already declared with modifiers " old))
								(else
									(let ((env (field-put (field-cons env 'sort-order name) 'sorts name mods)))
										(if (memq 'provable mods) (field-put env 'prov name '()) env))))))
					((term def)
						(let ((env (add-name env name 'terms 'term-order "term")))
							(if (fault? env)
								env
								(let ((n (+ (field env 'nterms) 1)))
									(pipe env (field-put 'terms name d) (field-put 'term-rank name n) (put 'nterms n))))))
					((axiom theorem)
						(let ((env (add-name env name 'thms 'thm-order "theorem")))
							(if (fault? env) env (field-put env 'thms name d))))
					((delimiter)
						(put env 'delims (delims-add (env-delims env) (cadr d) (or (caddr d) (cadr d)))))
					((prefix) (add-prefix env name name (caddr d) (cadddr d)))
					((infixl infixr) (add-infix env name name (caddr d) (cadddr d) (eq? (decl-kind d) 'infixr)))
					((coercion) (add-coercion env name name (caddr d) (cadddr d)))
					((notation) (add-notation env name name (caddr d) (list-ref d 4)))
					(else env))))))
