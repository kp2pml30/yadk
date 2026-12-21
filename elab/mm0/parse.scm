# The statement grammar of mm0.md, elaborated against an environment: one statement at a time
# into a declaration (see (mm0 env)). The environment is not extended here; env-add does that

(define-library (mm0 parse)
	(import (owl toplevel) (mm0 error) (mm0 lex) (mm0 env) (mm0 math))
	(export parse-statement)
	(begin
		(define (msg . parts) (string-concatenate (map show parts)))
		(define (sym? t c) (and (eq? (tok-kind t) 'sym) (eq? (tok-value t) c)))
		(define (id? t . names) (and (eq? (tok-kind t) 'id) (or (null? names) (memq (tok-value t) names))))
		(define c-semi 59) (define c-colon 58) (define c-gt 62) (define c-eq 61) (define c-dot 46)
		(define c-lparen 40) (define c-rparen 41) (define c-lbrace 123) (define c-rbrace 125) (define c-under 95)
		(define sort-modifiers '(pure strict provable free))

		# Binders and return type with dependencies as indices, names dropped
		(define (shape args ret)
			(define (index x)
				(let loop ((as args) (i 0)) (if (eq? (binder-name (car as)) x) i (loop (cdr as) (+ i 1)))))
			(cons (list (car ret) (map index (cadr ret)))
				(map (lambda (b) (list (binder-kind b) (binder-sort b) (map index (binder-deps b)))) args)))

		# The tokens of 1 statement (to the first ;, eof or bad token) and the rest
		(define (split-statement toks)
			(let loop ((ts toks) (out '()))
				(let ((t (car ts)))
					(cond
						((sym? t c-semi) (values (reverse (cons t out)) (cdr ts)))
						((memq (tok-kind t) '(eof bad)) (values (reverse (cons t out)) ts))
						(else (loop (cdr ts) (cons t out)))))))

		# Math tokens of every math string of a statement: notation statements split constants on
		# white space only
		(define (tokenize-math bv stmt delims atoms)
			(let loop ((ts stmt) (out '()) (atoms atoms))
				(cond
					((null? ts) (values out atoms))
					((eq? (tok-kind (car ts)) 'math)
						(let ((span (tok-value (car ts))))
							(receive (math-tokens bv (car span) (cdr span) delims atoms)
								(lambda (mts atoms) (loop (cdr ts) (cons (cons (tok-offset (car ts)) mts) out) atoms)))))
					(else (loop (cdr ts) out atoms)))))

		# raise: kind offset decl-name message
		(define (statement env bv ts maths raise)
			(define (fail kind off . parts) (raise kind off #f (string-concatenate (map show parts))))
			(define (off ts) (tok-offset (car ts)))
			(define (bad-token ts what)
				(let ((t (car ts)))
					(case (tok-kind t)
						((bad) (raise 'lex (tok-offset t) #f (tok-value t)))
						((eof) (fail 'syntax (tok-offset t) "expecting " what ", found the end of the file"))
						(else (fail 'syntax (tok-offset t) "expecting " what)))))
			(define (expect ts c)
				(if (sym? (car ts) c) (cdr ts) (bad-token ts (list->string (list c)))))
			(define (ident ts)
				(if (id? (car ts)) (values (tok-value (car ts)) (cdr ts)) (bad-token ts "an identifier")))
			(define (math ts)
				(if (eq? (tok-kind (car ts)) 'math) (values (car ts) (cdr ts)) (bad-token ts "a math string")))
			(define (math-toks t) (cdr (assq (tok-offset t) maths)))
			(define (math-end t) (cdr (tok-value t)))
			(define (prec ts)
				(cond
					# below 2^16 - 1 as in mm0-c, so that precedences stay fixnums
					((eq? (tok-kind (car ts)) 'num)
						(if (< (tok-value (car ts)) 65535)
							(values (tok-value (car ts)) (cdr ts))
							(fail 'notation (off ts) "precedence out of range")))
					((id? (car ts) 'max) (values 'max (cdr ts)))
					(else (bad-token ts "a precedence"))))
			# split-statement ends a statement at its ;
			(define (end ts)
				(if (not (sym? (car ts) c-semi)) (bad-token ts ";")))

			# Within a declaration NAME
			(define (in name)
				(define (fail kind off . parts) (raise kind off name (string-concatenate (map show parts))))
				(define (math-fail kind off m) (raise kind off name m))

				(define (formula t ctx)
					(parse-math env ctx (math-toks t) (math-end t) math-fail))
				(define (provable-formula t ctx)
					(lets ((e s (formula t ctx))) (coerce-provable env e s math-fail (tok-offset t))))

				(define (sort-name ts)
					(lets ((s ts2 (ident ts)))
						(if (env-sort env s) (values s ts2) (fail 'undeclared (off ts) "unknown sort " s))))

				# type: SORT DEP ..., deps checked against ctx
				(define (type ts ctx)
					(lets ((s ts (sort-name ts)))
						(let loop ((ts ts) (deps '()))
							(if (id? (car ts))
								(let* ((x (tok-value (car ts))) (v (get ctx x #f)))
									(cond
										((not v) (fail 'undeclared (off ts) "unknown variable " x))
										((not (eq? (car v) 'bound)) (fail 'binder (off ts) "dependency " x " is not a bound variable"))
										(else (loop (cdr ts) (cons x deps)))))
								(values (list s (reverse deps)) ts)))))

				# Binder groups. kind: term, def, assert. Result: args, dummies, hyps (reversed), ctx
				(define (binders ts kind)
					(let loop ((ts ts) (args '()) (dummies '()) (hyps '()) (ctx empty))
						(let ((t (car ts)))
							(cond
								((sym? t c-colon) (values (reverse args) (reverse dummies) (reverse hyps) ctx (cdr ts)))
								((or (sym? t c-lparen) (sym? t c-lbrace))
									(let ((curly (sym? t c-lbrace)))
										(let names ((ts (cdr ts)) (ns '()))
											(cond
												((sym? (car ts) c-colon)
													(lets ((args dummies hyps ctx ts (group (reverse ns) curly (cdr ts) kind args dummies hyps ctx)))
														(loop (expect ts (if curly c-rbrace c-rparen)) args dummies hyps ctx)))
												((sym? (car ts) c-dot)
													(lets ((x ts2 (ident (cdr ts)))) (names ts2 (cons (list x #t (off ts)) ns))))
												((sym? (car ts) c-under) (names (cdr ts) (cons (list '_ #f (off ts)) ns)))
												(else (lets ((x ts2 (ident ts))) (names ts2 (cons (list x #f (off ts)) ns))))))))
								(else (bad-token ts "a binder or :"))))))

				(define (fresh ctx x pos)
					(if (and (not (eq? x '_)) (get ctx x #f))
						(fail 'binder pos "variable " x " occurs twice")
						x))

				(define (group ns curly ts kind args dummies hyps ctx)
					(if (eq? (tok-kind (car ts)) 'math)
						(begin
							(if (not (eq? kind 'assert)) (fail 'binder (off ts) "hypotheses are only allowed in axioms and theorems"))
							(if curly (fail 'binder (off ts) "hypotheses are only allowed in ( ) binders"))
							(let ((e (provable-formula (car ts) ctx)))
								(values args dummies
									(fold (lambda (hyps n)
											(if (cadr n) (fail 'binder (caddr n) "dummies are only allowed in defs"))
											(fresh-hyp hyps ctx (car n) (caddr n))
											(cons (list (car n) e) hyps))
										hyps ns)
									ctx (cdr ts))))
						(lets ((ty ts (type ts ctx)) (sort (car ty)) (mods (env-sort env sort)))
							(if (pair? hyps) (fail 'binder (off ts) "hypotheses must follow variables"))
							(let loop ((ns ns) (args args) (dummies dummies) (ctx ctx))
								(if (null? ns)
									(values args dummies hyps ctx ts)
									(lets ((n (car ns)) (x (car n)) (dummy (cadr n)) (pos (caddr n)))
										(fresh ctx x pos)
										(cond
											(dummy
												(cond
													((not (eq? kind 'def)) (fail 'binder pos "dummies are only allowed in defs"))
													((pair? (cadr ty)) (fail 'binder pos "dummy " x " cannot have dependencies"))
													((memq 'strict mods) (fail 'binder pos "strict sort " sort " has no bound variables"))
													((memq 'free mods) (fail 'binder pos "free sort " sort " has no dummy variables")))
												(loop (cdr ns) args (cons (list x sort) dummies) (put ctx x (cons 'dummy sort))))
											(curly
												(cond
													((pair? (cadr ty)) (fail 'binder pos "bound variable " x " cannot have dependencies"))
													((memq 'strict mods) (fail 'binder pos "strict sort " sort " has no bound variables")))
												(loop (cdr ns) (cons (list 'bound x sort '()) args) dummies
													(if (eq? x '_) ctx (put ctx x (cons 'bound sort)))))
											(else
												(loop (cdr ns) (cons (list 'reg x sort (cadr ty)) args) dummies
													(if (eq? x '_) ctx (put ctx x (cons 'reg sort))))))))))))

				(define (fresh-hyp hyps ctx x pos)
					(if (and (not (eq? x '_)) (or (get ctx x #f) (assq x hyps)))
						(fail 'binder pos "hypothesis " x " occurs twice")))

				(define (ret-sort ty pos)
					(if (memq 'pure (env-sort env (car ty)))
						(fail 'binder pos "pure sort " (car ty) " has no term constructors")
						ty))

				# term NAME binders : type > ... > type ;
				(define (term-stmt ts)
					(lets ((args dummies hyps ctx ts (binders ts 'term)))
						(let loop ((ts ts) (args (reverse args)))
							(lets ((pos (off ts)) (ty ts (type ts ctx)))
								(if (sym? (car ts) c-gt)
									(loop (cdr ts) (cons (list 'reg '_ (car ty) (cadr ty)) args))
									(begin
										(end ts)
										(list 'term name (reverse args) (ret-sort ty pos))))))))

				# def NAME binders : type (= formula)? ;
				(define (def-stmt ts)
					(lets ((args dummies hyps ctx ts (binders ts 'def)) (pos (off ts)) (ty ts (type ts ctx)) (ty (ret-sort ty pos)))
						(if (sym? (car ts) c-eq)
							(lets ((t ts (math (cdr ts))) (e s (formula t ctx)))
								(end ts)
								(list 'def name args ty dummies (coerce env e s (car ty) math-fail (tok-offset t))))
							(begin
								(end ts)
								(list 'def name args ty dummies #f)))))

				# axiom|theorem NAME binders : (type | formula) > ... > formula ;
				(define (assert-stmt kind ts)
					(lets ((args dummies hyps ctx ts (binders ts 'assert)))
						(let loop ((ts ts) (args (reverse args)) (hyps (reverse hyps)))
							(if (eq? (tok-kind (car ts)) 'math)
								(let ((e (provable-formula (car ts) ctx)) (ts (cdr ts)))
									(if (sym? (car ts) c-gt)
										(loop (cdr ts) args (cons (list '_ e) hyps))
										(begin
											(end ts)
											(list kind name (reverse args) (reverse hyps) e))))
								(lets ((pos (off ts)) (ty ts (type ts ctx)))
									(cond
										((pair? hyps) (fail 'binder pos "hypotheses must follow variables"))
										((not (sym? (car ts) c-gt)) (fail 'syntax pos "the statement of an axiom or theorem is a formula"))
										(else (loop (cdr ts) (cons (list 'reg '_ (car ty) (cadr ty)) args) hyps))))))))

				(define (term-of pos)
					(or (env-term env name) (fail 'undeclared pos "unknown term " name)))

				(define (constant ts)
					(lets ((t ts (math ts)) (toks (math-toks t)))
						(cond
							((not (= (length toks) 1)) (fail 'notation (tok-offset t) "a constant is 1 token"))
							((memq (caar toks) (list open-paren close-paren)) (fail 'notation (tok-offset t) "( and ) are reserved"))
							(else (values (caar toks) ts)))))

				# prefix|infixl|infixr NAME : constant prec PREC ;
				(define (simple-notation kind pos ts)
					(term-of pos)
					(lets ((tok ts (constant (expect ts c-colon)))
							(ts (if (id? (car ts) 'prec) (cdr ts) (bad-token ts "prec")))
							(p ts (prec ts)))
						(end ts)
						(list kind name tok p)))

				# notation NAME binders : type = (constant : prec) literal ... ;
				(define (general-notation pos ts)
					(let ((d (term-of pos)))
						(lets ((args dummies hyps ctx ts (binders ts 'term)) (ty ts (type ts ctx)))
							(if (not (equal? (shape args ty) (shape (term-args d) (term-ret d))))
								(fail 'notation pos "the binders do not match term " name))
							(let loop ((ts (expect ts c-eq)) (lits '()))
								(cond
									((sym? (car ts) c-lparen)
										(lets ((tok ts (constant (cdr ts))) (p ts (prec (expect ts c-colon))))
											(loop (expect ts c-rparen) (cons (list 'const tok p) lits))))
									((id? (car ts))
										(let ((x (tok-value (car ts))))
											(cond
												((null? lits) (fail 'notation (off ts) "a notation starts with a constant"))
												((not (memq x (map binder-name args))) (fail 'undeclared (off ts) "unknown variable " x))
												((member (list 'var x) lits) (fail 'notation (off ts) "variable " x " occurs twice"))
												(else (loop (cdr ts) (cons (list 'var x) lits))))))
									(else
										(end ts)
										(let ((used (map cadr (filter (lambda (l) (eq? (car l) 'var)) lits))))
											(for-each
												(lambda (b)
													(if (not (memq (binder-name b) used))
														(fail 'notation pos "variable " (binder-name b) " is not in the notation")))
												args))
										(list 'notation name args ty (reverse lits))))))))

				# coercion NAME : SORT > SORT ;
				(define (coercion-stmt pos ts)
					(term-of pos)
					(lets ((from ts (sort-name (expect ts c-colon))) (to ts (sort-name (expect ts c-gt))))
						(end ts)
						(list 'coercion name from to)))

				# pos: of the name; for sort the modifiers instead
				(lambda (kind pos ts)
					(case kind
						((term) (term-stmt ts))
						((def) (def-stmt ts))
						((axiom theorem) (assert-stmt kind ts))
						((prefix infixl infixr) (simple-notation kind pos ts))
						((notation) (general-notation pos ts))
						((coercion) (coercion-stmt pos ts))
						((sort) (end ts) (list 'sort name pos)))))

			(define (delimiter-stmt ts)
				(define (chars t)
					(map
						(lambda (x)
							(let ((bytes (string->bytes (symbol->string (car x)))))
								(if (= (length bytes) 1)
									(car bytes)
									(fail 'notation (cdr x) "a delimiter is 1 character"))))
						(math-toks t)))
				(lets ((l ts (math ts)))
					(if (eq? (tok-kind (car ts)) 'math)
						(lets ((r ts (math ts))) (end ts) (list 'delimiter (chars l) (chars r)))
						(begin (end ts) (list 'delimiter (chars l) #f)))))

			(define (inout-stmt kind ts)
				(lets ((k ts (ident ts)))
					(let loop ((ts (expect ts c-colon)) (items '()))
						(cond
							((id? (car ts)) (loop (cdr ts) (cons (tok-value (car ts)) items)))
							((eq? (tok-kind (car ts)) 'math)
								(let ((t (car ts)))
									(lets ((e s (parse-math env empty (math-toks t) (math-end t) (lambda (kind off m) (raise kind off k m)))))
										(loop (cdr ts) (cons (list 'math e) items)))))
							(else (end ts) (list kind k (reverse items)))))))

			(define (import-stmt ts)
				(if (eq? (tok-kind (car ts)) 'str)
					(begin (end (cdr ts)) (list 'import (tok-value (car ts))))
					(bad-token ts "a string")))

			(define (sort-modifiers-then ts mods allowed)
				(cond
					((id? (car ts) 'sort)
						(lets ((x ts (ident (cdr ts)))) ((in x) 'sort mods ts)))
					((and (id? (car ts)) (memq (tok-value (car ts)) allowed))
						(let ((m (tok-value (car ts))))
							(sort-modifiers-then (cdr ts) (append mods (list m)) (cdr (memq m allowed)))))
					((pair? mods) (bad-token ts "a sort modifier in the order pure strict provable free, or sort"))
					(else (bad-token ts "a statement"))))

			(let ((t (car ts)))
				(if (id? t)
					(let ((kw (tok-value t)))
						(case kw
							((term def axiom theorem prefix infixl infixr notation coercion)
								(lets ((x ts2 (ident (cdr ts)))) ((in x) kw (off (cdr ts)) ts2)))
							((delimiter) (delimiter-stmt (cdr ts)))
							((input output) (inout-stmt kw (cdr ts)))
							((import) (import-stmt (cdr ts)))
							(else (sort-modifiers-then ts '() sort-modifiers))))
					(bad-token ts "a statement"))))

		# The declared name, for errors raised before the statement is understood
		(define (statement-name stmt)
			(let ((first (car stmt)) (next (if (pair? (cdr stmt)) (cadr stmt) (car stmt))))
				(cond
					((and (id? first 'term 'def 'axiom 'theorem 'prefix 'infixl 'infixr 'notation 'coercion) (id? next))
						(tok-value next))
					((id? first 'pure 'strict 'provable 'free 'sort)
						(let loop ((ts stmt))
							(cond
								((or (null? ts) (null? (cdr ts))) #f)
								((and (id? (car ts) 'sort) (id? (cadr ts))) (tok-value (cadr ts)))
								(else (loop (cdr ts))))))
					(else #f))))

		# env atoms bv toks -> fault | (DECL REST ATOMS); DECL #false at the end of the file
		(define (parse-statement env atoms bv toks)
			(if (eq? (tok-kind (car toks)) 'eof)
				(list #f toks atoms)
				(lets ((stmt rest (split-statement toks))
						(first (car stmt))
						(notation? (id? first 'prefix 'infixl 'infixr 'notation 'delimiter))
						(maths atoms (tokenize-math bv stmt (if notation? delims-empty (env-delims env)) atoms)))
					(let ((r (call/cc
								(lambda (k)
									(list (statement env bv stmt maths (lambda (kind off name m) (k (make-fault kind off name m))))
										rest atoms)))))
						(if (fault? r) (fault-in r (statement-name stmt)) r)))))))
