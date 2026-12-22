# The context a declaration is elaborated in: an ff of
#   env     the MM0 environment of (mm0 env), for math and binders
#   heads   term or def name → store head, numbered in declaration order from 1
#   names   store head → name
#   thms    axiom or theorem name → (ARGS HYPS CONCL HYP-TEMPLATES CONCL-TEMPLATE), binders and
#           statements as in (mm0 env), templates as store terms over formals
#   defs    def name → (ARGS VALUE DUMMIES), VALUE #false when it does not unfold, :closed when it does but
#           its value is not here (core thm-jobs), so that what would unfold it fails
# Terms in the store: an app of a head, lvar i for binder i of the declaration being elaborated,
# formal i for binder i of a template, meta i. As S-expressions: (NAME ARG ...), the binder's name,
# ?i for a metavariable

(define-library (core context)
	(import (owl toplevel) (ya store) (mm0 env))
	(export
		ctx-empty ctx-get ctx-put
		ctx-head ctx-name ctx-add-head
		ctx-thm ctx-add-thm thm-args thm-hyps thm-concl thm-hyp-templates thm-concl-template
		ctx-def ctx-add-def ctx-rank
		build build-list unbuild unbuild-memo
		binder-vars meta-name meta-symbol? reserved-symbol?)
	(begin
		(define ctx-empty
			(list->ff
				(list (cons 'env env-empty) (cons 'heads empty) (cons 'names empty) (cons 'nheads 0)
					(cons 'thms empty) (cons 'defs empty))))

		(define (ctx-get c k) (get c k #f))
		(define (ctx-put c k v) (put c k v))

		(define (ctx-head c name) (get (ctx-get c 'heads) name #f))
		(define (ctx-name c head) (get (ctx-get c 'names) head #f))

		(define (ctx-add-head c name)
			(let ((h (+ 1 (ctx-get c 'nheads))))
				(pipe c
					(ctx-put 'nheads h)
					(ctx-put 'heads (put (ctx-get c 'heads) name h))
					(ctx-put 'names (put (ctx-get c 'names) h name)))))

		# a theorem the environment in scope has
		(define (ctx-thm c name) (and (env-thm (ctx-get c 'env) name) (get (ctx-get c 'thms) name #f)))
		(define (ctx-add-thm c name info) (ctx-put c 'thms (put (ctx-get c 'thms) name info)))
		(define (thm-args t) (list-ref t 0))
		(define (thm-hyps t) (list-ref t 1))
		(define (thm-concl t) (list-ref t 2))
		(define (thm-hyp-templates t) (list-ref t 3))
		(define (thm-concl-template t) (list-ref t 4))

		(define (ctx-def c name) (get (ctx-get c 'defs) name #f))
		# the order of 2 terms or defs: their ranks in the environment in scope
		(define (ctx-rank c name) (env-term-rank (ctx-get c 'env) name))
		(define (ctx-add-def c name info) (ctx-put c 'defs (put (ctx-get c 'defs) name info)))

		# binders → ff name → (mk i), mk making the store term of binder i
		(define (binder-vars S st binders mk)
			(let loop ((bs binders) (i 0) (vars empty) (st st))
				(if (null? bs)
					(values vars st)
					(lets ((t st (mk st i)))
						(loop (cdr bs) (+ i 1) (put vars (binder-name (car bs)) t) st)))))

		# the store terms of S-expressions es; vars: symbol → term
		(define (build-list S st c es vars)
			(define (build e st)
				(if (symbol? e)
					(values (or (get vars e #f) (error "build: no variable" e)) st)
					(lets ((args st (all-of (cdr e) st)))
						((store-app S) st (or (ctx-head c (car e)) (error "build: no term" (car e))) args))))
			(define (all-of es st)
				(if (null? es)
					(values '() st)
					(lets ((x st (build (car es) st)) (xs st (all-of (cdr es) st)))
						(values (cons x xs) st))))
			(all-of es st))

		(define (build S st c e vars)
			(lets ((ts st (build-list S st c (list e) vars)))
				(values (car ts) st)))

		(define (meta-name i) (string->symbol (string-append "?" (number->string i))))

		(define (meta-symbol? x)
			(and (symbol? x)
				(let ((s (symbol->string x)))
					(and (> (string-length s) 1) (eq? (string-ref s 0) #\?)))))

		# whether no variable or step can have the name x: it is empty, or refine terms have a meaning
		# for it
		(define (reserved-symbol? x)
			(let ((s (symbol->string x)))
				(or (equal? s "") (memq x '(by ! !! @ _ ? quote)) (meta-symbol? x) (eq? (string-ref s 0) #\:))))

		# the S-expression of store term t, as unbuild, with a memo of the S-expressions of terms:
		# (values e memo). Terms are hash-consed, so the memo holds for later terms while names and
		# metas do not change
		(define (unbuild-memo S st c t names metas memo)
			(define view (store-view S))
			(let walk ((t t) (memo memo) (k (λ (e memo) (values e memo))))
				(let ((old (get memo t #f)))
					(if old
						(k old memo)
						(lets ((kind x args (view st t)))
							(case kind
								((app)
									(let loop ((as args) (out '()) (memo memo))
										(if (null? as)
											(let ((e (cons (ctx-name c x) (reverse out))))
												(k e (put memo t e)))
											(walk (car as) memo (λ (e memo) (loop (cdr as) (cons e out) memo))))))
								((meta) (k (or (metas x) (meta-name x)) memo))
								(else (k (list-ref names x) memo))))))))

		# the S-expression of store term t: lvar and formal i are (list-ref names i), meta i is
		# (metas i) or ?i; the caller resolves t first if it wants bindings followed
		(define (unbuild S st c t names metas)
			(lets ((e memo (unbuild-memo S st c t names metas empty))) e))))
