# The generated theorems of a program proven in jobs of (ya par), a batch at a time, for run-decls's
# 'theorem-jobs. A job proves a chunk of consecutive theorems on what they mention, transitively but for
# the values far below, of the declarations before them, so it holds neither the others nor their proofs. It
# gives back the MMB objects of its theorems; the run proves those it has none of itself, in their place, and reports
# what is wrong with them.
#
# With a result cache a batch's theorems are looked up first, and those proven are written when it ends, so a
# run that is stopped goes on from its last batch; the run then keeps no objects but reads each at
# the link. The key of a theorem covers what its job's result depends on:
# - the code: the key of this library, which covers all it imports, and the binary; the options of the run
#   that a result depends on, and a digest of those in scope, which covers the code of their procedures
# - the sorts of the environment
# - the theorem as generated: its name, visibility, statement and proof
# - the hash of each declaration it mentions: of its text, but a theorem's proof, and the hashes of those it
#   mentions, so of all below it; and those of the coercions in scope
# The order of the declarations is not covered: conversion unfolds the later of 2 defs first, so after
# defs are swapped an entry may hold another proof than a run with no cache finds, of the same statement

(define-library (core thm-jobs)
	(import (owl toplevel) (mm0 env) (core error) (core context) (core elab) (core entry)
		(only (out mmb) mmb-object?) (only (ya cache) cache-key) (only (ya fasl) fasl-encode) (only (ya hash) blake3)
		(only (ya par) par-try par-digest))
	(export theorem-jobs)
	(begin
		# theorems of a chunk, and chunks of a batch per thread
		(define chunk-size 32)
		(define chunks-per-thread 8)

		# an item (KIND NAME VIS DECL PROOF) as run-decls takes them
		(define (item-decl x) (cadddr x))
		(define (item-proof x) (car (list-ref x 4)))
		(define (theorem? x) (eq? (car x) 'theorem))

		# a proof a job can take: data with no text, which needs the notations, and no steps, which need
		# the tactics
		(define (job-proof? p)
			(define (plain? p)
				(if (pair? p) (and (plain? (car p)) (plain? (cdr p))) (or (symbol? p) (null? p) (number? p))))
			(and (plain? p) (not (and (pair? p) (eq? (car p) ':steps)))))

		(define (provable? x) (and (theorem? x) (job-proof? (item-proof x))))

		# DECLS as an item that declares them
		(define (declared ds) (list 'cached "job" #f "" (cons '() (map (λ (d) (list 'pub d)) ds))))

		# A def without arguments is a value, such as the rest of a long list, whose body names the next: a job
		# has the bodies of those up to a depth below what its theorems name, and those below are closed
		# (core context), so what it gets does not grow with the program. A theorem that would unfold one fails
		# there, has no outcome and goes to a job again, open-more times as deep, so a job gives the proof that
		# all bodies would
		(define open-depth 2)
		(define open-more 8)
		# a chunk with a long proof is a try ahead, as each may go through most of it; all bodies would be most of the program
		(define long-proof 4096)

		# n less the pairs of p, 0 at least
		(define (less-pairs p n) (if (and (pair? p) (> n 0)) (less-pairs (cdr p) (less-pairs (car p) (- n 1))) n))
		(define (depth-for xs depth)
			(if (any (λ (x) (= (less-pairs (item-proof (cdr x)) long-proof) 0)) xs) (* depth open-more) depth))

		(define (value? d) (and (eq? (car d) 'def) (null? (caddr d)) (null? (list-ref d 4)) (list-ref d 5) #t))
		(define (closed d) (list 'def (cadr d) (caddr d) (cadddr d) '() #true))

		# What theorems xs, (NUMBER . ITEM) ..., of the batch and names more mention, transitively, that is
		# declared before each: (values DECLS ITEMS CLOSED?), DECLS of env, ITEMS ((NUMBER . DECL) ...) of the
		# batch in its order but for xs, CLOSED? whether a value below depth has no body. near is an ff of
		# name → (NUMBER . ITEM)
		(define (mentioned env near more depth xs)
			(define own (fold (λ (ff x) (put ff (car x) #t)) empty xs))
			# acc: (SEEN DECLS ITEMS BELOW), BELOW the values met, (NUMBER . DECL) ..., NUMBER 0 for one of env;
			# what x mentions is declared before item number limit
			(define (walk x limit acc)
				(cond
					((pair? x) (walk (cdr x) limit (walk (car x) limit acc)))
					((or (not (symbol? x)) (get (car acc) x #f)) acc)
					(else
						(lets ((item (get near x #f)) (n (if (and item (< (car item) limit)) (car item) 0))
								(d (if (> n 0) (item-decl (cdr item)) (or (env-term env x) (env-thm env x))))
								(acc (if d (cons (put (car acc) x #t) (cdr acc)) acc)))
							(cond
								((or (not d) (get own n #f)) acc)
								((value? d) (list (car acc) (cadr acc) (caddr acc) (cons (cons n d) (cadddr acc))))
								(else (walk d n (take-in n d acc))))))))
			(define (take-in n d acc)
				(if (> n 0)
					(list (car acc) (cadr acc) (cons (cons n d) (caddr acc)) (cadddr acc))
					(list (car acc) (cons d (cadr acc)) (caddr acc) (cadddr acc))))
			# the values met, level by level, so that each has its least depth
			(define (levels depth acc closed?)
				(if (null? (cadddr acc))
					(values (cadr acc) (sort (λ (a b) (< (car a) (car b))) (caddr acc)) closed?)
					(let ((below (cadddr acc)) (acc (list (car acc) (cadr acc) (caddr acc) '())))
						(levels (- depth 1)
							(fold
								(λ (acc nd)
									(lets ((n d nd) (d (if (= depth 0) (closed d) d))) (walk d n (take-in n d acc))))
								acc below)
							(or closed? (= depth 0))))))
			(define roots
				(fold (λ (acc x) (walk (cons (item-decl (cdr x)) (item-proof (cdr x))) (car x) acc))
					(walk more 0 (list empty '() '() '())) xs))
			(levels depth roots #f))

		# the coercions in scope of ctx, each once, which terms need though they do not mention them
		(define (coercions ctx)
			(define (add acc d)
				(cond
					((eq? (car d) 'file) (fold add acc (cddr d)))
					((and (eq? (decl-kind d) 'coercion) (not (get (car acc) (decl-name d) #f)))
						(cons (put (car acc) (decl-name d) #t) (cons d (cdr acc))))
					(else acc)))
			(reverse (cdr (fold add
				(fold (λ (acc unit) (fold add acc (get (or (ctx-get ctx 'own) empty) unit '()))) (cons empty '()) (reverse (ctx-get ctx 'order)))
				(reverse (ctx-get ctx 'steps))))))

		# what proofs may come to cite without naming it: extra-args apply modus ponens, as MM1's
		# refine-extra-args; the run proves what cites more
		(define (hidden options) (if (get options 'extra-args #f) '(ax_mp) '()))

		# (CLOSED? . ITEMS), the items the job of theorems xs, (NUMBER . ITEM) ..., runs, CLOSED? as mentioned has it
		(define (job-items env sorts coes near more depth xs)
			(lets ((decls items closed? (mentioned env near (append coes more) depth xs))
					(term? (λ (d) (memq (decl-kind d) '(term def))))
					(terms (sort (λ (a b) (< (env-term-rank env (decl-name a)) (env-term-rank env (decl-name b)))) (filter term? decls))))
				(ilist closed? (declared (append sorts terms coes (remove term? decls)))
					(let merge ((bs items) (xs xs))
						(cond
							((null? xs) '())
							((and (pair? bs) (< (car (car bs)) (car (car xs)))) (cons (declared (list (cdr (car bs)))) (merge (cdr bs) xs)))
							(else (cons (cdr (car xs)) (merge bs (cdr xs)))))))))

		# ((NAME STEPS :object PIECES SHARED) ...) of the theorems of items proven
		(define (prove-items S run items)
			(lets ((outs pubs prof (run-decls run S items)))
				(foldr
					(λ (o out)
						(if (and (not (error? o)) (pair? (cadr o)) (eq? (car (cadr o)) ':object)) (cons (cons (car o) (cons (caddr o) (cadr o))) out) out))
					'() outs)))

		# the items ds starts with that jobs take, up to limit theorems: (values ITEMS THEOREMS NEAR TAIL),
		# THEOREMS those to prove, ((NUMBER . ITEM) ...), near as mentioned has it, the first of a name
		(define (batch-of ds limit)
			(let loop ((ds ds) (i 1) (n 0) (near empty) (items '()) (theorems '()))
				(if (or (= n limit) (null? ds) (not (value-item? (car ds))))
					(values (reverse items) (reverse theorems) near ds)
					(let ((x (car ds)))
						(loop (cdr ds) (+ i 1) (if (theorem? x) (+ n 1) n)
							(if (get near (cadr x) #f) near (put near (cadr x) (cons i x)))
							(cons x items) (if (provable? x) (cons (cons i x) theorems) theorems))))))

		(define (chunks-of xs)
			(let loop ((xs xs) (n 0) (chunk '()) (out '()))
				(cond
					((null? xs) (reverse (if (null? chunk) out (cons (reverse chunk) out))))
					((= n chunk-size) (loop xs 0 '() (cons (reverse chunk) out)))
					(else (loop (cdr xs) (+ n 1) (cons (car xs) chunk) out)))))

		# --Keys

		(define (digest x) (blake3 (fasl-encode x)))

		# the names declaration d refers to: the head of each term, and a symbol that stands alone unless it is
		# a variable of d. A variable may be named as a later declaration is, so to take it for a name could
		# make a hash depend on itself. Not the sorts, which may be named as a def is: each key has them all
		(define (decl-refs d)
			(define args (caddr d))
			(define dummies (if (eq? (car d) 'def) (list-ref d 4) '()))
			(define locals
				(fold (λ (ff b) (put ff (car b) #t)) (fold (λ (ff b) (put ff (binder-name b) #t)) empty args) dummies))
			(define (exprs out es) (if (pair? es) (exprs (expr out (car es)) (cdr es)) out))
			(define (expr out e)
				(cond
					((symbol? e) (if (get locals e #f) out (cons e out)))
					((pair? e) (exprs (if (symbol? (car e)) (cons (car e) out) (expr out (car e))) (cdr e)))
					(else out)))
			(case (car d)
				((axiom theorem) (expr (exprs '() (map cadr (cadddr d))) (list-ref d 4)))
				((def) (expr '() (list-ref d 5)))
				(else '())))

		# whether d, which a generator made, has the parts decl-refs takes; the run stops at one that has not
		(define (shaped? d)
			(define (lists? xs n) (and (list? xs) (all (λ (x) (and (list? x) (= (length x) n))) xs)))
			(and (list? d) (> (length d) 4) (lists? (caddr d) 4)
				(if (eq? (car d) 'def)
					(and (= (length d) 6) (pair? (cadddr d)) (lists? (list-ref d 4) 2))
					(and (= (length d) 5) (lists? (cadddr d) 2)))))

		# the hashes in memo, name → hash, of names, each once in order; those of no declaration have none
		(define (hashes memo names)
			(let loop ((names names) (seen empty) (out '()))
				(cond
					((null? names) (reverse out))
					((get seen (car names) #f) (loop (cdr names) seen out))
					(else (let ((h (get memo (car names) #f))) (loop (cdr names) (put seen (car names) #t) (if h (cons h out) out)))))))

		# the hash of declaration d when memo has those of refs, what it refers to
		(define (decl-hash memo d refs) (digest (cons d (hashes memo refs))))

		# memo with the hashes of names, those of env with what they refer to
		(define (hash-names memo env names)
			(fold
				(λ (memo name)
					(if (get memo name #f) memo
						(let ((d (or (env-term env name) (env-thm env name))))
							(if (not d) memo
								(lets ((refs (decl-refs d)) (memo (hash-names memo env refs)))
									(put memo name (decl-hash memo d refs)))))))
				memo names))

		(define (symbols x out)
			(cond ((pair? x) (symbols (cdr x) (symbols (car x) out))) ((symbol? x) (cons x out)) (else out)))

		# the key of each theorem of items in a run whose keys share common: (values MEMO KEYS), KEYS an
		# ff of the item's number → key; none from an item on that is no declaration
		(define (batch-keys memo env common items)
			(let loop ((xs items) (i 1) (memo memo) (keys empty))
				(if (or (null? xs) (not (shaped? (item-decl (car xs)))))
					(values memo keys)
					(lets ((x (car xs)) (name (cadr x)) (d (item-decl x)) (refs (decl-refs d))
							(names (if (provable? x) (symbols (item-proof x) refs) '()))
							(memo (hash-names memo env (append names refs)))
							(keys (if (provable? x) (put keys i (cache-key "elab/theorem" 1 (list common x (hashes memo names)))) keys)))
						(loop (cdr xs) (+ i 1) (if (get memo name #f) memo (put memo name (decl-hash memo d refs))) keys)))))

		# --Entries: (STEPS OBJECT SHARED)

		(define (read-outcome cache key d)
			(let ((v (and key (read-entry cache key))))
				(and (list? v) (= (length v) 3) (number? (car v)) (number? (caddr v)) (list? (cadr v)) (pair? (cadr v))
					(mmb-object? (cadr v) d) v)))

		# an outcome in the cache: its object is read when it is linked
		(define (stored cache key d v)
			(list (car v) ':object (list (list 'stored (decl-name d) (λ () (let ((v (read-outcome cache key d))) (and v (cadr v)))))) (caddr v)))

		# o, (STEPS :object (OBJECT) SHARED), stored; as it is when it cannot be written
		(define (store cache key d o)
			(let ((v (list (car o) (car (caddr o)) (cadddr o))))
				(if (and key (write-entry cache key v)) (stored cache key d v) o)))

		# the options of a run that a job gets, which its key covers
		(define job-options '(store fuel format))

		# run's 'theorem-jobs for threads threads, with the entries of memo, (CACHE . WHAT-MAKES-THEM) or
		# #false: RUN CTX DS → (values CTX (TAIL . OUTCOMES) HITS), the batch that items ds, which start with
		# one of a value, begin with: TAIL the items after it, OUTCOMES an ff of the name of each theorem of
		# it proven → (STEPS . OUTCOME), HITS how many the cache had. ctx's hashes are those of keys
		(define (theorem-jobs S threads memo)
			(λ (run ctx ds)
				(lets ((items theorems near tail (batch-of ds (* threads chunks-per-thread chunk-size)))
						(env (ctx-get ctx 'env))
						(sorts (map (λ (s) (list 'sort s (env-sort env s))) (car (env-names env))))
						(coes (coercions ctx))
						(more (hidden (ctx-get ctx 'options)))
						# by name, as an ff's order is not the same in each process
						(options
							(map (λ (kv) (list 'option #f (car kv) "" (cdr kv)))
								(sort (λ (a b) (string<? (symbol->string (car a)) (symbol->string (car b)))) (ff->list (ctx-get ctx 'options)))))
						(jrun (fold (λ (ff k) (put ff k (opt run k))) (list->ff '((objects . #t) (silent . #t))) job-options))
						(job (λ (items) (prove-items S jrun (append options items))))
						(cache (and memo (car memo)))
						(hashed keys
							(if memo
								(lets ((names (append more (symbols (map cddr coes) '()))) (hashed (hash-names (or (ctx-get ctx 'hashes) empty) env names))
										(image (par-digest (λ (_) options))))
									(batch-keys hashed env (digest (list (cdr memo) (map (λ (k) (opt run k)) job-options) image sorts coes (hashes hashed names))) items))
								(values #f empty)))
						(key-of (λ (x) (get keys (car x) #f)))
						(hits (if memo (map (λ (x) (read-outcome cache (key-of x) (item-decl (cdr x)))) theorems) '()))
						(found
							(fold (λ (ff xv) (let ((x (car xv)) (v (cdr xv))) (if v (put ff (cadr (cdr x)) (stored cache (key-of x) (item-decl (cdr x)) v)) ff)))
								empty (zip cons theorems hits)))
						(todo (filter (λ (x) (not (get found (cadr (cdr x)) #f))) theorems))
						(by-name (fold (λ (ff x) (if (get ff (cadr (cdr x)) #f) ff (put ff (cadr (cdr x)) x))) empty todo))
						(put-outcome
							(λ (ff o)
								(let ((x (get by-name (car o) #f)))
									(put ff (car o) (if memo (store cache (key-of x) (item-decl (cdr x)) (cdr o)) (cdr o))))))
						(proven
							(let again ((todo todo) (depth open-depth) (found found))
								(lets ((chunks (chunks-of todo))
										(jobs (map (λ (xs) (job-items env sorts coes near more (depth-for xs depth) xs)) chunks))
										(found (fold (λ (ff r) (fold put-outcome ff (if r (car r) '()))) found (par-try job (map cdr jobs))))
										(left
											(foldr
												(λ (xj left) (if (cadr xj) (append (filter (λ (x) (not (get found (cadr (cdr x)) #f))) (car xj)) left) left))
												'() (zip cons chunks jobs))))
									(if (null? left) found (again left (* depth open-more) found))))))
					(values (ctx-put ctx 'hashes hashed) (cons tail proven) (length (filter (λ (v) v) hits))))))))
