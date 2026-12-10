# The 120-goal workload of owl/prototype on a term store of (ya store): per goal, the walk's proof
# is replayed as refine would, each axiom instantiated with fresh metavariables and its conclusion
# unified with the goal, the hypotheses becoming the subgoals. Before that, injected failures run
# under a checkpoint that is rolled back. A goal's result holds only numbers and symbols, so the
# results of 2 stores compare with equal?

(define-library (bench)

	(export
		setup             # store env → ctx st
		run-goal          # store ctx st goal → result st
		export-terms)     # store st (term ...) → records roots, the terms as a DAG

	(import (owl toplevel) (ya store) (walk))

	(begin

		(define names '(mz Tb0 Tb1 ms pAdd pMul im eq pNat dbl poly))
		(define bad-head 999) # in no statement

		# name → head, in the prototype's order
		(define (symbols defs)
			(let loop ((xs (append names (map car defs))) (i 1) (tab empty))
				(cond
					((null? xs) tab)
					((get tab (car xs) #f) (loop (cdr xs) i tab))
					(else (loop (cdr xs) (+ i 1) (put tab (car xs) i))))))

		(define (head syms name)
			(or (get syms name #f) (error "bench: no head for" name)))

		# a compiled term: symbols are constants, -1-i is formal i
		(define (build S syms st t)
			(cond
				((number? t) ((store-formal S) st (- -1 t)))
				((symbol? t) ((store-app S) st (head syms t) #n))
				(else
					(let loop ((ts (cdr t)) (xs #n) (st st))
						(if (null? ts)
							((store-app S) st (head syms (car t)) (reverse xs))
							(lets ((x st (build S syms st (car ts))))
								(loop (cdr ts) (cons x xs) st)))))))

		(define (build-list S syms st ts)
			(if (null? ts)
				(values #n st)
				(lets ((x st (build S syms st (car ts))) (xs st (build-list S syms st (cdr ts))))
					(values (cons x xs) st))))

		(define (app S syms st name args) ((store-app S) st (head syms name) args))

		# ctx: (syms axioms defs), axioms: name → (nvars concl hyps) as templates
		(define (setup S env)
			(lets ((st ((store-start S)))
						(syms (symbols (cadr env)))
						(st (fold
								(λ (st d)
									(lets ((body st (build S syms st (compile-term (caddr d) (var-alist (cadr d) 0)))))
										((store-define S) st (head syms (car d)) body)))
								st (cadr env)))
						(axs st
							(let loop ((axs (car env)) (tab empty) (st st))
								(if (null? axs)
									(values tab st)
									(lets ((ax (car axs)) (al (var-alist (cadr ax) 0))
											(concl st (build S syms st (compile-term (cadddr ax) al)))
											(hyps st (build-list S syms st (map (λ (h) (compile-term h al)) (caddr ax)))))
										(loop (cdr axs) (put tab (car ax) (list (length al) concl hyps)) st))))))
				(values (list syms axs (def-table (cadr env))) st)))

		(define (fresh-n S st n)
			(if (eq? n 0)
				(values #n st)
				(lets ((m st ((store-fresh S) st)) (ms st (fresh-n S st (- n 1))))
					(values (cons m ms) st))))

		# proof p of ty: st metas → st metas, the metavariables made, newest first
		(define (plan S axs st p ty metas)
			(lets ((name (if (pair? p) (car p) p))
						(ax (or (get axs name #f) (error "bench: no axiom" name)))
						(ms st (fresh-n S st (car ax)))
						(c st ((store-instance S) st (cadr ax) ms))
						(r st ((store-unify S) st c ty)))
				(if (not (eq? r #true))
					(error "bench: a step of a valid proof failed:" (list name r)))
				(let loop ((hyps (caddr ax)) (subs (if (pair? p) (cdr p) #n)) (st st) (metas (append (reverse ms) metas)))
					(cond
						((and (null? hyps) (null? subs)) (values st metas))
						((or (null? hyps) (null? subs)) (error "bench: wrong subproof count" p))
						(else
							(lets ((h st ((store-instance S) st (car hyps) ms))
										(st metas (plan S axs st (car subs) h metas)))
								(loop (cdr hyps) (cdr subs) st metas)))))))

		# DAG of the terms, children first: records (head id ...), (meta i), (lvar i), (formal i) and
		# the root ids; memoized on the dereferenced term, so equal store graphs give equal records
		(define (export-terms S st ts)
			# recs: (count . records), newest first
			(define (ex t memo recs)
				(lets ((t ((store-deref S) st t)) (seen (get memo t #f)))
					(if seen
						(values (car seen) (cdr seen) memo recs)
						(lets ((kind x args ((store-view S) st t))
									(ids size memo recs
										(let loop ((args args) (ids #n) (size 1) (memo memo) (recs recs))
											(if (null? args)
												(values (reverse ids) size memo recs)
												(lets ((id s memo recs (ex (car args) memo recs)))
													(loop (cdr args) (cons id ids) (+ size s) memo recs)))))
									(rec (if (eq? kind 'app) (cons x ids) (list kind x)))
									(id (+ (car recs) 1)))
							(values id size (put memo t (cons id size)) (cons id (cons rec (cdr recs))))))))
			(let loop ((ts ts) (roots #n) (sizes 0) (memo empty) (recs (cons 0 #n)))
				(if (null? ts)
					(values (reverse (cdr recs)) (reverse roots) sizes)
					(lets ((id size memo recs (ex (car ts) memo recs)))
						(loop (cdr ts) (cons id roots) (+ sizes size) memo recs)))))

		# a unify result with its terms as a DAG
		(define (outcome S st r)
			(if (eq? r #true)
				r
				(lets ((recs roots size (export-terms S st (cdr r))))
					(list (car r) recs roots))))

		(define (expect what r)
			(if (not (if (symbol? what) (and (pair? r) (eq? (car r) what)) (eq? r what)))
				(error "bench: an injected case gave" (list 'expected what 'got r))))

		# wrong conclusion, occurs check through an alias, rollback over nested checkpoints
		(define (inject S syms st ty e)
			(lets ((unify (store-unify S))
						(k0 st ((store-checkpoint S) st))
						(v st ((store-fresh S) st))
						(bad st ((store-app S) st bad-head #n))
						(wrong st (app S syms st 'eq (list v bad)))
						(wrong st (unify st wrong ty))
						(a st ((store-fresh S) st))
						(b st ((store-fresh S) st))
						(msb st (app S syms st 'ms (list b)))
						(alias st (unify st a msb))
						(mz st (app S syms st 'mz #n))
						(pa st (app S syms st 'pAdd (list mz a)))
						(cycle st (unify st b pa))
						(failures (list (outcome S st wrong) (outcome S st cycle)))
						(n0 ((store-stats S) st))
						(k1 st ((store-checkpoint S) st))
						(c st ((store-fresh S) st))
						(ee st (build S syms st e))
						(r1 st (unify st c ee))
						(k2 st ((store-checkpoint S) st))
						(d st ((store-fresh S) st))
						(msc st (app S syms st 'ms (list c)))
						(r2 st (unify st d msc))
						(k3 st ((store-checkpoint S) st))
						(st ((store-commit S) st k3))
						(k4 st ((store-checkpoint S) st))
						(msd st (app S syms st 'ms (list d)))
						(msee st (app S syms st 'ms (list ee)))
						(msmsee st (app S syms st 'ms (list msee)))
						(r3 st (unify st msd msmsee))
						(n1 ((store-stats S) st))
						(st ((store-rollback S) st k1))
						(n2 ((store-stats S) st))
						(st ((store-rollback S) st k0)))
				(expect 'clash wrong)
				(expect #true alias)
				(expect 'occurs cycle)
				(for-each (λ (r) (expect #true r)) (list r1 r2 r3))
				(if (not (equal? (cddr n0) (cddr n2)))
					(error "bench: a rollback left metavariables or terms" (list n0 n2)))
				(values
					(append failures (list n0 n1 n2))
					st)))

		# goal: (name e v) → (v proof-nodes injected stats0 stats1 records roots expanded stats2)
		(define (run-goal S ctx st goal)
			(lets ((syms (car ctx)) (axs (cadr ctx)) (defs (caddr ctx))
						(e (cadr goal))
						(v p _ (ev e '() defs))
						(k st ((store-checkpoint S) st))
						(ty st (build S syms st (list 'eq e (caddr goal))))
						(injected st (inject S syms st ty e))
						(s0 ((store-stats S) st))
						(st metas (plan S axs st p ty #n))
						(s1 ((store-stats S) st))
						(recs roots expanded (export-terms S st (reverse metas)))
						(st ((store-rollback S) st k)))
				(values (list v (sz p) injected s0 s1 recs roots expanded ((store-stats S) st)) st)))))
