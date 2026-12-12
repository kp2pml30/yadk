# MM1 compatibility for transpiled proof files (ELABORATOR.md E12.3, tools/mm1-transpile). MM1's
# builtins the transpiler maps to ya-lisp names need nothing here; this is the rest:
#   (fresh PRE)                    refine PRE, then every metavariable left is a new dummy auxN
#   (exact DUMMIES PROOF)          the proof term mm0-rs found, replay-checked only (E12.8)
#   (frozen-proof DUMMIES PROOF)   its MMU proof as it is, judged by mm0-rs and mm0-c only (E12.6)
#   (mm1-string X)  (mm1-nth N L)  MM1's ->string and nth (#undef past the end)
#   (mm1-atom? X)                  MM1's atom?, true of a dummy! value too
#   (mm1-dummy NAME SORT)          MM1's dummy!: (:dummy NAME SORT), which refine makes the dummy
#                                  NAME of SORT; unlike MM1 it does not shadow a variable NAME
# and, ported by hand, the Lisp of R0.2b's library/logic.mm1, MM1 tactics on hidden state that the
# transpiler maps here instead of translating. MM1 Lisp that reads or changes hidden state runs
# as tactics on the state, with the builtins of --Effects below (ELABORATOR.md E12.4)

(define-library (core mm1)
	(import (owl toplevel) (ya store) (mm0 env) (core error) (core context) (core tactic))
	(export fresh foldl foldl%m refine-extra-args exact frozen-proof mm1-string mm1-nth mm1-atom? mm1-dummy
		mm1-undef mm1-def? mm1-no-ref mm1-truthy mm1-not mm1-null? mm1-pair? mm1-fn? mm1-number? mm1-string? mm1-equal? mm1-map-lists mm1-apply-spread mm1-apply-variadic mm1-apply-variadic%m mm1-fix-variadic mm1-lazy mm1-efn mm1-call mm1-apply mm1-map mm1-error
		mm1-world-empty mm1-enter mm1-leave mm1-world-merge mm1-world-prune
		mm1-static-ref mm1-static-map mm1-ref? mm1-ref! mm1-get! mm1-set! mm1-atom-map! mm1-lookup mm1-insert!
		mm1-refine mm1-refine-value mm1-proof mm1-focus mm1-get-decl mm1-formula mm1-have
		mm1-get-goals mm1-set-goals mm1-goal-type mm1-get-mvars mm1-local-ctx mm1-infer-type mm1-pp
		mm1-goal? mm1-goal-value-type mm1-mvar? mm1-mvar-sort mm1-copy-span mm1-set-timeout mm1-set-stack-limit)
	(begin
		(define (fresh pre) (tac-then (refine pre) metas-to-dummies))

		(define (exact dummies proof) (list ':exact dummies proof))

		(define (frozen-proof dummies proof) (list ':frozen dummies proof))

		# MM1's #undef: truthy, equal only to itself
		(define mm1-undef (list 'undef))

		(define (dummy-value? x) (and (pair? x) (eq? (car x) ':dummy)))


		# the strings of a reversed list, joined
		(define (concat rev) (fold (λ (acc s) (string-append s acc)) "" rev))

		# a string as it is, anything else as MM1 prints it, strings inside quoted
		(define (mm1-string x)
			(define (show x top)
				(cond
					((string? x) (if top x (string-append "\"" x "\"")))
					((symbol? x) (symbol->string x))
					((number? x) (number->string x 10))
					((eq? x #t) "#t")
					((eq? x #f) "#f")
					((null? x) "()")
					((eq? x mm1-undef) "#undef")
					((dummy-value? x) (symbol->string (cadr x)))
					((pair? x)
						(let loop ((x (cdr x)) (acc (list (show (car x) #f) "(")))
							(cond
								((null? x) (concat (cons ")" acc)))
								((and (pair? x) (not (dummy-value? x))) (loop (cdr x) (ilist (show (car x) #f) " " acc)))
								(else (concat (ilist ")" (show x #f) " . " acc))))))
					(else (error "->string: a value MM1 prints in a way not mapped:" x))))
			(show x #t))

		# past the end of l is #undef, as in MM1
		(define (nth-value n l)
			(cond
				((not (pair? l)) mm1-undef)
				((= n 0) (car l))
				(else (nth-value (- n 1) (cdr l)))))

		# refine makes (:dummy NAME SORT) the dummy NAME of SORT at its first use
		(define (mm1-dummy name sort) (list ':dummy name sort))

		# logic.mm1: (def (foldl l z s) (if (null? l) z (foldl (tl l) (s z (hd l)) s)))
		(define (foldl l z s) (if (null? l) z (foldl (cdr l) (s z (car l)) s)))

		# logic.mm1's refine-extra-args, for (set-option F extra-args refine-extra-args): arguments
		# past a theorem's hypotheses are modus ponens steps
		(define (refine-extra-args e ps) (foldl ps e (λ (acc p) (list 'ax_mp p acc))))

		# --Effects. An effectful MM1 function becomes one returning a tactic: what MM1 reads from
		# hidden state it reads from the state, what it changes is threaded in it. A run's Lisp
		# world, an ff of heap (ref id → value) and next (the next fixnum id), follows the units as
		# their environments do (core file); a tactic's state carries it as heap, ref-next, ref-base (the
		# first id made since it entered: ids before it, and symbols, persist) and dirty (a
		# persisting ref was written)

		(define (defined? x) (not (eq? x mm1-undef)))

		# a function mm1-fix-variadic made, given (spread ARGS), takes ARGS as its arguments
		(define spread (list 'spread))

		# (apply f args) for up to 24 arguments, ya-lisp's apply taking at most 5 (spec L4.3), and for
		# any number to MM1's associative builtins
		(define (apply-any f xs)
			(case (length xs)
				((0) (f))
				((1) (f (list-ref xs 0)))
				((2) (f (list-ref xs 0) (list-ref xs 1)))
				((3) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2)))
				((4) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3)))
				((5) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4)))
				((6) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5)))
				((7) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6)))
				((8) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7)))
				((9) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8)))
				((10) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9)))
				((11) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10)))
				((12) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11)))
				((13) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11) (list-ref xs 12)))
				((14) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11) (list-ref xs 12) (list-ref xs 13)))
				((15) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11) (list-ref xs 12) (list-ref xs 13) (list-ref xs 14)))
				((16) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11) (list-ref xs 12) (list-ref xs 13) (list-ref xs 14) (list-ref xs 15)))
				((17) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11) (list-ref xs 12) (list-ref xs 13) (list-ref xs 14) (list-ref xs 15) (list-ref xs 16)))
				((18) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11) (list-ref xs 12) (list-ref xs 13) (list-ref xs 14) (list-ref xs 15) (list-ref xs 16) (list-ref xs 17)))
				((19) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11) (list-ref xs 12) (list-ref xs 13) (list-ref xs 14) (list-ref xs 15) (list-ref xs 16) (list-ref xs 17) (list-ref xs 18)))
				((20) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11) (list-ref xs 12) (list-ref xs 13) (list-ref xs 14) (list-ref xs 15) (list-ref xs 16) (list-ref xs 17) (list-ref xs 18) (list-ref xs 19)))
				((21) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11) (list-ref xs 12) (list-ref xs 13) (list-ref xs 14) (list-ref xs 15) (list-ref xs 16) (list-ref xs 17) (list-ref xs 18) (list-ref xs 19) (list-ref xs 20)))
				((22) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11) (list-ref xs 12) (list-ref xs 13) (list-ref xs 14) (list-ref xs 15) (list-ref xs 16) (list-ref xs 17) (list-ref xs 18) (list-ref xs 19) (list-ref xs 20) (list-ref xs 21)))
				((23) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11) (list-ref xs 12) (list-ref xs 13) (list-ref xs 14) (list-ref xs 15) (list-ref xs 16) (list-ref xs 17) (list-ref xs 18) (list-ref xs 19) (list-ref xs 20) (list-ref xs 21) (list-ref xs 22)))
				((24) (f (list-ref xs 0) (list-ref xs 1) (list-ref xs 2) (list-ref xs 3) (list-ref xs 4) (list-ref xs 5) (list-ref xs 6) (list-ref xs 7) (list-ref xs 8) (list-ref xs 9) (list-ref xs 10) (list-ref xs 11) (list-ref xs 12) (list-ref xs 13) (list-ref xs 14) (list-ref xs 15) (list-ref xs 16) (list-ref xs 17) (list-ref xs 18) (list-ref xs 19) (list-ref xs 20) (list-ref xs 21) (list-ref xs 22) (list-ref xs 23)))
				(else
					(cond
						# associative: chunks of at most 24, each over the one before
						((memq f (list + * string-append))
							(let loop ((acc (apply-any f (take xs 24))) (xs (drop xs 24)))
								(if (null? xs) acc (loop (apply-any f (cons acc (take xs 23))) (drop xs 23)))))
						(else (error "apply of more than 24 arguments to a function not of variable arity, not mapped:" f))))))

		# MM1's map of several lists, to the end of the shortest
		(define (mm1-map-lists f . ls)
			(let loop ((ls ls))
				(if (all pair? ls) (cons (apply-any f (map car ls)) (loop (map cdr ls))) '())))

		# MM1's apply of arguments and then a list of more
		(define (spread-args args) (append (take args (- (length args) 1)) (last args '())))

		(define (mm1-apply-spread f . args) (apply-any f (spread-args args)))

		# MM1's apply of a function mm1-fix-variadic made, of any number of arguments
		(define (mm1-apply-variadic f . args) (f spread (spread-args args)))

		# the function of variable arity that calls w with itself and the list of its arguments: ya-lisp
		# compiles no recursive function of variable arity
		(define (mm1-fix-variadic w)
			((λ (h) (h h)) (λ (h) (λ xs (w (h h) (if (and (pair? xs) (eq? (car xs) spread)) (cadr xs) xs))))))

		# a tactic built only when it runs, so its pure parts evaluate then, in MM1's order
		(define-syntax mm1-lazy
			(syntax-rules ()
				((mm1-lazy m) (λ (s) (m s)))))

		(define (fail-in s message) ((tac-fail message) s))

		# A world: heap, ref id → value; owners, ref id → its ref; next, the next fresh ref number of
		# the unit in elaboration. A ref of a top-level def has its def's id; a fresh one, number N
		# of unit U, the id U#N, so siblings' refs never meet
		(define mm1-world-empty (list->ff (list (cons 'heap empty) (cons 'owners empty) (cons 'next 0))))

		# s on world w; its fresh refs those of s's file
		(define (mm1-enter s w)
			(pipe s (put 'heap (get w 'heap empty)) (put 'owners (get w 'owners empty)) (put 'ref-next (get w 'next 0))
				(put 'ref-base (get w 'next 0)) (put 'dirty #f)))

		# the world after s, and whether it changed
		(define (mm1-leave s w)
			(if (state-get s 'dirty)
				(values (list->ff (list (cons 'heap (state-get s 'heap)) (cons 'owners (state-get s 'owners)) (cons 'next (state-get s 'ref-next)))) #t)
				(values w #f)))

		(define-record-type mm1-ref
			(make-mm1-ref id init unit n)
			cell?
			(id mm1-ref-id)
			(init mm1-ref-init)
			(unit mm1-ref-unit)
			(n mm1-ref-n))

		# an atom map: an ff of symbol → value
		(define-record-type mm1-map
			(make-mm1-map ff)
			mm1-map?
			(ff mm1-map-ff))

		# an effectful function as a value: a callee calls it by mm1-call
		(define-record-type mm1-fn
			(mm1-efn proc)
			mm1-efn?
			(proc mm1-efn-proc))

		(define absent (list 'absent))

		# a value an import merge cannot give as MM1 does: read, it is an error
		(define-record-type mm1-clash
			(make-mm1-clash id unit import)
			mm1-clash?
			(id mm1-clash-id)
			(unit mm1-clash-unit)
			(import mm1-clash-import))

		(define (clash-message c)
			(string-append "the ref " (symbol->string (mm1-clash-id c)) " of " (mm1-clash-unit c) " is changed differently by "
				(mm1-clash-import c) " and by an import before it, which both reach it: MM1 copies refs per import, not mapped"))

		# the ids of fresh refs that values xs reach in heap
		(define (fresh-reach heap xs)
			(let loop ((xs xs) (seen empty))
				(if (null? xs)
					seen
					(let ((x (car xs)))
						(cond
							((pair? x) (loop (ilist (car x) (cdr x) (cdr xs)) seen))
							((mm1-map? x) (loop (append (ff-fold (λ (acc k v) (cons v acc)) '() (mm1-map-ff x)) (cdr xs)) seen))
							((and (cell? x) (not (get seen (mm1-ref-id x) #f)))
								(loop (cons (get heap (mm1-ref-id x) (mm1-ref-init x)) (cdr xs)) (put seen (mm1-ref-id x) #t)))
							(else (loop (cdr xs) seen)))))))

		# w with its refs that no def's ref reaches dropped: the temporaries of proofs and steps
		(define (mm1-world-prune w)
			(lets ((h (get w 'heap empty)) (o (get w 'owners empty))
					(live (fresh-reach h (ff-fold (λ (acc id r) (if (mm1-ref-n r) acc (cons (get h id (mm1-ref-init r)) acc))) '() o)))
					(keep? (λ (id) (or (not (mm1-ref-n (get o id #f))) (get live id #f)))))
				(list->ff
					(list
						(cons 'heap (ff-fold (λ (acc id v) (if (keep? id) acc (del acc id))) h h))
						(cons 'owners (ff-fold (λ (acc id r) (if (keep? id) acc (del acc id))) o o))
						(cons 'next (get w 'next 0))))))

		# w with the world u of an import named import over it, as MM1 merges an import's globals:
		# every ref of a unit of the import's closure (ff unit → #true) takes the import's value, a
		# def's ref its initial value when the import did not write it. A ref that the defs' refs of
		# another unit reach and the import gives another value, MM1 has as 2 copies: it becomes a clash
		(define (mm1-world-merge w u closure import)
			(lets ((wh (get w 'heap empty)) (uh (get u 'heap empty))
					(owners (ff-fold put (get w 'owners empty) (get u 'owners empty)))
					(in? (λ (r) (get closure (mm1-ref-unit r) #f)))
					# id → the import's value of the refs it changes from w's
					(new (ff-fold
							(λ (acc id r)
								(lets ((old (get wh id absent)) (v (get uh id (if (mm1-ref-n r) old absent))))
									(if (and (in? r) (not (eq? v old))) (put acc id v) acc)))
							empty owners))
					(reach (if (empty? new)
							empty
							(fresh-reach wh (ff-fold (λ (acc id r) (if (or (in? r) (mm1-ref-n r)) acc (cons (get wh id (mm1-ref-init r)) acc))) '() owners))))
					(heap (ff-fold
							(λ (h id v)
								(cond
									((get reach id #f) (put h id (make-mm1-clash id (mm1-ref-unit (get owners id #f)) import)))
									((eq? v absent) (del h id))
									(else (put h id v))))
							wh new)))
				(list->ff (list (cons 'heap heap) (cons 'owners owners) (cons 'next (get w 'next 0))))))

		# --Goals and metavariables, as MM1's refs to them. A goal is (mm1-goal ENTRY), ENTRY its
		# (ID NAME TARGET PATH) in the goals, open while assigned has no proof of ID; get! gives a goal
		# value while it is open, else (closed-proof ID): MM1 gives its proof term, which only goal?
		# may read here. A metavariable is (mm1-mvar TERM SORT); get! gives
		# its value, or (mm1-mvar-value SORT) while it has none. Terms are as get-decl gives them,
		# assigned metavariables followed and open ones their handles

		(define-record-type mm1-goal
			(make-mm1-goal entry)
			mm1-goal-handle?
			(entry mm1-goal-entry))

		(define-record-type mm1-goal-v
			(make-mm1-goal-value type)
			goal-value?
			(type mm1-goal-value-type))

		(define-record-type closed-proof
			(make-closed-proof id)
			closed-proof?
			(id closed-proof-id))

		(define-record-type mm1-mvar
			(make-mm1-mvar term sort)
			mm1-mvar-handle?
			(term mm1-mvar-term)
			(sort mm1-mvar-handle-sort))

		(define-record-type mm1-mvar-v
			(make-mm1-mvar-value sort)
			mm1-mvar-value?
			(sort mm1-mvar-value-sort))

		(define (mm1-mvar? x) (or (mm1-mvar-handle? x) (mm1-mvar-value? x)))
		(define (mm1-mvar-sort x) (if (mm1-mvar-handle? x) (mm1-mvar-handle-sort x) (mm1-mvar-value-sort x)))

		# MM1's ref?: refs, goals and metavariables
		(define (mm1-ref? x) (or (cell? x) (mm1-goal-handle? x) (mm1-mvar-handle? x)))

		# x, unless it is a ref or a goal, which MM1's builtins and match read through: only a name
		# known to be bound to a ref is read so (tools/mm1-transpile), so another is an error
		(define (mm1-no-ref x)
			(cond
				((or (cell? x) (mm1-goal-handle? x)) (error "a ref held in a value, which MM1 reads through here: not mapped" x))
				((closed-proof? x) (error "the proof term of a closed goal, read: not mapped"))
				(else x)))

		# x as a test (if, not, and, or): a ref there is read in MM1, a goal or a closed one's
		# proof is true either way
		(define (mm1-truthy x)
			(if (cell? x) (error "a ref held in a value, tested, which MM1 reads through: not mapped" x) x))
		(define (mm1-not x) (not (mm1-truthy x)))

		(define (mm1-null? x) (null? (mm1-no-ref x)))
		(define (mm1-pair? x) (pair? (mm1-no-ref x)))
		(define (mm1-fn? x) (let ((x (mm1-no-ref x))) (or (procedure? x) (mm1-efn? x))))
		(define (mm1-number? x) (number? (mm1-no-ref x)))
		(define (mm1-string? x) (string? (mm1-no-ref x)))
		(define (mm1-def? x) (not (eq? (mm1-no-ref x) mm1-undef)))
		(define (mm1-goal? x) (and (not (closed-proof? x)) (goal-value? (mm1-no-ref x))))
		(define (mm1-equal? x y) (equal? (mm1-no-ref x) (mm1-no-ref y)))
		(define (mm1-atom? x) (let ((x (mm1-no-ref x))) (or (symbol? x) (dummy-value? x))))
		(define (mm1-nth n l) (nth-value n (mm1-no-ref l)))

		(define (open? s entry) (not (get (state-get s 'assigned) (car entry) #f)))

		# store term t as MM1 shows it: (values value s)
		(define (term-value s t)
			(lets ((S (state-get s 'S)) (r st ((store-resolve S) (state-get s 'st) t))
					(handle (λ (i) (let ((m (get (or (state-get s 'mterms) empty) i #f))) (and m (make-mm1-mvar m (get (state-get s 'msorts) m #f)))))))
				(values (unbuild S st (state-get s 'ctx) r (state-get s 'names) handle) (put s 'st st))))

		# get! of a goal or a metavariable: (values value s)
		(define (handle-get s r)
			(if (mm1-goal-handle? r)
				(let ((e (mm1-goal-entry r)))
					(if (open? s e)
						(lets ((v s (term-value s (caddr e)))) (values (make-mm1-goal-value v) s))
						(values (make-closed-proof (car e)) s)))
				(lets ((S (state-get s 'S)) (st (state-get s 'st)) (k i as ((store-view S) st ((store-deref S) st (mm1-mvar-term r)))))
					(if (eq? k 'meta) (values (make-mm1-mvar-value (mm1-mvar-handle-sort r)) s) (term-value s (mm1-mvar-term r))))))

		# metavariable m := the term pre-expression x
		(define (assign s m x)
			(let ((r (elab-term x (mm1-mvar-handle-sort m) #f '() s)))
				(if (not (result-ok? r))
					r
					(lets ((s (result-state r)) (S (state-get s 'S)) (u st ((store-unify S) (state-get s 'st) (mm1-mvar-term m) (result-value r))))
						(if (eq? u #true) (ok mm1-undef (put s 'st st)) (fail-in (put s 'st st) "set!: the metavariable has another value"))))))

		(define (mm1-get-goals) (λ (s) (ok (map make-mm1-goal (state-get s 'goals)) s)))

		# the goals, those still open
		(define mm1-set-goals
			(mm1-fix-variadic
				(λ (_ gs) (λ (s) (ok mm1-undef (put s 'goals (map mm1-goal-entry (filter (λ (g) (and (mm1-goal-handle? g) (open? s (mm1-goal-entry g)))) gs))))))))

		(define (mm1-goal-type g)
			(λ (s)
				(cond
					((goal-value? g) (ok (mm1-goal-value-type g) s))
					((and (mm1-goal-handle? g) (open? s (mm1-goal-entry g))) (lets ((v s (term-value s (caddr (mm1-goal-entry g))))) (ok v s)))
					(else (fail-in s "goal-type: not a goal")))))

		# the metavariables made so far that have no value, oldest first: those refine made and those
		# unfolding made in the proof; one bound to another has one
		(define (mm1-get-mvars)
			(λ (s)
				(lets ((S (state-get s 'S)) (st (state-get s 'st))
						(index (λ (m) (lets ((k i as ((store-view S) st m))) i)))
						(ms (ff-fold
								(λ (ff m sort) (if (eq? ((store-deref S) st m) m) (put ff (index m) (make-mm1-mvar m sort)) ff))
								empty (state-get s 'msorts)))
						(ms (fold (λ (ff ms) (let ((i (index (car ms)))) (if (get ff i #f) ff (put ff i (make-mm1-mvar (car ms) (cdr ms))))))
								ms (proof-metas s))))
					(ok (map cdr (ff->list ms)) s))))

		# the hypotheses in order, those of have after the declaration's
		(define (mm1-local-ctx) (λ (s) (ok (map car (state-get s 'hyps)) s)))

		(define (mm1-infer-type h)
			(λ (s)
				(let ((x (assq h (state-get s 'hyps))))
					(if x (lets ((v s (term-value s (cdr x)))) (ok v s)) (fail-in s "infer-type: not a hypothesis")))))

		(define (mm1-pp e)
			(λ (s) (ok (math-text (ctx-get (state-get s 'ctx) 'env) e) s)))

		(define (mm1-copy-span from x) x)
		(define (mm1-set-timeout n) mm1-undef)
		(define (mm1-set-stack-limit n) mm1-undef)

		# --Calls of a function that may be effectful

		(define (call-list f args)
			(if (mm1-efn? f) (apply-any (mm1-efn-proc f) args) (tac-return (apply-any f args))))

		(define (mm1-call f . args) (call-list f args))

		(define (mm1-apply f . args)
			(call-list f (spread-args args)))

		# mm1-apply-variadic of a function that may be effectful
		(define (mm1-apply-variadic%m f . args)
			(if (mm1-efn? f) ((mm1-efn-proc f) spread (spread-args args)) (tac-return (f spread (spread-args args)))))

		(define (mm1-map f . ls)
			(let loop ((ls ls) (out '()))
				(if (all pair? ls)
					(tac-bind (call-list f (map car ls)) (λ (y) (loop (map cdr ls) (cons y out))))
					(tac-return (reverse out)))))

		(define (foldl%m l z f)
			(if (null? l) (tac-return z) (tac-bind (mm1-call f z (car l)) (λ (z) (foldl%m (cdr l) z f)))))

		(define (mm1-error . parts)
			(tac-fail (fold (λ (acc x) (string-append acc (mm1-string x))) "" parts)))

		(define (key-of k)
			(cond
				((symbol? k) k)
				((string? k) (string->symbol k))
				(else (error "atom map: not an atom:" k))))

		# MM1's atom-map! arguments: (KEY VALUE) puts, (KEY) removes
		(define (map-of pairs)
			(make-mm1-map
				(fold (λ (ff p) (if (pair? (cdr p)) (put ff (key-of (car p)) (cadr p)) (del ff (key-of (car p))))) empty pairs)))

		# a ref a top-level def of unit f makes: its id is fixed, its value init until written
		(define (mm1-static-ref f id init) (make-mm1-ref id init (get f 'name #f) #f))
		(define (mm1-static-map f id . pairs) (make-mm1-ref id (map-of pairs) (get f 'name #f) #f))

		(define (heap-get s r) (get (state-get s 'heap) (mm1-ref-id r) (mm1-ref-init r)))

		# (k VALUE) of ref r, a failure when an import merge made it a clash
		(define (heap-read s r k)
			(let ((v (heap-get s r)))
				(if (mm1-clash? v) (fail-in s (clash-message v)) (k v))))

		# a ref that persists: a def's, another unit's, or one made before this proof or step
		(define (heap-put s r v)
			(let ((id (mm1-ref-id r)) (n (mm1-ref-n r)))
				(pipe s
					(put 'heap (put (state-get s 'heap) id v))
					(put 'owners (put (state-get s 'owners) id r))
					(put 'dirty
						(or (state-get s 'dirty) (not n) (not (equal? (mm1-ref-unit r) (state-get s 'file))) (< n (state-get s 'ref-base)))))))

		(define (mm1-ref! . v)
			(λ (s)
				(lets ((n (state-get s 'ref-next)) (unit (state-get s 'file))
						(r (make-mm1-ref (string->symbol (string-append unit "#" (number->string n 10))) mm1-undef unit n)))
					(ok r (heap-put (put s 'ref-next (+ n 1)) r (if (pair? v) (car v) mm1-undef))))))

		(define (mm1-get! r)
			(λ (s)
				(cond
					((cell? r) (heap-read s r (λ (v) (ok v s))))
					((or (mm1-goal-handle? r) (mm1-mvar-handle? r)) (lets ((v s (handle-get s r))) (ok v s)))
					(else (fail-in s "get!: not a ref")))))

		(define (mm1-set! r v)
			(λ (s)
				(cond
					((cell? r) (heap-read s r (λ (_) (ok mm1-undef (heap-put s r v)))))
					((mm1-mvar-handle? r) (assign s r v))
					(else (fail-in s "set!: not a ref or a metavariable")))))

		(define (mm1-atom-map! . pairs) (mm1-ref! (map-of pairs)))

		# (k MAP) of m, a ref or a map, MAP #false when it is no map
		(define (map-value s m k)
			(if (cell? m)
				(heap-read s m (λ (v) (k (and (mm1-map? v) v))))
				(k (and (mm1-map? m) m))))

		# the value at k, else the default, called if it is a procedure, else #undef
		(define (mm1-lookup m k . default)
			(λ (s)
				(map-value s m
					(λ (v)
						(cond
							((not v) (fail-in s "lookup: not an atom map"))
							((not (or (symbol? k) (string? k))) (ok mm1-undef s))
							(else
								(let ((x (get (mm1-map-ff v) (key-of k) mm1-undef)))
									(cond
										((defined? x) (ok x s))
										((null? default) (ok mm1-undef s))
										((or (procedure? (car default)) (mm1-efn? (car default))) ((mm1-call (car default)) s))
										(else (ok (car default) s))))))))))

		(define (mm1-insert! m k . v)
			(λ (s)
				(map-value s m
					(λ (old)
						(if (not (and old (cell? m)))
							(fail-in s "insert!: not a mutable atom map")
							(ok mm1-undef
								(heap-put s m
									(make-mm1-map (if (pair? v) (put (mm1-map-ff old) (key-of k) (car v)) (del (mm1-map-ff old) (key-of k)))))))))))

		# --Tactics. MM1's goals may hold a closed goal (set-goals of 1 goal twice): refine passes
		# over it, and it counts as solved

		(define (open-goals s) (filter (λ (e) (open? s e)) (state-get s 'goals)))

		(define (skip-closed s gs) (if (and (pair? gs) (not (open? s (car gs)))) (skip-closed s (cdr gs)) gs))

		# MM1's (refine e): e against the first open goal; #undef
		(define (mm1-refine e)
			(λ (s) ((tac-bind (refine e) (λ (_) (tac-return mm1-undef))) (put s 'goals (skip-closed s (state-get s 'goals))))))

		# a value MM1 refines when a proof or a focus step gives it: #undef, or no goals, leave
		# the goals as they are
		(define (mm1-refine-value v)
			(λ (s) (if (or (not (defined? v)) (null? (open-goals s))) (ok mm1-undef s) ((mm1-refine v) s))))

		# a theorem's proof that runs Lisp: m, then its value refined
		(define (mm1-proof m)
			(tac-bind (tac-bind m mm1-refine-value) (λ (v) (λ (s) (ok v (put s 'goals (open-goals s)))))))

		# MM1's (focus e ...): m on the first goal alone, which it must close; the other goals come
		# back after
		(define (mm1-focus m)
			(λ (s)
				(let ((goals (state-get s 'goals)))
					(if (null? goals)
						(fail-in s "focus: no goals")
						(let ((r (m (put s 'goals (list (car goals))))))
							(cond
								((not (result-ok? r)) r)
								((pair? (open-goals (result-state r)))
									(fail-in (result-state r) "focus: the focused goal is not solved"))
								# put back as MM1's set-goals does: the open ones
								(else
									(let ((s (result-state r)))
										(ok mm1-undef (put s 'goals (filter (λ (e) (open? s e)) (cdr goals))))))))))))

		# MM1's (have 'h [STMT] PROOF): PROOF refined against the statement STMT, or against a
		# statement its proof makes known, which is then hypothesis h
		(define (mm1-have h . args)
			(λ (s)
				(let* ((env (ctx-get (state-get s 'ctx) 'env))
						(sorts (filter (λ (x) (memq 'provable (env-sort env x))) (car (env-names env))))
						(stmt (if (= (length args) 2) (car args) '_)))
					(if (not (= (length sorts) 1))
						(fail-in s "have: not 1 provable sort")
						(let ((r (elab-term stmt (car sorts) #f '() s)))
							(if (result-ok? r)
								((tac-bind (have-term h (result-value r) (mm1-refine (last args #f))) (λ (_) (tac-return mm1-undef))) (result-state r))
								r))))))

		# --The environment

		# a formula evaluated as Lisp: its expression, by the notations in scope; a name no variable
		# or term has stays a name, as in MM1
		(define (mm1-formula text)
			(λ (s)
				(let ((r (parse-formula s text #f)))
					(cond
						((string? r) (fail-in s r))
						((string? (cdr r)) (fail-in s (cdr r)))
						(else (ok (car r) s))))))

		(define (binder-sexp b)
			(if (eq? (binder-kind b) 'bound)
				(list (binder-name b) (binder-sort b))
				(list (binder-name b) (binder-sort b) (binder-deps b))))

		# MM1's (get-decl x) of the environment in scope: (term x BINDERS RET), (def x BINDERS RET
		# [VIS DUMMIES VALUE]), (axiom x BINDERS HYPS CONCL), (theorem x BINDERS HYPS CONCL VIS
		# PROOF), else #undef. VIS is pub, which the environment does not keep; PROOF is #undef
		(define (mm1-get-decl x)
			(λ (s)
				(let* ((env (ctx-get (state-get s 'ctx) 'env)) (t (and (symbol? x) (env-term env x))) (h (and (symbol? x) (env-thm env x))))
					(ok
						(cond
							((and t (eq? (decl-kind t) 'def))
								(append (list 'def x (map binder-sexp (term-args t)) (term-ret t))
									(if (list-ref t 5) (list 'pub (list-ref t 4) (list-ref t 5)) '())))
							(t (list 'term x (map binder-sexp (term-args t)) (term-ret t)))
							((and h (eq? (decl-kind h) 'axiom)) (list 'axiom x (map binder-sexp (caddr h)) (cadddr h) (list-ref h 4)))
							(h (list 'theorem x (map binder-sexp (caddr h)) (cadddr h) (list-ref h 4) 'pub mm1-undef))
							(else mm1-undef))
						s))))))
