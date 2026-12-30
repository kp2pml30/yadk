# The units of a run, and the jobs that elaborate them (PA6). Here is all that decides what a unit's
# elaboration runs on and what its cache entry holds: this library's key is in the key of each entry
# (core cache), with that of (core elab), which it imports. What looks entries up, writes them and
# reports them is (core main)

(define-library (core job)
	(import (owl toplevel) (mm0 error) (only (core error) error?) (core elab) (core entry) (only (out mmu) logical?) (only (out mmb) mmb-object?) (only (ya hash) blake3 hash32) (only (ya fasl) fasl-encode) (only (ya par) par-dag par-digest))
	(export file-decls unit-table unit-imports unit-entry? replayable-units result-options run-units theorem-objects chained with-kept with-proven kept-entry)
	(begin
		# the declarations of f in order, imported units inlined, and an ff of declaration name → the
		# unit it is in. Where a unit is first imported, its items are (enter NAME #f "" KEY) ...
		# (leave NAME #f "" #f), KEY its cache entry or #false; every import of it is then
		# (merge NAME #f "" #f) in the importing unit, which is elaborated against its imports only
		(define (file-decls f keys)
			(let loop ((items (reverse (get f 'decls '()))) (unit (get f 'name #f)) (seen empty) (out '()) (origin empty)
					(k (λ (seen out origin) (values (reverse out) origin))))
				(cond
					((null? items) (k seen out origin))
					((eq? (car (car items)) 'unit)
						(lets ((item (car items)) (name (cadr item)) (merge (list 'merge name #f "" #f)))
							(if (get seen name #f)
								(loop (cdr items) unit seen (cons merge out) origin k)
								(loop (cadddr item) name (put seen name #t) (cons (list 'enter name #f "" (get keys (list-ref item 4) #f)) out) origin
									(λ (seen out origin) (loop (cdr items) unit seen (cons merge (cons (list 'leave name #f "" #f) out)) origin k))))))
					(else
						(loop (cdr items) unit seen (cons (car items) out)
							(if (and unit (symbol? (cadr (car items)))) (put origin (cadr (car items)) unit) origin) k)))))

		# --Units in parallel (PA6). A unit the cache does not have is elaborated in a job of (ya par)
		# against the steps of its imports, as a unit importing cache hits is, when it can be: its
		# declarations after its imports, none frozen, the units of its closure such units or hits, no
		# error, its MM1 Lisp world unchanged. The run takes the unit as a cached one, its pieces,
		# outcomes and cache entry those of the job; it elaborates any other unit, as with 1 job

		# the units of decls in the order they are entered: an ff of index → (NAME KEY ITEMS), ITEMS
		# its own items and (imp INDEX MERGE) for each merge, the units entered inside it left out
		(define (unit-table decls)
			(let loop ((ds decls) (stack '()) (n 0) (table empty) (index empty))
				(if (null? ds)
					(ff-map (λ (i u) (list (car u) (cadr u) (reverse (caddr u)))) table)
					(lets ((x (car ds))
							(add (λ (y) (if (null? stack) table (let ((u (get table (car stack) #f))) (put table (car stack) (list (car u) (cadr u) (cons y (caddr u)))))))))
						(case (car x)
							((enter) (loop (cdr ds) (cons n stack) (+ n 1) (put table n (list (cadr x) (list-ref x 4) '())) (put index (cadr x) n)))
							((leave) (loop (cdr ds) (cdr stack) n table index))
							((merge) (loop (cdr ds) stack n (add (list 'imp (get index (cadr x) #f) x)) index))
							(else (loop (cdr ds) stack n (add x) index)))))))

		(define (own-items u) (filter (λ (x) (not (memq (car x) '(imp option tactic)))) (caddr u)))

		# a unit whose declarations are 1 cache entry, read
		(define (unit-hit? u)
			(let ((o (own-items u)))
				(and (pair? o) (null? (cdr o)) (eq? (car (car o)) 'cached) (pair? (list-ref (car o) 4)) (not (error? (list-ref (car o) 4))))))

		(define (unit-eligible? u)
			(and (not (any (λ (x) (memq (car x) '(frozen closure cached par))) (own-items u)))
				(let after ((xs (caddr u)) (own #f))
					(cond
						((null? xs) #t)
						((eq? (car (car xs)) 'imp) (and (not own) (after (cdr xs) own)))
						(else (after (cdr xs) (or own (not (memq (car (car xs)) '(option tactic))))))))))

		(define (unit-imports u) (map cadr (filter (λ (x) (eq? (car x) 'imp)) (caddr u))))

		# the items a job of unit u runs: the units of its closure, entered as the run enters them, each
		# but u and hits with its own items replaced by its steps in ifaces ((INDEX . STEPS) ...); u
		# keyed by key
		(define (job-decls table u key ifaces)
			(define (emit v seen out)
				(lets ((x (get table v #f)) (name (car x)) (hit (unit-hit? x)))
					(let loop ((items (caddr x)) (seen (put seen v #t)) (out (cons (list 'enter name #f "" (if (eq? v u) key (cadr x))) out)) (placed #f))
						(cond
							((null? items) (values seen (cons (list 'leave name #f "" #f) out)))
							((eq? (car (car items)) 'imp)
								(lets ((j (cadr (car items)))
										(seen out (if (get seen j #f) (values seen out) (emit j seen out))))
									(loop (cdr items) seen (cons (caddr (car items)) out) placed)))
							((or (eq? v u) hit (memq (car (car items)) '(option tactic))) (loop (cdr items) seen (cons (car items) out) placed))
							(placed (loop (cdr items) seen out placed))
							(else (loop (cdr items) seen (cons (list 'par name #f "" (list '() (cdr (assq v ifaces)) '() 0 #f)) out) #t))))))
			(lets ((seen out (emit u empty '()))) (reverse out)))

		# x, read from the cache, is (PIECES . STEPS) with pieces of run's format for the steps
		(define (unit-entry? run x)
			(and (pair? x) (list? (car x)) (list? (cdr x)) (all cached-step? (cdr x))
				(if (eq? (opt run 'format) 'mmu)
					(all bytevector? (car x))
					(let ((ds (filter logical? (map cadr (cdr x)))))
						(and (= (length (car x)) (length ds)) (all (λ (p) (mmb-object? (car p) (cdr p))) (zip cons (car x) ds)))))))

		# the options of a run a unit's elaboration depends on, which its key covers; a job gets no others
		# but proofs, whether its outcomes keep their proofs, which only --emit and --mmu read: its
		# pieces are its output, and --negative-control reads only those of failed theorems, whose unit
		# the run elaborates itself
		(define result-options '(store fuel param format))

		(define (proofs? run) (and (or (opt run 'emit) (opt run 'mmu)) #t))

		# an outcome (NAME PROOF STEPS PUBLIC DECL) without its proof
		(define (proofless o) (if (or (error? o) (error? (cadr o))) o (cons (car o) (cons (if (kept-outcome? o) 'kept #t) (cddr o)))))

		# a job: unit i elaborated on the results of the jobs it depends on, rs. → 'world when an importer
		# cannot go by the unit's steps: it, or one of those, changed its Lisp world, or stopped at a
		# declaration other than a theorem; or (((i . STEPS)) RESULT PROVEN), STEPS its own, RESULT (PIECES OUTS
		# SHARED), or #false when a theorem failed, and then PROVEN the ((NAME OBJECT . STEPS) ...) of the others. rs are
		# those of the job units of its closure, as job-share gives them
		(define (unit-job run S table i rs)
			(if (memq 'world rs)
				'world
				(lets ((ifaces (map car rs))
						(u (get table i #f))
						(key "unit"))
					(if (null? (own-items u))
						(list (list (cons i '())) (list '() '() 0))
						(lets ((outs pubs prof (run-decls run S (job-decls table i key ifaces)))
								# the end of the unit takes the key off its entries when its world changed
								(own (filter (λ (e) (equal? (cadddr e) key)) pubs))
								(failed (any (λ (o) (error? (cadr o))) (filter (λ (o) (not (error? o))) outs)))
								(r (if (or failed (any error? outs)) "" (entries-pieces run pubs outs)))
								(entry (and (pair? r) (get (cadddr r) key #f))))
							(cond
								((or (null? own) (any error? outs)) 'world)
								(failed
									(list (list (cons i (map (λ (e) (take e 2)) own))) #f
										(map (λ (o) (ilist (car o) (car (cadr (cadr o))) (caddr o)))
											(filter (λ (o) (and (pair? (cadr o)) (eq? (car (cadr o)) ':object))) outs))))
								(entry (list (list (cons i (reverse (cadr entry)))) (list (reverse (car entry)) (if (opt run 'proofs) outs (map proofless outs)) (caddr r))))
								(else 'world)))))))

		# the file of unit i's entry when result r of its job is one, else #false
		(define (unit-file cache key i r)
			(and (string? key) (pair? r) (cadr r)
				(entry-file cache key (cons (car (cadr r)) (cdr (assq i (car r)))))))

		# what a job gives the jobs depending on it: 'world, or its own (INDEX . STEPS) list, not its pieces
		(define (job-share r) (if (pair? r) (car r) r))

		# the units of table whose result may be an entry, as an ff: with their closures they are for
		# jobs, and none runs MM1 Lisp between its declarations
		(define (replayable-units table)
			(define (visit seen i)
				(if (get seen i #f) seen
					(lets ((u (get table i #f)) (ds (unit-imports u)) (seen (fold visit seen ds)))
						(put seen i
							(if (and (unit-eligible? u) (not (any (λ (x) (eq? (car x) 'lisp)) (own-items u))) (all (λ (j) (eq? (get seen j #f) 'yes)) ds))
								'yes 'no)))))
			(ff-fold (λ (ff i x) (if (eq? x 'yes) (put ff i #t) ff)) empty
				(ff-fold (λ (seen i _) (visit seen i)) empty table)))

		# --Theorems kept. An entry of a unit's theorems has the MMB objects of those proven in the last runs, also
		# of a run in which another failed, so that after a change only what depends on it is proven again. Its
		# key covers what the unit's does but the unit's own source. For that each object has its chain, a
		# hash of the items before the theorem, without the proofs of theorems, and of the theorem with its
		# proof: names, statements, options and the code of tactics

		(define (digest x) (hash32 (blake3 (fasl-encode (par-digest (λ (_) x))))))

		# the items of unit u, each theorem as (ITEM . CHAIN), any other as (ITEM . #false)
		(define (chained u)
			(let loop ((xs (caddr u)) (h "") (out '()))
				(if (null? xs) (reverse out)
					(let ((x (car xs)))
						(case (car x)
							((theorem) (loop (cdr xs) (digest (list h (take x 4))) (cons (cons x (digest (list h x))) out)))
							# an index of the table is of this program only
							((imp) (loop (cdr xs) (digest (list h (caddr x))) (cons (cons x #f) out)))
							(else (loop (cdr xs) (digest (list h x)) (cons (cons x #f) out))))))))

		# entry v, ((CHAIN OBJECT) ...), latest first, as it was read or #false, as an ff of chain → object
		(define (kept v)
			(if (and (list? v) (all (λ (x) (and (list? x) (= (length x) 2) (string? (car x)))) v))
				(fold (λ (ff x) (put ff (string->symbol (car x)) (cadr x))) empty v)
				empty))

		# unit u, chained as xcs, with the objects entry v has for its theorems
		(define (with-kept u xcs v)
			(let ((objects (kept v)))
				(if (eq? objects empty)
					u
					(list (car u) (cadr u)
						(map
							(λ (xc) (let ((object (and (cdr xc) (get objects (string->symbol (cdr xc)) #f)))) (if object (with-object (car xc) object 0 #t) (car xc))))
							xcs)))))

		# the theorems of a unit's pieces and steps: ((NAME OBJECT . 0) ...)
		(define (theorem-objects pieces steps)
			(foldr (λ (dp out) (if (eq? (car (car dp)) 'theorem) (cons (ilist (cadr (car dp)) (cdr dp) 0) out) out)) '()
				(zip cons (filter logical? (map cadr steps)) pieces)))

		# the theorems of unit u, which has its kept objects, that need no proof when a job proved proven, but
		# generated ones: an ff of name → item
		(define (with-proven u proven)
			(let ((items (fold (λ (ff x) (if (eq? (car x) 'theorem) (put ff (cadr x) x) ff)) empty (caddr u))))
				(fold
					(λ (ff no)
						(let ((x (get items (car no) #f)))
							(cond
								((not x) ff)
								((pair? (list-tail x 5)) (put ff (car no) x))
								(else (put ff (car no) (with-object x (cadr no) (cddr no) #f))))))
					empty proven)))

		# the entry of a unit chained as xcs after a run that proved proven, ((NAME OBJECT . STEPS) ...), v the one
		# before; #false when it has them all. Older ones stay, 3 for each theorem of the unit: other checkouts and edits
		# taken back use them
		(define (kept-entry xcs proven v)
			(lets ((by-name (fold (λ (ff x) (put ff (car x) (cadr x))) empty proven))
					(old (kept v))
					(new (foldr (λ (xc out) (let ((object (and (cdr xc) (get by-name (cadr (car xc)) #f)))) (if object (cons (list (cdr xc) object) out) out))) '() xcs)))
				(if (all (λ (x) (get old (string->symbol (car x)) #f)) new)
					#f
					(lets ((mine (fold (λ (ff x) (put ff (string->symbol (car x)) #t)) empty new))
							(rest (if (eq? old empty) '() (filter (λ (x) (not (get mine (string->symbol (car x)) #f))) v)))
							(most (* 3 (length (filter cdr xcs)))))
						(append new (if (> (length rest) most) (take rest most) rest))))))

		# the units of original not in entries, an ff of index → (PIECES . STEPS), in jobs. → (values HITS
		# DONE FAILED): HITS the entries that hold, DONE ((INDEX PIECES STEPS OUTS SHARED) ...) of the jobs, FAILED
		# ((INDEX . PROVEN) ...) of those with a failed theorem. A job
		# writes its unit's entry to cache as it ends, under the key keys has for it, so that a run killed
		# later has it; keys are of units whose result may be an entry
		(define (run-units run S original entries cache keys)
			(lets ((table (ff-map (λ (i u)
						(let ((r (get entries i #f)))
							(list (car u) #f (if r
								(append (filter (λ (x) (memq (car x) '(imp option tactic))) (caddr u))
									(list (list 'cached (car u) #f "" (cons '() (cdr r)))))
								(caddr u))))) original))
					(is (iota 0 1 (ff-fold (λ (n i u) (+ n 1)) 0 table)))
					(hit (fold (λ (ff i) (put ff i (unit-hit? (get table i #f)))) empty is))
					(ok (fold (λ (ff i) (put ff i (or (get hit i #f) (unit-eligible? (get table i #f))))) empty is))
					# index → the indices of its closure, as an ff
					(closure
						(fold
							(λ (memo i)
								(let visit ((i i) (memo memo))
									(if (get memo i #f)
										memo
										(let ((memo (fold (λ (memo j) (visit j memo)) memo (unit-imports (get table i #f)))))
											(put memo i
												(fold (λ (c j) (ff-fold (λ (c k v) (put c k #t)) (put c j #t) (get memo j empty))) empty (unit-imports (get table i #f))))))))
							empty is))
					(job (fold (λ (ff i) (put ff i (and (not (get hit i #f)) (get ok i #f) (ff-fold (λ (a k v) (and a (get ok k #f))) #t (get closure i empty))))) empty is))
					# the job units of i's closure, each of whose jobs gives it only its own steps
					(deps (λ (i) (reverse (ff-fold (λ (out k v) (if (get job k #f) (cons k out) out)) '() (get closure i empty)))))
					(js (filter (λ (i) (get job i #f)) is))
					(jrun (fold (λ (ff k) (put ff k (opt run k))) (put (put empty 'proofs (proofs? run)) 'objects (opt run 'objects)) result-options))
					(rs (zip cons js (if (null? js) '() (par-dag (λ (i rs) (unit-job jrun S table i rs)) (map (λ (i) (cons i (deps i))) js) job-share
						(and cache (car cache)) (and cache (λ (i r) (unit-file cache (get keys i #f) i r)))))))
					# an entry is of a run in which no import changed its Lisp world, which its key, of
					# the interfaces of the imports, does not say
					(worlds (map car (filter (λ (ir) (eq? (cdr ir) 'world)) rs)))
					(hits (ff-fold (λ (ff i v)
						(if (any (λ (j) (get (get closure i empty) j #f)) worlds) ff (put ff i v))) empty entries))
					(done (map
						(λ (ir)
							(lets ((i (car ir)) (ifaces (cadr ir)) (x (caddr ir)))
								(list i (car x) (cdr (assq i ifaces)) (cadr x) (caddr x))))
						(filter (λ (ir) (and (pair? (cdr ir)) (caddr ir))) rs)))
					(failed (map (λ (ir) (cons (car ir) (cadddr ir))) (filter (λ (ir) (and (pair? (cdr ir)) (not (caddr ir)))) rs))))
				(values hits done failed)))))
