# The program of a proof file (core file): its command line, the result cache and the jobs, the
# comparison with the .mm0, and the output linked and written. Nothing here changes what a unit's
# elaboration gives, and no cache key covers it; a change of what a job runs a unit on
# (job-decls) or of what an entry holds needs a new results-version (core cache).
# (proof-main F) checks the public declarations against the .mm0's, in order: a proof file may prove
# a prefix of it. --only NAME elaborates NAME in its context without the declarations after it or the
# .mm0 comparison: a fast loop, not a verdict. The .mm0 and nothing else is read: the program gets sys
# from main and passes its fs to the loader (ED2 revised, LD1). --out FILE.mmb writes the proofs as
# MMB for mm0-c, with --strip without its index, as mmu-mmb.scm makes it of the MMU; --out with any
# other name writes MMU

(define-library (core main)
	(import (owl toplevel) (owl sexp) (ya store) (ya store reference)
		(mm0 error) (mm0 lex) (mm0 env) (mm0 load)
		(core error) (core text) (core form) (core elab) (core cache) (out mmu) (out mmb) (out link)
		(only (ya sys) sys-export-keys) (only (ya cache) make-cache cache-sweep)
		(only (ya fasl) fasl-encode) (only (ya hash) blake3 hash32 image-hash) (only (ya par) par-dag par-jobs))
	(export proof-main)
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

		(define (split-lines s)
			(let loop ((cs (string->list s)) (cur '()) (out '()))
				(cond
					((null? cs) (reverse (cons (list->string (reverse cur)) out)))
					((eq? (car cs) #\newline) (loop (cdr cs) '() (cons (list->string (reverse cur)) out)))
					(else (loop (cdr cs) (cons (car cs) cur) out)))))

		(define (words s)
			(let loop ((cs (string->list s)) (cur '()) (out '()))
				(define (flush) (if (null? cur) out (cons (list->string (reverse cur)) out)))
				(cond
					((null? cs) (reverse (flush)))
					((memq (car cs) '(#\space #\tab)) (loop (cdr cs) '() (flush)))
					(else (loop (cdr cs) (cons (car cs) cur) out)))))

		(define declaration-heads '("(sort" "(term" "(def" "(axiom" "(theorem" "(prefix" "(infixl" "(infixr" "(coercion"))

		# line of the first declaration form (KIND F [VIS] NAME ...) per name, from the source text
		(define (form-lines text)
			(let loop ((ls (split-lines text)) (i 1) (out empty))
				(if (null? ls)
					out
					(let ((ws (words (car ls))))
						(loop (cdr ls) (+ i 1)
							(if (and (>= (length ws) 3) (member (car ws) declaration-heads))
								(let* ((rest (cddr ws)) (name (if (and (member (car rest) '("pub" "local" "abstract")) (pair? (cdr rest))) (cadr rest) (car rest)))
										(key (string->symbol name)))
									(if (get out key #f) out (put out key i)))
								out))))))

		(define (directory-of path)
			(let ((parts (split-char path #\/)))
				(if (null? (cdr parts)) "." (join "/" (reverse (cdr (reverse parts)))))))

		# a cached step (VIS DECL), as far as scope-add and add-frozen take it apart
		(define (cached-step? s)
			(define (size? xs n) (and (list? xs) (= (length xs) n)))
			(define (each? p xs) (and (list? xs) (all p xs)))
			(define (expr? x) (or (symbol? x) (and (pair? x) (symbol? (car x)) (each? expr? (cdr x)))))
			(define (binder? b) (and (size? b 4) (memq (car b) '(reg bound)) (symbol? (cadr b)) (symbol? (caddr b)) (each? symbol? (cadddr b))))
			(define (type? t) (and (size? t 2) (symbol? (car t)) (each? symbol? (cadr t))))
			(define (prec? p) (or (eq? p 'max) (and (integer? p) (<= 0 p) (< p 65535))))
			(define (byte? x) (and (integer? x) (<= 0 x) (< x 256)))
			(define (lit? x) (and (pair? x) (case (car x)
				((var) (and (size? x 2) (symbol? (cadr x))))
				((const) (and (size? x 3) (symbol? (cadr x)) (prec? (caddr x)))) (else #f))))
			(and (size? s 2) (let ((d (cadr s)))
				(and (list? d) (pair? d) (pair? (cdr d))
					(memq (car s) (case (car d) ((def) '(pub abstract local)) ((theorem) '(pub local)) (else '(pub))))
					(or (eq? (car d) 'delimiter) (symbol? (cadr d)))
					(case (car d)
						((sort) (and (size? d 3) (each? (λ (m) (memq m '(pure strict provable free))) (caddr d))))
						((term) (and (size? d 4) (each? binder? (caddr d)) (type? (cadddr d))))
						((def) (and (size? d 6) (each? binder? (caddr d)) (type? (cadddr d))
							(each? (λ (b) (and (size? b 2) (all symbol? b))) (list-ref d 4)) (or (not (list-ref d 5)) (expr? (list-ref d 5)))))
						((axiom theorem) (and (size? d 5) (each? binder? (caddr d))
							(each? (λ (h) (and (size? h 2) (symbol? (car h)) (expr? (cadr h)))) (cadddr d)) (expr? (list-ref d 4))))
						((delimiter) (and (size? d 3) (each? byte? (cadr d)) (or (not (caddr d)) (each? byte? (caddr d)))))
						((infixl infixr prefix) (and (size? d 4) (symbol? (caddr d)) (prec? (cadddr d))))
						((coercion) (and (size? d 4) (symbol? (caddr d)) (symbol? (cadddr d))))
						((notation) (and (size? d 5) (each? binder? (caddr d)) (type? (cadddr d))
							(pair? (list-ref d 4)) (each? lit? (list-ref d 4)) (eq? 'const (caar (list-ref d 4)))))
						(else #f))))))

		# p from the directory dir, both normalized, as ../ and names
		(define (relative-path dir p)
			(let loop ((ds (if (equal? dir ".") '() (split-char dir #\/))) (ps (split-char p #\/)))
				(if (and (pair? ds) (pair? (cdr ps)) (equal? (car ds) (car ps)))
					(loop (cdr ds) (cdr ps))
					(join "/" (append (map (λ (d) "..") ds) ps)))))

		# the declarations of the .mm0 at path and its imports, flat: (values DECLS #true), or
		# (values '() PROBLEM) as load-file has it. With a memo directory (the result cache's),
		# MEMO/mm0/KEY keeps them with the BLAKE3 of every file the load read, named from path's
		# directory, KEY of path's text: a load whose files are the same is not parsed again
		(define (load-mm0 fs memo build path)
			(lets ((dir (directory-of path))
					(bv (and memo (read-file-chunks fs path)))
					(entries (and bv (make-cache fs memo)))
					(key (and bv (string-append "mm0/" (hash32 (blake3 (fasl-encode (list "ya-elab mm0 3" (image-hash) build (blake3 bv))))))))
					(old (and key (read-entry entries key)))
					(hash-of (λ (rel) (let ((c (read-file-chunks fs (normalize-path (string-append dir "/" rel))))) (and c (blake3 c))))))
				(if (and (pair? old) (list? (car old)) (list? (cdr old))
						(all (λ (x) (and (pair? x) (string? (car x)) (equal? (hash-of (car x)) (cdr x)))) (car old))
						(all (λ (d) (and (list? d) (pair? d) (pair? (cdr d)) (or (memq (car d) '(input output)) (cached-step? (list 'pub d))))) (cdr old)))
					(values (cdr old) #t)
					(lets ((loaded cache atoms (load-file fs empty-cache empty-atoms path)))
						(if (not (pair? loaded))
							(values '() loaded)
							(let ((decls (flat-decls loaded cache)))
								(if key
									(write-entry entries key
										(cons (map (λ (f) (let ((rel (relative-path dir (symbol->string f)))) (cons rel (hash-of rel)))) (env-files (car loaded))) decls)))
								(values decls #t)))))))

		(define (publics entries)
			(fold (λ (out e) (let ((p (public (cadr e) (car e)))) (if (and p (logical? p)) (cons p out) out))) '() (reverse entries)))

		# the public declarations of entries against the .mm0's, as mm0-c compares them: sorts, terms,
		# defs, axioms and theorems in order, up to names. Errors, and how many are proved: those before the
		# first failed theorem
		(define (compare-mm0 run entries theirs failed)
			(let loop ((ours (publics entries)) (theirs (filter logical? theirs)) (n 0) (proving #t))
				(cond
					((null? ours) (values '() n))
					((null? theirs)
						(values (list (decl-error run 'statement (decl-name (car ours)) "a public declaration the .mm0 does not have")) n))
					((shape-match? (car ours) (car theirs))
						(let ((proving (and proving (not (get failed (decl-name (car ours)) #f)))))
							(loop (cdr ours) (cdr theirs) (if proving (+ n 1) n) proving)))
					(else
						(values
							(list (decl-error run 'statement (decl-name (car ours))
									(msg "differs from the .mm0, which has " (decl-kind (car theirs)) " " (decl-name (car theirs)) " here")))
							n)))))

		# --Output

		(define (binders-sexp args) (map (λ (b) (list (binder-name b) (binder-sort b) (binder-deps b))) args))

		# a theorem as MMU writes it, on 1 line
		(define (mmu-line d vis proof)
			(sexp-text
				(append (if (eq? vis 'pub) (list 'theorem) (list 'local 'theorem))
					(list (decl-name d) (binders-sexp (list-ref d 2)) (list-ref d 3) (list-ref d 4) (cadr proof) (caddr proof)))))

		# the file of entries in run's format: (CHUNKS DECLARATIONS SHARED), or a message, which says when
		# the declaration that does not link was read from the cache
		(define (output run entries done)
			(let ((r (entries-pieces run entries done)))
				(define (cached? name)
					(any (λ (e) (and (eq? (cadddr e) 'cached) (logical? (cadr e)) (eq? (decl-name (cadr e)) name))) entries))
				(if (or (string? r) (eq? (opt run 'format) 'mmu))
					r
					(let ((mmb
								(call/cc
									(λ (k)
										(mmb-link (car r) (opt run 'strip)
											(λ (m name)
												(k
													(if (cached? name)
														(msg m "; " name " is from the result cache " (opt run 'cache)
															": run with no cache, or delete that directory to have it made again")
														m))))))))
						(if (string? mmb) mmb (cons mmb (cdr r)))))))

		# x, read from the cache, is (PIECES . STEPS) with pieces of run's format for the steps
		(define (unit-entry? run x)
			(and (pair? x) (list? (car x)) (list? (cdr x)) (all cached-step? (cdr x))
				(if (eq? (opt run 'format) 'mmu)
					(all bytevector? (car x))
					(let ((ds (filter logical? (map cadr (cdr x)))))
						(and (= (length (car x)) (length ds)) (all (λ (p) (mmb-object? (car p) (cdr p))) (zip cons (car x) ds)))))))

		(define (strip-conv p)
			(cond
				((not (pair? p)) p)
				((eq? (car p) ':conv) (strip-conv (cadddr p)))
				(else (cons (car p) (cons (cadr p) (map strip-conv (cddr p)))))))

		# our proofs against an MMU file's, its sharing expanded: (equal-with-conversions
		# equal-without differ missing examples)
		(define (compare-mmu outs mmu)
			(let ((theirs (fold
						(λ (ff x)
							(let ((x (if (and (pair? x) (memq (car x) '(local pub))) (cdr x) x)))
								(if (and (pair? x) (eq? (car x) 'theorem)) (put ff (cadr x) x) ff)))
						empty mmu)))
				(fold
					(λ (acc o)
						(lets ((same (list-ref acc 0)) (eq (list-ref acc 1)) (df (list-ref acc 2)) (missing (list-ref acc 3)) (ex (list-ref acc 4))
								(name (car o)) (t (get theirs name #f)) (theirs (and t (unshare (list-ref t 6))))
								(ours (and (not (error? (cadr o))) (caddr (cadr o)))))
							(cond
								((error? (cadr o)) acc)
								((not t) (list same eq df (+ missing 1) ex))
								((equal? (strip-conv ours) (strip-conv theirs))
									(list (if (equal? ours theirs) (+ same 1) same) (+ eq 1) df missing ex))
								(else (list same eq (+ df 1) missing (if (< (length ex) 5) (append ex (list (list name (strip-conv ours) (strip-conv theirs)))) ex))))))
					(list 0 0 0 0 '()) outs)))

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

		(define (own-items u) (filter (λ (x) (not (memq (car x) '(imp option)))) (caddr u)))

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
						(else (after (cdr xs) (or own (not (eq? (car (car xs)) 'option)))))))))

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
							((or (eq? v u) hit (eq? (car (car items)) 'option)) (loop (cdr items) seen (cons (car items) out) placed))
							(placed (loop (cdr items) seen out placed))
							(else (loop (cdr items) seen (cons (list 'par name #f "" (list '() (cdr (assq v ifaces)) '() 0 #f)) out) #t))))))
			(lets ((seen out (emit u empty '()))) (reverse out)))

		(define (bad-outcome? o) (or (error? o) (error? (cadr o))))

		# a job: unit i elaborated on the results of the jobs it depends on, rs. → 'failed when a theorem
		# of it or of those failed, so the run fails; 'world when it has no result of its own, having
		# changed its Lisp world; or (IFACES PIECES OUTS SHARED), IFACES the steps of the job units of its
		# closure and its own
		(define (unit-job run S table i rs)
			(cond
				((memq 'failed rs) 'failed)
				((memq 'world rs) 'world)
				(else
					(lets ((ifaces (fold (λ (acc r) (fold (λ (acc p) (if (assq (car p) acc) acc (cons p acc))) acc (car r))) '() rs))
							(u (get table i #f))
							(key (or (cadr u) "par")))
						(if (null? (own-items u))
							(list (cons (cons i '()) ifaces) '() '() 0)
							(lets ((outs pubs prof (run-decls run S (job-decls table i key ifaces)))
									(failed (any bad-outcome? outs))
									(r (if failed "" (entries-pieces run pubs outs)))
									(entry (and (pair? r) (get (cadddr r) key #f))))
								(cond
									(failed 'failed)
									(entry (list (cons (cons i (reverse (cadr entry))) ifaces) (reverse (car entry)) outs (caddr r)))
									(else 'world))))))))

		# Replace each clean unit with its result; workers see import interfaces, never the cache.
		(define (par-decls sys run S decls)
			(lets ((original (unit-table decls))
					(cache (and (opt run 'cache) (make-cache (sys-fs sys) (opt run 'cache))))
					(options (map (λ (k) (opt run k)) '(build store fuel param format)))
					(keys (if cache (unit-keys sys cache (opt run 'base) original unit-imports options) empty))
					(replayable (letrec ((visit (λ (seen i)
						(if (get seen i #f) seen
							(lets ((u (get original i #f)) (ds (unit-imports u)) (seen (fold visit seen ds)))
								(put seen i (if (and (unit-eligible? u) (not (any (λ (x) (eq? (car x) 'lisp)) (own-items u)))
									(all (λ (j) (eq? (get seen j #f) 'yes)) ds)) 'yes 'no)))))))
						(ff-fold (λ (seen i _) (visit seen i)) empty keys)))
					(entries (ff-fold (λ (ff i key)
						(let ((v (and (eq? (get replayable i #f) 'yes) (string? key) (read-entry cache key))))
							(if (unit-entry? run v) (put ff i v) ff))) empty keys))
					(table (ff-map (λ (i u)
						(let ((r (get entries i #f)))
							(list (car u) #f (if r
								(append (filter (λ (x) (memq (car x) '(imp option))) (caddr u))
									(list (list 'cached (car u) #f "" (cons '() (cdr r)))))
								(caddr u))))) original))
					(n (ff-fold (λ (n i u) (+ n 1)) 0 table))
					(is (iota 0 1 n))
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
					# the nearest job units i depends on, through hits
					(deps (λ (i)
						(let loop ((js (unit-imports (get table i #f))) (seen empty) (out '()))
							(cond
								((null? js) (reverse out))
								((get seen (car js) #f) (loop (cdr js) seen out))
								((get job (car js) #f) (loop (cdr js) (put seen (car js) #t) (cons (car js) out)))
								(else (loop (append (unit-imports (get table (car js) #f)) (cdr js)) (put seen (car js) #t) out))))))
					(js (filter (λ (i) (get job i #f)) is))
					(jrun (fold del run '(fs clock t0 decls mm0-flat mm0-loaded mm0-decls)))
					(rs (if (null? js) '() (par-dag (λ (i rs) (unit-job jrun S table i rs)) (map (λ (i) (cons i (deps i))) js))))
					# an entry is of a run in which no import changed its Lisp world, which its key, of
					# the interfaces of the imports, does not say
					(worlds (map car (filter (λ (ir) (eq? (cdr ir) 'world)) (zip cons js rs))))
					(hits (ff-fold (λ (ff i v)
						(if (any (λ (j) (get (get closure i empty) j #f)) worlds) ff (put ff i v))) empty entries))
					(done (fold (λ (ff ir)
						(lets ((i (car ir)) (r (cdr ir)))
							(if (not (pair? r)) ff
								(lets ((steps (cdr (assq i (car r)))) (key (get keys i #f)))
									(if (and (eq? (get replayable i #f) 'yes) (string? key)) (write-entry cache key (cons (cadr r) steps)))
									(put ff i (list 'par (car (get table i #f)) #f "" (list (cadr r) steps (caddr r) (cadddr r))))))))
						(ff-map (λ (i v) (list 'cached (car (get table i #f)) #f "" v)) hits) (zip cons js rs))))
				(if (opt run 'cache-trace)
					(ff-fold (λ (_ i key) (write-stdout sys (msg "cache-unit " (car (get original i #f)) " " key " " (if (get hits i #f) "hit" "miss") "\n"))) #t keys))
				(if cache (let ((nh (length (ff->list hits)))) (write-stdout sys (msg "cache: " nh " hits, " (- n nh) " misses\n"))))
				(let loop ((ds decls) (stack '()) (k 0) (placed empty) (out '()))
					(if (null? ds) (reverse out)
						(lets ((x (car ds)) (i (and (pair? stack) (car stack))) (r (and i (get done i #f))))
							(case (car x)
								((enter) (loop (cdr ds) (cons k stack) (+ k 1) placed (cons (list 'enter (cadr x) #f "" #f) out)))
								((leave) (loop (cdr ds) (cdr stack) k placed (cons x out)))
								((merge option) (loop (cdr ds) stack k placed (cons x out)))
								(else (cond
									((not r) (loop (cdr ds) stack k placed (cons x out)))
									((get placed i #f) (loop (cdr ds) stack k placed out))
									(else (loop (cdr ds) stack k (put placed i #t) (cons r out)))))))))))

		(define (say sys . parts) (write-stdout sys (string-append (msg* parts) "\n")))

		(define (print-error sys run e)
			(say sys (if (eq? (opt run 'errors) 'sexp) (error-sexp e) (error-line e)))
			(let ((x (opt run 'expand)))
				(if x
					(let ((full (error-get e (car x))))
						(if full
							(say sys "  " (symbol->string (cadr x)) "@" (show-path (caddr x)) " = " (sexp-text (expand-handle full (caddr x)))))))))

		# --expand FIELD@PATH: (TERM-FIELD FIELD PATH)
		(define (parse-handle s)
			(let ((parts (split-char s #\@)))
				(and (= (length parts) 2)
					(let ((field (string->symbol (car parts)))
							(path (if (equal? (cadr parts) "root") '() (map (λ (w) (string->number w 10)) (split-char (cadr parts) #\.)))))
						(and (all number? path) (memq field '(expected actual))
							(list (if (eq? field 'expected) 'expected-term 'actual-term) field path))))))

		(define usage "usage: ya-lisp PROOF-FILE check [--only NAME [--repeat N]] [--store c|ref] [--errors line|sexp] [--fuel N] [--steps] [--profile] [--emit FILE] [--out FILE.mmu | --out FILE.mmb [--strip]] [--cache DIR] [--mmu FILE] [--variants FILE] [--expand FIELD@PATH] [--param STRING] [--negative-control FILE.mmu]")

		# run with its format, that of --out's file, MMB when there is none; or a message
		(define (with-format run)
			(lets ((out (opt run 'out)) (mmb? (and out (string-suffix? ".mmb" out))))
				(cond
					((and (opt run 'strip) (not mmb?)) "--strip is for --out FILE.mmb")
					((and (opt run 'control) mmb?) "--negative-control writes MMU only, not --out FILE.mmb")
					(else (put run 'format (if (or mmb? (not out)) 'mmb 'mmu))))))

		# command line → run ff, or a message
		(define (parse-args args)
			(if (not (and (pair? args) (equal? (car args) "check")))
				usage
				(let loop ((as (cdr args)) (run (list->ff (list (cons 'store 'c) (cons 'errors 'line)))))
					(cond
						((null? as) (with-format run))
						((equal? (car as) "--cache-trace") (loop (cdr as) (put run 'cache-trace #t)))
						((equal? (car as) "--strip") (loop (cdr as) (put run 'strip #t)))
						((equal? (car as) "--steps") (loop (cdr as) (put run 'steps #t)))
						((equal? (car as) "--profile") (loop (cdr as) (put run 'profile #t)))
						((null? (cdr as)) usage)
						(else
							(let ((k (car as)) (v (cadr as)) (more (cddr as)))
								(cond
									((equal? k "--only") (loop more (put run 'only (string->symbol v))))
									((equal? k "--store") (if (member v '("c" "ref")) (loop more (put run 'store (string->symbol v))) usage))
									((equal? k "--errors") (if (member v '("line" "sexp")) (loop more (put run 'errors (string->symbol v))) usage))
									((equal? k "--fuel") (let ((n (string->number v 10))) (if (and n (>= n 0)) (loop more (put run 'fuel n)) usage)))
									((equal? k "--repeat") (let ((n (string->number v 10))) (if (and n (>= n 0)) (loop more (put run 'repeat n)) usage)))
									((equal? k "--emit") (loop more (put run 'emit v)))
									((equal? k "--out") (loop more (put run 'out v)))
									((equal? k "--base") (loop more (put run 'base v)))
									((equal? k "--cache") (loop more (put run 'cache v)))
									((equal? k "--mmu") (loop more (put run 'mmu v)))
									((equal? k "--variants") (loop more (put run 'variants v)))
									((equal? k "--param") (loop more (put run 'param v)))
									((equal? k "--negative-control") (loop more (put run 'control v)))
									((equal? k "--expand") (let ((h (parse-handle v))) (if h (loop more (put run 'expand h)) usage)))
									(else usage))))))))

		(define (read-sexps fs path)
			(let ((text (read-file-string fs path)))
				(and text (force-ll (read-ll text)))))

		(define (clock-of run) (let ((c (opt run 'clock))) (and c (c))))

		(define (ms us) (quotient (+ us 500) 1000))

		# the n largest of an ff of times, as (KEY . TIME), largest first
		(define (largest ff n)
			(define (insert x xs)
				(cond
					((null? xs) (list x))
					((> (cdr x) (cdr (car xs))) (cons x xs))
					(else (cons (car xs) (insert x (cdr xs))))))
			(ff-fold (λ (top k t) (let ((xs (insert (cons k t) top))) (if (> (length xs) n) (take xs n) xs))) '() ff))

		(define (unit-task u)
			(let ((parts (split-char (symbol->string u) #\/)))
				(string->symbol (if (null? (cdr parts)) (symbol->string u) (car parts)))))

		# --profile: where the time of the run went, in ms
		(define (print-profile sys run prof t1 t2 t3)
			(lets ((kinds (caddr prof)) (units (cadddr prof)) (thms (list-ref prof 4))
					(tasks (ff-fold (λ (ff u t) (let ((k (unit-task u))) (put ff k (+ t (get ff k 0))))) empty units)))
				(say sys "profile: " (ms (- t1 (opt run 't0))) " ms from main to the declarations (the .mm0 read, units flattened), "
					(ms (- t2 t1)) " ms the declarations, " (ms (- t3 t2)) " ms output and checks after them")
				(for-each (λ (x) (say sys "profile: kind " (car x) " " (ms (cdr x)) " ms")) (largest kinds 20))
				(for-each (λ (x) (say sys "profile: task " (car x) " " (ms (cdr x)) " ms")) (largest tasks 30))
				(for-each (λ (x) (say sys "profile: unit " (car x) " " (ms (cdr x)) " ms")) (largest units 15))
				(for-each (λ (x) (say sys "profile: theorem " (car x) " " (ms (cdr x)) " ms")) (largest thms 15))))

		# elaborate per run; → exit status
		(define (check-file sys f run)
			(lets ((fs (sys-fs sys))
					(S (if (eq? (opt run 'store) 'c) c-store reference-store))
					(mm0-path (opt run 'mm0-path))
					(loaded (opt run 'mm0-loaded))
					(t1 (clock-of run))
					# with more than 1 job, units elaborated in jobs first (par-decls)
					(decls
						(if (and (or (opt run 'cache) (> (par-jobs sys) 1)) (not (opt run 'only)))
							(par-decls sys run S (opt run 'decls))
							(opt run 'decls)))
					(outs pubs prof (run-decls run S decls))
					(t2 (clock-of run)))
				(define (bad? o) (or (error? o) (error? (cadr o))))
				# an output not written leaves no older file at its path (E8.6 review 7)
				(define (refuse path . parts) (delete-file fs path) (say sys (msg* parts)))
				# nor one written in part
				(define (unwritten what path) (refuse path what ": cannot write " path))
				(define (out-error o) (if (error? o) o (cadr o)))
				(lets ((mm0-errors proved
							(cond
								((opt run 'only) (values '() #f))
								((mm0-error? loaded) (values (list (make-error 'io (format-error loaded) 'file (opt run 'file))) 0))
								((not (eq? loaded #t)) (values (list (make-error 'io (msg "cannot read " mm0-path) 'file (opt run 'file))) 0))
								(else (compare-mm0 run pubs (opt run 'mm0-flat) (fold (λ (ff o) (if (and (not (error? o)) (error? (cadr o))) (put ff (car o) #t) ff)) empty outs)))))
						(errors (append (map out-error (filter bad? outs)) mm0-errors))
						(done (filter (λ (o) (not (bad? o))) outs)))
					(for-each (λ (e) (print-error sys run e)) errors)
					# a later theorem may use a failed one, so a partial file would be wrong
					(define emitted
						(let ((path (opt run 'emit)))
							(cond
								((not path) #t)
								((pair? errors) (refuse path "emit: " path " not written, " (length errors) " errors") #f)
								((write-file-string fs path
										(string-concatenate (map (λ (o) (string-append (mmu-line (list-ref o 4) (if (list-ref o 3) 'pub 'local) (cadr o)) "\n")) done)))
									#t)
								(else (unwritten "emit" path) #f))))
					(define written
						(let ((path (opt run 'out)))
							(cond
								((not path) #t)
								# a negative control only: the output whatever failed, so that mm0-rs and mm0-c judge it
								((opt run 'control)
									(lets ((bvs (read-file-chunks fs (opt run 'control)))
											(items atoms (if bvs (mmu-read-chunks bvs empty-atoms) (values "cannot read it" empty-atoms))))
										(if (string? items)
											(begin (refuse path "out: " path " not written: " (opt run 'control) ": " items) #f)
											(lets ((theirs (fold (λ (ff x) (if (eq? (item-kind x) 'theorem) (put ff (item-name x) x) ff)) empty items))
													(subst (filter (λ (x) x) (map (λ (o) (let ((x (and (not (error? o)) (error? (cadr o)) (get theirs (car o) #f))))
																(and x (list (car o) (list ':raw x) 0 (list-ref o 3) (list-ref o 4)))))
															outs)))
													(r (output run pubs (append done subst))))
												(cond
													((string? r) (refuse path "out: " path " not written: " r) #f)
													((write-file fs path (car r))
														(say sys "out: " path ": a negative control, " (length subst) " failed theorems with the proofs of " (opt run 'control)) #f)
													(else (unwritten "out" path) #f))))))
								((pair? errors) (refuse path "out: " path " not written, " (length errors) " errors") #f)
								((opt run 'only) (refuse path "out: " path " not written: --only elaborates 1 theorem") #f)
								(else
									(let ((r (output run pubs done)))
										(cond
											((string? r) (refuse path "out: " path " not written: " r) #f)
											((write-file fs path (car r))
												(say sys "out: " path ": " (cadr r) " declarations, " (fold + 0 (map bytevector-length (car r))) " bytes, "
													(caddr r) " shared subproofs")
												#t)
											(else (unwritten "out" path) #f)))))))
					(say sys (opt run 'file) ": " (length done) " theorems elaborated and replay-checked, " (length errors) " errors"
						(let ((n (length (filter (λ (e) (and (eq? (cadddr e) 'cached) (eq? (decl-kind (cadr e)) 'theorem))) pubs))))
							(if (> n 0) (msg ", " n " theorems from the cache") ""))
						(if proved (msg "; proves the first " proved " of " (length (filter logical? (opt run 'mm0-flat))) " declarations of " (get f 'mm0 #f)) "")
						"; " (fold (λ (n o) (+ n (if (error? o) 0 (caddr o)))) 0 outs) " unification steps")
					(if (opt run 'steps)
						(for-each (λ (o) (if (not (error? o)) (say sys "steps " (car o) " " (caddr o)))) outs))
					(if (opt run 'mmu)
						(let ((mmu (read-sexps fs (opt run 'mmu))))
							(if (not mmu)
								(say sys "mmu: cannot read " (opt run 'mmu))
								(lets ((r (compare-mmu outs mmu)) (same (list-ref r 0))
										(eq (list-ref r 1)) (df (list-ref r 2)) (missing (list-ref r 3)) (ex (list-ref r 4)))
									(say sys "mmu: " (length done) " theorems: " eq " equal to " (opt run 'mmu) " with conversions dropped and sharing expanded, "
										same " of them with the same conversions, " df " differ, " missing " not there")
									(for-each (λ (x) (say sys "mmu: " (car x) " here " (sexp-text (cadr x)) "\nmmu: " (car x) " there " (sexp-text (caddr x)))) ex)))))
					(if prof (print-profile sys run prof t1 t2 (clock-of run)))
					(if (and (null? errors) emitted written) 0 1))))

		# a theorem form's binders, for a variant that changes its statement
		(define (theorem-binders decls name)
			(let ((d (find (λ (d) (and (eq? (car d) 'theorem) (eq? (cadr d) name))) decls)))
				(and d (cdr (list-ref d 4)))))

		# --variants FILE: each (variant ID (theorem NAME) OPTION ... (expect KIND PATH)) runs NAME
		# alone with the options (proof PRE) (statement STRING) (fuel N) (sealed DEF ...)
		# (extra-args #false), and must fail with KIND at PATH
		(define (check-variants sys f run)
			(let ((vs (read-sexps (sys-fs sys) (opt run 'variants))))
				(if (not vs)
					(begin (say sys "variants: cannot read " (opt run 'variants)) 1)
					(let loop ((vs vs) (bad 0) (n 0))
						(if (null? vs)
							(begin (say sys "variants: " n " broken proofs, " bad " not rejected as expected") (if (= bad 0) 0 1))
							(let* ((v (car vs)) (id (cadr v)) (o (λ (k) (let ((x (assq k (cddr v)))) (and x (cdr x)))))
									(name (car (o 'theorem)))
									(decl (find (λ (d) (eq? (cadr d) name)) (opt run 'decls)))
									(binders (and decl (theorem-binders (opt run 'decls) name)))
									(run (pipe run
											(put 'only name)
											(put 'proof (o 'proof))
											(put 'statement (and (o 'statement) (assert-text "theorem" name binders (car (o 'statement)))))
											(put 'fuel (if (o 'fuel) (car (o 'fuel)) (opt run 'fuel)))
											(put 'sealed (o 'sealed))
											(put 'no-extra-args (and (o 'extra-args) (not (car (o 'extra-args)))))))
									(S (if (eq? (opt run 'store) 'c) c-store reference-store)))
								(lets ((outs pubs prof (run-decls run S (opt run 'decls)))
										(e (and (pair? outs) (let ((o (last outs #f))) (if (error? o) o (and (error? (cadr o)) (cadr o))))))
										(expect (o 'expect))
										(good (and e (eq? (error-kind e) (car expect)) (equal? (error-get e 'path) (cadr expect)))))
									(say sys "variant " id ": " (if good "rejected as expected" "NOT AS EXPECTED"))
									(if e (print-error sys run e) (say sys "accepted"))
									(loop (cdr vs) (if good bad (+ bad 1)) (+ n 1)))))))))

		# (define main (proof-main F))
		(define (proof-main f)
			(λ (sys)
				(lets ((t0 (sys-clock sys)) (cl (command-line sys)) (run (parse-args (cdr cl))))
					(if (string? run)
						(begin (write-stderr sys (string-append run "\n")) 2)
						(lets ((file (car cl))
								(text (or (read-file-string (sys-fs sys) file) ""))
								(run (put run 'base (or (opt run 'base) (directory-of file))))
								(mm0-path (normalize-path (string-append (opt run 'base) "/" (get f 'mm0 #f))))
								(memo (and (not (opt run 'only)) (not (opt run 'variants)) (not (opt run 'control)) (not (opt run 'emit)) (not (opt run 'mmu)) (opt run 'cache)))
								(build (and memo (assq run-decls (sys-export-keys sys 'run-decls))))
								(native (and build (read-file-chunks (sys-fs sys) "/proc/self/exe")))
								(run (pipe run (put 'cache (and native memo)) (put 'build (and native (list (cdr build) (blake3 native))))))
								(flat loaded (load-mm0 (sys-fs sys) (opt run 'cache) (opt run 'build) mm0-path))
								(decls origin (file-decls f (if memo (list->ff (sys-export-keys sys 'F)) empty)))
								(run (pipe run
										(put 'fs (sys-fs sys))
										(put 't0 t0)
										(put 'clock (and (opt run 'profile) (λ () (sys-clock sys))))
										(put 'decls decls)
										(put 'origin origin)
										(put 'file file)
										(put 'mm0-path mm0-path)
										(put 'mm0-loaded loaded)
										(put 'mm0-flat flat)
										(put 'mm0-decls
											(fold (λ (ff d) (if (and (logical? d) (decl-name d)) (put ff (decl-name d) d) ff)) empty flat))
										(put 'lines (form-lines text)))))
							(let ((status (if (opt run 'variants) (check-variants sys f run) (check-file sys f run))))
								(if memo (cache-sweep (make-cache (sys-fs sys) memo) '(("elab" "unit") ("elab" "source") ("mm0") ("elab" "imports")) "YA_ELAB_CACHE_MIB"))
								status))))))))
