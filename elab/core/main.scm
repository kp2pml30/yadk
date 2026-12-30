# The program of a proof file (core file): its command line, the result cache looked up and written,
# the comparison with the .mm0, and the output linked and written. No key of a cached result covers
# what is here: what makes one is in (core job), and for the .mm0's in (core model).
# (proof-main F) checks the public declarations against the .mm0's, in order: a proof file may prove
# a prefix of it. --only NAME elaborates NAME in its context without the declarations after it or the
# .mm0 comparison: a fast loop, not a verdict. The .mm0 and nothing else is read: the program gets sys
# from main and passes its fs to the loader (ED2 revised, LD1). --out FILE.mmb writes the proofs as
# MMB for mm0-c, with --strip without its index, as mmu-mmb.scm makes it of the MMU; --out with any
# other name writes MMU

(define-library (core main)
	(import (owl toplevel) (owl sexp) (ya store) (ya store reference)
		(mm0 error) (mm0 lex) (mm0 env) (mm0 load)
		(core error) (core text) (core form) (core elab) (core entry) (core model) (core job) (core cache) (core place) (core thm-jobs) (out mmu) (out mmb) (out link)
		(only (ya sys) sys-export-keys sys-library-sources) (only (ya cache) make-cache cache-hold cache-sweep)
		(only (ya hash) blake3) (only (ya par) par-jobs))
	(export proof-main open-run ready-decls placed form-lines decl-line)
	(begin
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
		# forms that take the name of another declaration, or one that another can have
		(define naming-heads '("(notation" "(tactic"))
		(define (naming-key name) (string->symbol (string-append "(" name)))

		# line of the first declaration form (KIND F [VIS] NAME ...) per name, from the source text, that of
		# the first of naming-heads under its naming-key, and under generate that of the only generate form
		(define (form-lines text)
			(let loop ((ls (split-lines text)) (i 1) (out empty))
				(if (null? ls)
					out
					(let ((ws (words (car ls))))
						(loop (cdr ls) (+ i 1)
							(cond
								((null? ws) out)
								((equal? (car ws) "(generate") (put out 'generate (if (get out 'generate #f) 0 i)))
								((and (>= (length ws) 3) (or (member (car ws) declaration-heads) (member (car ws) naming-heads)))
									(let* ((rest (cddr ws)) (name (if (and (member (car rest) '("pub" "local" "abstract")) (pair? (cdr rest))) (cadr rest) (car rest)))
											(key (if (member (car ws) naming-heads) (naming-key name) (string->symbol name))))
										(if (get out key #f) out (put out key i))))
								(else out)))))))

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

		# a theorem as MMU writes it, on 1 line, a subproof used more than once in a (:let H P BODY)
		(define (mmu-line d vis proof)
			(lets ((dummies (cadr proof))
					(bindings body (share-proof (caddr proof) (proof-names d dummies))))
				(sexp-text
					(append (if (eq? vis 'pub) (list 'theorem) (list 'local 'theorem))
						(list (decl-name d) (binders-sexp (list-ref d 2)) (list-ref d 3) (list-ref d 4) dummies
							(foldr (λ (b body) (list ':let (car b) (cadr b) body)) body bindings))))))

		# the objects that roots refer to, transitively, in order, every sort kept: (OBJECTS . NAMES), or a
		# message naming a root that is no term or theorem. fail is mmb-link's
		(define (prune objects roots fail)
			(lets ((by (fold (λ (ff o) (if (eq? (car o) 'sort) ff (put ff (cadr o) o))) empty objects))
					(missing (filter (λ (n) (not (get by n #f))) roots)))
				(if (pair? missing)
					(msg "--prune: no declaration " (car missing))
					(let loop ((todo roots) (keep empty))
						(cond
							((null? todo)
								(let ((kept (filter (λ (o) (or (eq? (car o) 'sort) (get keep (cadr o) #f))) objects)))
									(cons kept (map cadr (filter (λ (o) (not (eq? (car o) 'sort))) kept)))))
							((get keep (car todo) #f) (loop (cdr todo) keep))
							(else
								(let ((o (get by (car todo) #f)))
									(if o
										(loop (fold (λ (t r) (cons (cdr r) t)) (cdr todo) (caddr (object-of o (λ (m) (fail m (cadr o)))))) (put keep (car todo) #t))
										(loop (cdr todo) keep)))))))))

		(define (chunks-length bvs) (fold + 0 (map bytevector-length bvs)))

		# where the statements of an MMB are until its length before them is known
		(define (spool-path run) (string-append (opt run 'out) ".statements"))

		# the file of entries in run's format: (FILE DECLARATIONS SHARED ...), or a message, which says when
		# the declaration that does not link was read from the cache, or #false when it cannot be written; with
		# --prune ROOTS only what they refer to, transitively, and (FILE DECLARATIONS SHARED (kept NAME ...)), the
		# names of its terms and theorems. FILE is an MMU's chunks, or (spooled HEAD TAIL BYTES), an MMB's before
		# and after its statements, of BYTES bytes in the file at spool-path
		(define (output run entries done)
			(let ((r (entries-pieces run entries done)))
				(define (cached? name)
					(any (λ (e) (and (eq? (cadddr e) 'cached) (logical? (cadr e)) (eq? (decl-name (cadr e)) name))) entries))
				(let* ((p (if (and (pair? r) (opt run 'prune))
								(call/cc (λ (k) (prune (car r) (opt run 'prune) (λ (m name) (k (msg name ": " m))))))
								(cons (and (pair? r) (car r)) #f)))
						(objects (if (pair? p) (car p) p)) (kept (and (pair? p) (cdr p))))
				(cond
					((or (string? r) (eq? (opt run 'format) 'mmu)) r)
					((string? p) p)
					(else
					(let ((mmb
								(call/cc
									(λ (k)
										(define (fail m name)
											(k
												(if (cached? name)
													(msg m "; " name " is from the result cache " (opt run 'cache)
														": run with no cache, or delete that directory to have it made again")
													m)))
										(define (spool n chunks)
											(if (append-file (opt run 'fs) (spool-path run) chunks) (+ n (chunks-length chunks)) (k #f)))
										(delete-file (opt run 'fs) (spool-path run))
										(lets ((head tail bytes (mmb-link-spooled objects (opt run 'strip) fail spool 0)))
											(list 'spooled head tail bytes))))))
						(cond
							((not (pair? mmb)) mmb)
							(kept (list mmb (length objects) (caddr r) (cons 'kept kept)))
							(else (cons mmb (cdr r))))))))))

		# output's FILE at path: its length, or #false
		(define (write-output run path file)
			(let ((fs (opt run 'fs)))
				(if (eq? (car file) 'spooled)
					(lets ((head (cadr file)) (tail (caddr file)) (bytes (cadddr file)))
						(and (write-file fs path head)
							(or (= bytes 0) (append-file-from fs path (spool-path run)))
							(append-file fs path tail)
							(+ (chunks-length head) bytes (chunks-length tail))))
					(and (write-file fs path file) (chunks-length file)))))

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
								(ours (and (not (error? (cadr o))) (unshare (caddr (cadr o))))))
							(cond
								((error? (cadr o)) acc)
								((not t) (list same eq df (+ missing 1) ex))
								((equal? (strip-conv ours) (strip-conv theirs))
									(list (if (equal? ours theirs) (+ same 1) same) (+ eq 1) df missing ex))
								(else (list same eq (+ df 1) missing (if (< (length ex) 5) (append ex (list (list name (strip-conv ours) (strip-conv theirs)))) ex))))))
					(list 0 0 0 0 '()) outs)))

		# the units of decls the cache does not have elaborated in jobs (core job), each clean unit
		# replaced with its result
		(define (par-decls sys run S decls)
			(lets ((table (unit-table decls))
					(cache (and (opt run 'cache) (make-cache (sys-fs sys) (opt run 'cache))))
					(options (cons (opt run 'job-build) (map (λ (k) (opt run k)) result-options)))
					(keys (if cache (unit-keys sys cache (opt run 'base) table unit-imports options) empty))
					(replayable (if cache (replayable-units table) empty))
					(entries (ff-fold (λ (ff i key)
						(let ((v (and (get replayable i #f) (string? (car key)) (read-entry cache (car key)))))
							(if (unit-entry? run v) (put ff i v) ff))) empty keys))
					# of the units that missed, their chained items and the entry of their theorems or #false
					(theorems
						(ff-fold (λ (ff i key)
							(if (and (opt run 'objects) (get replayable i #f) (string? (cdr key)) (not (get entries i #f)))
								(put ff i (cons (chained (get table i #f)) (read-entry cache (cdr key))))
								ff))
							empty keys))
					(units (ff-fold (λ (ff i xv) (put ff i (with-kept (get table i #f) (car xv) (cdr xv)))) table theorems))
					(hits done failed (run-units run S units entries cache (ff-fold (λ (ff i key) (if (get replayable i #f) (put ff i (car key)) ff)) empty keys)))
					(_ (for-each
							(λ (ip)
								(lets ((i (car ip)) (xv (get theorems i #f)) (v (and xv (kept-entry (car xv) (cdr ip) (cdr xv)))))
									(if v (write-entry cache (cdr (get keys i #f)) v))))
							(append failed (map (λ (d) (cons (car d) (theorem-objects (cadr d) (caddr d)))) done))))
					# units with a failed theorem go in the run itself, which proves what failed and what is generated: an ff
					# of index → items
					(again (fold (λ (ff ip) (put ff (car ip) (with-proven (get units (car ip) #f) (cdr ip)))) empty failed))
					(name (λ (i) (car (get units i #f))))
					(results
						(fold (λ (ff d) (put ff (car d) (list 'par (name (car d)) #f "" (cdr d))))
							(ff-map (λ (i v) (list 'cached (name i) #f "" v)) hits) done)))
				(if (opt run 'cache-trace)
					(ff-fold (λ (_ i key) (write-stdout sys (msg "cache-unit " (name i) " " (car key) " " (if (get hits i #f) "hit" "miss") "\n"))) #t keys))
				(if (and cache (not (opt run 'quiet)))
					(lets ((nh (length (ff->list hits))) (n (length (ff->list units)))) (write-stdout sys (msg "cache: " nh " hits, " (- n nh) " misses\n"))))
				(let loop ((ds decls) (stack '()) (k 0) (placed empty) (out '()))
					(if (null? ds) (reverse out)
						(lets ((x (car ds)) (i (and (pair? stack) (car stack))) (r (and i (get results i #f))))
							(case (car x)
								((enter) (loop (cdr ds) (cons k stack) (+ k 1) placed (cons (list 'enter (cadr x) #f "" #f) out)))
								((leave) (loop (cdr ds) (cdr stack) k placed (cons x out)))
								((merge option tactic) (loop (cdr ds) stack k placed (cons x out)))
								(else (cond
									((get again i #f) => (λ (theorems) (loop (cdr ds) stack k placed (cons (if (eq? (car x) 'theorem) (get theorems (cadr x) x) x) out))))
									((not r) (loop (cdr ds) stack k placed (cons x out)))
									((get placed i #f) (loop (cdr ds) stack k placed out))
									(else (loop (cdr ds) stack k (put placed i #t) (cons r out)))))))))))

		(define (run-store run) (if (eq? (opt run 'store) 'c) c-store reference-store))

		# the declarations of run as run-decls takes them: units read from the cache or elaborated in jobs
		# first, even with 1 job and no cache, so that the run holds each unit's pieces, not its proofs.
		# But for --profile and (fix main)'s watch, which jobs have not, those go in the run itself, with
		# 1 job and no cache
		(define (ready-decls sys run)
			(if (and (not (opt run 'only))
					(or (opt run 'cache) (> (par-jobs sys) 1) (not (or (opt run 'profile) (opt run 'watch)))))
				(par-decls sys run (run-store run) (opt run 'decls))
				(opt run 'decls)))

		(define (say sys . parts) (write-stdout sys (string-append (msg* parts) "\n")))

		# --Places

		# the file of each unit f imports whose library was loaded from one: ((NAME . PATH) ...)
		(define (unit-paths sys f)
			(define (by-key xs) (fold (λ (ff x) (if (string? (car x)) (put ff (string->symbol (car x)) (cdr x)) ff)) empty xs))
			(define paths (by-key (map (λ (x) (cons (car x) (caddr x))) (sys-library-sources sys))))
			(define keys (list->ff (sys-export-keys sys 'F)))
			(let walk ((f f) (out '()))
				(fold
					(λ (out item)
						(if (or (not (eq? (car item) 'unit)) (assoc (cadr item) out))
							out
							(lets ((g (list-ref item 4)) (key (get keys g #f)))
								(walk g (cons (cons (cadr item) (and (string? key) (get paths (string->symbol key) #f))) out)))))
					out (get f 'decls '()))))

		# the line of text with declaration name: of its form, else the first that has it as a word, as that
		# of a macro or generator, else of the only generate form, or #false
		(define (decl-line text lines name)
			(or (get lines name #f)
				(get lines (naming-key (symbol->string name)) #f)
				(let ((word (symbol->string name)))
					(let loop ((ls (split-lines text)) (i 1))
						(cond ((null? ls) #f) ((member word (words (car ls))) i) (else (loop (cdr ls) (+ i 1))))))
				(let ((k (get lines 'generate #f))) (and k (> k 0) k))))

		# errors with the file and line of the source of their unit or of the program, those of an item of
		# a proof form with the item's line
		(define (placed run errors)
			(define units (if (any (λ (e) (not (equal? (error-get e 'file) (opt run 'file)))) errors) ((opt run 'units)) '()))
			(define (path-of e)
				(let ((x (assoc (error-get e 'file) units))) (if (and x (cdr x)) (cdr x) (error-get e 'file))))
			# (TEXT LINES . PLACES) of the file at path, or #false
			(define (source path)
				(let ((text (read-file-string (opt run 'fs) path))) (and text (cons text (cons (form-lines text) (line-places text))))))
			(let loop ((es errors) (sources '()) (out '()))
				(if (null? es)
					(reverse out)
					(lets ((e (car es)) (path (path-of e))
							# no file to fix is known for a unit with no file of its own
							(e (if (and (equal? path (error-get e 'file)) (not (equal? path (opt run 'file)))) (error-put e 'fixable #f) e))
							(sources (if (assoc path sources) sources (cons (cons path (source path)) sources)))
							(src (cdr (assoc path sources)))
							(line (or (error-get e 'line) (and src (error-get e 'decl) (decl-line (car src) (cadr src) (error-get e 'decl)))))
							(k (error-get e 'item))
							(form (and k src line (get (cddr src) line #f)))
							(lines (and form (item-lines form)))
							(line (if (and lines (< k (vector-length lines))) (vector-ref lines k) line)))
						(loop (cdr es) sources (cons (pipe e (error-put 'file path) (error-put 'line line)) out))))))

		# path as a word of a shell
		(define (shell-word path)
			(define (plain? c) (or (<= 97 c 122) (<= 64 c 90) (<= 43 c 58) (eq? c 95)))
			(if (all plain? (string->list path))
				path
				(string-append "'" (join "'\\''" (split-char path #\')) "'")))

		# the command that writes what sources lack, for the files of errors
		(define (say-fix sys run errors)
			(for-each
				(λ (path) (say sys "fix: to have what the source lacks written, run `" (or (opt run 'fix-command) "ya-prove fix") " " (shell-word path) "`"))
				(reverse (fold (λ (out e) (let ((path (error-get e 'file))) (if (or (not (error-get e 'fixable)) (member path out)) out (cons path out)))) '() errors))))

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

		(define usage "usage: ya-lisp PROOF-FILE check [--only NAME [--repeat N]] [--store c|ref] [--errors line|sexp] [--fuel N] [--steps] [--profile] [--progress N] [--emit FILE] [--out FILE.mmu | --out FILE.mmb [--strip] [--prune NAME,...]] [--cache DIR] [--mmu FILE] [--variants FILE] [--expand FIELD@PATH] [--param STRING] [--negative-control FILE.mmu]")

		# run with its format, that of --out's file, MMB when there is none; or a message
		(define (with-format run)
			(lets ((out (opt run 'out)) (mmb? (and out (string-suffix? ".mmb" out))))
				(cond
					((and (opt run 'strip) (not mmb?)) "--strip is for --out FILE.mmb")
					((and (opt run 'repeat) (not (opt run 'only))) "--repeat is for --only NAME")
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
									((equal? k "--progress") (let ((n (string->number v 10))) (if (and n (> n 0)) (loop more (put run 'every n)) usage)))
									((equal? k "--emit") (loop more (put run 'emit v)))
									((equal? k "--out") (loop more (put run 'out v)))
									((equal? k "--prune")
										(let ((names (let split ((cs (string->list v)) (cur '()) (out '()))
													(cond
														((null? cs) (reverse (if (null? cur) out (cons (list->string (reverse cur)) out))))
														((eqv? (car cs) #\,) (split (cdr cs) '() (if (null? cur) out (cons (list->string (reverse cur)) out))))
														(else (split (cdr cs) (cons (car cs) cur) out))))))
											(if (null? names) usage (loop more (put run 'prune (map string->symbol names))))))
									((equal? k "--base") (loop more (put run 'base v)))
									((equal? k "--cache") (loop more (put run 'cache v)))
									((equal? k "--mmu") (loop more (put run 'mmu v)))
									((equal? k "--variants") (loop more (put run 'variants v)))
									((equal? k "--param") (loop more (put run 'param v)))
									((equal? k "--fix-command") (loop more (put run 'fix-command v)))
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

		# a theorem's name without its trailing digits, as generated helpers are numbered
		(define (stem name)
			(let loop ((cs (reverse (string->list (symbol->string name)))))
				(if (and (pair? cs) (pair? (cdr cs)) (char<=? #\0 (car cs)) (char<=? (car cs) #\9)) (loop (cdr cs)) (string->symbol (list->string (reverse cs))))))

		# --profile: where the time of the run went, in ms
		(define (print-profile sys run prof t1 t2 t3)
			(lets ((kinds (caddr prof)) (units (cadddr prof)) (thms (list-ref prof 4))
					(tasks (ff-fold (λ (ff u t) (let ((k (unit-task u))) (put ff k (+ t (get ff k 0))))) empty units)))
				(say sys "profile: " (ms (- t1 (opt run 't0))) " ms from main to the declarations (the .mm0 read, units flattened), "
					(ms (- t2 t1)) " ms the declarations, " (ms (- t3 t2)) " ms output and checks after them")
				(for-each (λ (x) (say sys "profile: kind " (car x) " " (ms (cdr x)) " ms")) (largest kinds 20))
				(for-each (λ (x) (say sys "profile: task " (car x) " " (ms (cdr x)) " ms")) (largest tasks 30))
				(for-each (λ (x) (say sys "profile: unit " (car x) " " (ms (cdr x)) " ms")) (largest units 15))
				(for-each (λ (x) (say sys "profile: theorem " (car x) " " (ms (cdr x)) " ms")) (largest thms 15))
				(lets ((stems (ff-fold (λ (ff k t) (let* ((s (stem k)) (c (get ff s '(0 . 0)))) (put ff s (cons (+ 1 (car c)) (+ t (cdr c)))))) empty thms))
						(times (ff-map (λ (s c) (cdr c)) stems)))
					(for-each (λ (x) (say sys "profile: stem " (car x) " " (car (get stems (car x) #f)) " theorems " (ms (cdr x)) " ms")) (largest times 15)))))

		# elaborate per run; → exit status
		(define (check-file sys f run)
			(lets ((fs (sys-fs sys))
					(S (run-store run))
					(mm0-path (opt run 'mm0-path))
					(loaded (opt run 'mm0-loaded))
					(t1 (clock-of run))
					(decls (ready-decls sys run))
					(outs pubs prof (run-decls run S decls))
					(t2 (clock-of run)))
				(define (bad? o) (or (error? o) (error? (cadr o))))
				# an output not written leaves no older file at its path (E8.6 review 7)
				(define (refuse path . parts) (delete-file fs path) (say sys (msg* parts)))
				# nor one written in part
				(define (unwritten what path) (refuse path what ": cannot write " path))
				(define failed (map (λ (o) (if (error? o) o (cadr o))) (filter bad? outs)))
				(lets ((mm0-errors proved
							(cond
								((opt run 'only) (values '() #f))
								((mm0-error? loaded) (values (list (make-error 'io (format-error loaded) 'file (opt run 'file))) 0))
								((not (eq? loaded #t)) (values (list (make-error 'io (msg "cannot read " mm0-path) 'file (opt run 'file))) 0))
								(else (compare-mm0 run pubs (opt run 'mm0-flat) (fold (λ (ff o) (if (and (not (error? o)) (error? (cadr o))) (put ff (car o) #t) ff)) empty outs)))))
						(errors (placed run (append (foldr append '() (map (λ (e) (cons e (or (error-get e 'more) '()))) failed)) mm0-errors)))
						(done (filter (λ (o) (not (bad? o))) outs)))
					(for-each (λ (e) (print-error sys run e)) errors)
					(say-fix sys run errors)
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
									(lets ((r (output run pubs done))
											(kept (and (pair? r) (pair? (cdddr r)) (pair? (cadddr r)) (eq? (car (cadddr r)) 'kept) (cdr (cadddr r)))))
										(cond
											((string? r) (refuse path "out: " path " not written: " r) #f)
											((not r) (unwritten "out" path) #f)
											((and kept
													(not (write-file fs (string-append path ".keep")
														(map (λ (n) (string->utf8 (string-append (symbol->string n) "\n"))) kept))))
												(unwritten "out" (string-append path ".keep")) #f)
											((write-output run path (car r))
												=> (λ (bytes)
													(say sys "out: " path ": " (cadr r) " declarations, " bytes " bytes, "
														(caddr r) " shared subproofs" (if kept (msg ", pruned to the closure of " (opt run 'prune) ", their names in " path ".keep") ""))
													#t))
											(else (unwritten "out" path) #f)))))))
					(if (and (opt run 'out) (eq? (opt run 'format) 'mmb)) (delete-file fs (spool-path run)))
					(say sys (opt run 'file) ": " (length (filter (λ (o) (not (kept-outcome? o))) done)) " theorems elaborated and replay-checked, " (length errors) " errors"
						(let ((n (+ (length (filter kept-outcome? done)) (length (filter (λ (e) (and (eq? (cadddr e) 'cached) (eq? (decl-kind (cadr e)) 'theorem))) pubs)))))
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
									(S (run-store run)))
								(lets ((outs pubs prof (run-decls run S (opt run 'decls)))
										(e (and (pair? outs) (let ((o (last outs #f))) (if (error? o) o (and (error? (cadr o)) (cadr o))))))
										(expect (o 'expect))
										(good (and e (eq? (error-kind e) (car expect)) (equal? (error-get e 'path) (cadr expect)))))
									(say sys "variant " id ": " (if good "rejected as expected" "NOT AS EXPECTED"))
									(if e (print-error sys run e) (say sys "accepted"))
									(loop (cdr vs) (if good bad (+ bad 1)) (+ n 1)))))))))

		# run, which has the options of a command line, made ready to elaborate f, the source of which is
		# file; memo is the result cache's directory, or #false
		(define (open-run sys f run file memo)
			(lets ((text (or (read-file-string (sys-fs sys) file) ""))
					(native (and memo (read-file-chunks (sys-fs sys) "/proc/self/exe")))
					# what makes an entry: the library of the code, by a value it exports, and the binary
					(build-of (λ (name value)
						(let ((x (and native (assq value (sys-export-keys sys name))))) (and x (list (cdr x) (blake3 native))))))
					(job-build (build-of 'run-units run-units))
					(model-build (build-of 'load-mm0 load-mm0))
					(theorem-build (build-of 'theorem-jobs theorem-jobs))
					(decls origin (file-decls f (if memo (list->ff (sys-export-keys sys 'F)) empty))))
				(pipe run
					(put 'base (or (opt run 'base) (directory-of file)))
					(put 'cache (and job-build model-build memo))
					(put 'job-build job-build)
					(put 'model-build model-build)
					(put 'theorem-build theorem-build)
					(put 'fs (sys-fs sys))
					(put 'decls decls)
					(put 'origin origin)
					(put 'units (λ () (unit-paths sys f)))
					(put 'file file)
					(put 'lines (form-lines text)))))

		# where the result cache has theorems (core thm-jobs)
		(define theorem-entries '("elab" "theorem"))

		(define (run-main sys f)
			(lets ((t0 (sys-clock sys)) (cl (command-line sys)) (run (parse-args (cdr cl))))
				(if (string? run)
					(begin (write-stderr sys (string-append run "\n")) 2)
					(lets ((memo (and (not (opt run 'only)) (not (opt run 'variants)) (not (opt run 'control)) (not (opt run 'emit)) (not (opt run 'mmu)) (opt run 'cache)))
							# the link reads the entries of theorems proven long before
							(_ (and memo (cache-hold (make-cache (sys-fs sys) memo) theorem-entries)))
							(run (open-run sys f run (car cl) memo))
							# MMB objects made as theorems are proven, their proofs dropped, unless an output reads them
							(run (put run 'objects
									(and (eq? (opt run 'format) 'mmb) (or (opt run 'out) memo) (not (opt run 'only)) (not (opt run 'variants))
										(not (opt run 'control)) (not (opt run 'emit)) (not (opt run 'mmu)))))
							# generated theorems proven in jobs or read from the cache, whose outcomes are objects;
							# --profile times them in the run
							(run (put run 'theorem-jobs
									(and (opt run 'objects) (not (opt run 'profile)) (or (opt run 'cache) (> (par-jobs sys) 1))
										(theorem-jobs (run-store run) (par-jobs sys)
											(and (opt run 'cache) (opt run 'theorem-build)
												(cons (make-cache (sys-fs sys) (opt run 'cache)) (opt run 'theorem-build)))))))
							(mm0-path (normalize-path (string-append (opt run 'base) "/" (get f 'mm0 #f))))
							(flat loaded (load-mm0 (sys-fs sys) (opt run 'cache) (opt run 'model-build) mm0-path))
							(run (pipe run
									(put 't0 t0)
									(put 'clock (and (opt run 'profile) (λ () (sys-clock sys))))
									(put 'progress
										(let ((n (opt run 'every)))
											(and n (cons n (λ (text) (write-stderr sys (msg "progress: " (ms (- (sys-clock sys) t0)) " ms: " text "\n")))))))
									(put 'mm0-path mm0-path)
									(put 'mm0-loaded loaded)
									(put 'mm0-flat flat)
									(put 'mm0-decls
										(fold (λ (ff d) (if (and (logical? d) (decl-name d)) (put ff (decl-name d) d) ff)) empty flat)))))
						(let ((status (if (opt run 'variants) (check-variants sys f run) (check-file sys f run))))
							(if memo
								(let ((cache (make-cache (sys-fs sys) memo)))
									(cache-sweep cache '(("elab" "unit") ("elab" "kept") ("elab" "source") ("mm0") ("elab" "imports")) "YA_ELAB_CACHE_MIB" #f)
									# of their own limit, so that a large program evicts no unit
									(cache-sweep cache (list theorem-entries) "YA_ELAB_CACHE_MIB" #f)))
							status)))))

		# (define main (proof-main F))
		(define (proof-main f) (λ (sys) (run-main sys f)))))
