# The result cache of transpiled units (ya-elab/cache.sh, ELABORATOR.md E9.5), the work of its
# commands in 1 process. A unit's key is the BLAKE3 of the build (this image, ya-elab's sources,
# the check options that change what it elaborates: --store, --fuel, --param, and the libraries
# that set options, which apply to every unit), its library's text, the frozen files it names and
# the keys of the libraries under ROOT it imports; its entry KEY.mmu, KEY.fasl is what ya-elab check
# --cache wrote for it, KEY.sum their BLAKE3s. The cache is untrusted: the MMU made from it is
# judged by mm0-rs and mm0-c as any other
#   prepare ROOT CACHE NEW STORE FUEL PARAM --build F ... --files F ... --roots F ...
#     every library of --files that is a unit: on a hit, the entry is copied into NEW/hit and its
#     declarations are replaced by (cached F "NEW/hit/KEY"); else its unit gets the key, for ya-elab
#     check --cache NEW to write. An entry that does not match its sum is a miss, made again, as is
#     a unit that imports after a declaration. A hit nothing kept whole imports more than F of (a
#     miss, a root, a library with other forms) is cut to F, 1 library that imports only the F of
#     the libraries kept whole it reaches: its items go to NEW/hit/tree.fasl. --roots are the
#     programs, kept whole; --build the sources of the build
#   publish NEW CACHE KEY ...
#     the entries KEY of NEW summed and written into CACHE, each file atomically, the sum last
#   sum DIR KEY ...
#     DIR/KEY.sum made again from DIR/KEY.mmu and DIR/KEY.fasl
# A hit rewrites its sum in CACHE, so that its time is that of its last hit. What prepare reads
# of a library's text is kept in CACHE/prepare by (ya cache), so a text seen before is not parsed

(define-library (core cache)
	(import (owl toplevel) (ya sys) (only (ya hash) blake3 hash32 image-hash) (only (ya fasl) fasl-encode) (only (ya cache) make-cache make-cached))
	(export cache-main)
	(begin
		(define (string-prefix? p s) (and (>= (string-length s) (string-length p)) (equal? (substring s 0 (string-length p)) p)))

		(define (string-suffix? p s)
			(let ((n (string-length s)) (m (string-length p)))
				(and (>= n m) (equal? (substring s (- n m) n) p))))

		(define (split-char s c)
			(let loop ((cs (reverse (string->list s))) (cur '()) (out '()))
				(cond
					((null? cs) (cons (list->string cur) out))
					((eq? (car cs) c) (loop (cdr cs) '() (cons (list->string cur) out)))
					(else (loop (cdr cs) (cons (car cs) cur) out)))))

		# the index of the first occurrence of p in s from i, or #false
		(define (search s p i)
			(let ((n (string-length s)) (m (string-length p)))
				(let loop ((i i))
					(cond
						((> (+ i m) n) #f)
						((let match ((j 0)) (or (= j m) (and (eq? (string-ref s (+ i j)) (string-ref p j)) (match (+ j 1))))) i)
						(else (loop (+ i 1)))))))

		(define (join sep xs)
			(if (null? xs) "" (string-concatenate (cons (car xs) (foldr (λ (x acc) (cons sep (cons x acc))) (quote ()) (cdr xs))))))

		(define (key-of x) (hash32 (blake3 (fasl-encode x))))

		(define (sum-text mmu fasl) (string-append (hash32 (blake3 mmu)) " " (hash32 (blake3 fasl)) "\n"))

		# the heads of the forms a hit replaces: declarations and generate, whose output its entry has
		(define decl-heads '("theorem" "def" "term" "sort" "axiom" "delimiter" "prefix" "infixl" "infixr" "coercion" "notation" "generate"))

		# --A library's text, as bytes: a line is its range (START . END) of them, END before its newline

		(define (bytes-of s) (string->bytes s))

		(define (text-bytes s) (list->bytevector (string->bytes s)))

		(define newline-bytes (text-bytes "\n"))

		# the lines of bv, with no last empty line
		(define (bv-lines bv)
			(let ((n (bytevector-length bv)))
				(let loop ((i 0) (start 0) (out '()))
					(cond
						((= i n) (reverse (if (< start n) (cons (cons start n) out) out)))
						((eq? (bytevector-u8-ref bv i) 10) (loop (+ i 1) (+ i 1) (cons (cons start i) out)))
						(else (loop (+ i 1) start out))))))

		# the text of line r, empty when it is not UTF-8, as no text the checks look for is
		(define (line-string bv r) (bytes->string (bytevector->list (bytevector-copy bv (car r) (cdr r))) ""))

		# whether line r of bv starts with the bytes p
		(define (line-prefix? bv r p)
			(let loop ((i (car r)) (p p))
				(cond
					((null? p) #t)
					((>= i (cdr r)) #f)
					((eq? (bytevector-u8-ref bv i) (car p)) (loop (+ i 1) (cdr p)))
					(else #f))))

		(define (line-byte bv r k) (let ((i (+ (car r) k))) (and (< i (cdr r)) (bytevector-u8-ref bv i))))

		# a line that starts a form of the library's body: 2 tabs and not a third
		(define (form-start? bv r) (and (eq? (line-byte bv r 0) 9) (eq? (line-byte bv r 1) 9) (line-byte bv r 2) (not (eq? (line-byte bv r 2) 9))))

		# a form's head and whether F is its first argument, or #false when it is not a list
		(define (form-head bv r)
			(and (eq? (line-byte bv r 2) 40)
				(let ((ws (split-char (line-string bv (cons (+ (car r) 3) (min (cdr r) (+ (car r) 83)))) #\space)))
					(cons (car ws)
						(and (pair? (cdr ws)) (or (equal? (cadr ws) "F") (string-prefix? "F)" (cadr ws))))))))

		# the texts in s between a ( and the next ) with no ( between, in order
		(define (groups s)
			(let loop ((cs (string->list s)) (cur #f) (out '()))
				(cond
					((null? cs) (reverse out))
					((eq? (car cs) #\() (loop (cdr cs) '() out))
					((and cur (eq? (car cs) #\))) (loop (cdr cs) #f (cons (list->string (reverse cur)) out)))
					(cur (loop (cdr cs) (cons (car cs) cur) out))
					(else (loop (cdr cs) #f out)))))

		# a library's text bv: (BV LINES HEADER-END UNIT NAMES FROZEN HEADER UNIT-TEXT F-IMPORTS).
		# HEADER-END is the index of the line of (export, HEADER the lines before it as text, NAMES the
		# (NAME ...) groups of HEADER as (NAME . F-ONLY), F-ONLY when every 1 is (only (NAME) F), UNIT
		# the line of (define F (unit "NAME")) or #false, F-IMPORTS (NAME . IMPORT) for each (only (NAME)
		# F), IMPORT as HEADER has it, with no closing ) of the import list
		(define (parse bv)
			(let* ((lines (bv-lines bv))
					(header (let loop ((ls lines) (i 0)) (cond ((null? ls) i) ((line-prefix? bv (car ls) (bytes-of "\t(export")) i) (else (loop (cdr ls) (+ i 1))))))
					(hdr (map (λ (r) (line-string bv r)) (take lines header)))
					(names
						(fold
							(λ (acc l)
								(fold
									(λ (acc g)
										(let ((f (and (search l (string-append "(only (" g ") F)") 0) #t)) (old (assoc g acc)))
											(if old
												(map (λ (x) (if (eq? x old) (cons g (and f (cdr old))) x)) acc)
												(append acc (list (cons g f))))))
									acc (groups l)))
							'() hdr))
					(unit (find
							(λ (r)
								(and (line-prefix? bv r (bytes-of "\t\t(define F (unit \""))
									(let ((l (line-string bv r)))
										(and (string-suffix? "\"))" l) (>= (string-length l) 22) (not (memv #\" (string->list (substring l 19 (- (string-length l) 3)))))))))
							lines))
					(frozen
						(foldr append '()
							(map (λ (r)
									(let ((ws (split-char (line-string bv r) #\")))
										(if (and (>= (length ws) 5) (equal? (list-ref ws 2) " ")) (list (cadr ws) (list-ref ws 3)) (list (cadr ws)))))
								(filter (λ (r) (line-prefix? bv r (bytes-of "\t\t(frozen F \""))) lines))))
					(fimports
						(fold
							(λ (acc l)
								(lets ((i (search l "(only (" 0)) (j (and i (search l ")" (+ i 7)))) (n (string-length l))
										(name (and j (<= (+ j 4) n) (equal? (substring l j (+ j 4)) ") F)") (substring l (+ i 7) j)))
										(start (and name (if (and (>= i 8) (equal? (substring l (- i 8) i) "(prefix ")) (- i 8) i))))
									(if (or (not name) (assoc name acc))
										acc
										(append acc
											(list (cons name (let loop ((s (substring l start n))) (if (string-suffix? "))" s) (loop (substring s 0 (- (string-length s) 1))) s))))))))
							'() hdr)))
				(list bv lines header unit names frozen hdr (and unit (line-string bv unit)) fimports)))

		# a library name as an import has it, as its path
		(define (lib-id name) (string->symbol (string-append (join "/" (split-char name #\space)) ".scm")))

		# the lines of a hit: the declarations replaced by the symbol hole, (cached F "ENTRY") to be,
		# where the first was; cut, also the forms that define helpers. #false when an import-unit
		# follows a declaration, or cut and a form is not a declaration, (define F (unit ...)),
		# (import-unit F ...) or a helper. A line is a range of the text or a string
		(define (hit-lines lib cut)
			(call/cc
				(λ (k)
					(let ((bv (car lib)) (header (caddr lib)))
						(let loop ((ls (drop (cadr lib) header)) (keep #t) (done #f)
								(out (if cut '() (reverse (filter (λ (r) (< (car r) (cdr r))) (take (cadr lib) header))))))
							(if (null? ls)
								(reverse out)
								(lets ((r (car ls))
										(last? (and (null? (cdr ls)) (>= (- (cdr r) (car r)) 2)
											(eq? (bytevector-u8-ref bv (- (cdr r) 1)) 41) (eq? (bytevector-u8-ref bv (- (cdr r) 2)) 41)))
										(r (if last? (cons (car r) (- (cdr r) 2)) r))
										(start (form-start? bv r))
										(h (and start (form-head bv r)))
										(decl? (and h (cdr h) (member (car h) decl-heads)))
										(helper? (and h (member (car h) '("define" "define-values")) (not (cdr h))))
										(keep (cond ((not start) keep) (decl? #f) ((and cut helper?) #f) (else #t)))
										(out (if (and decl? (not done)) (cons 'hole out) out))
										(done (or done decl?)))
									# an import after a declaration: the stub would put the declarations before it
									(if (or (and cut h (not (or decl? helper? (member (car h) '("import-unit" "define")))))
											(and h done (not decl?) (equal? (car h) "import-unit")))
										(k #f))
									(let ((out (if (and keep (< (car r) (cdr r)) (not (and cut (eq? (line-byte bv r 0) 9) (eq? (line-byte bv r 1) 40)))) (cons r out) out)))
										(loop (cdr ls) keep done (if last? (cons "\t\t))" out) out))))))))))

		# the header of a cut hit: (owl toplevel), (core file) and its imports of F
		(define (cut-header lib)
			(append
				(filter (λ (l) (string-prefix? "(define-library " l)) (list-ref lib 6))
				(list (string-append "\t(import (owl toplevel) (core file)"
					(join "" (map (λ (i) (string-append "\n\t\t" (cdr i))) (list-ref lib 8)))
					")")
					"\t(export F)"
					"\t(begin")))

		# the bytes of lines, each with its newline, as a list of bytevectors: lines next to each other
		# in bv as 1 copy
		(define (lines-bytes bv lines)
			(let loop ((ls lines) (run #f) (out '()))
				(define (flush) (if run (cons newline-bytes (cons (bytevector-copy bv (car run) (cdr run)) out)) out))
				(cond
					((null? ls) (reverse (flush)))
					((string? (car ls)) (loop (cdr ls) #f (cons (text-bytes (string-append (car ls) "\n")) (flush))))
					((and run (= (car (car ls)) (+ (cdr run) 1))) (loop (cdr ls) (cons (car run) (cdr (car ls))) out))
					(else (loop (cdr ls) (car ls) (flush))))))

		# lines of bv with a hole as (BEFORE AFTER), lists of bytevectors before and after what fills
		# it, prefix and suffix around it; (TEXT) when lines have no hole
		(define (holed bv lines prefix suffix)
			(let loop ((ls lines) (before '()))
				(cond
					((null? ls) (list (lines-bytes bv (reverse before))))
					((eq? (car ls) 'hole)
						(list (append (lines-bytes bv (reverse before)) (list (text-bytes prefix)))
							(cons (text-bytes suffix) (lines-bytes bv (cdr ls)))))
					(else (loop (cdr ls) (cons (car ls) before))))))

		# the items of a cut hit's F, in order: (import NAME), NAME the library it imports F of, or
		# cached; #false when a form is not (define F (unit ...)), (import-unit F PREFIX:F) of an import
		# with a prefix or the declarations
		(define (cut-items l cut)
			(call/cc
				(λ (k)
					(let ((bv (car l))
							(prefixes
								(map (λ (i) (let* ((s (cdr i)) (j (search s "F) " 0)))
										(cons (and j (string-suffix? ":)" s) (substring s (+ j 3) (- (string-length s) 2))) (car i))))
									(list-ref l 8))))
						(foldr
							(λ (r out)
								(cond
									((eq? r 'hole) (cons 'cached out))
									((or (string? r) (eq? r (list-ref l 3)) (not (line-prefix? bv r (bytes-of "\t\t(")))) out)
									((line-prefix? bv r (bytes-of "\t\t(import-unit F "))
										(let* ((x (line-string bv r)) (p (assoc (substring x 17 (max 17 (- (string-length x) 3))) prefixes)))
											(if (and p (string-suffix? ":F)" x)) (cons (list 'import (cdr p)) out) (k #f))))
									(else (k #f))))
							'() cut)))))

		# whether a line of bv starts with (set-option after tabs
		(define (sets-options? bv lines)
			(any (λ (r)
					(let skip ((i (car r)))
						(if (and (< i (cdr r)) (eq? (bytevector-u8-ref bv i) 9))
							(skip (+ i 1))
							(line-prefix? bv (cons i (cdr r)) (bytes-of "(set-option ")))))
				lines))

		# what prepare needs of a library's text: (UNIT NAMES FROZEN MISS HIT CUT ITEMS HEAD OPTIONS),
		# UNIT whether it is a unit, NAMES and FROZEN as parse has them; MISS the text with a hole for
		# its key, HIT and CUT with a hole for its entry, #false when it cannot be a hit or cut; ITEMS
		# (NAME ITEMS) as cut-items has them, HEAD its (define-library line, both #false when it cannot
		# be cut; OPTIONS whether it sets options
		(define (analyze chunks)
			(lets ((bv (bytevector-concatenate chunks))
					(l (parse bv))
					(unit (list-ref l 3))
					(text (list-ref l 7))
					(name (and unit (substring text 19 (- (string-length text) 3))))
					(cut (and unit (hit-lines l #t)))
					(items (and cut (cut-items l cut))))
				(list (and unit #t) (list-ref l 4) (list-ref l 5)
					(and unit (holed bv (map (λ (x) (if (eq? x unit) 'hole x)) (cadr l)) (string-append (substring text 0 (- (string-length text) 2)) " \"") "\"))\n"))
					(let ((h (and unit (hit-lines l #f)))) (and h (holed bv h "\t\t(cached F \"" "\")\n")))
					(and cut (holed bv (append (cut-header l) cut) "\t\t(cached F \"" "\")\n"))
					(and items (list name items))
					(and items (find (λ (x) (string-prefix? "(define-library " x)) (list-ref l 6)))
					(sets-options? bv (cadr l)))))

		# parts with the hole filled by s
		(define (fill parts s) (if (null? (cdr parts)) (car parts) (append (car parts) (list (text-bytes s)) (cadr parts))))

		(define (say sys . parts) (write-stdout sys (string-append (string-concatenate parts) "\n")))

		(define (args-after flag args)
			(let loop ((as (or (and (member flag args) (cdr (member flag args))) '())) (out '()))
				(if (or (null? as) (string-prefix? "--" (car as))) (reverse out) (loop (cdr as) (cons (car as) out)))))

		(define (prepare sys root cache new store fuel param args)
			(lets ((fs (sys-fs sys))
					(read (λ (p) (or (read-file-chunks fs p) '())))
					# a library is named by its path from root as a symbol: (lib-id NAME), NAME as an import
					# has it; whole paths share a long prefix, which makes interning slow
					(r (string-append root "/"))
					(id (λ (p) (string->symbol (if (string-prefix? r p) (substring p (string-length r) (string-length p)) p))))
					(path (λ (s) (string-append r (symbol->string s))))
					(ids (map id (args-after "--files" args)))
					(root-ids (map id (args-after "--roots" args)))
					# by the BLAKE3 of the text
					(analyzed (λ (text) ((make-cached (make-cache fs cache) "prepare" 1 (λ (h) (analyze text))) (blake3 text))))
					# the files, the roots and the libraries under root they import, read and analyzed;
					# names: id → (ID . F-ONLY) for each library it names
					(texts libs names
						(let loop ((todo (append ids root-ids)) (texts empty) (libs empty) (names empty))
							(cond
								((null? todo) (values texts libs names))
								((get names (car todo) #f) (loop (cdr todo) texts libs names))
								(else
									(lets ((text (read-file-chunks fs (path (car todo))))
											(l (and text (analyzed text)))
											(ns (if l (map (λ (n) (cons (lib-id (car n)) (cdr n))) (cadr l)) '())))
										(loop (append (map car ns) (cdr todo))
											(if l (put texts (car todo) text) texts) (if l (put libs (car todo) l) libs) (put names (car todo) ns)))))))
					(lib (λ (s) (get libs s #f)))
					# the build: the image, ya-elab's sources, the check options that change what a unit
					# elaborates and the libraries that set options, which apply to every unit
					(build (key-of (list "ya-elab build 2" (image-hash) (map (λ (p) (cons p (blake3 (read p)))) (args-after "--build" args)) store fuel param
							(map (λ (p) (cons (symbol->string (car p)) (blake3 (get texts (car p) '())))) (filter (λ (p) (list-ref (cdr p) 8)) (ff->list libs))))))
					# the libraries s names, (ID . F-ONLY)
					(deps (λ (s) (filter (λ (i) (and (lib (car i)) (not (eq? (car i) s)))) (get names s '()))))
					# keys of all libraries, imports first, so a unit's key has the text of a library that is
					# not a unit it imports helpers of; units have entries
					(keys (fold
							(λ (keys s)
								(let unit ((keys keys) (s s))
									(lets ((l (lib s)))
										(if (get keys s #f)
											keys
											(lets ((ds (map car (deps s)))
													(keys (fold unit keys ds)))
												(put keys s
													(key-of (list "ya-elab unit 1" build (blake3 (get texts s '()))
														(map (λ (f) (let ((c (read-file-chunks fs (string-append r f)))) (and c (blake3 c)))) (caddr l))
														(map (λ (d) (get keys d #f)) ds)))))))))
							empty ids))
					(unit-key (λ (s) (and (car (lib s)) (get keys s #f))))
					# hits: id → entry
					(hb (fold
							(λ (acc s)
								(lets ((hits (car acc)) (bad (cdr acc)) (k (and (list-ref (lib s) 4) (unit-key s))))
									(if (not k)
										(cons hits bad)
										(lets ((at (string-append cache "/" k))
												(sum (read-file fs (string-append at ".sum")))
												(mmu (and sum (read-file-chunks fs (string-append at ".mmu"))))
												(fasl (and mmu (read-file-chunks fs (string-append at ".fasl"))))
												(ok (and fasl (equal? (bytevector->list sum) (string->bytes (sum-text mmu fasl)))))
												(to (string-append new "/hit/" k)))
											(cond
												((not sum) (cons hits bad))
												((not ok) (cons hits (+ bad 1)))
												((and (write-file fs (string-append to ".mmu") mmu) (write-file fs (string-append to ".fasl") fasl))
													(write-file-atomic fs (string-append at ".sum") sum)
													(cons (put hits s to) bad))
												(else (cons hits bad)))))))
							(cons empty 0) ids))
					(hits (car hb)) (bad (cdr hb))
					(hit (λ (s) (get hits s #f)))
					(cut? (λ (s) (and (hit s) (list-ref (lib s) 5))))
					# kept whole: roots, misses, hits that cannot be cut and what they import more than F of
					(whole (let loop ((todo (append root-ids (filter (λ (s) (not (cut? s))) ids))) (whole empty))
							(cond
								((null? todo) whole)
								((get whole (car todo) #f) (loop (cdr todo) whole))
								(else
									(let ((l (lib (car todo))))
										(loop (append (if l (map car (filter (λ (d) (not (cdr d))) (deps (car todo)))) '()) (cdr todo)) (put whole (car todo) #t)))))))
					# the cut hits as their F's items, as file values have them, all in 1 tree: id →
					# (ITEMS . EXTERNALS), the items shared, the F of another library (external ID),
					# EXTERNALS those ids in the order their options merge, each once. Its library then
					# imports only those
					(trees (fold
							(λ (trees s)
								(let tree ((trees trees) (s s))
									(lets ((l (lib s)) (u (and l (cut? s) (not (get whole s #f)) (list-ref l 6))))
										(if (or (not u) (get trees s #f))
											trees
											(lets ((ds (map (λ (x) (if (pair? x) (lib-id (cadr x)) x)) (cadr u)))
													(trees (fold tree trees (filter (λ (d) (not (eq? d 'cached))) ds)))
													(t (λ (d) (get trees d #f))))
												(put trees s
													(cons
														(map (λ (d)
																(cond
																	((eq? d 'cached) (list 'cached (hit s) #f "" #f))
																	((t d) (list 'unit (car (list-ref (lib d) 6)) #f (car (t d)) #f))
																	(else (list 'external (symbol->string d)))))
															ds)
														(fold (λ (out d) (if (memq d out) out (append out (list d)))) '()
															(foldr append '() (map (λ (d) (cond ((eq? d 'cached) '()) ((t d) (cdr (t d))) (else (list d)))) ds))))))))))
							empty ids))
					(tree? (λ (s) (get trees s #f)))
					(tree-path (string-append new "/hit/tree.fasl"))
					(_ (write-file fs tree-path (fasl-encode (map (λ (s) (cons (symbol->string s) (car (get trees s #f)))) (filter tree? ids)))))
					# the library of a tree hit: (cached-closure NAME TREE ID ((ID . F) ...)) of its externals
					(closure-text
						(λ (s)
							(lets ((l (lib s)) (ext (cdr (get trees s #f)))
									(name (λ (e) (let ((x (symbol->string e))) (join " " (split-char (substring x 0 (- (string-length x) 4)) #\/)))))
									(n (iota 0 1 (length ext))))
								(text-bytes
									(string-append (list-ref l 7) "\n"
										"\t(import (owl toplevel) (core file)"
										(string-concatenate (map (λ (p) (string-append "\n\t\t(prefix (only (" (name (car p)) ") F) e" (number->string (cdr p) 10) ":)")) (zip cons ext n)))
										")\n\t(export F)\n\t(begin\n"
										"\t\t# its entry among the items of the tree: (cached F \"" (hit s) "\")\n"
										"\t\t(define F (cached-closure \"" (car (list-ref l 6)) "\" \"" tree-path "\" \"" (symbol->string s) "\"\n"
										"\t\t\t(list" (string-concatenate (map (λ (p) (string-append " (cons \"" (symbol->string (car p)) "\" e" (number->string (cdr p) 10) ":F)")) (zip cons ext n)))
										")))))\n")))))
					(n-cut (fold
							(λ (n s)
								(lets ((l (lib s)) (k (unit-key s)) (e (hit s)))
									(cond
										((not k) n)
										((tree? s)
											(write-file fs (path s) (closure-text s))
											(+ n 1))
										((and (cut? s) (not (get whole s #f)))
											(write-file fs (path s) (fill (list-ref l 5) e))
											(+ n 1))
										(e (write-file fs (path s) (fill (list-ref l 4) e)) n)
										(else (write-file fs (path s) (fill (list-ref l 3) k)) n))))
							0 ids))
					(n-hits (length (ff->list hits))))
				(say sys "cache: " (number->string n-hits 10) " hits, " (number->string (- (length (filter unit-key ids)) n-hits) 10) " misses, "
					(number->string bad 10) " entries that did not match their sum made again")
				(say sys "cache: " (number->string n-cut 10) " hits cut to their F, " (number->string (length (filter tree? ids)) 10) " of them to the run's tree")
				0))

		(define (publish sys new cache keys)
			(let ((fs (sys-fs sys)))
				(fold
					(λ (code k)
						(lets ((mmu (read-file-chunks fs (string-append new "/" k ".mmu")))
								(fasl (read-file-chunks fs (string-append new "/" k ".fasl")))
								(at (string-append cache "/" k)))
							(if (and mmu fasl
									(write-file-atomic fs (string-append at ".mmu") mmu)
									(write-file-atomic fs (string-append at ".fasl") fasl)
									(write-file-atomic fs (string-append at ".sum") (list->bytevector (string->bytes (sum-text mmu fasl)))))
								code
								(begin (say sys "cache: cannot publish " k) 1))))
					0 keys)))

		(define (resum sys dir keys)
			(let ((fs (sys-fs sys)))
				(fold
					(λ (code k)
						(lets ((at (string-append dir "/" k))
								(mmu (read-file-chunks fs (string-append at ".mmu")))
								(fasl (read-file-chunks fs (string-append at ".fasl"))))
							(if (and mmu fasl (write-file-string fs (string-append at ".sum") (sum-text mmu fasl))) code 1)))
					0 keys)))

		(define (cache-main sys)
			(let ((args (cdr (command-line sys))))
				(cond
					((and (>= (length args) 7) (equal? (car args) "prepare"))
						(let ((a (cdr args))) (prepare sys (car a) (cadr a) (caddr a) (cadddr a) (list-ref a 4) (list-ref a 5) (drop a 6))))
					((and (>= (length args) 3) (equal? (car args) "publish")) (publish sys (cadr args) (caddr args) (cdddr args)))
					((and (>= (length args) 2) (equal? (car args) "sum")) (resum sys (cadr args) (cddr args)))
					(else (write-stderr sys "usage: cache.scm prepare ROOT CACHE NEW STORE FUEL PARAM --build F ... --files F ... --roots F ... | publish NEW CACHE KEY ... | sum DIR KEY ...\n") 2))))))
