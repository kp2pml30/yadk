# The result cache of transpiled units (ya-elab/cache.sh, ELABORATOR.md E9.5), the work of its
# commands in 1 process. A unit's key is the BLAKE3 of the build (this image and ya-elab's sources),
# the check options that change what it elaborates (--store, --fuel), its library's text, the
# frozen files it names and the keys of the libraries it imports; its entry KEY.mmu, KEY.fasl is
# what ya-elab check --cache wrote for it, KEY.sum their BLAKE3s. The cache is untrusted: the MMU
# made from it is judged by mm0-rs and mm0-c as any other
#   prepare ROOT CACHE NEW STORE FUEL --build F ... --files F ... --roots F ...
#     every library of --files that is a unit: on a hit, the entry is copied into NEW/hit and its
#     declarations are replaced by (cached F "NEW/hit/KEY"); else its unit gets the key, for ya-elab
#     check --cache NEW to write. An entry that does not match its sum is a miss, made again. A hit
#     nothing kept whole imports more than F of (no miss, root or library with other forms) is cut
#     to F: its helpers and their imports go, so the run loads less. --roots are the programs
#     and other libraries, which are kept whole; --build the sources of the build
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
						((equal? (substring s i (+ i m)) p) i)
						(else (loop (+ i 1)))))))

		(define (join sep xs)
			(if (null? xs) "" (string-concatenate (cons (car xs) (foldr (λ (x acc) (cons sep (cons x acc))) (quote ()) (cdr xs))))))

		(define (key-of x) (hash32 (blake3 (fasl-encode x))))

		(define (sum-text mmu fasl) (string-append (hash32 (blake3 mmu)) " " (hash32 (blake3 fasl)) "\n"))

		# the heads of declaration forms, which a hit replaces
		(define decl-heads '("theorem" "def" "term" "sort" "axiom" "delimiter" "prefix" "infixl" "infixr" "coercion" "notation"))

		# a line that starts a form of the library's body: its head and whether F is its first
		# argument, else #false
		(define (form-head l)
			(and (string-prefix? "\t\t(" l) (> (string-length l) 3)
				(let* ((ws (split-char (substring l 3 (string-length l)) #\space)))
					(cons (car ws)
						(and (pair? (cdr ws)) (or (equal? (cadr ws) "F") (string-prefix? "F)" (cadr ws))))))))

		(define (form-start? l) (and (string-prefix? "\t\t" l) (> (string-length l) 2) (not (eq? (string-ref l 2) #\tab))))

		# the texts in s between a ( and the next ) with no ( between, in order
		(define (groups s)
			(let loop ((cs (string->list s)) (cur #f) (out '()))
				(cond
					((null? cs) (reverse out))
					((eq? (car cs) #\() (loop (cdr cs) '() out))
					((and cur (eq? (car cs) #\))) (loop (cdr cs) #f (cons (list->string (reverse cur)) out)))
					(cur (loop (cdr cs) (cons (car cs) cur) out))
					(else (loop (cdr cs) #f out)))))

		# a library file: (PATH LINES HEADER-END UNIT NAMES FROZEN). LINES has no last empty line,
		# HEADER-END is the line of (export, NAMES the (NAME ...) groups of the lines before it as
		# (NAME . F-ONLY), F-ONLY when every 1 is (only (NAME) F), UNIT the line of (define F (unit
		# "NAME")) or #false
		(define (parse path text)
			(let* ((lines (split-char text #\newline))
					(lines (if (and (pair? lines) (equal? (last lines #f) "")) (take lines (- (length lines) 1)) lines))
					(header (let loop ((ls lines) (i 0)) (cond ((null? ls) i) ((string-prefix? "\t(export" (car ls)) i) (else (loop (cdr ls) (+ i 1))))))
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
							'() (take lines header)))
					(unit (find
							(λ (l)
								(and (string-prefix? "\t\t(define F (unit \"" l) (string-suffix? "\"))" l) (>= (string-length l) 22)
									(not (memv #\" (string->list (substring l 19 (- (string-length l) 3)))))))
							lines))
					(frozen
						(foldr append '()
							(map (λ (l)
									(let ((ws (split-char l #\")))
										(if (and (>= (length ws) 5) (equal? (list-ref ws 2) " ")) (list (cadr ws) (list-ref ws 3)) (list (cadr ws)))))
								(filter (λ (l) (string-prefix? "\t\t(frozen F \"" l)) lines)))))
				(list path lines header unit names frozen)))

		# a library name as an import has it, as its path
		(define (lib-id name) (string->symbol (string-append (join "/" (split-char name #\space)) ".scm")))

		# the lines of a hit: the declarations replaced by the symbol hole, (cached F "ENTRY") to be,
		# where the first was; cut, also the forms that define helpers. #false when cut and a form is
		# not a declaration, (define F (unit ...)), (import-unit F ...) or a helper
		(define (hit-lines lib cut)
			(call/cc
				(λ (k)
					(let ((ls (cadr lib)) (header (caddr lib)))
						(let loop ((ls (drop ls header)) (keep #t) (done #f) (out (if cut '() (reverse (filter (λ (l) (not (equal? l ""))) (take (cadr lib) header))))))
							(if (null? ls)
								(reverse out)
								(lets ((l (car ls))
										(last? (and (null? (cdr ls)) (string-suffix? "))" l)))
										(l (if last? (substring l 0 (- (string-length l) 2)) l))
										(h (and (form-start? l) (form-head l)))
										(decl? (and h (cdr h) (member (car h) decl-heads)))
										(helper? (and h (member (car h) '("define" "define-values")) (not (cdr h))))
										(keep (cond ((not (form-start? l)) keep) (decl? #f) ((and cut helper?) #f) (else #t)))
										(out (if (and decl? (not done)) (cons (quote hole) out) out))
										(done (or done decl?)))
									(if (and cut h (not (or decl? helper? (member (car h) '("import-unit" "define")))))
										(k #f))
									(let ((out (if (and keep (not (equal? l "")) (not (and cut (string-prefix? "\t(" l)))) (cons l out) out)))
										(loop (cdr ls) keep done (if last? (cons "\t\t))" out) out))))))))))

		# the import line of lib's F, as the library has it, without a closing )
		(define (prefix-of lib name)
			(let* ((only (string-append "(only (" name ") F)"))
					(l (find (λ (l) (search l only 0)) (take (cadr lib) (caddr lib)))))
				(let loop ((l (let ((i (or (search l (string-append "(prefix " only) 0) (search l only 0)))) (substring l i (string-length l)))))
					(if (string-suffix? "))" l) (loop (substring l 0 (- (string-length l) 1))) l))))

		# the header of a cut hit: (owl toplevel), (core file) and its imports of F
		(define (cut-header lib)
			(let* ((ls (cadr lib)) (header (take ls (caddr lib)))
					(imports (filter (λ (i) (any (λ (l) (search l (string-append "(only (" (car i) ") F)") 0)) header)) (list-ref lib 4))))
				(append
					(filter (λ (l) (string-prefix? "(define-library " l)) (take ls (caddr lib)))
					(list (string-append "\t(import (owl toplevel) (core file)"
						(join "" (map (λ (i) (string-append "\n\t\t" (prefix-of lib (car i)))) imports))
						")")
						"\t(export F)"
						"\t(begin"))))

		(define (text-bytes s) (list->bytevector (string->bytes s)))

		# lines with a hole as (BEFORE AFTER), the text before and after what fills it, prefix and
		# suffix around it; (TEXT) when lines have no hole
		(define (holed lines prefix suffix)
			(let loop ((ls lines) (before '()))
				(cond
					((null? ls) (list (text-bytes (string-concatenate (reverse before)))))
					((eq? (car ls) 'hole)
						(list (text-bytes (string-concatenate (reverse (cons prefix before))))
							(text-bytes (string-concatenate (cons suffix (map (λ (l) (string-append l "\n")) (cdr ls)))))))
					(else (loop (cdr ls) (cons (string-append (car ls) "\n") before))))))

		# the items of a cut hit's F, in order: (import NAME), NAME the library it imports F of, or
		# cached; #false when a form is not (define F (unit ...)), (import-unit F PREFIX:F) of an import
		# with a prefix or the declarations
		(define (cut-items l cut)
			(call/cc
				(λ (k)
					(let ((prefixes
								(map (λ (i) (let* ((s (prefix-of l (car i))) (j (search s "F) " 0)))
										(cons (and j (string-suffix? ":)" s) (substring s (+ j 3) (- (string-length s) 2))) (car i))))
									(filter (λ (i) (any (λ (x) (search x (string-append "(only (" (car i) ") F)") 0)) (take (cadr l) (caddr l)))) (list-ref l 4)))))
						(foldr
							(λ (x out)
								(cond
									((eq? x 'hole) (cons 'cached out))
									((string-prefix? "\t\t(import-unit F " x)
										(let ((p (assoc (substring x 17 (max 17 (- (string-length x) 3))) prefixes)))
											(if (and p (string-suffix? ":F)" x)) (cons (list 'import (cdr p)) out) (k #f))))
									((or (eq? x (list-ref l 3)) (not (string-prefix? "\t\t(" x))) out)
									(else (k #f))))
							'() cut)))))

		# what prepare needs of a library's text: (UNIT NAMES FROZEN MISS HIT CUT ITEMS HEAD), UNIT
		# whether it is a unit, NAMES and FROZEN as parse has them; MISS the text with a hole for its
		# key, HIT and CUT with a hole for its entry, CUT #false when it cannot be cut; ITEMS (NAME
		# ITEMS) as cut-items has them, HEAD its (define-library line, both #false when it cannot be cut
		(define (analyze chunks)
			(lets ((l (parse #f (bytes->string (bytevector->list (bytevector-concatenate chunks)))))
					(unit (list-ref l 3))
					(name (and unit (substring unit 19 (- (string-length unit) 3))))
					(cut (and unit (hit-lines l #t)))
					(items (and cut (cut-items l cut))))
				(list (and unit #t) (list-ref l 4) (list-ref l 5)
					(and unit (holed (map (λ (x) (if (eq? x unit) 'hole x)) (cadr l)) (string-append (substring unit 0 (- (string-length unit) 2)) " \"") "\"))\n"))
					(and unit (holed (hit-lines l #f) "\t\t(cached F \"" "\")\n"))
					(and cut (holed (append (cut-header l) cut) "\t\t(cached F \"" "\")\n"))
					(and items (list name items))
					(and items (find (λ (x) (string-prefix? "(define-library " x)) (take (cadr l) (caddr l)))))))

		# parts with the hole filled by s
		(define (fill parts s) (if (null? (cdr parts)) parts (list (car parts) (text-bytes s) (cadr parts))))

		(define (say sys . parts) (write-stdout sys (string-append (string-concatenate parts) "\n")))

		(define (args-after flag args)
			(let loop ((as (or (and (member flag args) (cdr (member flag args))) '())) (out '()))
				(if (or (null? as) (string-prefix? "--" (car as))) (reverse out) (loop (cdr as) (cons (car as) out)))))

		(define (prepare sys root cache new store fuel args)
			(lets ((fs (sys-fs sys))
					(read (λ (p) (or (read-file-chunks fs p) '())))
					(build (key-of (list "ya-elab build 1" (image-hash) (map (λ (p) (cons p (blake3 (read p)))) (args-after "--build" args)) store fuel)))
					# a library is named by its path from root as a symbol: (lib-id NAME), NAME as an import
					# has it; whole paths share a long prefix, which makes interning slow
					(r (string-append root "/"))
					(id (λ (p) (string->symbol (if (string-prefix? r p) (substring p (string-length r) (string-length p)) p))))
					(path (λ (s) (string-append r (symbol->string s))))
					(ids (map id (args-after "--files" args)))
					# by the BLAKE3 of the text
					(analyzed (λ (text) ((make-cached (make-cache fs cache) "prepare" 1 (λ (h) (analyze text))) (blake3 text))))
					(texts (fold (λ (ff s) (put ff s (read (path s)))) empty ids))
					(libs (fold (λ (ff s) (put ff s (analyzed (get texts s '())))) empty ids))
					(lib (λ (s) (get libs s #f)))
					# the libraries l names, (ID . F-ONLY)
					(deps (λ (s l) (filter (λ (i) (and (lib (car i)) (not (eq? (car i) s)))) (map (λ (i) (cons (lib-id (car i)) (cdr i))) (cadr l)))))
					# keys of all libraries, imports first, so a unit's key has the text of a library that is
					# not a unit it imports helpers of; units have entries
					(keys (fold
							(λ (keys s)
								(let unit ((keys keys) (s s))
									(lets ((l (lib s)))
										(if (get keys s #f)
											keys
											(lets ((ds (map car (deps s l)))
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
								(lets ((hits (car acc)) (bad (cdr acc)) (k (unit-key s)))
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
					(roots (fold (λ (ff p) (put ff (id p) (analyzed (read p)))) empty (args-after "--roots" args)))
					# kept whole: roots, misses, hits that cannot be cut and what they import more than F of
					(whole (let loop ((todo (append (map car (ff->list roots)) (filter (λ (s) (not (cut? s))) ids))) (whole empty))
							(cond
								((null? todo) whole)
								((get whole (car todo) #f) (loop (cdr todo) whole))
								(else
									(let ((l (or (lib (car todo)) (get roots (car todo) #f))))
										(loop (append (map car (filter (λ (d) (not (cdr d))) (deps (car todo) l))) (cdr todo)) (put whole (car todo) #t)))))))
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
					((and (>= (length args) 6) (equal? (car args) "prepare"))
						(let ((a (cdr args))) (prepare sys (car a) (cadr a) (caddr a) (cadddr a) (list-ref a 4) (drop a 5))))
					((and (>= (length args) 3) (equal? (car args) "publish")) (publish sys (cadr args) (caddr args) (cdddr args)))
					((and (>= (length args) 2) (equal? (car args) "sum")) (resum sys (cadr args) (cddr args)))
					(else (write-stderr sys "usage: cache.scm prepare ROOT CACHE NEW STORE FUEL --build F ... --files F ... --roots F ... | publish NEW CACHE KEY ... | sum DIR KEY ...\n") 2))))))
