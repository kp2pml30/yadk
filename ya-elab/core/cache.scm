# The result cache of transpiled units (ELABORATOR.md E9.5): the commands of ya-elab/cache.sh, in
# 1 process. A unit's key is the BLAKE3 of the build, its library's text, the frozen files it names
# (a .mm0 with the files it imports) and the keys of the libraries under ROOT it imports. The build
# is this image, ya-elab's sources, the check arguments that change what a unit elaborates (--store,
# --fuel, --param) and what sets the options, which apply to every unit: the texts of the libraries
# that set options with those they import, and how every library on the way to them imports units,
# which orders their merge. Its entry KEY.mmu, KEY.fasl is what ya-elab check --cache wrote for it,
# KEY.sum their BLAKE3s. The cache is untrusted: the MMU made from it is judged by mm0-rs and mm0-c
# as any other
#   prepare ROOT CACHE NEW --build F ... --files F ... --roots F ... --check ARG ...
#     every library of --files that is a unit: on a hit, the entry is copied into NEW/hit and its
#     declarations are replaced by (cached F "NEW/hit/KEY"); else its unit gets the key, for ya-elab
#     check --cache NEW to write. NEW/keys has a line ID KEY per unit, ID its path from ROOT. An
#     entry that does not match its sum is a miss, made again, as is a unit that imports after a
#     declaration or binds F again. A hit nothing kept whole imports more than F of (a miss, a root,
#     a library with other forms) is cut to F, 1 library that imports only the F of the libraries
#     kept whole it reaches: its items go to NEW/hit/tree.fasl. --roots are the programs, kept
#     whole; --build the sources of the build; --check, last, the check arguments: with --only or
#     --variants nothing is a hit or gets a key. A tree prepared already is refused
#   publish NEW CACHE KEY ...
#     the entries KEY of NEW summed and written into CACHE, each file atomically, the sum last
#   sum DIR KEY ...
#     DIR/KEY.sum made again from DIR/KEY.mmu and DIR/KEY.fasl
# A hit rewrites its sum in CACHE, so that its time is that of its last hit. What prepare reads of a
# library's text is kept in CACHE/prepare by (ya cache), keyed by the build and the text: facts
# only, their shape checked when read, as the libraries it writes are made from the texts each
# run; the unit's line is checked against the text, the other facts are trusted as the entries are

(define-library (core cache)
	(import (owl toplevel) (ya sys) (only (ya hash) blake3 hash32 image-hash) (only (ya fasl) fasl-encode) (only (ya cache) make-cache make-cached)
		(only (mm0 error) mm0-error? format-error) (only (mm0 env) env-files) (only (mm0 lex) empty-atoms) (only (mm0 load) empty-cache load-file normalize-path)
		(core text))
	(export cache-main)
	(begin
		# the index of the first occurrence of p in s from i, or #false
		(define (search s p i)
			(let ((n (string-length s)) (m (string-length p)))
				(let loop ((i i))
					(cond
						((> (+ i m) n) #f)
						((let match ((j 0)) (or (= j m) (and (eq? (string-ref s (+ i j)) (string-ref p j)) (match (+ j 1))))) i)
						(else (loop (+ i 1)))))))

		# the hash of x, whose parts are each in it once: fasl-encode writes a shared part once
		(define (digest x) (hash32 (blake3 (fasl-encode x))))

		# x with no part in it twice: of 2 equal values, 1 from the memo, the encodings differ where
		# their parts are shared differently
		(define (unshared x)
			(cond
				((pair? x) (cons (unshared (car x)) (unshared (cdr x))))
				((string? x) (list->string (string->list x)))
				((bytevector? x) (bytevector-copy x 0 (bytevector-length x)))
				(else x)))

		(define (key-of x) (digest (unshared x)))

		(define (sum-text mmu fasl) (string-append (hash32 (blake3 mmu)) " " (hash32 (blake3 fasl)) "\n"))

		# the heads of the forms a hit replaces: declarations and generate, whose output its entry has
		(define decl-heads '("theorem" "def" "term" "sort" "axiom" "delimiter" "prefix" "infixl" "infixr" "coercion" "notation" "generate"))

		# the heads of the forms that bind a name
		(define binding-heads '("define" "define-values" "set!"))

		# --A library's text, as bytes: a line is its range (START . END) of them, END before its newline

		(define (text-bytes s) (list->bytevector (string->bytes s)))

		(define newline-bytes (text-bytes "\n"))

		# chunks as 1 bytevector, a file of 1 chunk as it is
		(define (joined chunks) (if (and (pair? chunks) (null? (cdr chunks))) (car chunks) (bytevector-concatenate chunks)))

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

		# whether line r of bv has the bytes p from i
		(define (bytes-at? bv r i p)
			(let loop ((i i) (p p))
				(cond
					((null? p) #t)
					((>= i (cdr r)) #f)
					((eq? (bytevector-u8-ref bv i) (car p)) (loop (+ i 1) (cdr p)))
					(else #f))))

		(define (line-prefix? bv r p) (bytes-at? bv r (car r) p))

		(define (line-byte bv r k) (let ((i (+ (car r) k))) (and (< i (cdr r)) (bytevector-u8-ref bv i))))

		# the index of the first byte of line r that is not a tab
		(define (indent bv r) (let loop ((i (car r))) (if (and (< i (cdr r)) (eq? (bytevector-u8-ref bv i) 9)) (loop (+ i 1)) i)))

		# the index of the first space or ) of line r from i, or its end
		(define (token-end bv r i)
			(let loop ((i i)) (if (and (< i (cdr r)) (not (memv (bytevector-u8-ref bv i) '(32 41)))) (loop (+ i 1)) i)))

		(define export-bytes (string->bytes "\t(export"))
		(define unit-bytes (string->bytes "\t\t(define F (unit \""))
		(define frozen-bytes (string->bytes "\t\t(frozen F \""))
		(define import-unit-bytes (string->bytes "(import-unit "))
		(define import-f-bytes (string->bytes "\t\t(import-unit F "))
		(define form-bytes (string->bytes "\t\t("))
		(define define-bytes (string->bytes "(define"))
		(define set!-bytes (string->bytes "(set! "))
		(define set-option-bytes (string->bytes "(set-option "))
		(define cached-bytes (string->bytes "(cached "))
		(define closure-bytes (string->bytes "(define F (cached-closure "))
		(define keyed-bytes (string->bytes "(define F (unit \""))

		# a line that starts a form of the library's body: 2 tabs, then neither a tab, a space, a
		# comment nor a ), which go on the form before
		(define (form-start? bv r)
			(and (eq? (line-byte bv r 0) 9) (eq? (line-byte bv r 1) 9)
				(let ((b (line-byte bv r 2))) (and b (not (memv b '(9 32 35 41 59)))))))

		# a form's head and whether it binds F, for a head of binding-heads, else whether F is its
		# first argument; #false when it is not a list. (define (NAME ...) ...) binds NAME,
		# (define-values (NAME ...) ...) each NAME, all when the list goes on past the line
		(define (form-head bv r)
			(and (eq? (line-byte bv r 2) 40)
				(lets ((i (+ (car r) 3)) (j (token-end bv r i)) (head (line-string bv (cons i j))) (a (+ j 1))
						(f? (λ (i) (equal? (line-string bv (cons i (token-end bv r i))) "F"))))
					(cons head
						(and (< a (cdr r)) (eq? (bytevector-u8-ref bv j) 32)
							(cond
								((not (and (eq? (bytevector-u8-ref bv a) 40) (member head binding-heads))) (f? a))
								((equal? head "define-values")
									(let names ((i (+ a 1)))
										(lets ((k (token-end bv r i)))
											(cond
												((f? i) #t)
												((>= k (cdr r)) #t)
												((eq? (bytevector-u8-ref bv k) 41) #f)
												(else (names (+ k 1)))))))
								(else (f? (+ a 1)))))))))

		# the texts in s between a ( and the next ) with no ( between, in order
		(define (groups s)
			(let loop ((cs (string->list s)) (cur #f) (out '()))
				(cond
					((null? cs) (reverse out))
					((eq? (car cs) #\() (loop (cdr cs) '() out))
					((and cur (eq? (car cs) #\))) (loop (cdr cs) #f (cons (list->string (reverse cur)) out)))
					(cur (loop (cdr cs) (cons (car cs) cur) out))
					(else (loop (cdr cs) #f out)))))

		# a library's text, taken apart. HEADER is the index of the line of (export, the lines before
		# it its header; UNIT the line of (define F (unit "NAME")) after it, or #false; NAME that NAME
		(define-record-type text
			(make-text bv lines header unit name)
			text?
			(bv text-bv)
			(lines text-lines)
			(header text-header)
			(unit text-unit)
			(name text-name))

		# a unit's name as prepare writes it into a library: no " or \, which a string would read
		(define (unit-name? s) (and (string? s) (not (any (λ (c) (memv c '(#\" #\\ #\newline))) (string->list s)))))

		(define (parse bv)
			(lets ((lines (bv-lines bv))
					(header (let loop ((ls lines) (i 0)) (cond ((null? ls) i) ((line-prefix? bv (car ls) export-bytes) i) (else (loop (cdr ls) (+ i 1))))))
					(name (λ (r) (let ((l (line-string bv r)) (n (length unit-bytes)))
							(and (string-suffix? "\"))" l) (>= (string-length l) (+ n 3)) (substring l n (- (string-length l) 3))))))
					(unit (find (λ (r) (and (line-prefix? bv r unit-bytes) (unit-name? (name r)))) (drop lines (min header (length lines))))))
				(make-text bv lines header unit (and unit (name unit)))))

		# the lines of a hit: the declarations replaced by the symbol hole, (cached F "ENTRY") to be,
		# where the first was; cut, also the forms that define helpers. #false when an import-unit
		# follows a declaration, a form but its unit binds F, or cut and a form is not a declaration,
		# (define F (unit ...)), (import-unit F ...) or a helper. A line is a range of the text or a
		# string. Its last line but blank ones must close the library with ))
		(define (hit-lines t cut)
			(call/cc
				(λ (k)
					(lets ((bv (text-bv t)) (header (text-header t))
							(blank? (λ (r) (let loop ((i (car r))) (or (= i (cdr r)) (and (memv (bytevector-u8-ref bv i) '(9 32)) (loop (+ i 1)))))))
							(body (reverse (let drop-blank ((ls (reverse (drop (text-lines t) header)))) (if (and (pair? ls) (blank? (car ls))) (drop-blank (cdr ls)) ls)))))
						(let loop ((ls body) (keep #t) (done #f)
								(out (if cut '() (reverse (filter (λ (r) (< (car r) (cdr r))) (take (text-lines t) header))))))
							(if (null? ls)
								(reverse out)
								(lets ((r (car ls))
										(last? (and (null? (cdr ls)) (>= (- (cdr r) (car r)) 2)
											(eq? (bytevector-u8-ref bv (- (cdr r) 1)) 41) (eq? (bytevector-u8-ref bv (- (cdr r) 2)) 41)))
										(r (if last? (cons (car r) (- (cdr r) 2)) r))
										(start (form-start? bv r))
										(h (and start (form-head bv r)))
										(decl? (and h (cdr h) (member (car h) decl-heads)))
										(binding? (and h (member (car h) binding-heads)))
										(helper? (and h (member (car h) '("define" "define-values")) (not (cdr h))))
										(keep (cond ((not start) keep) (decl? #f) ((and cut helper?) #f) (else #t)))
										(out (if (and decl? (not done)) (cons 'hole out) out))
										(done (or done decl?)))
									(if (or (and (null? (cdr ls)) (not last?))
											(and binding? (cdr h) (not (equal? r (text-unit t))))
											(and cut h (not (or decl? helper? (equal? r (text-unit t)) (equal? (car h) "import-unit"))))
											# the stub would put the declarations before the import
											(and h done (not decl?) (equal? (car h) "import-unit")))
										(k #f))
									(let ((out (if (and keep (< (car r) (cdr r)) (not (and cut (eq? (line-byte bv r 0) 9) (eq? (line-byte bv r 1) 40)))) (cons r out) out)))
										(loop (cdr ls) keep done (if last? (cons "\t\t))" out) out))))))))))

		# (NAME . IMPORT) for each (only (NAME) F) of the header, IMPORT as it has it, with no closing
		# ) of the import list
		(define (f-imports hdr)
			(fold
				(λ (acc l)
					(lets ((i (search l "(only (" 0)) (j (and i (search l ")" (+ i 7)))) (n (string-length l))
							(name (and j (<= (+ j 4) n) (equal? (substring l j (+ j 4)) ") F)") (substring l (+ i 7) j)))
							(start (and name (if (and (>= i 8) (equal? (substring l (- i 8) i) "(prefix ")) (- i 8) i))))
						(if (or (not name) (assoc name acc))
							acc
							(append acc
								(list (cons name (let loop ((s (substring l start n))) (if (string-suffix? "))" s) (loop (substring s 0 (- (string-length s) 1))) s))))))))
				'() hdr))

		# PREFIX: → NAME for each (prefix (only (NAME) F) PREFIX:) of the imports
		(define (prefixes imports)
			(filter car
				(map (λ (i) (let* ((s (cdr i)) (j (search s "F) " 0)))
						(cons (and j (string-suffix? ":)" s) (substring s (+ j 3) (- (string-length s) 1))) (car i))))
					imports)))

		# the items of a cut hit's F, in order: (import NAME), NAME the library it imports F of, or
		# cached; #false when a form is not (define F (unit ...)), (import-unit F PREFIX:F) of an import
		# with a prefix or the declarations
		(define (cut-items t cut prefixes)
			(call/cc
				(λ (k)
					(let ((bv (text-bv t)))
						(foldr
							(λ (r out)
								(cond
									((eq? r 'hole) (cons 'cached out))
									((or (string? r) (equal? r (text-unit t)) (not (line-prefix? bv r form-bytes))) out)
									((line-prefix? bv r import-f-bytes)
										(let* ((x (line-string bv r)) (n (length import-f-bytes))
												(p (and (string-suffix? ":F)" x) (>= (string-length x) (+ n 2)) (assoc (substring x n (- (string-length x) 2)) prefixes))))
											(if p (cons (list 'import (cdr p)) out) (k #f))))
									(else (k #f))))
							'() cut)))))

		# how many times each of ps, lists of bytes, is in bv
		(define (occurrences bv ps)
			(let ((n (bytevector-length bv)) (span (cons 0 (bytevector-length bv))) (firsts (map car ps)))
				(let loop ((i 0) (ks (map (λ (p) 0) ps)))
					(cond
						((= i n) ks)
						((memv (bytevector-u8-ref bv i) firsts) (loop (+ i 1) (zip (λ (p k) (if (bytes-at? bv span i p) (+ k 1) k)) ps ks)))
						(else (loop (+ i 1) ks))))))

		(define option-words (map string->bytes '("set-option" "options" "with-unit")))

		# what a library does to its F's options, in order: (set KEY), (import NAME) of the F of NAME,
		# then unknown when it names options otherwise, as in a form that does not start its line
		(define (option-steps bv lines prefixes)
			(lets ((steps
						(foldr
							(λ (r out)
								(lets ((i (indent bv r)) (at (cons i (cdr r))))
									(cond
										((line-prefix? bv at set-option-bytes)
											(let ((ws (split-char (line-string bv at) #\space)))
												(cons (if (>= (length ws) 3) (list 'set (list-ref ws 2)) 'unknown) out)))
										((line-prefix? bv at import-unit-bytes)
											(lets ((ws (split-char (line-string bv at) #\space))
													# PREFIX:F, the )s that close it and the forms around cut
													(x (and (= (length ws) 3) (let strip ((x (list-ref ws 2))) (if (string-suffix? ")" x) (strip (substring x 0 (- (string-length x) 1))) x))))
													(p (and x (string-suffix? ":F" x) (assoc (substring x 0 (- (string-length x) 1)) prefixes))))
												(cons (if p (list 'import (cdr p)) 'unknown) out)))
										(else out))))
							'() lines))
					(ks (occurrences bv option-words))
					# the file values it sets options of or imports units into, and the names each
					# line that starts with define or set! binds
					(words (λ (r) (split-char (line-string bv (cons (indent bv r) (cdr r))) #\space)))
					(vars
						(fold (λ (vs r) (let ((at (cons (indent bv r) (cdr r))))
								(if (or (line-prefix? bv at set-option-bytes) (line-prefix? bv at import-unit-bytes))
									(let ((ws (words r))) (if (and (pair? (cdr ws)) (not (member (cadr ws) vs))) (cons (cadr ws) vs) vs))
									vs)))
							'() lines))
					(bound
						(foldr
							(λ (r out)
								(let ((at (cons (indent bv r) (cdr r))) (trim (λ (w) (list->string (filter (λ (c) (not (memv c '(#\( #\))))) (string->list w))))))
									(if (or (line-prefix? bv at define-bytes) (line-prefix? bv at set!-bytes))
										(let ((ws (words r)))
											(cond
												((null? (cdr ws)) out)
												((equal? (car ws) "(define-values")
													(let names ((ws (cdr ws)) (out out))
														(if (null? ws) out
															(let ((out (cons (trim (car ws)) out))) (if (search (car ws) ")" 0) out (names (cdr ws) out))))))
												(else (cons (trim (cadr ws)) out))))
										out)))
							'() lines)))
				# a file value bound again, as (define F (tune F)), may have any options
				(if (or (> (car ks) (length (filter (λ (x) (and (pair? x) (eq? (car x) 'set))) steps))) (> (cadr ks) 0) (> (caddr ks) 0)
						(any (λ (v) (> (length (filter (λ (b) (equal? b v)) bound)) 1)) vars))
					(append steps '(unknown))
					steps)))

		# whether a line is what prepare writes: a unit with its key, a hit's entry or a cut hit
		(define (prepared? bv lines)
			(any (λ (r)
					(let ((at (cons (indent bv r) (cdr r))))
						(or (line-prefix? bv at cached-bytes) (line-prefix? bv at closure-bytes)
							# (define F (unit "NAME" "KEY"))
							(and (line-prefix? bv at keyed-bytes) (search (line-string bv at) "\" \"" 0) #t))))
				lines))

		# --What prepare reads of a library's text, as the memo keeps it: facts, no text it writes
		#   UNIT      (NAME START END) of its (define F (unit "NAME")) line, or #false: no unit
		#   NAMES     ((NAME . F-ONLY) ...) of the (NAME) groups of its header, F-ONLY when every 1 is
		#             (only (NAME) F)
		#   FROZEN    ((MMU MM0) ...) of its frozen forms, MM0 or #false
		#   ITEMS     its F's items, as cut-items has them, or #false when it cannot be cut
		#   HIT       whether it can be a hit
		#   OPTIONS   as option-steps has them
		#   PREPARED  whether prepare wrote it

		(define (fact-unit l) (list-ref l 0))
		(define (fact-names l) (list-ref l 1))
		(define (fact-frozen l) (list-ref l 2))
		(define (fact-items l) (list-ref l 3))
		(define (fact-hit l) (list-ref l 4))
		(define (fact-options l) (list-ref l 5))
		(define (fact-prepared l) (list-ref l 6))

		(define (analyze bv)
			(lets ((t (parse bv))
					(lines (text-lines t))
					(hdr (map (λ (r) (line-string bv r)) (take lines (text-header t))))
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
					(frozen
						(map (λ (r)
								(let ((ws (split-char (line-string bv r) #\")))
									(list (cadr ws) (and (>= (length ws) 5) (equal? (list-ref ws 2) " ") (list-ref ws 3)))))
							(filter (λ (r) (line-prefix? bv r frozen-bytes)) lines)))
					(ps (prefixes (f-imports hdr)))
					(unit (text-unit t))
					(cut (and unit (hit-lines t #t))))
				(list (and unit (list (text-name t) (car unit) (cdr unit))) names frozen
					(and cut (cut-items t cut ps))
					(and unit (hit-lines t #f) #t)
					(option-steps bv lines ps)
					(prepared? bv lines))))

		# whether l is facts of bv, as analyze makes them
		(define (facts? l bv)
			(and (list? l) (= (length l) 7)
				(let ((u (fact-unit l)))
					(or (not u)
						(and (list? u) (= (length u) 3) (unit-name? (car u)) (fixnum? (cadr u)) (fixnum? (caddr u))
							(<= 0 (cadr u)) (<= (cadr u) (caddr u)) (<= (caddr u) (bytevector-length bv))
							(or (= (cadr u) 0) (eq? (bytevector-u8-ref bv (- (cadr u) 1)) 10))
							(or (= (caddr u) (bytevector-length bv)) (eq? (bytevector-u8-ref bv (caddr u)) 10))
							(equal? (bytevector->list (bytevector-copy bv (cadr u) (caddr u))) (string->bytes (string-append "\t\t(define F (unit \"" (car u) "\"))"))))))
				(list? (fact-names l)) (all (λ (n) (and (pair? n) (string? (car n)) (boolean? (cdr n)))) (fact-names l))
				(list? (fact-frozen l)) (all (λ (f) (and (list? f) (= (length f) 2) (string? (car f)) (or (not (cadr f)) (string? (cadr f))))) (fact-frozen l))
				(or (not (fact-items l))
					(and (list? (fact-items l)) (all (λ (x) (or (eq? x 'cached) (and (list? x) (= (length x) 2) (eq? (car x) 'import) (string? (cadr x))))) (fact-items l))))
				(boolean? (fact-hit l))
				(list? (fact-options l))
				(all (λ (x) (or (eq? x 'unknown) (and (list? x) (= (length x) 2) (memq (car x) '(set import)) (string? (cadr x))))) (fact-options l))
				(boolean? (fact-prepared l))))

		# a library name as an import has it, as its path
		(define (lib-id name) (string->symbol (string-append (join "/" (split-char name #\space)) ".scm")))

		# a word of a library name as prepare writes it into a library
		(define (word? s)
			(and (> (string-length s) 0)
				(all (λ (c) (and (< 32 c 127) (not (memv c '(34 35 39 40 41 44 59 92 96 124))))) (string->list s))))

		# the library name of the path id from ROOT, or #false when prepare cannot write it
		(define (id-name s)
			(let* ((x (symbol->string s)) (ws (split-char (substring x 0 (max 0 (- (string-length x) 4))) #\/)))
				(and (string-suffix? ".scm" x) (all word? ws) (join " " ws))))

		# lines of bv with a hole as a list of bytevectors, the hole filled by s
		(define (filled bv lines s)
			(let loop ((ls lines) (run #f) (out '()))
				(define (flush) (if run (cons newline-bytes (cons (bytevector-copy bv (car run) (cdr run)) out)) out))
				(cond
					((null? ls) (reverse (flush)))
					((eq? (car ls) 'hole) (loop (cons s (cdr ls)) #f (flush)))
					((string? (car ls)) (loop (cdr ls) #f (cons (text-bytes (string-append (car ls) "\n")) (flush))))
					((and run (= (car (car ls)) (+ (cdr run) 1))) (loop (cdr ls) (cons (car run) (cdr (car ls))) out))
					(else (loop (cdr ls) (car ls) (flush))))))

		(define (say sys . parts) (write-stdout sys (string-append (string-concatenate parts) "\n")))

		(define (args-after flag args)
			(let loop ((as (or (and (member flag args) (cdr (member flag args))) '())) (out '()))
				(if (or (null? as) (string-prefix? "--" (car as))) (reverse out) (loop (cdr as) (cons (car as) out)))))

		# the check arguments that change what a unit elaborates, as ya-elab check reads them:
		# (STORE FUEL PARAM), FUEL and PARAM #false when not given; #false with --only or --variants
		(define (check-options args)
			(let loop ((as args) (store "c") (fuel #f) (param #f))
				(cond
					((or (null? as) (null? (cdr as))) (list store fuel param))
					((member (car as) '("--steps" "--profile")) (loop (cdr as) store fuel param))
					((member (car as) '("--only" "--variants")) #f)
					((equal? (car as) "--store") (loop (cddr as) (cadr as) fuel param))
					((equal? (car as) "--fuel") (loop (cddr as) store (cadr as) param))
					((equal? (car as) "--param") (loop (cddr as) store fuel (cadr as)))
					(else (loop (cddr as) store fuel param)))))

		(define (prepare sys root cache new args)
			(call/cc
				(λ (exit)
					(define (fail . parts) (write-stderr sys (string-append "cache: " (string-concatenate parts) "\n")) (exit 1))
					(define (write! path data) (or (write-file (sys-fs sys) path data) (fail "cannot write " path)))
					(lets ((fs (sys-fs sys))
							(check (check-options (or (and (member "--check" args) (cdr (member "--check" args))) '())))
							# a library is named by its path from root as a symbol: (lib-id NAME), NAME as an
							# import has it; whole paths share a long prefix, which makes interning slow
							(r (string-append root "/"))
							(id (λ (p) (string->symbol (if (string-prefix? r p) (substring p (string-length r) (string-length p)) p))))
							(path (λ (s) (string-append r (symbol->string s))))
							(ids (map id (args-after "--files" args)))
							(root-ids (map id (args-after "--roots" args)))
							(sources (map (λ (p) (cons p (let ((c (read-file-chunks fs p))) (if c (blake3 c) (fail "cannot read " p))))) (args-after "--build" args)))
							(memo (make-cached (make-cache fs cache) "prepare" 2 (λ (build text) (analyze (joined text)))))
							# the files, the roots and the libraries under root they import, read and analyzed,
							# but for the sources of the build, as ya-elab's linked into root, which the build
							# has; names: id → (ID . F-ONLY) for each library it names
							(texts libs names
								(let loop ((todo (append ids root-ids)) (texts empty) (libs empty) (names empty))
									(cond
										((null? todo) (values texts libs names))
										((get names (car todo) #f) (loop (cdr todo) texts libs names))
										(else
											(lets ((text (read-file-chunks fs (path (car todo))))
													(text (and text (not (member (blake3 text) (map cdr sources))) text))
													(bv (and text (joined text)))
													(l (and text (let ((l (memo sources text))) (if (facts? l bv) l (analyze bv)))))
													(ns (if l (map (λ (n) (cons (lib-id (car n)) (cdr n))) (fact-names l)) '())))
												(if (and l (fact-prepared l)) (fail (path (car todo)) " was prepared already: prepare a fresh copy of the tree"))
												(loop (append (map car ns) (cdr todo))
													(if l (put texts (car todo) bv) texts) (if l (put libs (car todo) l) libs) (put names (car todo) ns)))))))
							(lib (λ (s) (get libs s #f)))
							# the libraries s names, (ID . F-ONLY)
							(deps (λ (s) (filter (λ (i) (and (lib (car i)) (not (eq? (car i) s)))) (get names s '()))))
							(ordered (sort (λ (a b) (string<? (symbol->string a) (symbol->string b))) (map car (ff->list libs))))
							(dep-ids (fold (λ (ff s) (put ff s (map car (deps s)))) empty ordered))
							# id → the set of the libraries it reaches, itself too: names in a comment of a
							# header make cycles
							(reach (fold
									(λ (ff s)
										(put ff s
											(let loop ((todo (list s)) (seen empty))
												(cond
													((null? todo) seen)
													((get seen (car todo) #f) (loop (cdr todo) seen))
													(else (loop (append (get dep-ids (car todo) '()) (cdr todo)) (put seen (car todo) #t)))))))
									empty ordered))
							# the libraries s reaches, in order
							(closure (λ (s) (let ((r (get reach s empty))) (filter (λ (d) (get r d #f)) ordered))))
							# the texts of s and of what it reaches, where the value of an option it sets
							# comes from
							(closure-texts (λ (s) (map (λ (d) (cons (symbol->string d) (blake3 (get texts d #f)))) (closure s))))
							# id → its F's options once its forms ran, ((KEY . FROM) ...), FROM the library
							# whose set-option gave it, as option-set and with-unit of file.scm make them: a
							# set replaces, an import adds what is not set yet. A step it cannot tell is
							# the key (unknown ID)
							(effective
								(fold
									(λ (memo s)
										(lets ((_ memo
												(let walk ((s s) (stack '()) (memo memo))
													(cond
														((not (eq? (get memo s 'none) 'none)) (values (get memo s '()) memo))
														((memq s stack) (values '() memo))
														(else
															# (OPTS . MEMO)
															(let ((om
																	(fold
																		(λ (om x)
																			(lets ((opts (car om)) (memo (cdr om)))
																				(cond
																					((eq? x 'unknown) (cons (append opts (list (cons (list 'unknown (symbol->string s)) s))) memo))
																					((eq? (car x) 'set) (cons (append (filter (λ (o) (not (equal? (car o) (cadr x)))) opts) (list (cons (cadr x) s))) memo))
																					((lib (lib-id (cadr x)))
																						(lets ((more memo (walk (lib-id (cadr x)) (cons s stack) memo)))
																							(cons (fold (λ (opts o) (if (assoc (car o) opts) opts (append opts (list o)))) opts more) memo)))
																					(else om))))
																		(cons '() memo) (fact-options (lib s)))))
																(values (car om) (put memo s (car om)))))))))
											memo))
									empty ordered))
							(unknown? (λ (s) (memq 'unknown (fact-options (lib s)))))
							# the options the programs run every unit with, each different set once: each key
							# and where it comes from (those of the units when there are no programs). A step
							# it cannot tell may change any of them: what every library that reaches 1 does
							# to its F's options
							(options
								(list
									(fold (λ (out x) (if (or (null? x) (member x out)) out (append out (list x)))) '()
										(map (λ (s) (map (λ (o) (list (car o) (symbol->string (cdr o)) (closure-texts (cdr o)))) (get effective s '())))
											(filter lib (if (null? root-ids) ids root-ids))))
									(map (λ (s) (list (symbol->string s) (fact-options (lib s)) (and (unknown? s) (closure-texts s))))
										(filter (λ (s) (ff-fold (λ (y d _) (or y (unknown? d))) #f (get reach s empty))) ordered))))
							(build (key-of (list "ya-elab build 3" (image-hash) sources check options)))
							# the BLAKE3 of a frozen file, its path from the proof file's directory, root,
							# as file.scm reads it
							(frozen-hash
								(λ (p)
									(let ((c (read-file-chunks fs (normalize-path (string-append r p)))))
										(if c (blake3 c) (fail "cannot read the frozen file " (normalize-path (string-append r p)))))))
							# a frozen .mm0 and the files it imports, as file.scm loads them
							(mm0-hash
								(λ (p)
									(lets ((loaded cache atoms (load-file fs empty-cache empty-atoms (normalize-path (string-append r p)))))
										(cond
											((mm0-error? loaded) (fail (format-error loaded)))
											((not (pair? loaded)) (fail "cannot load the frozen file " (normalize-path (string-append r p))))
											(else
												# named from root, which moves between runs
												(map (λ (f)
														(lets ((x (symbol->string f)) (c (read-file-chunks fs x)) (rn (string-append (normalize-path root) "/")))
															(cons (if (string-prefix? rn x) (substring x (string-length rn) (string-length x)) x) (and c (blake3 c)))))
													(env-files (car loaded))))))))
							# what of a library its importers read, as a hash: its text and its frozen files
							(contents (fold
									(λ (cs s)
										(put cs s
											(key-of (list (symbol->string s) (blake3 (get texts s #f))
												(map (λ (f) (list (frozen-hash (car f)) (and (cadr f) (mm0-hash (cadr f))))) (fact-frozen (lib s)))))))
									empty (if check ordered '())))
							# the keys of the units of --files: the contents of all a unit reaches
							(keys (fold
									(λ (keys s)
										(if (fact-unit (lib s))
											(put keys s (digest (list "ya-elab unit 3" build (symbol->string s) (map (λ (d) (get contents d #f)) (closure s)))))
											keys))
									empty (if check ids '())))
							(unit-key (λ (s) (and (fact-unit (lib s)) (get keys s #f))))
							# hits: id → entry
							(hb (fold
									(λ (acc s)
										(lets ((hits (car acc)) (bad (cdr acc)) (k (and (fact-hit (lib s)) (unit-key s))))
											(if (not k)
												acc
												(lets ((at (string-append cache "/" k))
														(sum (read-file fs (string-append at ".sum")))
														(mmu (and sum (read-file-chunks fs (string-append at ".mmu"))))
														(fasl (and mmu (read-file-chunks fs (string-append at ".fasl"))))
														(to (string-append new "/hit/" k)))
													(cond
														# a sum with no entry, as a sweep of another run leaves it, is a miss
														((not fasl) acc)
														((not (equal? (bytevector->list sum) (string->bytes (sum-text mmu fasl)))) (cons hits (+ bad 1)))
														(else
															(write! (string-append to ".mmu") mmu)
															(write! (string-append to ".fasl") fasl)
															(write-file-atomic fs (string-append at ".sum") sum)
															(cons (put hits s to) bad)))))))
									(cons empty 0) ids))
							(hits (car hb)) (bad (cdr hb))
							(hit (λ (s) (get hits s #f)))
							(cut? (λ (s) (and (hit s) (fact-items (lib s)))))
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
										(let tree ((trees trees) (s s) (stack '()))
											(lets ((u (and (lib s) (cut? s) (not (get whole s #f)) (fact-items (lib s)))))
												(cond
													((or (not u) (get trees s #f)) trees)
													((memq s stack) (fail "the cut hits of " (symbol->string s) " import each other"))
													(else
														(lets ((ds (map (λ (x) (if (pair? x) (lib-id (cadr x)) x)) u))
																(trees (fold (λ (trees d) (tree trees d (cons s stack))) trees (filter (λ (d) (not (eq? d 'cached))) ds)))
																(t (λ (d) (get trees d #f))))
															(put trees s
																(cons
																	(map (λ (d)
																			(cond
																				((eq? d 'cached) (list 'cached (hit s) #f "" #f))
																				((t d) (list 'unit (car (fact-unit (lib d))) #f (car (t d)) #f))
																				(else (list 'external (symbol->string d)))))
																		ds)
																	(fold (λ (out d) (if (memq d out) out (append out (list d)))) '()
																		(foldr append '() (map (λ (d) (cond ((eq? d 'cached) '()) ((t d) (cdr (t d))) (else (list d)))) ds)))))))))))
									empty ids))
							(tree? (λ (s) (get trees s #f)))
							(tree-path (string-append new "/hit/tree.fasl"))
							# a string as prepare writes it into a library
							(quoted (λ (s) (if (unit-name? s) (string-append "\"" s "\"") (fail "cannot write " s " into a library"))))
							(name-of (λ (s) (or (id-name s) (fail "cannot write the library name of " (symbol->string s)))))
							# the library of a tree hit: (cached-closure NAME TREE ID ((ID . F) ...)) of its externals
							(closure-text
								(λ (s)
									(lets ((ext (cdr (get trees s #f))) (n (iota 0 1 (length ext))))
										(text-bytes
											(string-append "(define-library (" (name-of s) ")\n"
												"\t(import (owl toplevel) (core file)"
												(string-concatenate (map (λ (p) (string-append "\n\t\t(prefix (only (" (name-of (car p)) ") F) e" (number->string (cdr p) 10) ":)")) (zip cons ext n)))
												")\n\t(export F)\n\t(begin\n"
												"\t\t(define F (cached-closure " (quoted (car (fact-unit (lib s)))) " " (quoted tree-path) " " (quoted (symbol->string s)) "\n"
												"\t\t\t(list" (string-concatenate (map (λ (p) (string-append " (cons " (quoted (symbol->string (car p))) " e" (number->string (cdr p) 10) ":F)")) (zip cons ext n)))
												")))))\n")))))
							# the text of a miss: its unit with the key
							(miss-text
								(λ (s k)
									(lets ((bv (get texts s #f)) (u (fact-unit (lib s))))
										(list (bytevector-copy bv 0 (cadr u))
											(text-bytes (string-append "\t\t(define F (unit " (quoted (car u)) " " (quoted k) "))"))
											(bytevector-copy bv (caddr u) (bytevector-length bv))))))
							(_ (write! tree-path (fasl-encode (map (λ (s) (cons (symbol->string s) (car (get trees s #f)))) (filter tree? ids)))))
							(n-cut (fold
									(λ (n s)
										(lets ((k (unit-key s)) (e (hit s)))
											(cond
												((not k) n)
												((tree? s)
													(write! (path s) (closure-text s))
													(+ n 1))
												(else
													# a hit kept whole, its declarations replaced in the text as it is now
													(let* ((bv (get texts s #f)) (h (and e (hit-lines (parse bv) #f))))
														(write! (path s) (if h (filled bv h (string-append "\t\t(cached F " (quoted e) ")")) (miss-text s k)))
														n)))))
									0 ids))
							(n-hits (length (ff->list hits))))
						(write! (string-append new "/keys") (text-bytes (string-concatenate (map (λ (s) (string-append (symbol->string s) " " (unit-key s) "\n")) (filter unit-key ids)))))
						(if check
							(begin
								(say sys "cache: " (number->string n-hits 10) " hits, " (number->string (- (length (filter unit-key ids)) n-hits) 10) " misses, "
									(number->string bad 10) " entries that did not match their sum made again")
								(say sys "cache: " (number->string n-cut 10) " hits cut to their F, in the run's tree"))
							(say sys "cache: not used with --only or --variants"))
						0))))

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
									(write-file-atomic fs (string-append at ".sum") (text-bytes (sum-text mmu fasl))))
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
					((and (>= (length args) 4) (equal? (car args) "prepare")) (prepare sys (cadr args) (caddr args) (cadddr args) (drop args 4)))
					((and (>= (length args) 3) (equal? (car args) "publish")) (publish sys (cadr args) (caddr args) (cdddr args)))
					((and (>= (length args) 2) (equal? (car args) "sum")) (resum sys (cadr args) (cddr args)))
					(else (write-stderr sys "usage: cache.scm prepare ROOT CACHE NEW --build F ... --files F ... --roots F ... --check ARG ... | publish NEW CACHE KEY ... | sum DIR KEY ...\n") 2))))))
