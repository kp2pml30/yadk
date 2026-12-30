# MMU, the text proof format mm0-rs reads and writes (mm0-rs/src/mmu/import.rs, export.rs):
#   (sort NAME [pure] [strict] [provable] [free])
#   ([local] term|def NAME BINDERS (SORT DEPS) [DUMMIES VALUE])   a def has DUMMIES and VALUE
#   (axiom NAME BINDERS (HYP ...) CONCL)
#   ([local] theorem NAME BINDERS ((H HYP) ...) CONCL DUMMIES PROOF)
# A binder is (x SORT) when bound, (x SORT (DEP ...)) when regular; a dummy (x SORT); an expression
# a variable or (TERM ARG ...). A proof is a hypothesis H, (THM (ARG ...) P ...), (:conv E C P)
# or (:let H P BODY); a conversion is a term, (TERM C ...) by congruence, (:sym C) or
# (:unfold TERM (ARG ...) (DUMMY ...) C). -- starts a comment at the start of a token.
# The reader makes items (KIND NAME VIS DECL PROOF), DECL as (mm0 env) has declarations and PROOF
# (CURSOR . END), the bytes of a theorem's DUMMIES and PROOF, parsed only for MMB (item-proof-sexps):
# frozen proofs are written back as they were read. The writer makes the text of a declaration; a new proof shares
# every subproof that is a theorem application or a conversion and occurs twice with :let, as
# mm0-rs does. The interface printer makes the .mm0 statement of a declaration without notations.
# Neither holds a proof in 1 bytevector, which ya-lisp caps at 16 MiB

(define-library (out mmu)
	(import (owl toplevel) (only (owl bytevector) bytevector-max-length bytevector-concatenate) (mm0 lex) (mm0 env))
	(export
		mmu-read mmu-read-chunks item-kind item-name item-vis item-decl item-proof item-proof-chunks item-proof-sexps
		mmu-decl decl-mmu theorem-mmu share-proof proof-pieces piece-chunks item-chunks decl-end decl-mm0 text-bytes
		decl-shape logical? shape-match? items-against-mm0)
	(begin
		(define (item-kind x) (list-ref x 0))
		(define (item-name x) (list-ref x 1))
		(define (item-vis x) (list-ref x 2))
		(define (item-decl x) (list-ref x 3))
		(define (item-proof x) (list-ref x 4))

		(define (msg . parts)
			(fold (λ (acc x) (string-append acc (if (string? x) x (list->string (render x '()))))) "" parts))

		(define sort-mods '(pure strict provable free))

		# --Reading

		(define ident-bytes (list->bytevector (map (λ (c) (if (and (< 32 c 127) (not (eq? c 40)) (not (eq? c 41))) 1 0)) (iota 0 1 256))))
		(define (ident-byte? c) (eq? (bytevector-u8-ref ident-bytes c) 1))

		(define (name-end bv k end)
			(if (or (eq? k end) (not (ident-byte? (bytevector-u8-ref bv k)))) k (name-end bv (+ k 1) end)))

		# A cursor is (absolute position . remaining pages), each page (absolute start . bytes).
		# Scans use plain bytevector indices within a page; no growing carry or lookup by page number
		(define (page-end pg) (+ (car pg) (bytevector-length (cdr pg))))

		(define (cursor i pages)
			(if (and (pair? pages) (>= i (page-end (car pages)))) (cursor i (cdr pages)) (cons i pages)))

		(define (next p) (cursor (+ (car p) 1) (cdr p)))

		(define (lex-at n p)
			(if (< (car p) n) (bytevector-u8-ref (cdadr p) (- (car p) (caadr p))) -1))

		(define (scan-while pred n p)
			(if (= (car p) n) p
				(lets ((pg (cadr p)) (base (car pg)) (bv (cdr pg)) (stop (min (bytevector-length bv) (- n base)))
						(i (let loop ((i (- (car p) base)))
							(if (and (< i stop) (pred (bytevector-u8-ref bv i))) (loop (+ i 1)) i)))
						(q (cursor (+ base i) (cdr p))))
					(if (= i stop) (scan-while pred n q) q))))

		(define (space? c) (or (eq? c 32) (eq? c 10) (eq? c 9) (eq? c 13)))
		(define (lex-line-end n p) (scan-while (λ (c) (not (eq? c 10))) n p))

		(define (lex-ws n p)
			(let ((c (lex-at n p)))
				(cond
					((space? c) (lex-ws n (scan-while space? n p)))
					((and (eq? c 45) (eq? (lex-at n (next p)) 45)) (lex-ws n (lex-line-end n p)))
					(else p))))

		(define (range-chunks p end)
			(if (= (car p) end) '()
				(lets ((pg (cadr p)) (base (car pg)) (bv (cdr pg)) (stop (min end (page-end pg))))
					(let ((tail (range-chunks (cursor stop (cdr p)) end)))
						(if (and (= (car p) base) (= stop (page-end pg))) (cons bv tail)
							# bytevector-copy uses a temporary byte list; bound it for a partial 8 MiB page
							(let pieces ((j (- stop base)) (out tail))
								(let ((i (max (- (car p) base) (- j 65536))))
									(if (= i j) out (pieces i (cons (bytevector-copy bv i j) out))))))))))

		# In the usual case the intern table hashes and compares directly against the source page
		(define (lex-ident n p atoms fail)
			(lets ((q (scan-while ident-byte? n p)) (i (car p)) (j (car q)))
				(if (= i j) (fail p "expected a name"))
				(if (> (- j i) bytevector-max-length) (fail p "identifier too long"))
				(lets ((pg (cadr p))
						(s atoms (if (<= j (page-end pg)) (intern-range atoms (cdr pg) (- i (car pg)) (- j (car pg)))
							(intern-range atoms (bytevector-concatenate (range-chunks p j)) 0 (- j i)))))
					(values s (lex-ws n q) atoms))))

		# Keep local indices and open lists across tokens; reconstruct a cursor only at an edge or return
		(define (lex-sexp n start atoms fail)
			(let pages ((p start) (out '()) (parents '()) (atoms atoms))
				(if (= (car p) n) (fail p (if (null? parents) "expected a name" "a list is not closed")))
				(lets ((pg (cadr p)) (base (car pg)) (bv (cdr pg)) (end (min (- n base) (bytevector-length bv))))
					(define (at j) (cursor (+ base j) (cdr p)))
					(let scan ((j (- (car p) base)) (out out) (parents parents) (atoms atoms))
						(define (emit x j out parents atoms)
							(if (null? parents) (values x (lex-ws n (at j)) atoms) (scan j (cons x out) parents atoms)))
						(if (eq? j end) (pages (at j) out parents atoms)
							(let ((c (bytevector-u8-ref bv j)))
								(cond
									((eq? c 40) (scan (+ j 1) '() (cons out parents) atoms))
									((eq? c 41)
										(if (null? parents) (fail (at j) "expected a name"))
										(emit (reverse out) (+ j 1) (car parents) (cdr parents) atoms))
									((space? c) (scan (+ j 1) out parents atoms))
									((and (eq? c 45) (eq? (lex-at n (at (+ j 1))) 45))
										(pages (lex-line-end n (at j)) out parents atoms))
									((ident-byte? c)
										(let ((k (name-end bv (+ j 1) end)))
											(if (eq? k end)
												(lets ((x q atoms (lex-ident n (at j) atoms fail)))
													(if (null? parents) (values x q atoms) (pages q (cons x out) parents atoms)))
												(lets ((x atoms (intern-range atoms bv j k))) (emit x k out parents atoms)))))
									(else (fail (at j) "expected a name")))))))))

		(define (byte-message i message) (string-append "byte " (number->string (car i) 10) ": " message))

		# A frozen theorem retains its proof pages, not the rest of the file
		(define (proof-range start end)
			(cons (cons (car start) (let keep ((ps (cdr start)))
				(if (or (null? ps) (>= (caar ps) (car end))) '() (cons (car ps) (keep (cdr ps)))))) (car end)))

		(define (item-proof-chunks x) (let ((r (item-proof x))) (range-chunks (car r) (cdr r))))

		# the declarations from cursor start up to absolute offset n
		(define (mmu-read-range start n atoms)
			(define (at i) (lex-at n i))
			(define (ws i) (lex-ws n i))
			# a continuation takes 1 value: the result is (ITEMS-OR-MESSAGE . ATOMS)
			(define r (call/cc
				(λ (k)
					(define (fail i message) (k (cons (byte-message i message) atoms)))
					(define (ident i atoms) (lex-ident n i atoms fail))
					(define (sexp i atoms) (lex-sexp n i atoms fail))
					(define (expect c i) (if (eq? (at i) c) (ws (next i)) (fail i (string-append "expected " (list->string (list (integer->char c)))))))
					# the position of the ) that closes the list i is in
					(define (close i depth)
						(let pages ((p i) (depth depth) (in-name? #f))
							(if (= (car p) n) (fail p "a declaration is not closed"))
							(lets ((pg (cadr p)) (base (car pg)) (bv (cdr pg)) (end (bytevector-length bv)))
								(let scan ((j (- (car p) base)) (depth depth))
									(if (eq? j end) (pages (cons (+ base j) (cddr p)) depth (ident-byte? (bytevector-u8-ref bv (- j 1))))
										(let ((c (bytevector-u8-ref bv j)))
											(cond
												((eq? c 40) (scan (+ j 1) (+ depth 1)))
												((eq? c 41) (if (= depth 0) (cons (+ base j) (cdr p)) (scan (+ j 1) (- depth 1))))
												((and (eq? c 45) (not (if (= j 0) in-name? (ident-byte? (bytevector-u8-ref bv (- j 1)))))
													(eq? (at (cursor (+ base j 1) (cdr p))) 45))
													(pages (lex-line-end n (cons (+ base j) (cdr p))) depth #f))
												(else (scan (+ j 1) depth)))))))))
					(define (binders bs i)
						(if (not (list? bs)) (fail i "not a binder list"))
						(let loop ((bs bs) (bound '()) (out '()))
							(if (null? bs)
								(reverse out)
								(let ((b (car bs)))
									(cond
										((and (list? b) (= (length b) 2) (all symbol? b))
											(loop (cdr bs) (cons (car b) bound) (cons (list 'bound (car b) (cadr b) '()) out)))
										((and (list? b) (= (length b) 3) (symbol? (car b)) (symbol? (cadr b)) (list? (caddr b)) (all (λ (d) (memq d bound)) (caddr b)))
											(loop (cdr bs) bound (cons (list 'reg (car b) (cadr b) (caddr b)) out)))
										(else (fail i (msg "not a binder: " b))))))))
					(define (ret x i)
						(if (and (list? x) (= (length x) 2) (symbol? (car x)) (list? (cadr x))) x (fail i (msg "not a type: " x))))
					(define (dummies x i)
						(if (and (list? x) (all (λ (d) (and (list? d) (= (length d) 2) (all symbol? d))) x)) x (fail i (msg "not a dummy list: " x))))
					(define (decl i atoms)
						(lets ((start i)
								(head i atoms (ident (ws (next i)) atoms))
								(vis (if (eq? head 'local) 'local 'pub))
								(kind i atoms (if (eq? vis 'local) (ident i atoms) (values head i atoms)))
								(name i atoms (ident i atoms)))
							(if (and (eq? vis 'local) (not (memq kind '(def theorem)))) (fail start (msg "a local " kind)))
							(case kind
								((sort)
									(let loop ((i i) (mods '()) (atoms atoms))
										(if (eq? (at i) 41)
											(let ((mods (reverse mods)))
												(if (equal? mods (filter (λ (m) (memq m mods)) sort-mods))
													(values (list 'sort name vis (list 'sort name mods) #f) (ws (next i)) atoms)
													(fail start (msg "sort modifiers out of order: " mods))))
											(lets ((m i atoms (ident i atoms)))
												(if (memq m sort-mods) (loop i (cons m mods) atoms) (fail i (msg "not a sort modifier: " m)))))))
								((term def)
									(lets ((bs i atoms (sexp i atoms)) (args (binders bs i))
											(r i atoms (sexp i atoms)) (r (ret r i)))
										(if (eq? kind 'term)
											(values (list 'term name vis (list 'term name args r) #f) (expect 41 i) atoms)
											(lets ((ds i atoms (sexp i atoms)) (ds (dummies ds i))
													(v i atoms (sexp i atoms)))
												(values (list 'def name vis (list 'def name args r ds v) #f) (expect 41 i) atoms)))))
								((axiom)
									(lets ((bs i atoms (sexp i atoms)) (args (binders bs i))
											(hs i atoms (sexp i atoms))
											(c i atoms (sexp i atoms)))
										(if (not (list? hs)) (fail i "not a hypothesis list"))
										(values (list 'axiom name vis (list 'axiom name args (map (λ (h) (list '_ h)) hs) c) #f) (expect 41 i) atoms)))
								((theorem)
									(lets ((bs i atoms (sexp i atoms)) (args (binders bs i))
											(hs i atoms (sexp i atoms))
											(c i atoms (sexp i atoms))
											(end (close i 0)))
										(if (not (and (list? hs) (all (λ (h) (and (list? h) (= (length h) 2) (symbol? (car h)))) hs)))
											(fail i "not a hypothesis list"))
										(values (list 'theorem name vis (list 'theorem name args hs c) (proof-range i end)) (ws (next end)) atoms)))
								(else (fail start (msg "not a declaration: " kind))))))
					(let loop ((i (ws start)) (out '()) (atoms atoms))
						(cond
							((= (car i) n) (cons (reverse out) atoms))
							((eq? (at i) 40) (lets ((d i atoms (decl i atoms))) (loop i (cons d out) atoms)))
							(else (fail i "expected ( or the end")))))))
			(values (car r) (cdr r)))

		# the DUMMIES and PROOF of a theorem item read, as S-expressions: (values LIST atoms) or (values
		# message atoms)
		(define (item-proof-sexps x atoms)
			(lets ((p (item-proof x)) (n (cdr p))
					(r (call/cc
							(λ (k)
								(define (fail i message) (k (cons (byte-message i message) atoms)))
								(let loop ((i (lex-ws n (car p))) (out '()) (atoms atoms))
									(if (= (car i) n)
										(cons (reverse out) atoms)
										(lets ((s i atoms (lex-sexp n i atoms fail))) (loop i (cons s out) atoms))))))))
				(values (car r) (cdr r))))

		# the bytes of an MMU file as a list of bytevectors of any lengths (read-file-chunks): (values
		# items atoms) or (values message atoms)
		(define (mmu-read-chunks chunks atoms)
			(let loop ((cs chunks) (base 0) (pages '()))
				(if (null? cs) (mmu-read-range (cons 0 (reverse pages)) base atoms)
					(let ((n (bytevector-length (car cs))))
						(loop (cdr cs) (+ base n) (if (= n 0) pages (cons (cons base (car cs)) pages)))))))

		# bytes bv of an MMU file: (values items atoms) or (values message atoms)
		(define (mmu-read bv atoms) (mmu-read-chunks (list bv) atoms))

		# --Writing

		(define (text x) (list->string (render x '())))

		(define (text-bytes s) (list->bytevector (string->bytes s)))

		(define (join sep xs)
			(if (null? xs) "" (fold (λ (acc x) (string-append acc sep x)) (car xs) (cdr xs))))

		(define (binders-mmu args)
			(text
				(map (λ (b) (if (eq? (binder-kind b) 'bound) (list (binder-name b) (binder-sort b)) (list (binder-name b) (binder-sort b) (binder-deps b))))
					args)))

		# the MMU text of a declaration that is not a theorem; vis local or pub
		(define (decl-mmu d vis)
			(case (decl-kind d)
				((sort) (string-append "(sort " (join " " (map text (cons (decl-name d) (caddr d)))) ")\n\n"))
				((term) (string-append "(term " (text (decl-name d)) " " (binders-mmu (caddr d)) " " (text (cadddr d)) ")\n\n"))
				((def)
					(string-append (if (eq? vis 'local) "(local def " "(def ") (text (decl-name d)) " " (binders-mmu (caddr d)) " " (text (cadddr d))
						"\n" (text (list-ref d 4)) "\n" (text (list-ref d 5)) ")\n\n"))
				((axiom)
					(string-append "(axiom " (text (decl-name d)) " " (binders-mmu (caddr d)) "\n  " (text (map cadr (cadddr d)))
						"\n  " (text (list-ref d 4)) ")\n\n"))
				(else (error "decl-mmu: not a declaration of MMU:" d))))

		# the hypotheses of theorem d: one without a name (_), which mm0-rs's MMU reader refuses, gets a
		# fresh one: no proof can refer to it
		(define (named-hyps d)
			(let* ((taken (append (map binder-name (caddr d)) (map car (cadddr d))))
					(fresh (λ (i) (let loop ((i i)) (let ((x (string->symbol (string-append "hyp" (number->string i 10))))) (if (memq x taken) (loop (+ i 1)) (cons x (+ i 1))))))))
				(let loop ((hs (cadddr d)) (i 1) (out '()))
					(cond
						((null? hs) (reverse out))
						((eq? (car (car hs)) '_) (let ((x (fresh i))) (loop (cdr hs) (cdr x) (cons (cons (car x) (cdr (car hs))) out))))
						(else (loop (cdr hs) i (cons (car hs) out)))))))

		# d as the reader has it once written: an axiom's hypotheses lose their names
		(define (mmu-decl d)
			(case (decl-kind d)
				((axiom) (append (take d 3) (list (map (λ (h) (list '_ (cadr h))) (cadddr d)) (list-ref d 4))))
				((theorem) (append (take d 3) (list (named-hyps d) (list-ref d 4))))
				(else d)))

		# a theorem up to its conclusion; its DUMMIES PROOF and ")\n\n" follow
		(define (theorem-mmu d vis)
			(string-append (if (eq? vis 'local) "(local theorem " "(theorem ") (text (decl-name d)) " " (binders-mmu (caddr d))
				"\n  " (text (named-hyps d)) "\n  " (text (list-ref d 4)) "\n"))

		(define decl-end (text-bytes ")\n\n"))

		# an item read from MMU as bytevectors, its proof as it was read
		(define (item-chunks x)
			(if (eq? (item-kind x) 'theorem)
				(cons (text-bytes (theorem-mmu (item-decl x) (item-vis x))) (append (item-proof-chunks x) (list decl-end)))
				(list (text-bytes (decl-mmu (item-decl x) (item-vis x))))))

		# The proof, with sharing. A subproof gets an id from its head, the ids of its terms and the ids
		# of its subproofs: equal ids are equal subproofs. ids of S-expressions come from a table of
		# names and of (car-id . cdr-id) pairs

		# st: (NAMES PAIRS NEXT)
		(define (hc x st)
			(if (pair? x)
				(lets ((a st (hc (car x) st)) (d st (hc (cdr x) st))
						(row (get (cadr st) a empty)) (old (get row d #f)))
					(if old
						(values old st)
						(let ((next (caddr st)))
							(values next (list (car st) (put (cadr st) a (put row d next)) (+ next 1))))))
				(let ((old (get (car st) x #f)) (next (caddr st)))
					(if old (values old st) (values next (list (put (car st) x next) (cadr st) (+ next 1)))))))

		(define hc-empty (list empty empty 1))

		# the first n atoms of x in order, list ends included, a cheap part of a key that keeps the
		# buckets below small
		(define (atoms x n)
			(let walk ((x x) (n n) (out '()) (k (λ (n out) (reverse out))))
				(cond
					((<= n 0) (k n out))
					((pair? x) (walk (car x) n out (λ (n out) (walk (cdr x) n out k))))
					(else (k (- n 1) (cons x out))))))

		# the id of a subproof whose head and kids hash to key and whose terms are data: equal terms
		# under an equal key are found by equal?, so terms are never hashed node by node.
		# st: (HC BUCKETS NEXT SEEN), BUCKETS key → ((DATA . ID) ...), SEEN as annotate's
		(define (subproof-id key data st)
			(lets ((k hst (hc (cons (atoms data 24) key) (car st)))
					(bucket (get (cadr st) k '()))
					(old (assoc data bucket)))
				(if old
					(values (cdr old) (cons hst (cdr st)))
					(let ((id (caddr st)))
						(values id (list hst (put (cadr st) k (cons (cons data id) bucket)) (+ id 1) (cadddr st)))))))

		(define annotate-empty (list hc-empty empty 1 empty))

		# an annotated subproof: (ID KIND NODE KIDS), KIND hyp app conv. bound is an ff of the names that
		# :let around p binds → their annotated subproofs, which take their place, so no name is left to
		# clash with those share-proof gives and what was shared is annotated once. A subproof used again
		# (eq?) is annotated once: SEEN maps it to its (BOUND . ANNOTATED)s
		(define (annotate p bound st)
			(define (of p bound st)
				(cond
					((symbol? p)
						(let ((q (get bound p #f)))
							(if q (values q st) (lets ((id st (subproof-id (list ':hyp p) '() st))) (values (list id 'hyp p '()) st)))))
					((eq? (car p) ':let)
						(lets ((q st (annotate (caddr p) bound st))) (annotate (cadddr p) (put bound (cadr p) q) st)))
					((eq? (car p) ':conv)
						(lets ((k st (annotate (cadddr p) bound st))
								(id st (subproof-id (list ':conv (car k)) (cons (cadr p) (caddr p)) st)))
							(values (list id 'conv p (list k)) st)))
					(else
						(lets ((ks st (let loop ((ps (cddr p)) (st st))
										(if (null? ps) (values '() st) (lets ((k st (annotate (car ps) bound st)) (ks st (loop (cdr ps) st))) (values (cons k ks) st)))))
								(id st (subproof-id (cons (car p) (map car ks)) (cadr p) st)))
							(values (list id 'app p ks) st)))))
			(if (pair? p)
				(let ((seen (assq bound (get (cadddr st) p '()))))
					(if seen
						(values (cdr seen) st)
						(lets ((a st (of p bound st)) (memo (cadddr st)))
							(values a (list (car st) (cadr st) (caddr st) (put memo p (cons (cons bound a) (get memo p '()))))))))
				(of p bound st)))

		# uses of each subproof in the DAG, and the subproofs in an order where uses come first
		(define (dag-uses ann)
			(let walk ((a ann) (uses empty) (order '()))
				(let ((id (car a)))
					(if (get uses id #f)
						(values (put uses id (+ 1 (get uses id 0))) order)
						(let kids ((ks (cadddr a)) (uses uses) (order order))
							(if (null? ks)
								(values (put uses id 1) (cons a order))
								(lets ((uses order (walk (car ks) uses order))) (kids (cdr ks) uses order))))))))

		(define (h-number x)
			(let ((s (symbol->string x)))
				(and (> (string-length s) 1) (eq? (string-ref s 0) #\H)
					(string->number (substring s 1 (string-length s)) 10))))

		# proof p of a theorem whose variable and hypothesis names are names, each shared subproof, those
		# under p's own :let too, bound to a name, which the bindings after it and the body use:
		# (values ((H P) ...) BODY)
		(define (share-proof p names)
			(lets ((ann st (annotate p empty annotate-empty))
					(uses order (dag-uses ann))
					(shared (filter (λ (a) (and (not (eq? (cadr a) 'hyp)) (> (get uses (car a) 0) 1) (not (eq? a ann)))) (reverse order)))
					(start (+ 1 (fold max 0 (filter number? (map h-number names)))))
					(hnames (let loop ((as shared) (i start) (out empty))
							(if (null? as) out (loop (cdr as) (+ i 1) (put out (car (car as)) (string->symbol (string-append "H" (number->string i 10)))))))))
				(define (use a) (or (get hnames (car a) #f) (tree a)))
				(define (tree a)
					(let ((p (caddr a)))
						(case (cadr a)
							((hyp) p)
							((conv) (list ':conv (cadr p) (caddr p) (use (car (cadddr a)))))
							(else (ilist (car p) (cadr p) (map use (cadddr a)))))))
				(values (map (λ (a) (list (get hnames (car a) #f) (tree a))) shared) (tree ann))))

		# Text is made as pieces: a bytevector, or a list of pieces in order

		(define space (text-bytes " "))
		(define line (text-bytes "\n"))
		(define lparen (text-bytes "("))
		(define rparen (text-bytes ")"))
		(define conv-open (text-bytes "(:conv "))
		(define let-open (text-bytes "(:let "))

		# above so many bytes a term's text stays a list, so that no byte of a deep term is copied at each level
		(define joined 1024)

		# S-expression x as text has it: (values (SIZE . PIECE) SEEN), SEEN an ff of the symbols and lists
		# met so far → their (SIZE . PIECE): a term used again (eq?) is written once
		(define (sexp-piece x seen)
			(define (made bv) (cons (bytevector-length bv) bv))
			(let ((old (and (or (pair? x) (symbol? x)) (get seen x #f))))
				(cond
					(old (values old seen))
					((pair? x)
						(let loop ((xs x) (seen seen) (n 1) (ps (list lparen)))
							(cond
								((pair? xs)
									(lets ((p seen (sexp-piece (car xs) seen)))
										(loop (cdr xs) seen (+ n (car p) 1) (ilist (if (null? (cdr xs)) rparen space) (cdr p) ps))))
								((null? xs)
									(let ((p (cons n (if (< joined n) (reverse ps) (bytevector-concatenate (reverse ps))))))
										(values p (put seen x p))))
								(else (error "sexp-piece: not a list, its tail is" xs)))))
					((symbol? x) (let ((p (made (text-bytes (text x))))) (values p (put seen x p))))
					(else (values (made (text-bytes (text x))) seen)))))

		# proof p, names as share-proof has them, after the text head, as pieces, newest first, for
		# piece-chunks, and the number of its shared subproofs: (values PIECES LETS)
		(define (proof-pieces head p names)
			(lets ((shared body (share-proof p names)))
				(define (sexp x out seen) (lets ((p seen (sexp-piece x seen))) (values (cons (cdr p) out) seen)))
				(define (proof p out seen)
					(cond
						((symbol? p) (sexp p out seen))
						((eq? (car p) ':conv)
							(lets ((out seen (sexp (cadr p) (cons conv-open out) seen))
									(out seen (sexp (caddr p) (cons space out) seen))
									(out seen (proof (cadddr p) (cons line out) seen)))
								(values (cons rparen out) seen)))
						(else
							(lets ((out seen (sexp (car p) (cons lparen out) seen))
									(out seen (sexp (cadr p) (cons space out) seen)))
								(let loop ((ks (cddr p)) (out out) (seen seen))
									(if (null? ks) (values (cons rparen out) seen)
										(lets ((out seen (proof (car ks) (cons line out) seen))) (loop (cdr ks) out seen))))))))
				(let loop ((bs shared) (out (list (text-bytes head))) (seen empty))
					(if (null? bs)
						(lets ((out seen (proof body out seen)))
							(values (fold (λ (out _) (cons rparen out)) out shared) (length shared)))
						(lets ((out seen (sexp (car (car bs)) (cons let-open out) seen))
								(out seen (proof (cadr (car bs)) (cons space out) seen)))
							(loop (cdr bs) (cons line out) seen))))))

		(define out-chunk 1048576)

		# pieces, newest first, joined in order to bytevectors of at most out-chunk bytes, a larger one alone
		(define (piece-chunks pieces)
			# group: bytevectors of n bytes that go before those of out; ps: pieces before them, newest first
			(define (add ps n group out k)
				(cond
					((null? ps) (k n group out))
					((pair? (car ps)) (add (reverse (car ps)) n group out (λ (n group out) (add (cdr ps) n group out k))))
					((null? (car ps)) (add (cdr ps) n group out k))
					(else
						(let ((m (+ n (bytevector-length (car ps)))))
							(if (and (pair? group) (< out-chunk m))
								(add ps 0 '() (cons (bytevector-concatenate group) out) k)
								(add (cdr ps) m (cons (car ps) group) out k))))))
			(add pieces 0 '() '() (λ (n group out) (if (null? group) out (cons (bytevector-concatenate group) out)))))

		# --The interface

		(define (math e)
			(define (arg e) (if (and (pair? e) (pair? (cdr e))) (string-append "(" (math e) ")") (math e)))
			(cond
				((symbol? e) (text e))
				((null? (cdr e)) (text (car e)))
				(else (join " " (cons (text (car e)) (map arg (cdr e)))))))

		(define (formula e) (string-append "$ " (math e) " $"))

		(define (binder-mm0 b)
			(if (eq? (binder-kind b) 'bound)
				(string-append "{" (text (binder-name b)) ": " (text (binder-sort b)) "}")
				(string-append "(" (text (binder-name b)) ": " (join " " (map text (cons (binder-sort b) (binder-deps b)))) ")")))

		(define (binders-mm0 args) (join "" (map (λ (b) (string-append " " (binder-mm0 b))) args)))

		(define (uses? e p) (and (pair? e) (or (p (car e)) (any (λ (x) (uses? x p)) (cdr e)))))

		(define (decl-mm0* d)
			(case (decl-kind d)
				((sort) (string-append (join " " (map text (append (caddr d) (list 'sort (decl-name d))))) ";\n"))
				((term) (string-append "term " (text (decl-name d)) (binders-mm0 (caddr d)) ": " (join " " (map text (cons (car (cadddr d)) (cadr (cadddr d))))) ";\n"))
				((def)
					(string-append "def " (text (decl-name d)) (binders-mm0 (caddr d))
						(join "" (map (λ (x) (string-append " (." (text (car x)) ": " (text (cadr x)) ")")) (list-ref d 4)))
						": " (join " " (map text (cons (car (cadddr d)) (cadr (cadddr d)))))
						(if (list-ref d 5) (string-append " = " (formula (list-ref d 5))) "") ";\n"))
				((axiom)
					(string-append "axiom " (text (decl-name d)) (binders-mm0 (caddr d)) ": "
						(join " > " (map formula (append (map cadr (cadddr d)) (list (list-ref d 4))))) ";\n"))
				((theorem)
					(string-append "theorem " (text (decl-name d)) (binders-mm0 (caddr d))
						(join "" (map (λ (h) (string-append " (" (text (car h)) ": " (formula (cadr h)) ")")) (cadddr d)))
						": " (formula (list-ref d 4)) ";\n"))
				(else "")))

		# the MM0 statement of a public declaration, with no notation: terms are applied by name. A
		# def whose value uses a term local? says is local is given without its value
		(define (decl-mm0 d local?)
			(if (and (eq? (decl-kind d) 'def) (list-ref d 5) (uses? (list-ref d 5) local?))
				(decl-mm0* (append (take d 4) (list '() #f)))
				(decl-mm0* d)))

		# --Comparing with a .mm0

		# d as mm0-c compares it: names of binders, dummies and hypotheses replaced by their positions,
		# sort modifiers as a set; #false for what mm0-c does not compare
		(define (decl-shape d)
			(define (rename e sub) (if (symbol? e) (get sub e e) (cons (car e) (map (λ (x) (rename x sub)) (cdr e)))))
			(define (args-sub args)
				(let loop ((as args) (i 0) (sub empty))
					(if (null? as) sub (loop (cdr as) (+ i 1) (if (eq? (binder-name (car as)) '_) sub (put sub (binder-name (car as)) i))))))
			# a set: a .mm0 may list dependencies in any order, MMU lists them in binder order
			(define (deps xs sub)
				(let ((ys (map (λ (x) (get sub x x)) xs))) (if (all number? ys) (sort < ys) ys)))
			(define (args-shape args sub)
				(map (λ (b) (list (binder-kind b) (binder-sort b) (deps (binder-deps b) sub))) args))
			(case (decl-kind d)
				((sort) (list 'sort (decl-name d) (filter (λ (m) (memq m (caddr d))) sort-mods)))
				((term)
					(let ((sub (args-sub (caddr d))))
						(list 'term (decl-name d) (args-shape (caddr d) sub) (car (cadddr d)) (deps (cadr (cadddr d)) sub))))
				# dummies are numbered by their first occurrence in the value, as in an MMB
				((def)
					(lets ((sub (args-sub (caddr d)))
							(value (list-ref d 5))
							(dsub (let walk ((e value) (s sub) (i 0) (k (λ (s i) s)))
									(cond
										((not e) (k s i))
										((symbol? e)
											(let ((x (assq e (list-ref d 4))))
												(if (and x (not (get s e #f))) (k (put s e (list 'dummy i (cadr x))) (+ i 1)) (k s i))))
										(else
											(let args ((as (cdr e)) (s s) (i i))
												(if (null? as) (k s i) (walk (car as) s i (λ (s i) (args (cdr as) s i))))))))))
						(list 'def (decl-name d) (args-shape (caddr d) sub) (car (cadddr d)) (deps (cadr (cadddr d)) sub)
							(and value (rename value dsub)))))
				((axiom theorem)
					(let ((sub (args-sub (caddr d))))
						(list (decl-kind d) (decl-name d) (args-shape (caddr d) sub)
							(map (λ (h) (rename (cadr h) sub)) (cadddr d)) (rename (list-ref d 4) sub))))
				(else #f)))

		# the declarations mm0-c matches between an MMB and its .mm0, in order
		(define (logical? d) (memq (decl-kind d) '(sort term def axiom theorem)))

		# ours matches theirs, a declaration of a .mm0: a def the .mm0 gives no value is matched
		# without its value
		(define (shape-match? ours theirs)
			(let ((a (decl-shape ours)) (b (decl-shape theirs)))
				(or (equal? a b)
					(and (eq? (car a) 'def) (eq? (car b) 'def) (not (list-ref b 5))
						(equal? (take a 5) (take b 5))))))

		# public items against all logical declarations of a .mm0: #false, or a message
		(define (items-against-mm0 items decls)
			(let loop ((ours (map item-decl (filter (λ (x) (eq? (item-vis x) 'pub)) items))) (theirs (filter logical? decls)))
				(cond
					((and (null? ours) (null? theirs)) #f)
					((null? ours) (msg "the .mm0 declares " (decl-kind (car theirs)) " " (decl-name (car theirs)) ", which the MMU does not"))
					((null? theirs) (msg (decl-kind (car ours)) " " (decl-name (car ours)) " is not in the .mm0"))
					((shape-match? (car ours) (car theirs)) (loop (cdr ours) (cdr theirs)))
					(else (msg (decl-kind (car ours)) " " (decl-name (car ours)) " differs from the .mm0's "
						(decl-kind (car theirs)) " " (decl-name (car theirs)))))))))
