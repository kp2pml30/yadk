# MMB files: the objects of (out mmb) linked to a file, in order (mmb-link), or the items of an MMU
# file compiled and linked (mmb-chunks). A file gives its declarations indices, which the final
# bytes of an object's references are, its tables, and the index: the Name, VarN and HypN tables
# (mm0-c's error messages, audits by name), not mm0-rs's Delm, Nota and Lisp. No object depends on
# what is here

(define-library (out link)
	(import (owl toplevel) (mm0 env) (out mmu)
		(only (out mmb) mmb-compile item-proof-pair msg le cmd check-width end-byte stmt-sort proof-dummy unify-dummy proof-thm proof-thm-save))
	(export mmb-link mmb-link-spooled mmb-chunks object-of)
	(begin
		# --Bytes. A rope is (), a bytevector or (ROPE . ROPE), in order. Pack completed sections in
		# blocks, not byte lists

		(define (rope a b) (cond ((null? a) b) ((null? b) a) (else (cons a b))))

		# the bytevectors of r in order, before tail; ropes grow to the right, so the left spine is a loop
		(define (rope-chunks r tail)
			(cond
				((pair? r) (rope-chunks (car r) (rope-chunks (cdr r) tail)))
				((null? r) tail)
				(else (cons r tail))))

		(define (rope-length r) (fold (λ (n bv) (+ n (bytevector-length bv))) 0 (rope-chunks r '())))

		(define (rope-bytes r)
			(define (flush batch out)
				(cond ((null? batch) out) ((null? (cdr batch)) (cons (car batch) out))
					(else (cons (bytevector-concatenate (reverse batch)) out))))
			(let loop ((xs (rope-chunks r '())) (n 0) (batch '()) (out '()))
				(if (null? xs)
					(reverse (flush batch out))
					(let ((k (bytevector-length (car xs))))
						(cond ((= k 0) (loop (cdr xs) n batch out))
							((and (pair? batch) (> (+ n k) 65536)) (loop xs 0 '() (flush batch out)))
							(else (loop (cdr xs) (+ n k) (cons (car xs) batch) out)))))))

		(define (u32 n) (check-width n 32 'header) (le n 4))

		(define (u64 n) (check-width n 64 'index) (le n 8))

		(define (padding pos) (band (- 8 (band pos 7)) 7))

		(define (zeros k) (le 0 k))

		# a statement and its proof stream, a rope: data is the length of all of it
		(define (stmt-head c n)
			(cond
				((< (+ n 2) 256) (cmd c (+ n 2)))
				((< (+ n 3) 65536) (cmd c (+ n 3)))
				(else (check-width (+ n 5) 32 'statement-length) (cmd c (+ n 5)))))

		# the final bytes of blocks, refs a tuple of those of the references
		(define (fill blocks refs)
			(map (λ (block) (bytevector-concatenate (map (λ (x) (if (fixnum? x) (ref refs x) x)) block))) blocks))

		# --Linking. A state is (SORTS TERMS THMS BITS): for each kind (name → index . COUNT) of what is
		# placed, and a sort's modifiers. A placed declaration is (KIND ENTRY STMT NAMES): ENTRY the sort's
		# modifiers, or the table entry (NARGS SORT-BYTE DATA); STMT its statement and proof stream; NAMES
		# (NAME VARS [HYPS]); DATA and STMT ropes

		(define link-empty (list (cons empty 0) (cons empty 0) (cons empty 0) empty))

		(define (sort-index st name fail) (or (get (car (car st)) name #f) (fail (msg "not a sort: " name))))
		(define (term-index st name fail) (or (get (car (cadr st)) name #f) (fail (msg "not a term: " name))))
		(define (thm-index st name fail) (or (get (car (caddr st)) name #f) (fail (msg "not a theorem: " name))))

		# the final bytes of reference r
		(define (ref-bytes st r fail)
			(let ((op (car r)) (name (cdr r)))
				(cond
					((eq? op 'reg) (le (sort-index st name fail) 1))
					((eq? op 'bound) (le (+ (sort-index st name fail) #x80) 1))
					((memq op (list proof-dummy unify-dummy)) (cmd op (sort-index st name fail)))
					((memq op (list proof-thm proof-thm-save)) (cmd op (thm-index st name fail)))
					(else (cmd op (term-index st name fail))))))

		# terms and theorems share 1 namespace, sorts have their own
		(define (check-unused st name fail)
			(if (or (get (car (cadr st)) name #f) (get (car (caddr st)) name #f)) (fail "declaration name already used")))

		(define (next-index table name) (cons (put (car table) name (cdr table)) (+ (cdr table) 1)))

		(define (place-sort st x decls fail)
			(lets ((name (cadr x)) (bits (caddr x)) (old (get (cadddr st) name #f)))
				(cond
					((not old)
						(if (= (cdr (car st)) 128) (fail "more than 128 sorts"))
						(values (list (next-index (car st) name) (cadr st) (caddr st) (put (cadddr st) name bits))
							(cons (list 'sort bits (stmt-head stmt-sort 0) (list name)) decls)))
					((= old bits) (values st decls))
					(else (fail "sort redeclared")))))

		# a term or theorem, the fields of its object as the last arguments
		(define (place-decl st decls fail kind name refs nargs ret data op body . names)
			(check-unused st name fail)
			(lets ((refs (list->tuple (map (λ (r) (ref-bytes st r fail)) refs)))
					(body (fill body refs))
					(b (if ret (+ (sort-index st (car ret) fail) (if (cdr ret) #x80 0)) 0))
					(decl (list kind (list nargs b (fill data refs)) (cons (stmt-head op (rope-length body)) body) (cons name names))))
				(values
					(if (eq? kind 'term)
						(list (car st) (next-index (cadr st) name) (caddr st) (cadddr st))
						(list (car st) (cadr st) (next-index (caddr st) name) (cadddr st)))
					(cons decl decls))))

		# object x at the next index of its kind, what it refers to placed before: (values STATE DECLS),
		# its declaration put on decls unless it repeats a sort
		(define (place st x decls fail)
			(let ((fail (λ (m) (fail (msg (cadr x) ": " m)))))
				(if (eq? (car x) 'sort)
					(place-sort st x decls fail)
					(apply place-decl (ilist st decls fail x)))))

		# --The file

		(define (concat xss) (foldr append '() xss))

		(define (u64s xs out) (fold (λ (out x) (rope out (u64 x))) out xs))

		(define name-tag (string->utf8 "Name"))
		(define vars-tag (string->utf8 "VarN"))
		(define hyps-tag (string->utf8 "HypN"))

		# each name once from pos, NUL-terminated, onto the rope out: (values OUT name → position POS)
		(define (strings names pos out)
			(let loop ((ns names) (pos pos) (out out) (at empty))
				(cond
					((null? ns) (values out at pos))
					((get at (car ns) #f) (loop (cdr ns) pos out at))
					(else
						(let ((bs (string->utf8 (symbol->string (car ns)))))
							(loop (cdr ns) (+ pos (bytevector-length bs) 1) (rope (rope out bs) end-byte) (put at (car ns) pos)))))))

		# The index from pos, after the proof stream: the Name, VarN and HypN tables and their
		# strings. decls are (DECL . STATEMENT-POSITION): (values P-INDEX OUT)
		(define (index decls pos)
			(lets ((of (λ (kind) (filter (λ (x) (eq? (car (car x)) kind)) decls)))
					(names (λ (xs) (map (λ (x) (list-ref (car x) 3)) xs)))
					(all (append (of 'sort) (of 'term) (of 'thm)))
					(out at pos (strings (append (map car (names all)) (concat (concat (map cdr (names all))))) pos '()))
					(out (rope out (zeros (padding pos))))
					(pos (+ pos (padding pos)))
					# the str_lists: each term's and theorem's variables, then each theorem's hypotheses
					(lists (append (map cadr (names (of 'term))) (map cadr (names (of 'thm))) (map caddr (names (of 'thm)))))
					(out ptrs pos
						(let loop ((ls lists) (out out) (ptrs '()) (pos pos))
							(if (null? ls)
								(values out (reverse ptrs) pos)
								(loop (cdr ls) (u64s (map (λ (x) (get at x #f)) (car ls)) (rope out (u64 (length (car ls)))))
									(cons pos ptrs) (+ pos (* 8 (+ 1 (length (car ls)))))))))
					(p-names pos)
					(out (u64s (concat (map (λ (x) (list (cdr x) (get at (car (list-ref (car x) 3)) #f))) all)) out))
					(p-vars (+ p-names (* 16 (length all))))
					(nvars (+ (length (of 'term)) (length (of 'thm))))
					(out (u64s ptrs out))
					(p-hyps (+ p-vars (* 8 nvars)))
					(p-index (+ p-hyps (* 8 (length (of 'thm))))))
				(values p-index
					(fold (λ (out e) (rope (rope (rope out (car e)) (u32 0)) (u64 (cdr e))))
						(rope out (u64 3))
						(list (cons name-tag p-names) (cons vars-tag p-vars) (cons hyps-tag p-hyps))))))

		# the table entries from pos: (values (BYTEVECTOR ...) entries' data positions POS), each data
		# 8-aligned
		(define (table entries pos)
			(let loop ((es entries) (pos pos) (out '()) (ps '()))
				(if (null? es)
					(values (reverse out) (reverse ps) pos)
					(lets ((data (caddr (car es))) (k (padding pos)))
						(loop (cdr es) (+ pos k (rope-length data)) (cons data (cons (zeros k) out)) (cons (+ pos k) ps))))))

		(define (header nsorts nterms nthms p-terms p-thms p-proof p-index)
			(fold rope (rope (u32 #x42304d4d) (u32 (+ (<< nsorts 8) 1)))
				(list (u32 nterms) (u32 nthms) (u32 p-terms) (u32 p-thms) (u32 p-proof) (u32 0) (u64 p-index))))

		# a table entry: NARGS, the term's sort byte or 0, the data's position
		(define (entry-header nargs b p) (le (+ (<< p 32) (<< b 16) nargs) 8))

		(define (sort-flags sorts)
			(let loop ((ss sorts) (n 0) (word 0) (out '()))
				(cond ((= n 8) (loop ss 0 0 (rope out (le word 8))))
					((null? ss) (if (= n 0) out (rope out (le word n))))
					(else (loop (cdr ss) (+ n 1) (+ word (<< (cadr (car ss)) (* 8 n))) out)))))

		# new, decls with those place put on old: (values DECLS STREAM), the statement of that declaration
		# taken off as STREAM and its length left
		(define (cut new old)
			(if (eq? new old)
				(values new '())
				(lets ((d (car new)) (stmt (caddr d)))
					(values (cons (list (car d) (cadr d) (rope-length stmt) (cadddr d)) old) stmt))))

		# the file of decls, cut, around their statements: (values CHUNKS CHUNKS)
		(define (assemble decls strip? fail)
			(lets ((of (λ (kind) (filter (λ (x) (eq? (car x) kind)) decls)))
					(sorts (of 'sort)) (terms (of 'term)) (thms (of 'thm))
					(p-terms (+ 40 (length sorts) (padding (+ 40 (length sorts)))))
					(term-data term-ps pos (table (map cadr terms) (+ p-terms (* 8 (length terms)))))
					(p-thms (+ pos (padding pos)))
					(thm-data thm-ps p-proof (table (map cadr thms) (+ p-thms (* 8 (length thms)))))
					(_ (if (> p-proof #xffffffff) (fail "MMB tables exceed the 32-bit offset range")))
					(stmt-ps end (let loop ((ds decls) (pos p-proof) (ps '()))
							(if (null? ds)
								(values (reverse ps) pos)
								(loop (cdr ds) (+ pos (caddr (car ds))) (cons pos ps)))))
					(p-index tail (if strip? (values 0 (zeros 4)) (index (zip cons decls stmt-ps) (+ end 1))))
					(headers (λ (xs ps) (rope-bytes (fold rope '() (zip (λ (x p) (entry-header (car x) (cadr x) p)) (map cadr xs) ps))))))
				(values
					(append
						(rope-bytes
							(rope (rope (header (length sorts) (length terms) (length thms) p-terms p-thms p-proof p-index)
									(sort-flags sorts))
								(zeros (padding (+ 40 (length sorts))))))
						(headers terms term-ps)
						(rope-bytes (list term-data (zeros (padding pos))))
						(headers thms thm-ps)
						(rope-bytes thm-data))
					(rope-bytes (rope end-byte tail)))))

		# object x itself: (stored NAME READ) stands for one that READ gives, or #false when it is gone
		(define (object-of x fail)
			(if (eq? (car x) 'stored) (or ((caddr x)) (fail "its object is no longer in the result cache: run again to have it made")) x))

		(define spool-size 1048576)

		# objects in order, each after those it refers to, as an MMB, without the index when strip?: the
		# chunks before its statements and after them, (values CHUNKS CHUNKS OUT). The statements, in order,
		# go to (spool OUT CHUNKS) → OUT as they are linked, about spool-size at a time. fail takes a message
		# and the name of the object it is on, or #false
		(define (mmb-link-spooled objects strip? fail spool out)
			(let loop ((xs objects) (st link-empty) (decls '()) (stream '()) (n 0) (out out))
				(cond
					((or (>= n spool-size) (and (null? xs) (> n 0)))
						(loop xs st decls '() 0 (spool out (rope-bytes stream))))
					((null? xs)
						(lets ((head tail (assemble (reverse decls) strip? (λ (m) (fail m #f))))) (values head tail out)))
					(else
						(lets ((fail (λ (m) (fail m (cadr (car xs)))))
								(st new (place st (object-of (car xs) fail) decls fail))
								(decls stmt (cut new decls)))
							(loop (cdr xs) st decls (rope stream stmt) (+ n (rope-length stmt)) out))))))

		# the same in memory: (BYTEVECTOR ...)
		(define (mmb-link objects strip? fail)
			(lets ((head tail out (mmb-link-spooled objects strip? fail (λ (out chunks) (append (reverse chunks) out)) '())))
				(append head (reverse out) tail)))

		# the MMB of items read from MMU, compiled and linked 1 by 1, so the first error in the file is the
		# one reported: (values (BYTEVECTOR ...) atoms) or (values message atoms)
		(define (mmb-chunks items atoms strip?)
			(define r (call/cc
				(λ (k)
					(let loop ((xs items) (sorts empty) (terms empty) (thms empty) (st link-empty) (decls '()) (stream '()) (atoms atoms))
						(define (fail m) (k (cons m atoms)))
						(define (lookup kind name) (get (case kind ((sort) sorts) ((term) terms) (else thms)) name #f))
						(if (null? xs)
							(lets ((head tail (assemble (reverse decls) strip? fail))) (cons (append head (rope-bytes stream) tail) atoms))
							(lets ((x (car xs)) (d (item-decl x)) (name (decl-name d))
									(_ (if (not (eq? (item-kind x) 'sort)) (check-unused st name (λ (m) (fail (msg name ": " m))))))
									(pf atoms (item-proof-pair x atoms fail))
									(o info (mmb-compile lookup (λ (m) (k (cons m atoms))) d (item-vis x) pf))
									(st new (place st o decls fail))
									(decls stmt (cut new decls))
									(stream (rope stream stmt)))
								(case (car o)
									((sort) (loop (cdr xs) (put sorts name info) terms thms st decls stream atoms))
									((term) (loop (cdr xs) sorts (put terms name info) thms st decls stream atoms))
									(else (loop (cdr xs) sorts terms (put thms name info) st decls stream atoms)))))))))
			(values (car r) (cdr r)))))
