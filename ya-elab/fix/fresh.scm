# Edits of a proof source that name in it the dummies (core mm1)'s fresh makes, and drop fresh, from
# what (fix record) says of the runs of each call (fresh TERM):
#   - a call that makes no dummy is its TERM
#   - when each dummy is an argument left out of a lemma written in TERM, it is written there: LEMMA
#     becomes !! LEMMA aux1, or ! LEMMA _ aux1 for a regular argument
#   - any other call becomes (with-dummies (aux1 ...) TERM)
# Names and their order stay; comments and layout do too, but that the lines of a TERM that began its
# own line go 1 tab left when it stands alone.
# No edit is made of a call that
#   - no run reached
#   - made other dummies in 2 runs
# and why is said

(define-library (fix fresh)
	(import (owl toplevel) (fix cst) (only (core error) sexp-text) (only (core text) msg join))
	(export
		fresh-sites    # cst → (SITE ...), the evaluated fresh in order
		site-node      # SITE → the node of the call (fresh TERM), or of the name where it is a value
		site-owner     # cst SITE → (KIND NAME DIRECT), the theorem form or define it is in, or (#false "" #false); DIRECT: it is the value
		record-calls   # cst FILE → bytevector: fresh-at of (fix record) for fresh
		fix-sites)     # cst ((OFFSET DECL DUMMY ...) ...) → (values bytevector ((SITE . WHY) ...)), WHY #false if done
	(begin
		(define (atom? x) (eq? (node-kind x) 'atom))
		(define (text? c x s) (and (atom? x) (equal? (cst-text c x) s)))

		# the text of the symbol at the head of list x, else #false
		(define (head c x)
			(and (eq? (node-kind x) 'list) (pair? (node-children x)) (atom? (car (node-children x))) (cst-text c (car (node-children x)))))

		# A site is (CALL? NODE FORM ...), FORM the forms it is in, innermost first
		(define (site-call? s) (car s))
		(define (site-node s) (cadr s))
		(define (site-forms s) (cddr s))

		(define (fresh-sites c)
			(define (walk x depth forms out)
				(let ((kind (node-kind x)) (kids (node-children x)))
					(define (each kids) (fold (λ (out y) (walk y depth (cons x forms) out)) out kids))
					(cond
						((eq? kind 'quote) out)
						((eq? kind 'quasiquote) (walk (car kids) (+ depth 1) forms out))
						((memq kind '(unquote unquote-splicing)) (walk (car kids) (- depth 1) forms out))
						((> depth 0) (each kids))
						((atom? x) (if (text? c x "fresh") (cons (ilist #f x forms) out) out))
						((member (head c x) '("import" "export" "quote")) out)
						((equal? (head c x) "fresh")
							(fold (λ (out y) (walk y depth (cons x forms) out)) (cons (ilist #t x forms) out) (cdr kids)))
						((equal? (head c x) "define-library") (each (cddr kids)))
						(else (each kids)))))
			(sort (λ (a b) (< (node-start (site-node a)) (node-start (site-node b)))) (walk (cst-root c) 0 '() '())))

		(define (site-owner c s)
			(lets ((forms (site-forms s))
					(theorem (find (λ (x) (equal? (head c x) "theorem")) forms))
					(form (or theorem (last (filter (λ (x) (member (head c x) '("define" "define-values"))) forms) #f)))
					(kids (if form (node-children form) '())))
				(define (name x) (cst-text c (if (pair? (node-children x)) (car (node-children x)) x)))
				(cond
					((not form) (list #f "" #f))
					(theorem
						(list 'theorem (name (list-ref kids (if (member (cst-text c (caddr kids)) '("pub" "local")) 3 2)))
							(eq? (car forms) theorem)))
					(else (list 'define (name (cadr kids)) (eq? (car forms) form))))))

		(define (record-calls c file)
			(define (mm1? x) (or (equal? (cst-text c x) "(core mm1)") (any mm1? (node-children x))))
			# the import set with (core mm1)
			(define (find-import x)
				(if (equal? (head c x) "import") (find mm1? (cdr (node-children x))) (any find-import (node-children x))))
			(lets ((sites (fresh-sites c)) (from (and (pair? sites) (find-import (cst-root c)))))
				(cond
					((null? sites) (cst-bytes c))
					((not from) (error "fresh without an import of (core mm1) in" file))
					(else
						(splice (cst-bytes c)
							(cons
								(list (node-end from) (node-end from) " (fix record)")
								(map
									(λ (s)
										(let ((x (if (site-call? s) (car (node-children (site-node s))) (site-node s))))
											(list (node-start x) (node-end x) (msg "(fresh-at " (sexp-text file) " " (node-start (site-node s)) ")"))))
									sites)))))))

		# --The term as written. An item is (CODE? . NODE): data, or code that makes it, 'x, `x or (list x ...)

		(define (item-node i) (cdr i))

		# item i as data when it is quoted, what an unquote has as code
		(define (opened i)
			(let ((kind (node-kind (item-node i))) (inner (λ (code?) (cons code? (car (node-children (item-node i)))))))
				(cond
					((and (car i) (memq kind '(quote quasiquote))) (inner #f))
					((and (not (car i)) (eq? kind 'unquote)) (opened (inner #t)))
					(else i))))

		(define (item-symbol c i)
			(let ((i (opened i))) (and (not (car i)) (atom? (item-node i)) (cst-text c (item-node i)))))

		(define (take-while* ok? xs) (if (and (pair? xs) (ok? (car xs))) (cons (car xs) (take-while* ok? (cdr xs))) '()))

		# the items of a list as far as they are known, else #false
		(define (item-elements c i)
			(let* ((i (opened i)) (x (item-node i)) (kids (node-children x)))
				(cond
					((not (eq? (node-kind x) 'list)) #f)
					((not (car i)) (map (λ (y) (cons #f y)) (take-while* (λ (y) (not (eq? (node-kind y) 'unquote-splicing))) kids)))
					((equal? (head c x) "list") (map (λ (y) (cons #t y)) (cdr kids)))
					(else #f))))

		# A part of the term, as refine reads it, is an item or (@ SPLICES? ITEM ...), what follows an @
		(define (part-items c p) (if (eq? (car p) '@) (cddr p) (item-elements c p)))

		(define (splices? p)
			(if (eq? (car p) '@)
				(cadr p)
				(let ((i (opened p)))
					(and (not (car i)) (any (λ (y) (eq? (node-kind y) 'unquote-splicing)) (node-children (item-node i)))))))

		(define (parts c p)
			(let loop ((is (or (part-items c p) '())))
				(cond
					((null? is) '())
					((and (equal? (item-symbol c (car is)) "@") (pair? (cdr is))) (list (ilist '@ (splices? p) (cdr is))))
					(else (cons (car is) (loop (cdr is)))))))

		(define (part-at c p path)
			(if (null? path)
				p
				(let ((ps (parts c p))) (and (< (car path) (length ps)) (part-at c (list-ref ps (car path)) (cdr path))))))

		# --Places. A use of (fix record) is (THEOREM INDEX BINDERS PATH OWN SAID TERM)
		(define (use-key u) (list (car u) (cadddr u)))
		(define (use-index u) (cadr u))
		(define (use-binders u) (string->list (symbol->string (caddr u))))
		(define (use-own? u) (list-ref u 4))
		(define (use-term u) (list-ref u 6))

		# 2 terms with _ in them as 1, or #false
		(define (merge a b)
			(cond
				((eq? a '_) b)
				((or (eq? b '_) (equal? a b)) a)
				((and (pair? a) (pair? b) (= (length a) (length b)))
					(let ((xs (zip merge a b))) (and (all (λ (x) x) xs) xs)))
				(else #f)))

		(define (drop-blank xs) (if (and (pair? xs) (eq? (car xs) '_)) (drop-blank (cdr xs)) xs))

		# the arguments of binders with the terms of uses, up to the last when last?, else all; #false
		# when they disagree. After !, or when a regular one has a term, of all binders, else of the bound
		# ones: (BANG ARG ...)
		(define (arguments bang binders uses last?)
			(lets ((bound? (λ (i) (eq? (list-ref binders i) #\b)))
					(is (iota 0 1 (length binders)))
					(only-bound (and (not (equal? bang "!")) (all (λ (u) (bound? (use-index u))) uses)))
					(args (map (λ (i) (fold (λ (t u) (and t (if (= (use-index u) i) (merge t (use-term u)) t))) '_ uses))
							(if only-bound (filter bound? is) is))))
				(and (all (λ (x) x) args)
					(cons (if only-bound "!!" "!")
						(if last? (reverse (drop-blank (reverse args))) args)))))

		# the edits that write args after the lemma of a ! or !! that ends at end, before or into rest, its
		# parts there; slots says which of them rest has its own part for. #false when it has another one
		(define (fill-in c args slots rest end text)
			(define (insert end new edits) (if (equal? new "") edits (cons (list end end new) edits)))
			(let loop ((args args) (slots slots) (rest rest) (end end) (new "") (edits '()))
				(cond
					((null? args) (insert end new edits))
					((or (null? rest) (not (car slots)))
						(loop (cdr args) (cdr slots) rest end (string-append new " " (text (car args))) edits))
					((eq? (car (car rest)) '@) #f)
					(else
						(let ((x (item-node (car rest))) (edits (insert end new edits)))
							(cond
								((eq? (car args) '_) (loop (cdr args) (cdr slots) (cdr rest) (node-end x) "" edits))
								((equal? (item-symbol c (car rest)) "_")
									(loop (cdr args) (cdr slots) (cdr rest) (node-end x) ""
										(cons (list (node-start x) (node-end x) (text (car args))) edits)))
								(else #f)))))))

		# the edits that give the application p the terms of uses, all of it, or #false
		(define (name-at c p uses)
			(lets ((alone (and (not (eq? (car p) '@)) (item-symbol c p)))
					(items (if alone (list p) (or (part-items c p) '())))
					(ps (if alone (list p) (parts c p)))
					(h (and (pair? items) (item-symbol c (car items))))
					(bang (and (member h '("!" "!!")) h))
					(lemma (if bang (and (pair? (cdr items)) (cadr items)) (and (pair? items) (car items))))
					(rest (if bang (if (pair? ps) (drop ps 2) '()) (if (pair? ps) (cdr ps) '())))
					(text (λ (code? t) (string-append (if code? "'" "") (if (symbol? t) (symbol->string t) (sexp-text t)))))
					(texts (λ (code? ts) (fold (λ (s t) (string-append s " " (text code? t))) "" ts))))
				(cond
					((not (and lemma (equal? (item-symbol c lemma) (symbol->string (car (car uses)))))) #f)
					((and (not alone) (splices? p)) #f)
					(bang
						(lets ((binders (use-binders (car uses))) (code? (car lemma)) (args (arguments bang binders uses #t))
								(same (and args (equal? (car args) bang)))
								# a !! becomes ! for a regular argument
								(args (if (or same (null? rest)) args (arguments "!" binders uses #f)))
								(slots (map (λ (b) (or same (eq? b #\b))) binders))
								(edits (and args (fill-in c (cdr args) slots rest (node-end (item-node lemma)) (λ (t) (text code? t)))))
								(x (item-node (car items))))
							(and edits
								(if same edits (cons (list (node-start x) (node-end x) (text (car (car items)) '!)) edits)))))
					(else
						(lets ((args (arguments bang (use-binders (car uses)) uses (null? rest))) (x (item-node lemma)) (code? (car lemma)))
							(and args
								(if alone
									(list
										(list (node-start x) (node-end x)
											(string-append (if code? "'" "") "(" (car args) " " (item-symbol c lemma) (texts #f (cdr args)) ")")))
									(list
										(list (node-start x) (node-start x) (string-append (if code? "'" "") (car args) " "))
										(list (node-end x) (node-end x) (texts code? (cdr args)))))))))))

		(define (edits-size edits) (fold (λ (n e) (+ n (string-length (caddr e)))) 0 edits))

		# of uses of 1 application, the first that names each dummy
		(define (once us)
			(define (names t) (cond ((pair? t) (foldr append '() (map names (cdr t)))) ((eq? t '_) '()) (else (list t))))
			(let loop ((us us) (seen '()))
				(cond
					((null? us) '())
					((all (λ (x) (memq x seen)) (names (use-term (car us)))) (loop (cdr us) seen))
					(else (cons (car us) (loop (cdr us) (append (names (use-term (car us))) seen)))))))

		# the edits that name dummies in item as arguments, or #false. The application that names dummies
		# with the shortest text for each is taken first, then the next for what is left
		(define (name-all c item dummies)
			(define (candidates left)
				(let ((uses (foldr append '() (map (λ (d) (filter (λ (u) (and (use-own? u) (symbol? (use-term u)))) (cdddr d))) left))))
					(foldr
						(λ (key out)
							(lets ((us (filter (λ (u) (equal? (use-key u) key)) uses)) (p (part-at c item (cadr key))))
								# all of them, else 1 by 1
								(append
									(filter (λ (x) x)
										(map (λ (us) (let ((es (and p (name-at c p us)))) (and es (cons us es)))) (cons (once us) (map (λ (u) (list u)) us))))
									out)))
						'()
						(fold (λ (ks u) (if (member (use-key u) ks) ks (append ks (list (use-key u))))) '() uses))))
			(define (named us) (filter (λ (d) (any (λ (u) (memq u us)) (cdddr d))) dummies))
			(let loop ((left dummies) (taken '()) (edits '()))
				(if (null? left)
					edits
					(lets ((found (filter (λ (x) (not (member (use-key (car (car x))) taken))) (candidates left)))
							(cost (λ (x) (/ (edits-size (cdr x)) (length (named (car x))))))
							(best (fold (λ (b x) (if (or (not b) (< (cost x) (cost b))) x b)) #f found)))
						(and best
							(let ((done (named (car best))))
								(loop (filter (λ (d) (not (memq d done))) left) (cons (use-key (car (car best))) taken) (append (cdr best) edits))))))))

		# --Without fresh

		(define (trivia c start end)
			(filter (λ (t) (and (<= start (token-start t)) (<= (token-end t) end))) (cst-tokens c)))

		(define (newline-in c start end)
			(let loop ((i (- end 1))) (cond ((< i start) #f) ((eq? (bytevector-u8-ref (cst-bytes c) i) 10) i) (else (loop (- i 1))))))

		# 1 tab off each line node x has after its first
		(define (shift-left c x)
			(foldr
				(λ (t out)
					(let ((n (and (eq? (token-kind t) 'space) (newline-in c (token-start t) (token-end t)))))
						(if (and n (< (+ n 1) (token-end t)) (eq? (bytevector-u8-ref (cst-bytes c) (+ n 1)) 9))
							(cons (list (+ n 1) (+ n 2) "") out)
							out)))
				'() (trivia c (node-start x) (node-end x))))

		# the edits that leave x of list form, or #false when there is a comment next to it
		(define (only c form x)
			(lets ((first (car (node-children form))) (last (last (node-children form) #f)) (before (trivia c (node-end first) (node-start x))))
				(and (all (λ (t) (not (memq (token-kind t) '(comment block-comment)))) (append before (trivia c (node-end x) (node-end form))))
					(append
						(list (list (node-start form) (node-start x) "") (list (node-end x) (node-end form) ""))
						(if (newline-in c (node-end first) (node-start x)) (shift-left c x) '())))))

		# the tac-bind form of site s in (mm1-proof (tac-bind M (lambda (X) (fresh X)))), or #false:
		# mm1-proof refines what M gives
		(define (bound-value c s)
			(lets ((forms (site-forms s)) (x (cadr (node-children (site-node s)))))
				(and (> (length forms) 2) (atom? x)
					(equal? (head c (car forms)) "lambda") (equal? (head c (cadr forms)) "tac-bind") (equal? (head c (caddr forms)) "mm1-proof")
					(= (length (node-children (car forms))) 3) (= (length (node-children (cadr forms))) 3)
					(equal? (map (λ (y) (cst-text c y)) (node-children (cadr (node-children (car forms))))) (list (cst-text c x)))
					(cadr forms))))

		# the edits that take fresh off its term: the theorem form and mm1-proof refine it, any other
		# place has refine
		(define (drop-fresh c s)
			(lets ((call (site-node s)) (kids (node-children call)) (owner (site-owner c s)) (bind (bound-value c s)))
				(or (and (eq? (car owner) 'theorem) (caddr owner) (only c call (cadr kids)))
					(and bind (only c bind (cadr (node-children bind))))
					(list (list (node-start (car kids)) (node-end (car kids)) "refine")))))

		(define (name-left c s names)
			(let ((name (car (node-children (site-node s))))) (list (list (node-start name) (node-end name) (msg "with-dummies " (sexp-text names))))))

		# the edits of site s from the dummies of each of its runs, or why there are none
		(define (fix-site c s runs)
			(cond
				((null? runs) "no run reached it")
				((not (site-call? s)) "not a call")
				((not (= (length (node-children (site-node s))) 2)) "not a call with 1 term")
				(else
					(lets ((item (cons #t (cadr (node-children (site-node s)))))
							(each (map (λ (ds) (and (all (λ (d) (eq? (caddr d) 'arg)) ds) (name-all c item ds))) runs))
							(names (map (λ (ds) (map car ds)) runs)))
						(cond
							((and (car each) (all (λ (es) (equal? es (car each))) each)) (append (drop-fresh c s) (car each)))
							((all (λ (ns) (equal? ns (car names))) names) (name-left c s (car names)))
							(else
								(msg "its runs differ: "
									(join ", " (map sexp-text (fold (λ (out ns) (if (member ns out) out (append out (list ns)))) '() names))))))))))

		(define (fix-sites c records)
			(let loop ((ss (fresh-sites c)) (edits '()) (said '()))
				(if (null? ss)
					(values (splice (cst-bytes c) edits) (reverse said))
					(lets ((s (car ss))
							(runs (map cddr (filter (λ (r) (= (car r) (node-start (site-node s)))) records)))
							(r (fix-site c s runs)))
						(if (string? r)
							(loop (cdr ss) edits (cons (cons s r) said))
							(loop (cdr ss) (append r edits) (cons (cons s #f) said)))))))))
