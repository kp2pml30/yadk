# The proof forms in the text of a source, and the edits that (fix main) makes in them. A form is the
# text of 1 theorem, read on its own, so that its edits move no other

(define-library (fix form)
	(import (owl toplevel) (only (core text) msg) (only (core form) assert-text) (only (core error) sexp-text) (fix cst))
	(export
		theorem-forms                             # cst LIBRARY → ((START . END) ...)
		read-form form-cst form-items form-ids    # bytevector → form | #false
		form-decl                                 # form → (NAME VIS TEXT BINDERS ITEMS)
		form-unit                                 # form → the F of (theorem F ...)
		item-data unstated                        # the items of a form, as data
		item-term term-at first-node hole?
		cert-edit uncert-edit cert-comment? statement-edit lift-edits
		formula-literal)
	(begin
		(define (datum? c x d) (and (pair? x) (eq? (node-kind x) 'atom) (eq? (cst-datum c x) d)))

		# the nodes of the elements of node x when it is a list written as one, with no dot, else #false
		(define (parts x) (and (eq? (node-kind x) 'list) (node-children x)))

		# the spans of the theorems at the top of a program, LIBRARY #false, or in the body of a library
		(define (theorem-forms c library)
			(define (head? d) (λ (x) (let ((xs (parts x))) (and xs (pair? xs) (datum? c (car xs) d)))))
			(define top (node-children (cst-root c)))
			(define bodies
				(if library
					(foldr append '()
						(map
							(λ (x) (foldr append '() (map (λ (b) (cdr (parts b))) (filter (head? 'begin) (cddr (parts x))))))
							(filter (λ (x) (equal? (cst-datum c (cadr (parts x))) library)) (filter (λ (x) (> (length (parts x)) 1)) (filter (head? 'define-library) top)))))
					top))
			(map (λ (x) (cons (node-start x) (node-end x))) (filter (head? 'theorem) bodies)))

		# (CST DECL ITEMS IDS UNIT), ITEMS the nodes of the proof's and IDS their names: a step's, 0 for the last
		# item, and #false for what is no step and for steps that share a name
		(define (form-cst f) (car f))
		(define (form-decl f) (cadr f))
		(define (form-items f) (caddr f))
		(define (form-ids f) (cadddr f))
		(define (form-unit f) (list-ref f 4))

		(define (item-ids items)
			(define names (map (λ (x) (and (pair? x) (symbol? (car x)) (car x))) items))
			(define counts (fold (λ (ff x) (if x (put ff x (+ 1 (get ff x 0))) ff)) empty (if (null? names) '() (cdr (reverse names)))))
			(let loop ((names names) (out '()))
				(cond
					((null? names) '())
					((null? (cdr names)) (reverse (cons 0 out)))
					(else (loop (cdr names) (cons (and (eq? (get counts (car names) 0) 1) (car names)) out))))))

		# bv as the form (theorem F [VIS] NAME BINDERS STATEMENT (proof ITEM ...)), with 1 item or more
		(define (read-form bv)
			(lets ((c (read-cst bv)) (xs (and (cst? c) (= (length (node-children (cst-root c))) 1) (parts (car (node-children (cst-root c)))))))
				(and xs (memq (length xs) '(6 7)) (datum? c (car xs) 'theorem)
					(lets ((long (= (length xs) 7)) (vis (if long (cst-datum c (caddr xs)) 'local)) (proof (last xs #f)) (items (parts proof)))
						(and (memq vis '(pub local)) items (pair? items) (pair? (cdr items)) (datum? c (car items) 'proof)
							(lets ((ds (map (λ (x) (cst-datum c x)) (if long (cdddr xs) (cddr xs)))) (name (car ds)) (binders (cadr ds)) (stmt (caddr ds)))
								(list c (list name vis (assert-text "theorem" name binders stmt) binders (cdr (cadddr ds))) (cdr items)
									(item-ids (cdr (cadddr ds))) (cst-datum c (cadr xs)))))))))

		(define (item-data f) (list-ref (form-decl f) 4))

		# whether step item x, data, has no statement, and the hole it has for one, or #true
		(define (unstated x)
			(and (list? x) (pair? x) (symbol? (car x))
				(cond
					((= (length x) 2) (not (string? (cadr x))))
					((= (length x) 3) (and (memq (cadr x) '(_ ?)) (cadr x)))
					(else #f))))

		# --Parts of a term. A part is a node or (virtual . PARTS), what comes after an @

		(define (desugar c xs)
			(if (or (null? xs) (datum? c (car xs) 'by))
				xs
				(let loop ((xs xs) (out '()))
					(cond
						((null? xs) (reverse out))
						((and (datum? c (car xs) '@) (pair? (cdr xs))) (reverse (cons (cons 'virtual (desugar c (cdr xs))) out)))
						(else (loop (cdr xs) (cons (car xs) out)))))))

		(define (part-list c x)
			(if (eq? (car x) 'virtual)
				(cdr x)
				(let ((xs (parts x))) (and xs (desugar c xs)))))

		# the part of x at path, whose indices are those of errors, or #false
		(define (term-at f x path)
			(if (null? path)
				x
				(let ((xs (part-list (form-cst f) x)))
					(and xs (number? (car path)) (< (car path) (length xs))
						(term-at f (list-ref xs (car path)) (cdr path))))))

		(define (first-node x) (if (eq? (car x) 'virtual) (first-node (cadr x)) x))

		(define (hole? f x) (or (datum? (form-cst f) x '_) (datum? (form-cst f) x '?)))

		# the term of item x, a step or not
		(define (item-term f x step?)
			(if step? (let ((xs (parts x))) (and xs (pair? xs) (last xs #f))) x))

		# --Edits, as splice takes them

		# of part x, (by TACTIC ARG ... [:cert CERT]): (END MARK CERT), END where its arguments do, the
		# others nodes or #false. Or #false when x is no such part
		(define (by-parts c x)
			(let ((xs (part-list c x)))
				(and xs (> (length xs) 1) (datum? c (car xs) 'by)
					(lets ((n (length xs)) (cert (and (> n 3) (datum? c (list-ref xs (- n 2)) ':cert))))
						(list (node-end (list-ref xs (- n (if cert 3 1)))) (and cert (list-ref xs (- n 2))) (and cert (list-ref xs (- n 1))))))))

		# whether a comment is between offsets start and end
		(define (comment? f start end)
			(any (λ (t) (and (memq (token-kind t) '(comment block-comment)) (>= (token-start t) start) (<= (token-end t) end))) (cst-tokens (form-cst f))))

		# whether the certificate of x has a comment in it, which no edit keeps
		(define (cert-comment? f x)
			(lets ((by (by-parts (form-cst f) x)) (cert (and by (caddr by)))) (and cert (comment? f (node-start cert) (node-end cert)))))

		(define (cert-edit f x text)
			(let ((by (by-parts (form-cst f) x)))
				(cond
					((not by) #f)
					((caddr by) => (λ (cert) (list (list (node-start cert) (node-end cert) text))))
					(else (list (list (car by) (car by) (string-append " :cert " text)))))))

		# without the certificate, the comments around it kept
		(define (uncert-edit f x)
			(let ((by (by-parts (form-cst f) x)))
				(and by (caddr by)
					(lets ((end (car by)) (mark (cadr by)) (cert (caddr by)))
						(cond
							((comment? f (node-end mark) (node-start cert))
								(list (list (node-start mark) (node-end mark) "") (list (node-start cert) (node-end cert) "")))
							((comment? f end (node-start mark)) (list (list (node-start mark) (node-end cert) "")))
							(else (list (list end (node-end cert) ""))))))))

		# statement text as a formula of a source
		(define (formula-literal text)
			(if (memv #\" (string->list text)) (sexp-text text) (string-append "#\"" text "\"")))

		(define (statement-edit x text)
			(let ((xs (parts x)))
				(cond
					((not xs) #f)
					((= (length xs) 2) (let ((end (node-end (car xs)))) (list (list end end (string-append " " (formula-literal text))))))
					(else (list (list (node-start (cadr xs)) (node-end (cadr xs)) (formula-literal text)))))))

		# what is between the item before offset i and the one at i, when steps are written as that one is
		(define (separator bv i)
			(let loop ((j i))
				(let ((b (if (= j 0) 0 (bytevector-u8-ref bv (- j 1)))))
					(cond
						((memq b '(32 9)) (loop (- j 1)))
						((eq? b 10)
							(let ((from (if (and (> j 1) (eq? (bytevector-u8-ref bv (- j 2)) 13)) (- j 2) (- j 1))))
								(bytes->string (bytevector->list (bytevector-copy bv from i)))))
						(else " ")))))

		# hole part x of item proved by a new step, NAME of the statement text, before the item
		(define (lift-edits f item x name text)
			(let ((i (node-start item)))
				(list
					(list i i (msg "(" name " " (formula-literal text) " ?)" (separator (cst-bytes (form-cst f)) i)))
					(list (node-start x) (node-end x) (symbol->string name)))))))
