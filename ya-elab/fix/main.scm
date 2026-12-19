# `ya-prove fix`: writes what a build finds missing in the (proof ...) forms of a source, computed
# statements and certificates, and nothing else. The text of each theorem is edited and elaborated
# in memory, as the build would elaborate the source with it, until that asks for no other edit. An
# edit is taken back when its place has another statement then, or any item of the proof a new error
# or no proof any more

(define-library (fix main)
	(import (owl toplevel) (ya sys)
		(core error) (core text) (only (core context) ctx-get) (only (core tactic) state-get has-meta?) (only (core elab) run-decls) (only (core job) file-decls) (only (mm0 env) env-thm env-term) (only (mm0 lex) ident-rest?) (core main) (only (ya store) c-store)
		(fix cst) (fix form))
	(export fix-main)
	(begin
		# --Elaboration

		# what a run says of a proof form: (:fix ERRORS FACTS PROVED ENV), PROVED the names of the
		# steps proved, and 0 for the last item. A unit's is left as it is
		(define (watch s out)
			(let ((ctx (state-get s 'ctx)) (steps (map car (state-get s 'proofs))))
				(if (ctx-get ctx 'unit)
					out
					(list ':fix (if (error? out) (cons out (or (error-get out 'more) '())) '())
						(state-get s 'facts) (if (state-get s 'ended) (cons 0 steps) steps) (ctx-get ctx 'env)))))
		(define (seen-errors r) (list-ref r 1))
		(define (seen-facts r) (list-ref r 2))
		(define (seen-proved r) (list-ref r 3))
		(define (seen-env r) (list-ref r 4))

		# the declarations of a run that has items, an ff of theorem → proof items, for the program's own
		# theorems; with others? the rest is elaborated too, else only declared
		(define (decls-with decls items others?)
			(define assumed '(:frozen () assumed))
			(let loop ((ds decls) (depth 0) (out '()))
				(if (null? ds)
					(reverse out)
					(lets ((d (car ds)) (kind (car d)) (own (and (eq? depth 0) (eq? kind 'theorem) (get items (cadr d) #f)))
							(with (λ (proof) (append (take d 4) (list proof)))))
						(case kind
							((enter) (loop (cdr ds) (+ depth 1) (cons d out)))
							((leave) (loop (cdr ds) (- depth 1) (cons d out)))
							(else
								(loop (cdr ds) depth
									(cond
										(own (cons (with (cons (cons ':steps own) (cdr (list-ref d 4)))) out))
										(others? (cons d out))
										((eq? kind 'lisp) out)
										((eq? kind 'theorem) (cons (with (cons assumed (cdr (list-ref d 4)))) out))
										((eq? kind 'generate)
											(cons
												(with
													(λ (env param)
														(let ((r ((list-ref d 4) env param)))
															(if (list? r) (map (λ (x) (if (and (list? x) (= (length x) 3) (caddr x)) (list (car x) (cadr x) assumed) x)) r) r))))
												out))
										(else (cons d out))))))))))

		# the outcomes of a run
		(define (elaborated run decls)
			(lets ((outs pubs prof (run-decls (put run 'watch watch) c-store decls))) outs))

		(define (outcomes outs)
			(fold (λ (ff o) (if (and (not (error? o)) (pair? (cadr o)) (eq? (car (cadr o)) ':fix)) (put ff (car o) (cadr o)) ff)) empty outs))

		# the program's own theorems in steps: an ff of name → what (fix form) says a form of it is, or
		# #false for a name of 2 theorems
		(define (own-theorems decls)
			(let loop ((ds decls) (depth 0) (out empty))
				(if (null? ds)
					out
					(lets ((d (car ds)) (proof (and (eq? (car d) 'theorem) (list-ref d 4))))
						(loop (cdr ds) (+ depth (case (car d) ((enter) 1) ((leave) -1) (else 0)))
							(cond
								((not (and (= depth 0) proof)) out)
								((not (eq? (get out (cadr d) 'none) 'none)) (put out (cadr d) #f))
								((and (pair? (car proof)) (eq? (caar proof) ':steps))
									(put out (cadr d) (list (cadr d) (caddr d) (cadddr d) (cdr proof) (cdar proof))))
								(else (put out (cadr d) #f))))))))

		# xs in the order of (key X), a number, those with the same one as they are
		(define (in-order key xs)
			(map cddr (sort (λ (x y) (or (< (car x) (car y)) (and (= (car x) (car y)) (< (cadr x) (cadr y))))) (zip (λ (x n) (cons (key x) (cons n x))) xs (iota 0 1 (length xs))))))

		# --Theorems. A theorem is an ff:
		#   name start   its name and the offset of its form in the source
		#   old text     (fix form)'s form of it in the source, and with the edits so far
		#   bare         ((ID . PATH) ...) of the certificates left out to see what their tactics find
		#   dead         ((KEY . REASON) ...) of the edits that cannot be made
		#   unsure       as dead, of certificates about which a run without them says nothing
		#   hidden       ((ID . ERROR) ...) that only the runs without those of unsure have
		#   lifted       ((NAME . (ID . PATH)) ...) of the new steps, with the holes they are for
		#   log          (KEY WHAT) of the edits made, newest first
		#   trial        edits that the next run judges: (EDITS THEOREM RESULT) with those before them
		#   edited       whether an edit was made since dead was last empty
		#   single       whether to try edits 1 by 1, as some together were wrong
		#   result       what the last run says
		#   again        whether it needs another run
		# An ID is one of (fix form), a KEY is (KIND ID . PATH), KIND of statement, certificate, uncertify
		# and lift, and an edit is (KEY SPLICES WHAT SIZE FACT), FACT what it makes step ID or a new step
		# state, (NAME . STATEMENT), or #false

		(define (theorem-of start form)
			(list->ff
				(list (cons 'name (car (form-decl form))) (cons 'start start) (cons 'old form) (cons 'text form)
					(cons 'bare '()) (cons 'dead '()) (cons 'unsure '()) (cons 'hidden '()) (cons 'lifted '()) (cons 'log '())
					(cons 'trial #f) (cons 'edited #f) (cons 'single #f) (cons 'result #f) (cons 'again #t))))

		# those of own whose form in c is of unit, and the only one of the name. As unit can be defined more
		# than once, only a run of the edited source shows that the form is what makes it (verify)
		(define (own-forms c library unit own)
			(define ts
				(filter (λ (t) t)
					(map
						(λ (span)
							(lets ((form (read-form (bytevector-copy (cst-bytes c) (car span) (cdr span)))) (d (and form (get own (car (form-decl form)) #f))))
								(and d (eq? (form-unit form) unit) (equal? d (form-decl form)) (theorem-of (car span) form))))
						(theorem-forms c library))))
			(define counts (fold (λ (ff t) (put ff (get t 'name #f) (+ 1 (get ff (get t 'name #f) 0)))) empty ts))
			(filter (λ (t) (= (get counts (get t 'name #f) 0) 1)) ts))

		(define (position x xs)
			(let loop ((xs xs) (k 0)) (cond ((null? xs) #f) ((equal? (car xs) x) k) (else (loop (cdr xs) (+ k 1))))))

		# the part of form at path of the term of its item k, or #false
		(define (part-at form k path)
			(let ((term (item-term form (list-ref (form-items form) k) (< (+ k 1) (length (form-items form))))))
				(and term (term-at form term path))))

		(define (part-of form id path) (let ((k (position id (form-ids form)))) (and k (part-at form k path))))

		(define (form-text form) (cst-bytes (form-cst form)))

		# the items of t as the next run takes them: without the certificates of bare, and without the
		# holes for statements
		(define (run-items t)
			(lets ((form (get t 'text #f))
					(edits (foldr append '() (map (λ (p) (uncert-edit form (part-of form (car p) (cdr p)))) (get t 'bare #f))))
					(items (item-data (if (null? edits) form (read-form (splice (form-text form) edits))))))
				(let loop ((xs items))
					(cond
						((null? xs) '())
						((null? (cdr xs)) xs)
						((symbol? (unstated (car xs))) (cons (list (car (car xs)) (caddr (car xs))) (loop (cdr xs))))
						(else (cons (car xs) (loop (cdr xs))))))))

		# the part of path, which starts with a step's name, or of no path, that is in the step's term
		(define (term-path path) (cond ((not path) '()) ((and (pair? path) (symbol? (car path))) (cdr path)) (else path)))

		(define (error-path e) (term-path (error-get e 'path)))

		# ((ID . ERROR) ...) of result r of form
		(define (errors-of form r)
			(map (λ (e) (cons (list-ref (form-ids form) (error-get e 'item)) e)) (seen-errors r)))

		(define (item-errors form r id) (map cdr (filter (λ (x) (eq? (car x) id)) (errors-of form r))))

		(define (sign x) (list (car x) (error-kind (cdr x)) (error-path (cdr x))))

		(define (within? path p)
			(or (null? p) (and (pair? path) (equal? (car path) (car p)) (within? (cdr path) (cdr p)))))

		(define (owed? e) (eq? (error-kind e) 'uncertified))
		(define (goals? e) (eq? (error-kind e) 'goals))
		(define (proved? r id) (and (memv id (seen-proved r)) #t))

		# why edit key of t is not made, or #false
		(define (reason t key)
			(let ((x (or (assoc key (get t 'dead #f)) (assoc key (get t 'unsure #f))))) (and x (cdr x))))
		(define (bury t key why) (put t 'dead (cons (cons key why) (get t 'dead #f))))

		# xs without those whose (key X) one before has: a term can be used twice, as extra-args may do
		(define (unique key xs)
			(reverse (fold (λ (out x) (if (any (λ (y) (equal? (key y) (key x))) out) out (cons x out))) '() xs)))

		# --Edits

		# the edits that result r of t asks for: statements and certificates
		(define (missing t r)
			(define form (get t 'text #f))
			(define env (seen-env r))
			(define (of-item id x data)
				(define errors (item-errors form r id))
				(define (certificate e)
					(lets ((path (error-path e)) (part (part-of form id path)) (text (sexp-text (error-get e 'cert))) (edit (and part (cert-edit form part text))))
						(and edit (list (cons 'certificate (cons id path)) edit (string-append ":cert " text) (string-length text) #f))))
				# the certificate of bare's p when its tactic proves its goal without
				(define (uncertify p)
					(and (eq? (car p) id)
						(all (λ (e) (or (owed? e) (goals? e))) errors)
						(or (proved? r id) (any goals? errors))
						(not (any (λ (e) (and (owed? e) (within? (error-path e) (cdr p)))) errors))
						(list (cons 'uncertify p) (uncert-edit form (part-of form id (cdr p))) "a certificate that the tactic does not take" 0 #f)))
				(define (statement)
					(lets ((fact (and (symbol? id) (unstated data) (proved? r id) (assq id (seen-facts r))))
							(text (and fact (math-text env (cadr fact)))) (edit (and fact (statement-edit x text))))
						(and edit (list (cons 'statement (cons id '())) edit (formula-literal text) (string-length text) (cons id (cadr fact))))))
				(cons (statement) (append (map certificate (filter owed? errors)) (map uncertify (get t 'bare #f)))))
			(filter (λ (e) (and e (not (reason t (car e)))))
				(foldr append '()
					(zip (λ (id x) (if id (of-item id (car x) (cdr x)) '())) (form-ids form) (zip cons (form-items form) (item-data form))))))

		# the names in the text of form, also in its formulas and comments
		(define (names-in form)
			(define (name cs ff) (if (null? cs) ff (put ff (string->symbol (list->string (reverse cs))) #t)))
			(let loop ((bs (bytevector->list (form-text form))) (cs '()) (ff empty))
				(cond
					((null? bs) (name cs ff))
					((ident-rest? (car bs)) (loop (cdr bs) (cons (car bs) cs) ff))
					(else (loop (cdr bs) '() (name cs ff))))))

		# the steps for the holes that result r of t leaves in terms, when their statements are known
		(define (lifts t r)
			(define form (get t 'text #f))
			(define env (seen-env r))
			(define holes
				(foldr append '()
					(map
						(λ (x) (if (and (car x) (goals? (cdr x))) (zip (λ (h type) (list (car x) (cdr h) type)) (error-get (cdr x) 'holes) (error-get (cdr x) 'types)) '()))
						(errors-of form r))))
			(define (free n used)
				(let ((name (string->symbol (msg "h" n))))
					(if (or (get used name #f) (env-thm env name) (env-term env name)) (free (+ n 1) used) (values name (put used name #t)))))
			(let loop ((hs holes) (used (names-in form)) (out '()))
				(if (null? hs)
					(reverse out)
					(lets ((id (car (car hs))) (h (cadr (car hs))) (type (caddr (car hs))) (path (term-path (cadr (assq 'path h))))
							(key (cons 'lift (cons id path))) (part (part-of form id path)))
						(if (and part (pair? path) (hole? form part) (not (has-meta? type)) (not (reason t key))
								(all (λ (x) (assq x (seen-facts r))) (cadr (assq 'hyps h))))
							(lets ((name used (free 1 used)) (text (math-text env type)) (item (list-ref (form-items form) (position id (form-ids form)))))
								(loop (cdr hs) used
									(cons (list key (lift-edits form item part name text) (msg "the step (" name " " (formula-literal text) " ?) for a hole") (string-length text) (cons name type)) out)))
							(loop (cdr hs) used out))))))

		# t with edits made, for the next run to judge
		(define (try-edits t r edits)
			(lets ((edits (if (get t 'single #f) (list (car edits)) edits)) (keys (map car edits)) (form (get t 'text #f)))
				(pipe t
					(put 'text (read-form (splice (form-text form) (foldr append '() (map cadr edits)))))
					(put 'bare (filter (λ (p) (not (or (member (cons 'certificate p) keys) (member (cons 'uncertify p) keys)))) (get t 'bare #f)))
					(put 'lifted (append (map (λ (e) (cons (car (list-ref e 4)) (cdr (car e)))) (filter (λ (e) (eq? (caar e) 'lift)) edits)) (get t 'lifted #f)))
					(put 'trial (list edits t r))
					(put 'again #t))))

		# the name that item k of form has in a result
		(define (item-name form k)
			(let ((x (list-ref (item-data form) k)))
				(cond ((= (+ k 1) (length (form-ids form))) 0) ((pair? x) (car x)) (else #f))))

		(define (item-text id) (cond ((eqv? id 0) "the last item") (id id) (else "a step")))

		# why edits are wrong, as result r of t after them and old of before show, or #false
		(define (trial-fault t r edits before old)
			(define form (get t 'text #f))
			(define old-form (get before 'text #f))
			(define olds (map sign (errors-of old-form old)))
			(define old-failed (map (λ (e) (error-get e 'item)) (seen-errors old)))
			# the old items that were not proved and have no error: the core is silent about an item that
			# uses a failed step, and about a tactic that gave up when a step failed before
			(define silent
				(filter (λ (k) (not (or (memv k old-failed) (proved? old (item-name old-form k))))) (iota 0 1 (length (form-ids old-form)))))
			# the index before the edits of item k
			(define (old-index k)
				(- k (length (filter (λ (e) (and (eq? (caar e) 'lift) (< (position (car (list-ref e 4)) (form-ids form)) k))) edits))))
			(define lost (find (λ (name) (not (proved? r name))) (seen-proved old)))
			(define lifts (filter (λ (e) (eq? (caar e) 'lift)) edits))
			(define (expected? x)
				(or (member (sign x) olds) (memv (old-index (error-get (cdr x) 'item)) silent)
					(and (goals? (cdr x)) (any (λ (e) (or (eq? (car (list-ref e 4)) (car x)) (eqv? (cadar e) (car x)))) lifts))
					(and (owed? (cdr x)) (any (λ (e) (eqv? (cadar e) (car x))) lifts))))
			(let ((new (find (λ (x) (not (expected? x))) (errors-of form r))))
				(cond
					(new (msg "with it, " (item-text (car new)) " fails: " (error-get (cdr new) 'message)))
					(lost (msg "with it, " (item-text lost) " is proved no more"))
					((any (λ (e) (let ((fact (list-ref e 4))) (and fact (not (equal? (assq (car fact) (seen-facts r)) (list (car fact) (cdr fact))))))) edits)
						"its text is not read back as it")
					(else #f))))

		# t with the next edits that its result r asks for, if any
		(define (find-edits t r limit)
			(define form (get t 'text #f))
			(define bare (get t 'bare #f))
			(define errors (errors-of form r))
			(define (rerun t bare) (pipe t (put 'bare bare) (put 'again #t)))
			(define stale
				(unique (λ (p) p)
					(filter
						(λ (p) (and (car p) (not (reason t (cons 'certificate p))) (not (member p bare)) (let ((part (part-of form (car p) (cdr p)))) (and part (uncert-edit form part)))))
						(map (λ (x) (cons (car x) (error-path (cdr x)))) (filter (λ (x) (eq? (error-kind (cdr x)) 'stale)) errors)))))
			(define commented (filter (λ (p) (cert-comment? form (part-of form (car p) (cdr p)))) stale))
			# why p's tactic fails without its certificate, or #false
			(define (failure p)
				(let ((x (find (λ (x) (and (eqv? (car x) (car p)) (not (owed? (cdr x))) (not (goals? (cdr x))) (within? (error-path (cdr x)) (cdr p)))) errors)))
					(and x (error-get (cdr x) 'message))))
			# edits no longer than limit, the others buried
			(define (short t edits)
				(fold2
					(λ (t out e)
						(if (<= (list-ref e 3) limit)
							(values t (append out (list e)))
							(values
								(bury t (car e) (msg "the " (if (eq? (caar e) 'lift) 'statement (caar e)) " has " (list-ref e 3) " characters, and " limit " are the limit (--limit N): state a smaller step"))
								out)))
					t '() (unique car edits)))
			(cond
				((pair? commented) (find-edits (fold (λ (t p) (bury t (cons 'certificate p) "the one there has a comment in it")) t commented) r limit))
				((pair? stale) (rerun t (append stale bare)))
				((any failure bare)
					(lets ((failed (filter failure bare)))
						(rerun (fold (λ (t p) (bury t (cons 'certificate p) (string-append "without it, " (failure p)))) t failed)
							(filter (λ (p) (not (member p failed))) bare))))
				(else
					(lets ((t edits (short t (missing t r))))
						(cond
							((pair? edits) (try-edits t r edits))
							((pair? bare)
								(lets ((others (filter (λ (x) (and (assv (car x) bare) (not (owed? (cdr x))))) errors))
										(why (λ (p) (if (assv (car p) others) "its item has another error" "a step before it failed"))))
									(rerun
										(pipe t
											(put 'unsure (append (map (λ (p) (cons (cons 'certificate p) (or (reason t (cons 'certificate p)) (why p)))) bare) (get t 'unsure #f)))
											(put 'hidden (append others (get t 'hidden #f))))
										'())))
							(else
								(lets ((t edits (short t (lifts t r))))
									(cond
										((pair? edits) (try-edits t r edits))
										# what could not be written before the last edit may be now
										((get t 'edited #f)
											(find-edits (pipe t (put 'edited #f) (put 'single #f) (put 'dead '()) (put 'unsure '()) (put 'hidden '())) r limit))
										(else t)))))))))

		# t after a run with result r, or #false when the run ended before t
		(define (advance t r limit)
			(define t2 (pipe t (put 'trial #f) (put 'again #f)))
			(cond
				((not r) t2)
				((get t 'trial #f)
					=> (λ (trial)
						(lets ((edits (car trial)) (before (cadr trial)) (old (caddr trial)) (fault (trial-fault t r edits before old)))
							(cond
								((not fault)
									(find-edits
										(pipe t2 (put 'result r) (put 'unsure '()) (put 'hidden '()) (put 'edited #t) (put 'log (append (map (λ (e) (list (car e) (caddr e))) edits) (get t 'log #f))))
										r limit))
								((pair? (cdr edits)) (find-edits (put before 'single #t) old limit))
								(else (find-edits (bury before (car (car edits)) fault) old limit))))))
				(else (find-edits (put t2 'result r) r limit))))

		(define (items-of ts) (list->ff (map (λ (t) (cons (get t 'name #f) (run-items t))) ts)))

		# theorems ts, whose results are in ff found, run until no one has to
		(define (settle run decls ts found limit)
			(let ((ts (map (λ (t) (if (get t 'again #f) (advance t (get found (get t 'name #f) #f) limit) t)) ts)))
				(if (any (λ (t) (get t 'again #f)) ts)
					(settle run decls ts (outcomes (elaborated run (decls-with decls (items-of (filter (λ (t) (get t 'again #f)) ts)) #f))) limit)
					ts)))

		# --Reports

		# a procedure from an offset in bv to its line
		(define (line-finder bv)
			(define ends (list->vector (reverse (lets ((_ out (fold2 (λ (i out b) (values (+ i 1) (if (eq? b 10) (cons i out) out))) 0 '() (bytevector->list bv)))) out))))
			(λ (offset)
				(let loop ((from 0) (to (vector-length ends)))
					(if (= from to)
						(+ from 1)
						(let ((mid (quotient (+ from to) 2))) (if (< (vector-ref ends mid) offset) (loop (+ mid 1) to) (loop from mid)))))))

		# the offset in t's form, or with check? in its form in the source, of path in the term of its item
		# k, or with whole? and no path of the item. With check? a new step is at the hole it is for
		(define (place t check? k path whole?)
			(define ids (form-ids (get t 'text #f)))
			(define lifted (get t 'lifted #f))
			(define hole (and check? (assv (list-ref ids k) lifted)))
			(if hole
				(place t check? (position (cadr hole) ids) (cddr hole) #f)
				(lets ((form (get t (if check? 'old 'text) #f))
						(k (if check? (- k (length (filter (λ (id) (assv id lifted)) (take ids k)))) k))
						(x (or (and (not (and whole? (null? path))) (part-at form k path)) (list-ref (form-items form) k))))
					(node-start (first-node x)))))

		# what is left of t in its result: ((K PATH ERROR) ...)
		(define (left t)
			(define form (get t 'text #f))
			(define r (get t 'result #f))
			(define (unwritten e why) (if why (error-put e 'message (msg (error-get e 'message) "; not written: " why)) e))
			(define (explained x)
				(let ((e (cdr x)) (key (λ (kind path) (cons kind (cons (car x) path)))))
					(case (error-kind e)
						((uncertified stale)
							(unwritten e
								(or (reason t (key 'certificate (error-path e))) (reason t (key 'uncertify (error-path e)))
									"it is in no (by ...), a list without a dot, of a step that has its name alone")))
						((goals) (unwritten e (any (λ (h) (reason t (key 'lift (term-path (cadr (assq 'path (cdr h))))))) (error-get e 'holes))))
						(else e))))
			(define signs (map sign (errors-of form r)))
			(append
				(filter (λ (x) x)
					(zip
						(λ (k item)
							(lets ((id (car item)) (step (< (+ k 1) (length (form-ids form)))) (hole (and step (unstated (cdr item)))) (why (and hole (reason t (cons 'statement (cons id '()))))))
								(and (or why (symbol? hole))
									(list k '()
										(make-error 'syntax (if why (msg "the step's statement is not written: " why) "the step has a hole for its statement, which is not known")
											'path (list (car (cdr item))))))))
						(iota 0 1 (length (form-ids form))) (zip cons (form-ids form) (item-data form))))
				(append
					(map (λ (x) (list (position (car x) (form-ids form)) (error-path (cdr x)) (cdr x)))
						(filter (λ (x) (not (member (sign x) signs))) (get t 'hidden #f)))
					(map (λ (x) (list (error-get (cdr x) 'item) (error-path (cdr x)) (explained x))) (errors-of form r)))))

		# the errors of outcomes outs that are of no theorem of ts
		(define (other-errors outs ts)
			(define (unwritten e)
				(if (error-get e 'fixable)
					(error-put e 'message (msg (error-get e 'message) "; not written: the file has no (theorem F NAME ... (proof ...)) that alone makes it"))
					e))
			(foldr append '()
				(map
					(λ (o)
						(let ((e (if (error? o) o (cadr o))))
							(cond
								((error? e) (cons e (or (error-get e 'more) '())))
								((and (pair? e) (eq? (car e) ':fix) (not (any (λ (t) (eq? (get t 'name #f) (car o))) ts))) (map unwritten (seen-errors e)))
								(else '()))))
					outs)))

		# xs in the order of (key X), a number, those with the same one as they are
		(define (in-order key xs)
			(map cddr (sort (λ (x y) (or (< (car x) (car y)) (and (= (car x) (car y)) (< (cadr x) (cadr y))))) (zip (λ (x n) (cons (key x) (cons n x))) xs (iota 0 1 (length xs))))))

		(define (count-text n what) (msg n " " what (if (= n 1) "" "s")))

		# the lines about theorems ts and others, errors of the rest, and (values LINES EDITS ERRORS), the
		# numbers of both; shown is the text they are about, the source with check?
		(define (report run file ts others shown check?)
			(define line-of (line-finder shown))
			(define shown-text (or (bytes->string (bytevector->list shown)) ""))
			(define lines (form-lines shown-text))
			# the starts of ts in shown
			(define starts
				(lets ((shift out
							(fold2
								(λ (shift out t)
									(values (+ shift (if check? 0 (- (bytevector-length (form-text (get t 'text #f))) (bytevector-length (form-text (get t 'old #f))))))
										(put out (get t 'name #f) (+ shift (get t 'start #f)))))
								0 empty ts)))
					out))
			(define (offset t k path whole?) (+ (get starts (get t 'name #f) #f) (place t check? k path whole?)))
			(define reached (filter (λ (t) (get t 'result #f)) ts))
			(define edits
				(foldr append '()
					(map
						(λ (t)
							(map
								(λ (x)
									(lets ((kind (car (car x))) (id (cadr (car x))) (path (cddr (car x))) (at (offset t (position id (form-ids (get t 'text #f))) path (eq? kind 'statement)))
											(verb (if (eq? kind 'uncertify) (if check? "would remove " "removed ") (if check? "would write " "wrote "))))
										(cons at (msg file ":" (line-of at) ": " (get t 'name #f) " at " (show-path (if (symbol? id) (cons id path) path)) ": " verb (cadr x)))))
								(get t 'log #f)))
						reached)))
			(define errors
				(append
					(map (λ (e) (if (and (equal? (error-get e 'file) file) (error-get e 'decl)) (error-put e 'line (decl-line shown-text lines (error-get e 'decl))) e)) (placed run others))
					(foldr append '()
						(map
							(λ (t)
								(map (λ (x) (pipe (caddr x) (error-put 'file file) (error-put 'decl (get t 'name #f)) (error-put 'line (line-of (offset t (car x) (cadr x) #t))))) (left t)))
							reached))))
			# those of file first, then those of each unit as they come
			(define files (cons file (map (λ (e) (error-get e 'file)) errors)))
			(define sorted (in-order (λ (e) (position (error-get e 'file) files)) (in-order (λ (e) (or (error-get e 'line) 0)) errors)))
			(values (append (map cdr (in-order car edits)) (map error-line sorted)) (length edits) (length errors)))

		# prints those of names whose theorem in f is not what its form in bv, the source of f, says
		(define (verify sys f bv library unit names)
			(lets ((decls origin (file-decls f empty)) (ts (own-forms (read-cst bv) library unit (own-theorems decls))))
				(for-each (λ (n) (if (not (any (λ (t) (eq? (get t 'name #f) n)) ts)) (write-stdout sys (msg n " ")))) names)
				0))

		# f fixed as args, those of fix-main, say; → the exit status
		(define (fix sys f args)
			(lets ((fs (sys-fs sys)) (arg (λ (i) (vector-ref args i)))
					(file (arg 0)) (check? (equal? (arg 6) "check")) (limit (string->number (arg 7) 10)) (cache (if (equal? (arg 8) "") #f (arg 8)))
					(bv (read-file fs (arg 1)))
					# the source is the program, also when it is a unit
					(run (open-run sys (put f 'name #f) (put (list->ff '((store . c) (errors . line))) 'base (arg 3)) (arg 1) cache))
					(run (pipe run (put 'file file) (put 'quiet #t) (put 'watch watch)))
					(decls (ready-decls sys run))
					(skip (read (arg 9)))
					(ts (filter (λ (t) (not (memq (get t 'name #f) skip))) (own-forms (read-cst bv) (read (arg 4)) (read (arg 5)) (own-theorems decls))))
					(outs (elaborated run (decls-with decls (items-of ts) #t)))
					(ts (settle run decls ts (outcomes outs) limit))
					(changed (filter (λ (t) (pair? (get t 'log #f))) ts))
					(result
						(splice bv
							(map (λ (t) (list (get t 'start #f) (+ (get t 'start #f) (bytevector-length (form-text (get t 'old #f)))) (form-text (get t 'text #f)))) changed)))
					(lines edits errors (report run file ts (other-errors outs ts) (if check? bv result) check?)))
				(if (and (pair? changed) (not (and (write-file fs (arg 2) result) (write-file fs (string-append (arg 2) ".names") (string->bytes (msg* (map (λ (t) (msg (get t 'name #f) " ")) changed)))))))
					(begin (write-stderr sys (msg "cannot write " (arg 2) "\n")) 1)
					(begin
						(for-each (λ (x) (write-stdout sys (string-append x "\n"))) lines)
						(write-stdout sys (msg file ": " (count-text edits "edit") (if check? " to write, " ", ") (count-text errors "problem") " left\n"))
						(if (or (> errors 0) (and check? (> edits 0))) 3 0)))))

		# F, the file value of a source, fixed as the command line says, which ya-elab/fix/fix.sh makes:
		# FILE SOURCE NEW BASE LIBRARY UNIT write|check LIMIT CACHE LEFT; LEFT is a list of the theorems to
		# leave as they are. Writes NEW, the source with the edits, and NEW.names, the theorems edited,
		# when there are any; → the exit status, 0 when nothing is left and 3 when something is. Or, with
		# verify in place of write|check and the names in LEFT, verify
		(define (fix-main f)
			(λ (sys)
				(let ((args (cdr (command-line sys))))
					(if (equal? (list-ref args 6) "verify")
						(verify sys f (read-file (sys-fs sys) (cadr args)) (read (list-ref args 4)) (read (list-ref args 5)) (read (list-ref args 9)))
						(fix sys f (list->vector args))))))))
