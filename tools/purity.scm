(import (tools driver) (only (owl parse) first-match) (only (owl sexp) sexp-parser))

;; Driver procedures (docs/spec/ya-lisp.yamd L4.2): only the body of the top-level `main` calls them
(define driver-procedures
	'(read-file-string write-file-string print print-error command-line exit))

;; Removed names (L3) that a program reaches without an import. Every name ending in `!` is removed too
(define removed-names
	'(call/cc call-with-current-continuation dynamic-wind call/cc2 call/cc3 lets/cc
		raise raise-continuable with-exception-handler guard error-object? error-object-message
		error-object-irritants file-error? read-error? try try-thunk
		eval environment *toplevel*
		make-parameter parameterize
		delay delay-force force make-promise promise?
		;; (owl syscall), except error
		syscall interact accept-mail wait-mail next-mail check-mail exit-owl release-thread catch-thread
		set-signal-action single-thread? kill link mail return-mails fork-named exit-thread
		poll-mail-from start-profiling stop-profiling running-threads library-exit thread thunk->thread
		;; (owl io), except print, a driver procedure
		open-output-file open-input-file open-append-file open-socket open-tcp-socket open-udp-socket
		open-connection file-size port->fd fd->port port? close-port start-io-threads wait-write
		when-readable readable? writeable? blocks->port closing-blocks->port tcp-client tcp-clients
		tcp-send udp-packets udp-client-socket wait-udp-packet check-udp-packet send-udp-packet
		file->list list->file file->byte-stream port->meta-byte-stream port->byte-stream
		port->tail-byte-stream byte-stream->port byte-stream->block-stream port->block-stream
		block-stream->port copy-port copy-file display-to print-to print* print*-to write writer-to
		write-to write-bytes write-bytevector read-bytevector try-get-block try-write-block
		byte-stream->lines lines system-print system-println system-stderr fasl-save fasl-load
		start-muxer sleep popen
		;; (owl port), (owl os), (owl time), (scheme write), the ports of (scheme base)
		stdin stdout stderr stdio-port? unix? windows? system time time-ms time-ns
		display write-shared write-simple
		binary-port? call-with-port char-ready? close-input-port close-output-port current-error-port
		current-input-port current-output-port flush-output-port get-output-bytevector
		get-output-string input-port-open? input-port? newline open-input-bytevector open-input-string
		open-output-bytevector open-output-string output-port-open? output-port? peek-char peek-u8
		read-char read-line read-string read-u8 textual-port? u8-ready? write-char write-string write-u8
		;; the toplevel's read, read-ll and suspend; date reads the clock; define* prints
		read read-ll suspend date define*
		_define-macro
		sys sys-prim run set-ticker next-thread wait halt mkt raw set-memory-limit
		include include-ci))

(define removed-libraries
	'((scheme file) (scheme read) (scheme write) (scheme time) (scheme process-context)
		(scheme eval) (scheme repl) (scheme load)
		(owl io) (owl port) (owl sys) (owl os) (owl time) (owl readline) (owl terminal)
		(owl thread) (owl syscall) (owl variable) (owl eval) (owl repl)))

(define (removed? sym)
	(or (memq sym removed-names)
		(let ((cs (string->list (symbol->string sym))))
			(and (pair? cs) (eq? (car (reverse cs)) #\!)))))

;; Owl's reader keeps no positions, so forms are read again: a symbol as #(symbol line), any
;; other atom as #false, #( ... ) as a list headed by vector-tag
(define (mark sym line) (vector sym line))
(define (name x) (and (vector? x) (vector-ref x 0)))
(define (head x) (and (pair? x) (name (car x))))
(define vector-tag (list 'vector))
(define fail (list 'fail))

(define (starts? bs prefix)
	(or (null? prefix)
		(and (pair? bs) (eq? (car bs) (car prefix)) (starts? (cdr bs) (cdr prefix)))))

(define (count-lines from to line)
	(if (or (eq? from to) (null? from))
		line
		(count-lines (cdr from) to (if (eq? (car from) 10) (+ line 1) line))))

(define (skip-until bs stop)
	(if (or (null? bs) (memq (car bs) stop)) bs (skip-until (cdr bs) stop)))

;; Tail after the #| ... |# whose body starts at bs, or #false when it is not closed
(define (block-end bs depth)
	(cond
		((null? bs) #f)
		((starts? bs '(124 35)) (if (= depth 1) (cddr bs) (block-end (cddr bs) (- depth 1))))
		((starts? bs '(35 124)) (block-end (cddr bs) (+ depth 1)))
		(else (block-end (cdr bs) depth))))

;; White space and comments as owl/sexp.scm reads them; an unclosed comment is left to the reader
(define (layout bs)
	(cond
		((null? bs) bs)
		((memq (car bs) '(9 10 11 12 13 32)) (layout (cdr bs)))
		((eq? (car bs) 59)
			(let ((end (skip-until bs '(10))))
				(if (null? end) bs (layout (cdr end)))))
		((or (equal? bs '(35)) (starts? bs '(35 32)) (starts? bs '(35 10)) (starts? bs '(35 13)))
			(layout (skip-until (cdr bs) '(10 13))))
		((starts? bs '(35 124))
			(let ((end (block-end (cddr bs) 1)))
				(if end (layout end) bs)))
		(else bs)))

;; Reads 1 datum of a form Owl has read already: datum, rest, line after it
(define (located bs line)
	(define (datum bs line)
		(let* ((p (layout bs)) (line (count-lines bs p line)))
			(cond
				((starts? p '(40)) (elements (cdr p) line '()))
				((starts? p '(35 40)) (elements (cddr p) line (list vector-tag)))
				((starts? p '(44 64)) (quoted 'unquote-splicing (cddr p) line))
				((assq (car p) '((39 . quote) (96 . quasiquote) (44 . unquote)))
					=> (lambda (q) (quoted (cdr q) (cdr p) line)))
				(else
					(lets ((v r n (first-match sexp-parser p fail)) (rest (list-tail p n)))
						(values (and (symbol? v) (mark v line)) rest (count-lines p rest line)))))))
	(define (quoted sym bs line)
		(lets ((x rest end (datum bs line)))
			(values (list (mark sym line) x) rest end)))
	;; Owl reads a lone `.` in a list as the dot, any other datum starting with `.` as an atom
	(define (dot? p)
		(and (eq? (car p) 46)
			(lets ((v r n (first-match sexp-parser p fail))) (eq? v fail))))
	(define (elements bs line rev)
		(let* ((p (layout bs)) (line (count-lines bs p line)))
			(cond
				((eq? (car p) 41) (values (reverse rev) (cdr p) line))
				((dot? p)
					(lets ((tail rest end (datum (cdr p) line)) (close (layout rest)))
						(values (append (reverse rev) tail) (cdr close) (count-lines rest close end))))
				(else
					(lets ((x rest end (datum p line)))
						(elements rest end (cons x rev)))))))
	(datum bs line))

;; An issue is (line form reason)
(define (issue x reason) (list (list (vector-ref x 1) (symbol->string (name x)) reason)))

;; An import set is a library name, or only, except, prefix or rename of an import set
(define (import-issues set)
	(define (names x)
		(cond
			((pair? x) (append (names (car x)) (names (cdr x))))
			((and (name x) (removed? (name x))) (issue x "removed from the pure core"))
			(else '())))
	(cond
		((and (memq (head set) '(only except prefix rename)) (pair? (cdr set)))
			(append (import-issues (cadr set)) (names (cddr set))))
		((and (list? set) (pair? set) (member (map name set) removed-libraries))
			=> (lambda (lib) (list (list (vector-ref (car set) 1) (str (car lib)) "removed library"))))
		(else '())))

;; Issues of the elements of xs. Quoted data is not code; inside quasiquote only what is unquoted is
(define (walk-all xs depth main?)
	(define (walk x depth)
		(let ((h (head x)) (s (name x)))
			(cond
				((pair? x)
					(cond
						((eq? (car x) vector-tag) (if (> depth 0) (all (cdr x) depth) '()))
						((eq? h 'quasiquote) (all (cdr x) (+ depth 1)))
						((and (> depth 0) (memq h '(unquote unquote-splicing))) (all (cdr x) (- depth 1)))
						((> depth 0) (all x depth))
						((eq? h 'quote) '())
						((eq? h 'define-syntax) (syntax-issues x))
						((eq? h 'import) (apply append (map import-issues (cdr x))))
						((and main? (memq h driver-procedures)) (all (cdr x) 0))
						(else (all x 0))))
				((or (not s) (> depth 0)) '())
				((memq s driver-procedures)
					(issue x
						(if main?
							"a driver procedure is only called directly"
							"a driver procedure is only called in the body of main")))
				((removed? s) (issue x "removed from the pure core"))
				(else '()))))
	(define (all xs depth)
		(if (pair? xs)
			(append (walk (car xs) depth) (all (cdr xs) depth))
			(walk xs depth)))
	(define (syntax-issues x)
		(let ((rules (and (list? x) (= (length x) 3) (caddr x))))
			(if (and (eq? (head rules) 'syntax-rules) (pair? (cdr rules)))
				(all (cddr rules) 0)
				(issue (car x) "define-syntax takes only syntax-rules"))))
	(all xs depth))

;; Names a top-level form defines, as marks
(define (definitions x)
	(let ((target (and (pair? x) (pair? (cdr x)) (cadr x))))
		(case (head x)
			((define define-syntax)
				(cond
					((name target) (list target))
					((and (pair? target) (name (car target))) (list (car target)))
					(else '())))
			((define-values)
				(let formals ((f target))
					(cond
						((pair? f) (append (formals (car f)) (formals (cdr f))))
						((name f) (list f))
						(else '()))))
			(else '()))))

(define (main-definition? x)
	(and (eq? (head x) 'define) (pair? (cdr x)) (pair? (cadr x)) (eq? (head (cadr x)) 'main)))

(define (top-level-issues x defined)
	(append
		(apply append
			(map (lambda (d) (if (memq (name d) defined) (issue d "defined twice") '()))
				(definitions x)))
		(if (main-definition? x)
			(append (walk-all (cdadr x) 0 #f) (walk-all (cddr x) 0 #t))
			(walk-all (list x) 0 #f))))

;; Issues in source order; reading stops at the first form Owl cannot read
(define (check bytes)
	(let loop ((bs bytes) (line 1) (defined '()) (rev '()))
		(let* ((p (layout bs)) (line (count-lines bs p line)))
			(if (null? p)
				(reverse rev)
				(lets ((v r n (first-match sexp-parser p fail)) (rest (list-tail p n)))
					(if (eq? v fail)
						(reverse (cons (list (count-lines p rest line) "reader" "cannot read this form") rev))
						(lets ((x unused-rest unused-line (located p line)))
							(loop rest (count-lines p rest line)
								(append (map name (definitions x)) defined)
								(append (reverse (top-level-issues x defined)) rev)))))))))

(define (main)
	(let ((paths (cddr (command-line))))
		(if (null? paths)
			(begin
				(print-error "usage: purity.scm FILE ...")
				(exit 1))
			(let loop ((paths paths) (status 0))
				(if (null? paths)
					(exit status)
					(let* ((path (car paths))
							(text (read-file-string path))
							(issues
								(if text
									(check (string->bytes text))
									'((1 "reader" "cannot read the file as UTF-8")))))
						(for-each
							(lambda (i)
								(print-error
									(string-append path ":" (number->string (car i)) ": " (cadr i) ": " (caddr i))))
							issues)
						(loop (cdr paths) (if (null? issues) status 1))))))))

(main)
