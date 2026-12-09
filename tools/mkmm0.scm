(import (tools driver))

;; Port of work/R2.3/mkmm0.py. The text is a list of code points; a cursor is a tail of it, and a
;; matcher returns the cursor after its word or #false

(define (matcher text)
	(define (after p word)
		(cond
			((null? word) p)
			((and (pair? p) (eq? (car p) (car word))) (after (cdr p) (cdr word)))
			(else #f)))
	(let ((word (string->list text)))
		(lambda (p) (after p word))))

(define doc (matcher "--|"))
(define comment (matcher "--"))
(define import-keyword (matcher "import"))
(define import-path (matcher "import \""))
(define def (matcher "def "))
(define pub (matcher "pub theorem "))
(define delimiter (matcher "delimiter"))
(define def-end (matcher "$;"))
(define pub-end (matcher "$ ="))
(define mm1-quote-semicolon (matcher ".mm1\";"))

(define (at? p c) (and (pair? p) (eq? (car p) c)))
(define (line-end p) (if (or (null? p) (at? p 10)) p (line-end (cdr p))))
(define (next-line p)
	(let ((q (line-end p)))
		(if (null? q) q (cdr q))))
(define (spaces p) (if (at? p 32) (spaces (cdr p)) p))

;; gap = (?: *(?:--[^\n]*)?\n)*: the start of the first line that is not blank or a comment
(define (after-gap p)
	(let* ((q (spaces p)) (r (if (comment q) (line-end q) q)))
		(if (at? r 10) (after-gap (cdr r)) p)))

(define (newlines-between p end)
	(let loop ((p p) (n 0))
		(if (eq? p end) n (loop (cdr p) (if (at? p 10) (+ n 1) n)))))

;; Python's \w: _ and what str.isalnum accepts. Owl has no Unicode categories, so this is exact up to
;; U+00FF and in General Punctuation (U+2000-U+206F, no word characters); any other code point
;; counts as a word character
(define (word-char? c)
	(cond
		((< c #x100)
			(or (<= 65 c 90) (<= 97 c 122) (<= 48 c 57) (eq? c 95)
				(memq c '(#xAA #xB2 #xB3 #xB5 #xB9 #xBA #xBC #xBD #xBE))
				(and (>= c #xC0) (not (memq c '(#xD7 #xF7))))))
		((<= #x2000 c #x206F) #f)
		(else #t)))

(define (import-word? p)
	(let ((q (import-keyword p)))
		(and q (not (and (pair? q) (word-char? (car q)))))))

;; Cursor after the "..." or $...$ literal opening at p, or #false where the regex fails:
;; "(?:\\.|[^"\\])*" and \$[^$]*\$
(define (literal-end p)
	(let ((close (car p)))
		(let loop ((p (cdr p)))
			(cond
				((null? p) #f)
				((eq? (car p) close) (cdr p))
				((and (eq? close 34) (eq? (car p) 92))
					(and (pair? (cdr p)) (not (at? (cdr p) 10)) (loop (cddr p))))
				(else (loop (cdr p)))))))

;; Line of the first --| comment followed by an import, scanning strings, formulas and comments
;; as tokens: "--|" can be literal text inside the first two
(define (ignored-import p)
	(let loop ((p p) (line 1))
		(cond
			((null? p) #f)
			((and (or (at? p 34) (at? p 36)) (literal-end p))
				=> (lambda (q) (loop q (+ line (newlines-between p q)))))
			((comment p)
				(let ((q (line-end p)))
					(if (and (doc p) (import-word? (spaces (after-gap q))))
						line
						(loop q line))))
			(else (loop (cdr p) (if (at? p 10) (+ line 1) line))))))

;; First cursor from p on where match holds; .*? under (?s)
(define (search p match)
	(and (pair? p) (if (match p) p (search (cdr p) match))))

;; Cursor at the .mm1"; that closes import "[^"]*\.mm1";
(define (import-end p)
	(cond
		((or (null? p) (at? p 34)) #f)
		((mm1-quote-semicolon p) p)
		(else (import-end (cdr p)))))

(define (text p end suffix)
	(let loop ((p p) (rev '()))
		(if (eq? p end)
			(list->string (append (reverse rev) suffix))
			(loop (cdr p) (cons (car p) rev)))))

;; Cursor at the newline ending a run of (?: *--\|[^\n]*\n)+ from p, or #false
(define (docs-end p)
	(and (doc (spaces p))
		(let ((e (line-end p)))
			(and (pair? e) (or (docs-end (cdr e)) e)))))

;; The matches of the extraction regex, each anchored at a line start
(define (extract p)
	(let loop ((p p) (out '()))
		(cond
			((null? p)
				(if (null? out) "\n" (string-concatenate (reverse out))))
			((let ((q (import-path p))) (and q (import-end q)))
				=> (lambda (q)
					(loop (next-line (mm1-quote-semicolon q)) (cons (text p q (string->list ".mm0\";\n")) out))))
			((let ((q (def p))) (and q (search q def-end)))
				=> (lambda (q)
					(let ((end (def-end q)))
						(loop (next-line end) (cons (text p end '(10)) out)))))
			((let ((q (pub p))) (and q (search q pub-end)))
				=> (lambda (q) (loop (next-line (pub-end q)) (cons (text (list-tail p 4) (cdr q) '(59 10)) out))))
			((delimiter p)
				(let ((q (line-end p)))
					(loop (next-line q) (cons (text p q '(10)) out))))
			((docs-end p)
				=> (lambda (q)
					(let ((r (after-gap (cdr q))))
						(loop (cdr q) (if (or (def r) (pub r)) (cons (text p q '(10)) out) out)))))
			(else (loop (next-line p) out)))))

;; Python's universal newlines: \r\n and \r read as \n
(define (universal-newlines chars)
	(if (not (memq 13 chars))
		chars
		(let loop ((p chars) (rev '()))
			(cond
				((null? p) (reverse rev))
				((at? p 13) (loop (if (at? (cdr p) 10) (cddr p) (cdr p)) (cons 10 rev)))
				(else (loop (cdr p) (cons (car p) rev)))))))

(define (main)
	(let ((args (cddr (command-line))))
		(if (not (= (length args) 2))
			(begin
				(print-error "usage: mkmm0.scm INPUT OUTPUT")
				(exit 2))
			(let* ((input (car args)) (output (cadr args)) (text (read-file-string input)))
				(if (not text)
					(begin
						(print-error (string-append input ": cannot read the file as UTF-8"))
						(exit 1))
					(let* ((source (universal-newlines (string->list text))) (line (ignored-import source)))
						(cond
							(line
								(print-error
									(string-append input ":" (number->string line)
										": mm0-rs ignores this import; use -- instead of --|"))
								(exit 1))
							((write-file-string output (extract source)) (exit 0))
							(else
								(print-error (string-append output ": cannot write the file"))
								(exit 1)))))))))

(main)
