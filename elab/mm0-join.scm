# A .mm0 and the files it imports as 1 file, byte for byte as `mm0-rs join` writes it run from DIR,
# by default the directory of IN: each file once, where it is first imported, its imports replaced
# by those files, after a banner naming it from DIR; a header lists the files in the order they end. As
# mm0-rs, an import may carry modifiers (pure import ...) and nothing after exit; is joined; an
# import with a doc comment, which mm0-rs leaves as it is, is refused. Paths are lexical, where
# mm0-rs resolves symbolic links: IN and DIR must be absolute, and no `..` of an import may leave a
# symbolic link
#   ya-lisp elab/mm0-join.scm IN.mm0 OUT.mm0 [DIR]

(import (mm0 lex) (mm0 pieces) (only (mm0 load) normalize-path resolve-import directory-of split-path))

(define (parts path) (filter (λ (p) (not (equal? p ""))) (split-path path)))

(define (join-parts ps) (if (null? ps) "" (fold (λ (acc p) (string-append acc "/" p)) (car ps) (cdr ps))))

# path from the absolute directory dir, as Rust's pathdiff gives it
(define (relative path dir)
	(let loop ((p (parts path)) (d (parts dir)))
		(if (and (pair? p) (pair? d) (equal? (car p) (car d)))
			(loop (cdr p) (cdr d))
			(join-parts (append (map (λ (_) "..") d) p)))))

(define (base-name path) (last (parts path) path))

(define (utf8 s) (list->bytevector (string->bytes s)))

(define modifiers '(pure strict provable free))

# whether bytes i..j of bv hold a line starting with --|, a doc comment
(define (doc-comment? bv i j)
	(let loop ((i i) (line-start #t))
		(cond
			((>= (+ i 2) j) #f)
			((and line-start (eq? (bytevector-u8-ref bv i) 32)) (loop (+ i 1) #t))
			((and line-start (eq? (bytevector-u8-ref bv i) 45) (eq? (bytevector-u8-ref bv (+ i 1)) 45) (eq? (bytevector-u8-ref bv (+ i 2)) 124)) #t)
			(else (loop (+ i 1) (eq? (bytevector-u8-ref bv i) 10))))))

# (values IMPORTS EXIT?), the imports of piece bv, which starts at byte base of its file, as
# (START END TARGET), START..END the statement `MODIFIER... import "TARGET";`, up to exit, if it has
# one; or an error; every statement ends with ;, so one starts at the first token and after each ;,
# PREV the end of the statement before
(define (imports bv base)
	(define (semi? t) (and (eq? (tok-kind t) 'sym) (eq? (tok-value t) 59)))
	(define (id? t x) (and (eq? (tok-kind t) 'id) (eq? (tok-value t) x)))
	(lets ((toks _ (lex bv empty-atoms)))
		(let loop ((ts toks) (start? #t) (mods #f) (prev 0) (out '()))
			(let ((t (car ts)))
				(cond
					((eq? (tok-kind t) 'eof) (values (reverse out) #f))
					((eq? (tok-kind t) 'bad) (values (tok-value t) #f))
					((and start? (eq? (tok-kind t) 'id) (memq (tok-value t) modifiers))
						(loop (cdr ts) #t (or mods (tok-offset t)) prev out))
					((and start? (not mods) (id? t 'exit) (semi? (cadr ts))) (values (reverse out) #t))
					((and start? (id? t 'import))
						(lets ((s (cadr ts)) (semi (if (eq? (tok-kind s) 'eof) s (caddr ts))) (at (or mods (tok-offset t))))
							(cond
								((not (and (eq? (tok-kind s) 'str) (semi? semi)))
									(values (string-append "a malformed import at byte " (number->string (+ base at))) #f))
								((doc-comment? bv prev at)
									(values (string-append "an import with a doc comment at byte " (number->string (+ base at)) ", which mm0-rs does not join") #f))
								(else
									(let ((end (+ (tok-offset semi) 1)))
										(loop (cdddr ts) #t #f end (cons (list at end (tok-value s)) out)))))))
					((semi? t) (loop (cdr ts) #t #f (+ (tok-offset t) 1) out))
					(else (loop (cdr ts) #f #f prev out)))))))

# the file of the pieces as bytevectors, its text, and between them (TARGET) for each import; or an error
(define (segments pieces)
	(let next ((pieces pieces) (base 0) (out '()))
		(if (null? pieces)
			(reverse out)
			(lets ((bv (car pieces)) (size (bytevector-length bv)) (is exit? (imports bv base)))
				(if (string? is)
					is
					(let loop ((is is) (start 0) (out out))
						(if (pair? is)
							(let ((i (car is)))
								(loop (cdr is) (cadr i) (ilist (cddr i) (bytevector-copy bv start (car i)) out)))
							(let ((out (cons (bytevector-copy bv start size) out)))
								(if exit? (append (reverse out) (cdr pieces)) (next (cdr pieces) (+ base size) out))))))))))

# path written, its imports first: (values CHUNKS DONE SEEN) | (values ERROR _ _), CHUNKS and DONE
# reversed, SEEN the files imported so far, stack the files being written
(define (write-file-joined fs dir path stack chunks done seen)
	(lets ((pieces (read-mm0-pieces fs path))
			(ss (cond ((not pieces) (string-append "cannot read " path)) ((string? pieces) pieces) (else (segments pieces)))))
		(cond
			((member path stack) (values (string-append "an import cycle through " path) #f #f))
			((string? ss) (values (string-append path ": " ss) #f #f))
			(else
				(let loop ((ss ss) (chunks chunks) (done done) (seen seen))
					(cond
						# its banner stands after the last import
						((not (any pair? ss))
							(lets ((rel (relative path dir))
									(dashes (make-string (+ (bytevector-length (utf8 rel)) 6) #\-)))
								(values
									(append (reverse ss) (cons (utf8 (string-append dashes "\n-- " rel " --\n" dashes "\n")) chunks))
									(cons path done) seen)))
						((bytevector? (car ss)) (loop (cdr ss) (cons (car ss) chunks) done seen))
						(else
							(let ((target (resolve-import path (caar ss))))
								(if (member target seen)
									(loop (cdr ss) chunks done seen)
									(lets ((chunks done seen (write-file-joined fs dir target (cons path stack) chunks done (cons target seen))))
										(if (string? chunks)
											(values chunks #f #f)
											(loop (cdr ss) (cons (utf8 "\n") chunks) done seen))))))))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)))
		(cond
			((not (memv (length args) '(2 3)))
				(write-stderr sys "usage: ya-lisp elab/mm0-join.scm IN.mm0 OUT.mm0 [DIR]\n")
				2)
			((not (all (λ (a) (and (> (string-length a) 0) (eq? (string-ref a 0) #\/))) (cons (car args) (cddr args))))
				(write-stderr sys "mm0-join: IN and DIR must be absolute paths\n")
				2)
			(else
				(lets ((in (normalize-path (car args)))
						(dir (if (pair? (cddr args)) (normalize-path (caddr args)) (directory-of in)))
						(chunks done _ (write-file-joined fs dir in '() '() '() '())))
					(if (string? chunks)
						(begin (write-stderr sys (string-append "mm0-join: " chunks "\n")) 1)
						(let ((header
									(string-append
										"-- This is an autogenerated file constructed by `mm0-rs join " (base-name in) "`.\n"
										"-- It concatenates the files:\n"
										(string-concatenate (map (λ (p) (string-append "-- * " (base-name p) "\n")) (reverse done)))
										"\n")))
							(if (write-file fs (cadr args) (cons (utf8 header) (reverse chunks)))
								0
								(begin (write-stderr sys (string-append "mm0-join: cannot write " (cadr args) "\n")) 1)))))))))
