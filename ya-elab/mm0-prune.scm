# A joined .mm0 (mm0-join.scm) cut to the declarations an MMB pruned by `check --prune` keeps, so that mm0-c
# judges the pair: a term, def, axiom or theorem stays when KEEP names it (1 name a line), and so do the
# notations of the terms that stay; sorts, delimiters and anything else stay as they are. Each statement is
# kept with the text before it since the last `;`, its comments. The axioms kept are listed on stdout
#   ya-lisp ya-elab/mm0-prune.scm IN.mm0 KEEP OUT.mm0

(import (mm0 lex))

(define decl-kinds '(term def axiom theorem))
(define notation-kinds '(notation infixl infixr prefix coercion))
(define modifiers '(pure strict provable free abstract local))

(define (split-lines s)
	(let loop ((cs (string->list s)) (cur '()) (out '()))
		(cond
			((null? cs) (reverse (if (null? cur) out (cons (list->string (reverse cur)) out))))
			((eqv? (car cs) #\newline) (loop (cdr cs) '() (if (null? cur) out (cons (list->string (reverse cur)) out))))
			(else (loop (cdr cs) (cons (car cs) cur) out)))))

# the statements of bv as (START END KIND NAME): START..END its bytes with the text before it, KIND its
# keyword, NAME the identifier after it or #false; or an error
(define (statements bv)
	(define (semi? t) (and (eq? (tok-kind t) 'sym) (eq? (tok-value t) 59)))
	(lets ((toks _ (lex bv empty-atoms)))
		(let loop ((ts toks) (start 0) (kind #f) (name #f) (want-name #f) (out '()))
			(let ((t (car ts)))
				(cond
					((eq? (tok-kind t) 'eof) (values (reverse out) start))
					((eq? (tok-kind t) 'bad) (values (tok-value t) #f))
					((semi? t)
						(let ((end (+ (tok-offset t) 1)))
							(loop (cdr ts) end #f #f #f (cons (list start end kind name) out))))
					((and (not kind) (eq? (tok-kind t) 'id) (memq (tok-value t) modifiers)) (loop (cdr ts) start kind name want-name out))
					((not kind) (loop (cdr ts) start (if (eq? (tok-kind t) 'id) (tok-value t) 'other) #f #t out))
					((and want-name (eq? (tok-kind t) 'id)) (loop (cdr ts) start kind (tok-value t) #f out))
					(else (loop (cdr ts) start kind name #f out)))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)))
		(if (not (= (length args) 3))
			(begin (write-stderr sys "usage: ya-lisp ya-elab/mm0-prune.scm IN.mm0 KEEP OUT.mm0\n") 2)
			(lets ((bv (read-file fs (car args))) (keep-text (read-file-string fs (cadr args))))
				(if (not (and bv keep-text))
					(begin (write-stderr sys "mm0-prune: cannot read its inputs\n") 1)
					(lets ((keep (fold (λ (ff n) (put ff (string->symbol n) #t)) empty (split-lines keep-text)))
							(sts tail (statements bv)))
						(if (string? sts)
							(begin (write-stderr sys (string-append "mm0-prune: " sts "\n")) 1)
							(lets ((stays? (λ (s) (let ((kind (caddr s)) (name (cadddr s)))
										(cond
											((memq kind decl-kinds) (get keep name #f))
											((memq kind notation-kinds) (get keep name #f))
											(else #t)))))
									(kept (filter stays? sts))
									(axioms (map cadddr (filter (λ (s) (eq? (caddr s) 'axiom)) kept)))
									(chunks (append (map (λ (s) (bytevector-copy bv (car s) (cadr s))) kept)
										(list (bytevector-copy bv tail (bytevector-length bv)) (list->bytevector (string->bytes "\n"))))))
								(if (write-file fs (caddr args) chunks)
									(begin
										(write-stdout sys
											(string-append "mm0-prune: " (number->string (length kept) 10) " of " (number->string (length sts) 10)
												" statements, " (number->string (length axioms) 10) " axioms:"
												(string-concatenate (map (λ (a) (string-append " " (symbol->string a))) axioms)) "\n"))
										0)
									(begin (write-stderr sys "mm0-prune: cannot write its output\n") 1))))))))))
