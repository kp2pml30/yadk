# A joined .mm0 (mm0-join.scm) cut to the declarations an MMB pruned by `check --prune` keeps, so that mm0-c
# judges the pair: a term, def, axiom or theorem stays when KEEP names it (1 name a line), and so do the
# notations of the terms that stay; sorts, delimiters and anything else stay as they are. Each statement is
# kept with the text before it since the last `;`, its comments. The axioms kept are listed on stdout
#   ya-lisp elab/mm0-prune.scm IN.mm0 KEEP OUT.mm0

(import (mm0 lex) (mm0 pieces))

(define decl-kinds '(term def axiom theorem))
(define notation-kinds '(notation infixl infixr prefix coercion))
(define modifiers '(pure strict provable free abstract local))

(define (split-lines cs)
	(let loop ((cs cs) (cur '()) (out '()))
		(cond
			((null? cs) (reverse (if (null? cur) out (cons (list->string (reverse cur)) out))))
			((eqv? (car cs) #\newline) (loop (cdr cs) '() (if (null? cur) out (cons (list->string (reverse cur)) out))))
			(else (loop (cdr cs) (cons (car cs) cur) out)))))

# the statements of bv as (TEXT KIND NAME): TEXT its bytes with the text before it, KIND its keyword, NAME the
# identifier after it or #false, and last the text after them, of KIND #false; or an error
(define (statements bv)
	(define (semi? t) (and (eq? (tok-kind t) 'sym) (eq? (tok-value t) 59)))
	(lets ((toks _ (lex bv empty-atoms)))
		(let loop ((ts toks) (start 0) (kind #f) (name #f) (want-name #f) (out '()))
			(let ((t (car ts)))
				(cond
					((eq? (tok-kind t) 'eof) (reverse (cons (list (bytevector-copy bv start (bytevector-length bv)) #f #f) out)))
					((eq? (tok-kind t) 'bad) (tok-value t))
					((semi? t)
						(let ((end (+ (tok-offset t) 1)))
							(loop (cdr ts) end #f #f #f (cons (list (bytevector-copy bv start end) kind name) out))))
					((and (not kind) (eq? (tok-kind t) 'id) (memq (tok-value t) modifiers)) (loop (cdr ts) start kind name want-name out))
					((not kind) (loop (cdr ts) start (if (eq? (tok-kind t) 'id) (tok-value t) 'other) #f #t out))
					((and want-name (eq? (tok-kind t) 'id)) (loop (cdr ts) start kind (tok-value t) #f out))
					(else (loop (cdr ts) start kind name #f out)))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)))
		(if (not (= (length args) 3))
			(begin (write-stderr sys "usage: ya-lisp elab/mm0-prune.scm IN.mm0 KEEP OUT.mm0\n") 2)
			(lets ((pieces (read-mm0-pieces fs (car args))) (keep-text (read-file-chunks fs (cadr args)))
					(sts (if (list? pieces) (map statements pieces) (list pieces))) (problem (find string? sts)))
				(cond
					((not (and pieces keep-text)) (write-stderr sys "mm0-prune: cannot read its inputs\n") 1)
					(problem (write-stderr sys (string-append "mm0-prune: " problem "\n")) 1)
					(else
						(lets ((keep (fold (λ (ff n) (put ff (string->symbol n) #t)) empty (split-lines (bytevector-concatenate->list keep-text))))
								(sts (foldr append '() sts))
								(stays? (λ (s) (or (not (memq (cadr s) (append decl-kinds notation-kinds))) (get keep (caddr s) #f))))
								(kept (filter stays? sts)) (count (λ (l) (number->string (length (filter cadr l)) 10)))
								(axioms (map caddr (filter (λ (s) (eq? (cadr s) 'axiom)) kept))))
							(if (write-file fs (caddr args) (append (map car kept) (list (list->bytevector (string->bytes "\n")))))
								(begin
									(write-stdout sys
										(string-append "mm0-prune: " (count kept) " of " (count sts)
											" statements, " (number->string (length axioms) 10) " axioms:"
											(string-concatenate (map (λ (a) (string-append " " (symbol->string a))) axioms)) "\n"))
									0)
								(begin (write-stderr sys "mm0-prune: cannot write its output\n") 1)))))))))
