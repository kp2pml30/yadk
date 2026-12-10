# The statements of 2 MMU files, per declaration named in NAMES (lines "FILE NAME", as
# tools/mm1-transpile --names writes them): equal when kind, visibility, binders, hypotheses,
# statement or value are the same as mm0-c compares them (names of binders and dummies by position).
# Prints a line per FILE and a total; exit status 1 when any differs or is missing
#   ya-lisp ya-elab/mmu-compare.scm OURS.mmu THEIRS.mmu NAMES

(import (mm0 lex) (out mmu))

(define (say sys . parts)
	(write-stdout sys (string-append (string-concatenate (map (λ (x) (if (string? x) x (list->string (render x '())))) parts)) "\n")))

(define (read-items fs path)
	(lets ((bv (read-file-chunks fs path))
			(items atoms (if bv (mmu-read-chunks bv empty-atoms) (values (string-append "cannot read " path) empty-atoms))))
		(if (string? items)
			items
			(fold (λ (ff x) (put ff (item-name x) x)) empty items))))

(define (split-words s)
	(let loop ((cs (string->list s)) (cur '()) (out '()))
		(define (flush) (if (null? cur) out (cons (list->string (reverse cur)) out)))
		(cond
			((null? cs) (reverse (flush)))
			((memv (car cs) '(#\space #\tab #\newline)) (loop (cdr cs) '() (flush)))
			(else (loop (cdr cs) (cons (car cs) cur) out)))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)))
		(if (not (= (length args) 3))
			(begin (write-stderr sys "usage: ya-lisp ya-elab/mmu-compare.scm OURS.mmu THEIRS.mmu NAMES\n") 2)
			(lets ((ours (read-items fs (car args))) (theirs (read-items fs (cadr args)))
					(text (read-file-string fs (caddr args))))
				(cond
					((string? ours) (say sys ours) 1)
					((string? theirs) (say sys theirs) 1)
					((not text) (say sys "cannot read " (caddr args)) 1)
					(else
						# (FILE NAME) in order
						(let loop ((ws (split-words text)) (files '()) (per empty) (bad 0) (named 0))
							(if (or (null? ws) (null? (cdr ws)))
								(begin
									(for-each
										(λ (f) (let ((c (get per f #f))) (say sys "statements " f " " (car c) " of " (cdr c) " equal")))
										(reverse files))
									(let ((n (fold (λ (n f) (+ n (cdr (get per f #f)))) 0 files)))
										(say sys "statements total " (- n bad) " of " n " equal as mm0-c compares, " named
											" with the same names and dummy order too"))
									(if (= bad 0) 0 1))
								(lets ((f (string->symbol (car ws))) (name (string->symbol (cadr ws)))
										(a (get ours name #f)) (b (get theirs name #f))
										(same (and a b (eq? (item-vis a) (item-vis b)) (equal? (decl-shape (item-decl a)) (decl-shape (item-decl b)))))
										(c (get per f (cons 0 0))))
									(if (not same) (say sys "differs: " name))
									(loop (cddr ws) (if (get per f #f) files (cons f files))
										(put per f (cons (+ (car c) (if same 1 0)) (+ (cdr c) 1)))
										(if same bad (+ bad 1))
										(if (and same (equal? (item-decl a) (item-decl b))) (+ named 1) named)))))))))))
