# ya-elab elab/file-imports.scm FILE...: a line per .scm or .mm0 FILE, what it imports, separated by tabs: libraries as paths, .mm0
# files as written. An error at the first file that cannot be read
(import (core imports) (only (core text) join string-suffix?) (mm0 lex) (mm0 pieces) (ya sys))

(define (piece-imports bv)
	(lets ((toks _ (lex bv empty-atoms)))
		(let loop ((ts toks) (out '()))
			(cond
				((or (null? ts) (null? (cdr ts))) (reverse out))
				((and (eq? (tok-kind (car ts)) 'id) (eq? (tok-value (car ts)) 'import) (eq? (tok-kind (cadr ts)) 'str))
					(loop (cddr ts) (cons (tok-value (cadr ts)) out)))
				(else (loop (cdr ts) out))))))

(define (mm0-imports fs path)
	(let ((pieces (read-mm0-pieces fs path)))
		(if (pair? pieces) (foldr append '() (map piece-imports pieces)) (error "cannot read" path))))

(define (library-imports fs path)
	(map (λ (i) (string-append (join "/" (car i)) ".scm")) (source-imports (or (read-file fs path) (error "cannot read" path)))))

(define (main sys)
	(for-each
		(λ (path)
			(write-stdout sys
				(string-append (join "\t" ((if (string-suffix? ".mm0" path) mm0-imports library-imports) (sys-fs sys) path)) "\n")))
		(cdr (command-line sys)))
	0)
