# Lists of passes that make no compiler (bootstrap/sx/pipeline): each must stop with the name of what does not fit
# Usage: ya-elab -I . -I elab THIS CASE, of pipeline.sh

(import (owl toplevel) (ya sys) (only (core file) proof-file) (bootstrap sx pipeline pass) (bootstrap sx pipeline prove)
	(only (frontend sx text read) sx-text-read) (only (frontend yair text program) sx-yair-program)
	(only (backend object lower) sx-object-lower) (model yair languages) (backend object pass) (backend amd64-bootstrap pass))

(define lower (step '(backend object lower) 'sx-object-lower sx-object-lower 'ol-program '(Some bs) '(None)))
# the bottom with calls of at most C octets of stack
(define (low c) (language (λ (p) (s "yb_lowTraces " c " (sxd_prog " p ")"))))
(define (named-theorem what) `(Lsyl a_theorem ,(what 'eq)))
(define (reader . steps) (apply front (cons object (cons (list (λ (p) (s "a_reading " p)) 'a_readingEq named-theorem) steps))))
(define read
	(reader (step '(frontend sx text read) 'sx-text-read sx-text-read 'rd-text '(Some d) '(None))
		(step '(frontend yair text program) 'sx-yair-program sx-yair-program 'yr-program '(yIs p) '(yNo w a))))
(define (compile . passes)
	(compiler-correct (proof-file "none.mm0") (apply compiler (append '((a compiler) a-compiler a-main Out "") passes)) 'a_correct))

(define cases
	(list
		(cons "languages" (λ () (then object-lower object-lower)))
		(cons "parameters" (λ () (then (pass object (low "c1") lower named-theorem) (pass (low "c2") elf lower named-theorem))))
		(cons "types" (λ () (compile (list (reader lower) 'err) (list object-lower 'err) (list amd64-bootstrap 'err))))
		(cons "errors" (λ () (compile (list read 'err 'err) (list object-lower) (list amd64-bootstrap 'err))))
		(cons "need" (λ () (compile (list read 'err 'err) (list (pass object bottom lower (λ (what) (what 'small))) 'err) (list amd64-bootstrap 'err))))))

(define (main sys)
	((cdr (assoc (cadr (command-line sys)) cases)))
	(write-stdout sys "no error\n")
	0)
