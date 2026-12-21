# The passes of the SX compiler for the bottom subset can be exported to MM0 with their typing theorems
# (docs/spec/frontend/sx.yamd SX4): the declarations are made and dropped, no proof is checked
# Usage: ya-elab -I . -I elab THIS

(import (owl toplevel) (ya sys) (mm0 lex) (mm0 error) (mm0 env) (mm0 load) (only (bootstrap sx export export) sx-export-items)
	(only (model yair refboot) sx-yair-refboot) (only (model yair bottom syntax) sx-yair-bottom) (only (frontend sx core) sx-fs-core)
	(only (frontend sx refboot) sx-fs-refboot) (only (bootstrap arena refboot) sx-ar-refboot)
	(only (backend amd64-bootstrap ins) sx-ab-ins) (only (backend amd64-bootstrap select) sx-ab-select)
	(only (backend amd64-bootstrap image) sx-ab-image) (only (bootstrap sx-compiler src sx main) sx-top-main))

(define programs
	(list (cons "bottom" sx-yair-bottom) (cons "refboot" sx-yair-refboot) (cons "core" sx-fs-core) (cons "frontend" sx-fs-refboot)
		(cons "arena" sx-ar-refboot) (cons "ins" sx-ab-ins) (cons "select" sx-ab-select) (cons "image" sx-ab-image)
		(cons "main" sx-top-main)))

(define (main sys)
	(define (say . l) (write-stdout sys (string-append (foldr string-append "" l) "\n")))
	(lets ((r cache atoms (load-file (sys-fs sys) empty-cache empty-atoms "bootstrap/sx-compiler/rec/pred.mm0")))
		(if (mm0-error? r)
			(begin (say (format-error r)) 1)
			(let loop ((env (car r)) (ps programs))
				(if (null? ps) 0
					(let ((items (sx-export-items env (cdr (car ps)) "" '())))
						(if (string? items)
							(begin (say "export: " (car (car ps)) ": " items) 1)
							(loop (fold (λ (env it) (env-add env (cadr it))) env items) (cdr ps)))))))))
