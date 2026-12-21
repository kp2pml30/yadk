# The passes of the SX compiler (frontend/sx, bootstrap/arena) can be exported to MM0 with their typing theorems
# (docs/spec/frontend/sx.yamd SX4): the declarations are made and dropped, no proof is checked
# Usage: ya-elab -I . -I elab THIS

(import (owl toplevel) (ya sys) (mm0 lex) (mm0 error) (mm0 env) (mm0 load) (only (bootstrap sx export export) sx-export-items)
	(only (bootstrap sx-compiler src yair) sx-cc-yair) (only (model yair sx) sx-yair-sx) (only (frontend sx ast) sx-fs-ast)
	(only (frontend sx gen) sx-fs-gen) (only (frontend sx equal) sx-fs-equal) (only (frontend sx front) sx-fs-front)
	(only (bootstrap arena mem) sx-ar-mem) (only (bootstrap arena lower) sx-ar-lower))

(define programs
	(list (cons "dialect" sx-yair-sx) (cons "ast" sx-fs-ast) (cons "gen" sx-fs-gen) (cons "equal" sx-fs-equal)
		(cons "front" sx-fs-front) (cons "mem" sx-ar-mem) (cons "lower" sx-ar-lower)))

(define (main sys)
	(define (say . l) (write-stdout sys (string-append (foldr string-append "" l) "\n")))
	(lets ((r cache atoms (load-file (sys-fs sys) empty-cache empty-atoms "bootstrap/sx-compiler/export/yair.mm0")))
		(if (mm0-error? r)
			(begin (say (format-error r)) 1)
			(let loop ((env (car r)) (ps programs))
				(if (null? ps) 0
					(let ((items (sx-export-items env (cdr (car ps)) "" (list (cons sx-cc-yair "c_")))))
						(if (string? items)
							(begin (say "sxc-export: " (car (car ps)) ": " items) 1)
							(loop (fold (λ (env it) (env-add env (cadr it))) env items) (cdr ps)))))))))
