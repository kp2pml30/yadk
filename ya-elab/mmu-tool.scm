# ya-lisp ya-elab/mmu-tool.scm IN.mmu [--check X.mm0] [--out OUT.mmu] [--mm0 OUT.mm0]
# Reads an MMU file as frozen declarations (out mmu) and prints their counts. --check compares the
# public ones, in order, with every sort, term, def, axiom and theorem of X.mm0 (with no imports:
# join it first), as mm0-c will. --out writes the declarations back: statements from what was read,
# proofs as they were. --mm0 writes the interface of the public declarations, terms applied by name.
# Exit status 1 on any error

(import (mm0 error) (mm0 lex) (mm0 load) (mm0 env) (out mmu))

(define (say sys . parts)
	(write-stdout sys (string-append (string-concatenate (map (λ (x) (if (string? x) x (list->string (render x '())))) parts)) "\n")))

(define usage "usage: ya-lisp ya-elab/mmu-tool.scm IN.mmu [--check X.mm0] [--out OUT.mmu] [--mm0 OUT.mm0]")

(define (options args)
	# never the empty ff, which is #false
	(let loop ((as args) (opts (put empty 'parsed #t)))
		(cond
			((null? as) opts)
			((and (member (car as) '("--check" "--out" "--mm0")) (pair? (cdr as)))
				(loop (cddr as) (put opts (string->symbol (substring (car as) 2 (string-length (car as)))) (cadr as))))
			(else #f))))

(define (main sys)
	(lets ((args (cdr (command-line sys)))
			(opts (and (pair? args) (options (cdr args)))))
		(if (not opts)
			(begin (write-stderr sys (string-append usage "\n")) 2)
			(lets ((fs (sys-fs sys)) (in (car args)) (bv (read-file-chunks fs in))
					(items atoms (if bv (mmu-read-chunks bv empty-atoms) (values (string-append "cannot read " in) empty-atoms))))
				(define (fail . parts) (apply say (cons sys parts)) 1)
				(if (string? items)
					(fail in ": " items)
					(let ((count (λ (k) (length (filter (λ (x) (eq? (item-kind x) k)) items))))
							(check (get opts 'check #f)))
						(say sys in ": " (length items) " declarations: " (count 'sort) " sorts, " (count 'term) " terms, " (count 'def) " defs, "
							(count 'axiom) " axioms, " (count 'theorem) " theorems, " (length (filter (λ (x) (eq? (item-vis x) 'local)) items)) " local; "
							(fold + 0 (map bytevector-length bv)) " bytes")
						(lets ((loaded cache atoms (if check (load-file fs empty-cache atoms check) (values #f #f atoms)))
								(problem (cond
										((not check) #f)
										((mm0-error? loaded) (format-error loaded))
										((not (pair? loaded)) (string-append "cannot read " check))
										((any (λ (d) (eq? (decl-kind d) 'import)) (cdr loaded)) (string-append check " has imports: join it first"))
										(else (items-against-mm0 items (cdr loaded))))))
							(cond
								(problem (fail in ": " problem))
								((and (get opts 'out #f) (not (write-file fs (get opts 'out #f) (foldr append '() (map item-chunks items)))))
									(fail "cannot write " (get opts 'out #f)))
								((and (get opts 'mm0 #f)
										(not (write-file fs (get opts 'mm0 #f)
											(cons (text-bytes "delimiter $ ( ) $;\n")
												(let ((locals (fold (λ (ff x) (if (eq? (item-vis x) 'local) (put ff (item-name x) #t) ff)) empty items)))
													(map (λ (x) (text-bytes (decl-mm0 (item-decl x) (λ (t) (get locals t #f)))))
														(filter (λ (x) (eq? (item-vis x) 'pub)) items)))))))
									(fail "cannot write " (get opts 'mm0 #f)))
								(else
									(if check (say sys in ": the public declarations match " check))
									0)))))))))
