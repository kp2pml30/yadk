# The octets a checked compile theorem names, from the joined .mm0 alone (ported from M-hello.1's extract.py):
#   ya-lisp ya-elab/hello-extract.scm SPEC.mm0 THEOREM "AST ARG ..." OUT.bin
#   ya-lisp ya-elab/hello-extract.scm SPEC.mm0 --def NAME OUT.bin
# SPEC may also be an MMU file, as ya-elab writes it
# THEOREM must state exactly cp_compile AST ARG ... = cp_ok NAME, the arguments nullary terms and
# NAME a nullary class def, whose octets go to OUT. A def's value may use only bytes_cat A n B (n
# the octet count of A), bytes_one v (v < 256), bytes_empty, the numerals mz Tb0 Tb1 and other
# such defs. SPEC is what mm0-c accepted with the MMB, so the octets are those of the checked
# theorem. Independent of the generator (M-hello.1 gen). Exit status 1 on any mismatch

(import (mm0 error) (mm0 lex) (mm0 load) (mm0 env) (out mmu))

(define (say sys . parts)
	(write-stdout sys (string-append (string-concatenate (map (λ (x) (if (string? x) x (list->string (render x '())))) parts)) "\n")))

(define usage "usage: ya-lisp ya-elab/hello-extract.scm SPEC.mm0 (THEOREM \"AST ARG ...\" | --def NAME) OUT.bin")

(define (words s)
	(let loop ((cs (string->list s)) (cur '()) (out '()))
		(define (flush) (if (null? cur) out (cons (string->symbol (list->string (reverse cur))) out)))
		(cond
			((null? cs) (reverse (flush)))
			((memv (car cs) '(#\space #\tab #\newline)) (loop (cdr cs) '() (flush)))
			(else (loop (cdr cs) (cons (car cs) cur) out)))))

# the octets of def name in decls, or a message
(define (def-octets decls name)
	(call/cc
		(λ (k)
			(define (fail . parts) (k (string-concatenate (map (λ (x) (if (string? x) x (list->string (render x '())))) parts))))
			(define (lookup kind name)
				(let ((ds (filter (λ (d) (and (eq? (decl-kind d) kind) (eq? (decl-name d) name))) decls)))
					(if (= (length ds) 1) (car ds) (fail kind " " name ": " (length ds) " declarations, not 1"))))
			(define (number e)
				(cond
					((equal? e '(mz)) 0)
					((and (pair? e) (memq (car e) '(Tb0 Tb1)) (= (length e) 2)) (+ (* 2 (number (cadr e))) (if (eq? (car e) 'Tb1) 1 0)))
					(else (fail "not a numeral: " e))))
			(let named ((name name) (active '()))
				(if (memq name active) (fail "cyclic def " name))
				(let ((d (lookup 'def name)))
					(if (not (and (null? (caddr d)) (equal? (cadddr d) '(class ())) (null? (list-ref d 4)) (list-ref d 5)))
						(fail name " is not a nullary class def with a value"))
					(let walk ((e (list-ref d 5)))
						(cond
							((equal? e '(bytes_empty)) '())
							((and (pair? e) (eq? (car e) 'bytes_one) (= (length e) 2))
								(let ((v (number (cadr e)))) (if (< v 256) (list v) (fail "octet " v " out of range"))))
							((and (pair? e) (eq? (car e) 'bytes_cat) (= (length e) 4))
								(let ((a (walk (cadr e))) (n (number (caddr e))))
									(if (= n (length a)) (append a (walk (cadddr e))) (fail "bytes_cat length " n " but its left part has " (length a) " octets"))))
							((and (pair? e) (null? (cdr e)) (not (memq (car e) '(bytes_cat bytes_one bytes_empty mz Tb0 Tb1))))
								(named (car e) (cons name active)))
							(else (fail "not an octet tree: " (car e))))))))))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)))
		(if (not (= (length args) 4))
			(begin (write-stderr sys (string-append usage "\n")) 2)
			(lets ((spec (car args)) (which (cadr args)) (arg (caddr args)) (out (cadddr args))
					(mmu? (let ((n (string-length spec))) (and (> n 4) (equal? (substring spec (- n 4) n) ".mmu"))))
					(loaded cache atoms
						(if mmu?
							(lets ((bvs (read-file-chunks fs spec)) (items atoms (if bvs (mmu-read-chunks bvs empty-atoms) (values #f empty-atoms))))
								(values (if (string? items) items (and items (cons #f (map item-decl items)))) #f atoms))
							(load-file fs empty-cache empty-atoms spec))))
				(define (fail . parts) (apply say (cons sys (cons "extract: " parts))) 1)
				(cond
					((string? loaded) (fail spec ": " loaded))
					((mm0-error? loaded) (fail (format-error loaded)))
					((not (pair? loaded)) (fail "cannot read " spec))
					((any (λ (d) (eq? (decl-kind d) 'import)) (cdr loaded)) (fail spec " has imports: join it first"))
					(else
						(lets ((decls (cdr loaded))
								(thms (filter (λ (d) (and (eq? (decl-kind d) 'theorem) (eq? (decl-name d) (string->symbol which)))) decls))
								(name
									(cond
										((equal? which "--def") (string->symbol arg))
										((not (= (length thms) 1)) (string-append which ": " (number->string (length thms) 10) " theorems, not 1"))
										(else
											(let ((t (car thms)) (ast (map (λ (w) (list w)) (words arg))))
												(if (and (null? (caddr t)) (null? (cadddr t))
														(let ((c (list-ref t 4)))
															(and (eq? (car c) 'wceq) (equal? (cadr c) (cons 'cp_compile ast))
																(pair? (caddr c)) (eq? (car (caddr c)) 'cp_ok) (= (length (caddr c)) 2)
																(pair? (cadr (caddr c))) (null? (cdr (cadr (caddr c)))))))
													(car (cadr (caddr (list-ref t 4))))
													(string-append which " is not cp_compile " arg " = cp_ok NAME")))))))
							(if (string? name)
								(fail name)
								(let ((bytes (def-octets decls name)))
									(cond
										((string? bytes) (fail bytes))
										((write-file fs out (list->bytevector bytes))
											(say sys "extract: " name ": " (length bytes) " octets") 0)
										(else (fail "cannot write " out))))))))))))
