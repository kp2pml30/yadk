# syntax.scm ENTRY... -- ROOT...: the sources of the programs ENTRY and of the libraries they import
# from ROOTs that cannot be read, with the place; exits with 1 when there are any
(import (core imports) (core text) (fix read) (ya sys))

(define (main sys)
	(lets ((fs (sys-fs sys)) (args (cdr (command-line sys))) (roots (cdr (member "--" args))))
		(let loop ((todo (take args (- (length args) (+ (length roots) 1)))) (seen empty) (bad 0))
			(if (null? todo)
				(if (> bad 0) 1 0)
				(lets ((path (car todo)) (key (string->symbol path)) (bv (and (not (get seen key #f)) (read-file fs path))) (seen (put seen key #t))
						(problem (and bv (read-problem path bv))))
					(cond
						((not bv) (loop (cdr todo) seen bad))
						(problem (write-stdout sys (string-append problem "\n")) (loop (cdr todo) seen (+ bad 1)))
						(else
							(loop
								(append
									(foldr append '()
										(map
											(λ (x)
												(if (member (caar x) '("core" "mm0" "out" "owl" "ya"))
													'()
													# the first root that has it, as the loader takes it
													(let ((p (find (λ (p) (or (get seen (string->symbol p) #f) (read-file fs p))) (map (λ (r) (string-append r "/" (join "/" (car x)) ".scm")) roots))))
														(if p (list p) '()))))
											(source-imports bv)))
									(cdr todo))
								seen bad))))))))
