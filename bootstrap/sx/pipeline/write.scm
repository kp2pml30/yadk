# The source of a compiler's `main`: the library that ./pass.scm's value of it names, as text
#   (compiler-source C FROM GATE)   FROM is the file of the value, GATE the command that writes the source again
(define-library (bootstrap sx pipeline write)
	(import (owl toplevel) (bootstrap sx pipeline pass))
	(export compiler-source)
	(begin
		(define (append-map f l) (foldr (λ (x r) (append (f x) r)) '() l))
		(define (joined sep l) (if (null? l) "" (fold (λ (a b) (s a sep b)) (car l) (cdr l))))
		(define (once l) (reverse (fold (λ (out x) (if (member x out) out (cons x out))) '() l)))
		(define (line n) (list->string (cons 10 (map (λ (_) 9) (iota 0 1 n)))))

		(define (pattern p) (if (null? (cdr p)) (s "'" (str (car p))) (s "('" (joined " " (map str p)) ")")))
		(define (result head fields) (if (null? fields) (s "'" (str head)) (s "`(" (str head) (joined "" (map (λ (x) (s " ," (str x))) fields)) ")")))

		# the constructor of the error ERR, with the types of the fields that the refusal of the step has
		(define (error-shape step err)
			(let ((types (cdr (assq (car (step-no step)) (step-shapes step)))))
				(if (null? types) (s "'" (str err)) (s "('" (joined " " (map str (cons err types))) ")"))))

		# the calls from the variable V on, N tabs deep: the last one in 1 line
		(define (calls steps errors v n)
			(lets ((step (car steps)) (ok (step-ok step)) (last? (null? (cdr steps))) (out (if (null? (cdr ok)) v (cadr ok)))
					(head (s "(match (" (str (step-fn step)) " " (str v) ")"))
					(refused (s "(" (pattern (step-no step)) " " (result (car errors) (cdr (step-no step))) "))")))
				(if last?
					(s head " (" (pattern ok) " " (result 'ok (list out)) ") " refused)
					(lets ((deep? (pair? (cddr steps))) (rest (calls (cdr steps) (cdr errors) out (+ n 2))))
						(s head (line (+ n 1)) "(" (pattern ok) (if deep? (line (+ n 2)) " ") rest ")" (line (+ n 1)) refused)))))

		(define (compiler-source c from gate)
			(lets ((steps (append-map part-steps (compiler-parts c))) (errors (compiler-errors c)) (main (str (compiler-main c)))
					(name (str (compiler-name c))) (shapes (once (zip error-shape steps errors)))
					(type (s "(or ('ok (List Nat)) " (joined " " shapes) ")")))
				(s "# The octets of a text to those of an ELF. Written by `" gate "`, not by hand," (line 0)
					"# from " from (line 0) (line 0) "(define-library " (str (compiler-lib c))
					(line 1) "(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base)"
					(line 2) (joined (line 2) (map str (once (map step-lib steps)))) ")"
					(line 1) "(export " name " " main ")"
					(line 1) "(begin"
					(line 2) "(define-sx " name " " (str (once (map step-name steps)))
					(line 3) "# " (compiler-note c)
					(line 3) "(define-type " (str (compiler-type c)) (if (= 1 (length shapes)) " " (line 4)) type ")"
					(line 3) "(define-fn (" main " (text (List Nat))) " (str (compiler-type c))
					(line 4) (calls steps errors 'text 4) "))))" (line 0))))))
