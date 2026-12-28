# Pure fallback on closed G -> T. Return a complete preterm, #f, or a stop reason.
(define-library (logic zf disjunction)
	(import (owl toplevel))
	(export disjunction)
	(begin
		(define (head? e op) (and (pair? e) (eq? (car e) op)))

		(define (weaken p n)
			(if (= n 0) p (weaken (list 'anwl p) (- n 1))))

		# Entries carry a proof at their introduction depth. Append each new
		# breadth-first index after inherited facts, queuing only fresh cases.
		(define (extend facts cases depth e p fuel)
			(let loop ((todo (list (list e p depth))) (next '()) (out '()) (ors '()) (fuel fuel))
				(cond ((and (null? todo) (null? next))
						(values (append facts (reverse out)) (append cases (reverse ors)) fuel))
					((= fuel 0) (values #f #f #f))
					((null? todo) (loop (reverse next) '() out ors fuel))
					(else
						(lets ((f (car todo)) (e (car f)) (p (cadr f)))
							(loop (cdr todo)
								(if (head? e 'wa)
									(cons (list (caddr e) (list 'anrd p) depth)
										(cons (list (cadr e) (list 'anld p) depth) next)) next)
								(cons f out) (if (head? e 'or) (cons f ors) ors) (- fuel 1)))))))

		(define (at f depth) (weaken (cadr f) (- depth (caddr f))))

		# Try the whole target before splitting any context. Failed choices
		# spend fuel too; #f fuel means a cut, not an ordinary miss.
		(define (assemble facts named depth t fuel)
			(cond ((= fuel 0) (values #f #f))
				((assoc t facts) => (λ (f) (values (at f depth) (- fuel 1))))
				((named t) => (λ (p) (values (weaken p depth) (- fuel 1))))
				((head? t 'wa)
					(lets ((l fuel (assemble facts named depth (cadr t) (- fuel 1))))
						(if l
							(lets ((r fuel (assemble facts named depth (caddr t) fuel)))
								(values (and r (list 'iand l r)) fuel))
							(values #f fuel))))
				((head? t 'or)
					(lets ((l fuel (assemble facts named depth (cadr t) (- fuel 1))))
						(cond (l (values (list 'orld l) fuel))
							((not fuel) (values #f #f))
							(else
								(lets ((r fuel (assemble facts named depth (caddr t) fuel)))
									(values (and r (list 'orrd r)) fuel))))))
				(else (values #f (- fuel 1)))))

		(define (disjunction g t named available?)
			(define (search facts cases depth fuel splits)
				(define (branch side fuel splits)
					(lets ((fs cs fuel (extend facts (cdr cases) (+ depth 1) side 'anr fuel)))
						(search fs cs (+ depth 1) fuel splits)))
				(lets ((p fuel (if fuel (assemble facts named depth t fuel) (values #f #f))))
					(cond ((or p (not fuel) (null? cases)) (values p fuel splits))
						((or (= depth 8) (= splits 0)) (values #f #f splits))
						(else
							(lets ((f (car cases)) (e (car f))
								(l fuel splits (branch (cadr e) fuel (- splits 1))))
								(if l
									(lets ((r fuel splits (branch (caddr e) fuel splits)))
										(values (and r (list 'Lmpd (at f depth) (list 'eorda l r))) fuel splits))
									(values #f fuel splits)))))))

			# Named leaves are hypotheses, not construction theorems.
			(define (check p n)
				(cond ((or (not n) (string? n)) n)
					((= n 0) "disjunction proof limit reached")
					((pair? p) (and (available? (car p))
						(let loop ((qs (cdr p)) (n (- n 1)))
							(if (null? qs) n (loop (cdr qs) (check (car qs) n))))))
					(else (and (or (not (memq p '(anr Lid))) (available? p)) (- n 1)))))
			(lets ((facts cases fuel (extend '() '() 0 g 'Lid 512))
				(p fuel splits (search facts cases 0 fuel 32)))
				(cond ((not fuel) (values #f "disjunction search limit reached"))
					((not p) (values #f #f))
					(else
						(let ((n (check p 4096)))
							(cond ((not n) (values #f "disjunction theorem unavailable or shadowed"))
								((string? n) (values #f n))
								(else (values p #f))))))))))
