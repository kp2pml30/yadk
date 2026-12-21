# A unit of the logic of logic.mm0 and 3 tactics for the proof form (core steps), for steps-unit.scm
# and tests/steps.sh
(define-library (tests steps logic)
	(import (owl toplevel) (core file))
	(export F)
	(begin
		(define F (unit "logic"))
		(delimiter F #"(" #")")
		(sort F wff strict provable)
		(sort F nat)
		(term F im ((p q wff)) wff)
		(infixr F im #"->" 25)
		(term F an ((p q wff)) wff)
		(infixl F an #"/\" 34)
		(term F al ((bound x nat) (p (wff x))) wff)
		(term F P ((a nat)) wff)
		(term F zero () nat)
		(axiom F ax_1 ((a b wff)) #"a -> b -> a")
		(axiom F ax_2 ((a b c wff)) #"(a -> b -> c) -> (a -> b) -> a -> c")
		(axiom F ax_mp ((a b wff) (_ #"a -> b") (_ #"a")) #"b")
		(axiom F ax_an ((a b wff) (_ #"a") (_ #"b")) #"a /\ b")
		(axiom F ax_gen ((bound x nat) (p (wff x)) (_ #"p")) #"al x p")
		(axiom F ax_inst ((bound x nat) (a wff) (_ #"al x (P x -> a)")) #"a")
		(def F both ((a wff)) wff #"a /\ a")
		(set-option F extra-args (λ (e ps) (fold (λ (acc p) (list 'ax_mp acc p)) e ps)))

		# the first hypothesis or step that states the goal
		(tactic F assumption
			(λ (goal ctx args cert)
				(let ((h (find (λ (h) (equal? (cadr h) goal)) (get ctx 'hyps #f))))
					(if h (values (car h) #f) (values #f "no hypothesis states the goal")))))

		# (by conj H1 H2) proves a /\ b from H1 of a and H2 of b
		(tactic F conj
			(λ (goal ctx args cert)
				(if (= (length args) 2) (values (cons 'ax_an args) #f) (values #f "it takes 2 proofs"))))

		# A path from the hypotheses to a goal is read in preorder: intro drops the left side of an
		# implication, a hypothesis goes on with a path for each of its premises. (TERM . REST), REST
		# what is left of path, or #false when it does not lead to goal
		(define (follow goal hyps path)
			(cond
				((null? path) #f)
				((eq? (car path) 'intro)
					(let ((r (and (pair? goal) (eq? (car goal) 'im) (follow (caddr goal) hyps (cdr path)))))
						(and r (cons (list 'ax_mp 'ax_1 (car r)) (cdr r)))))
				((assq (car path) hyps)
					=> (λ (h)
						(let loop ((stmt (cadr h)) (term (car h)) (rest (cdr path)))
							(cond
								((equal? stmt goal) (cons term rest))
								((and (pair? stmt) (eq? (car stmt) 'im))
									(let ((r (follow (cadr stmt) hyps rest)))
										(and r (loop (caddr stmt) (list 'ax_mp term (car r)) (cdr r)))))
								(else #f)))))
				(else #f)))

		# a path to goal through at most depth hypotheses at a time, or #false
		(define (find-path goal hyps depth)
			(and (> depth 0)
				(or
					(any
						(λ (h)
							(let loop ((stmt (cadr h)) (path (list (car h))))
								(cond
									((equal? stmt goal) path)
									((and (pair? stmt) (eq? (car stmt) 'im))
										(let ((p (find-path (cadr stmt) hyps (- depth 1))))
											(and p (loop (caddr stmt) (append path p)))))
									(else #f))))
						hyps)
					(and (pair? goal) (eq? (car goal) 'im)
						(let ((p (find-path (caddr goal) hyps (- depth 1)))) (and p (cons 'intro p)))))))

		# the goal from the hypotheses by modus ponens; the certificate is the path
		(tactic F search
			(λ (goal ctx args cert)
				(lets ((hyps (get ctx 'hyps #f))
						(path (or cert (find-path goal hyps 5)))
						(r (and (list? path) (follow goal hyps path))))
					(cond
						((and r (null? (cdr r))) (values (car r) path))
						(cert (values #f "the path does not lead to the goal"))
						(else (values #f "no path of depth 5"))))))))
