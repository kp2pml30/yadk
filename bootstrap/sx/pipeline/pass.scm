# Passes of compilers as values, and compilers as lists of them. Nothing here is trusted: ./write.scm makes the SX `main` of a
# compiler, ./prove.scm its theorem, which the checker checks
#   (language MEANS EQ)     MEANS maps the text of a term to that of its histories; EQ proves P = Q -> MEANS P = MEANS Q, for
#                           the source of a compiler only
#   (step LIB NAME PROGRAM FN OK NO)  1 call of FN, a function of PROGRAM, which LIB defines as NAME. OK and NO are the
#                           constructors of its result with names for their fields; OK without a field keeps the input
#   (pass IN OUT STEP PROOF)  PROOF gives `refines (OUT Y) (IN X)` from (what KEY ...), of which ./prove.scm says more
#   (front OUT SAYS STEP ...)  from octets to OUT. SAYS is (TEXT EQ PROOF): what holds of the program P, as (TEXT P), and that
#                           equal programs have it both
#   (check LANGUAGE STEP)   takes a program or refuses it, and says that it took it
#   (then A B)              a pass again, if B takes what A gives
#   (compiler LIB NAME MAIN TYPE NOTE (PASS ERROR ...) ...)  a constructor of TYPE for each step that refuses; NOTE is a comment
(define-library (bootstrap sx pipeline pass)
	(import (owl toplevel) (bootstrap sx lang sx))
	(export language means means-eq step step-lib step-name step-fn step-ok step-no step-takes step-gives step-shapes
		pass front check then part-in part-out part-steps part-says part-proof
		compiler compiler-lib compiler-name compiler-main compiler-type compiler-note compiler-parts compiler-errors s mm)
	(begin
		(define (s . l) (foldr string-append "" l))
		(define (mm x) (symbol->string (sx-mangle x)))
		(define (append-map f l) (foldr (λ (x r) (append (f x) r)) '() l))

		(define language (λ l l))
		(define (means l x) ((car l) x))
		(define means-eq cadr)

		(define (step lib name program fn ok no)
			(lets ((all (cons program (sx-program-deps program)))
					(f (find (λ (f) (eq? (sx-fn-name f) fn)) (append-map sx-program-fns all)))
					(takes (cadr (car (sx-fn-params f)))) (gives (sx-fn-result f))
					(type (find (λ (t) (eq? (sx-type-name t) (if (pair? gives) (car gives) gives))) (append-map sx-program-types all))))
				(list lib name fn ok no takes gives (sx-type-shapes type))))
		(define (field i) (λ (l) (list-ref l i)))
		(define step-lib (field 0))
		(define step-name (field 1))
		(define step-fn (field 2))
		(define step-ok (field 3))
		(define step-no (field 4))
		(define step-takes (field 5))
		(define step-gives (field 6))
		(define step-shapes (field 7))

		# a pass is the list of its parts, (IN OUT STEPS SAYS PROOF), with SAYS or PROOF
		(define (pass in out step proof) (list (list in out (list step) #false proof)))
		(define texts (language (λ (x) (s "the text " x))))
		(define (front out says . steps) (list (list texts out steps says #false)))
		(define (check l step)
			(let ((fn (mm (step-fn step))) (ok (mm (car (step-ok step)))))
				(list (list l l (list step)
					(list (λ (p) (s fn " " p " = sx_" ok)) (list 'Lsyl 'Teqeq1 (string->symbol (string-append fn "Eq"))) (λ (what) (what 'eq)))
					#false))))
		(define part-in (field 0))
		(define part-out (field 1))
		(define part-steps (field 2))
		(define part-says (field 3))
		(define part-proof (field 4))

		(define (then a b)
			(lets ((gives (part-out (last a #false))) (takes (part-in (car b))) (fn (λ (part) (step-fn (car (part-steps part))))))
				(if (equal? (means gives "X") (means takes "X"))
					(append a b)
					(error "pipeline: no joint:"
						(list (fn (last a #false)) 'gives (means gives "X") (fn (car b)) 'takes (means takes "X"))))))

		(define (compiler lib name main type note . passes)
			(lets ((parts (fold then (caar passes) (map car (cdr passes)))) (errors (append-map cdr passes)))
				(if (= (length errors) (length (append-map part-steps parts)))
					(list lib name main type note parts errors)
					(error "pipeline: not 1 error for each step of" main))))
		(define compiler-lib (field 0))
		(define compiler-name (field 1))
		(define compiler-main (field 2))
		(define compiler-type (field 3))
		(define compiler-note (field 4))
		(define compiler-parts (field 5))
		(define compiler-errors (field 6))))
