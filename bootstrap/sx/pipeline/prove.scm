# The theorem of a compiler from those of its passes (./pass.scm): a compile that succeeds went through a value of each pass
#   (compiler-correct F C NAME)  the unit F with NAME, for the program P of the text I and the octets O:
#                 sx_isList abs_byte I -> MAIN I = sx_ok O -> E. p (SAYS p /\ refines (MEANS O) (MEANS p))
#                 F needs the exports of the compiler, `abs_octSeq` and what the proofs of the passes use
#   (compiler-run C)    in a unit behind that, what is known of a run, by (KEY [FN]), a proof from sx_isList abs_byte I /\
#                 MAIN I = sx_ok O. FN is the function of a step, the last one if left out:
#     in out      the type of its argument, and of what it gives
#     eq          FN of its argument is OK of what it gives
#     refines     of the pass that ends with FN
# The PROOF of a pass gets such a procedure for its own steps, with `octets`, the type of I, and `in-set`, `out-set`
(define-library (bootstrap sx pipeline prove)
	(import (owl toplevel) (only (core form) assert-text) (bootstrap sx pipeline pass) (only (bootstrap sx enc gen) sx-sym-ne))
	(export compiler-correct compiler-run)
	(begin
		(define (append-map f l) (foldr (λ (x r) (append (f x) r)) '() l))
		(define (named . l) (string->symbol (foldr string-append "" l)))
		(define (add u name vis binders stmt proof)
			(put u 'decls (cons (list 'theorem name vis (assert-text "theorem" name binders stmt) (cons proof binders)) (get u 'decls '()))))
		(define (has? u name) (find (λ (d) (eq? (cadr d) name)) (get u 'decls '())))
		(define (sym p) `(Lsyl Teqcom ,p))
		# hypothesis I of D behind the first one, in a context that nests to the left
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (conj l) (if (null? (cdr l)) (car l) (s (car l) " /\\ (" (conj (cdr l)) ")")))
		# part K of N of what P proves, a conjunction as `conj` has it
		(define (part k n p)
			(cond ((= n 1) p) ((= k 0) `(Lsyl anl ,p)) (else (part (- k 1) (- n 1) `(Lsyl anr ,p)))))

		# --Types of SX as MM0

		(define (class t) (if (pair? t) (s "(" (class (car t)) (foldr (λ (a r) (s " " (class a) r)) "" (cdr t)) ")") (s "sxt_" (mm t))))
		(define (typed t x) (if (pair? t) (s "sx_is" (mm (car t)) (foldr (λ (a r) (s " " (class a) r)) "" (cdr t)) " " x) (s "sx_is" (mm t) " " x)))
		(define (head t) (mm (if (pair? t) (car t) t)))

		# --A value of a result type by its head

		(define hd '(La1i (ax_mp sx_headNode Teqcom)))
		(define (nested n p) (if (= n 0) p `(ax_mp ws_setSet ,(nested (- n 1) p))))
		# the shapes of a type as the theorems of its export have them: constants first
		(define (rule-order shapes) (let ((constant? (λ (d) (null? (cdr d))))) (append (filter constant? shapes) (remove constant? shapes))))
		# NAMEis_C: of X with the head C, X = C (sx_arg1 X), or X = C; NAMEin_C: sx_arg1 X e. T
		(define (add-result u name step)
			(lets ((t (step-gives step)) (c (car (step-ok step))) (shapes (rule-order (step-shapes step))) (T (if (pair? t) " T" ""))
					(binders (if (pair? t) '((T X class)) '((X class)))) (isC (named name "is_" (mm c)))
					(from (s "sx_is" (head t) T " X -> sx_head X = sym_" (mm c) " -> "))
					(inverse (λ (value)
						# in the context X = D, or the head and fields of X, of the case D
						(define (case d)
							`(exp ,(cond
								((eq? (car d) c) value)
								((null? (cdr d)) `(sylc absurd (La1i ,(sx-sym-ne (car d) c)) (mEqTrd ,hd (mEqTrd ,(sym '(Lsyl sx_headEq anr)) (Lsyl anr anl)))))
								(else `(sylc absurd (La1i ,(sx-sym-ne (car d) c)) (mEqTrd ,(sym '(Lsyl anl anr)) (Lsyl anr anl)))))))
						`(exp (Lmpd (Lsyl ,(named "sx_is" (head t) "Inv") anl)
							,(let loop ((l shapes)) (if (null? (cdr l)) (case (car l)) `(eord ,(case (car l)) ,(loop (cdr l))))))))))
				(if (null? (cdr (step-ok step)))
					(add u isC 'local binders (s from "X = sx_" (mm c)) (inverse 'anr))
					(lets ((cg (named name "cg_" (mm c))) (abI `(!! sx_abI w u ,cg))
							(is (λ (x) (s "(sx_head " x " = sym_" (mm c) " -> " x " = sx_" (mm c) " (sx_arg1 " x "))")))
							(set (λ (d) (nested (length (cdr d)) (named "sx_" (mm (car d)) "_set"))))
							(value `(La1i (ax_mp (ax_mp sx_arg1Node ,(named "sx_" (mm c) "_eq")) Teqcom)))
							(other (λ (d) `(Lsyl (ax_mp ,(sx-sym-ne (car d) c) absurd) (mEqTrd ,hd Lid))))
							(case (λ (d)
								(if (null? (cdr d)) `(ax_mp ,(other d) (ax_mp ,(set d) ,abI))
									(fold (λ (p _) (list 'exp p)) `(sylc ,abI (La1i ,(set d)) (La1i ,(if (eq? (car d) c) value (other d)))) (cddr d)))))
							(vars (take '(a b c d) (fold max 0 (map (λ (d) (length (cdr d))) shapes))))
							(u (add u cg 'local '((A B class)) (s "A = B -> (" (is "A") " <-> " (is "B") ")") '(:steps (by congr))))
							(u (add u isC 'local binders (s "sx_is" (head t) T " X -> " (is "X"))
								`(Lsyl (!! sx_abE w u ,cg) (!! ,(named "sx_is" (head t) "Ind") ,@vars ,@(map case shapes))))))
						(add u (named name "in_" (mm c)) 'local binders (s from "sx_arg1 X e. T") (inverse '(Lsyl anr anr)))))))

		# --The facts of a run: ((KEY . FN) STATEMENT PROOF), PROOF made from a procedure that proves an earlier statement

		(define (name-of c) (s (mm (compiler-main c)) "P"))
		(define (run-of c) (s (mm (compiler-main c)) " I = sx_ok O"))

		(define (step-facts name step v end)
			(lets ((fn (step-fn step)) (ok (step-ok step)) (c (mm (car ok))) (t (step-gives step)) (r (s "(" (mm fn) " " v ")"))
					(value (s "(sx_arg1 " r ")")) (w (cond ((null? (cdr ok)) v) (end "O") (else value)))
					(in (typed (step-takes step) v)) (type (typed t r)) (is (s "sx_head " r " = sym_" c))
					(by (λ (lemma have) `(sylc ,(named name lemma c) ,(have type) ,(have is)))))
				(append
					(list (list (cons 'in fn) in #false)
						(list (cons 'type fn) type (λ (have) `(Lsyl ,(named (mm fn) "Ty") ,(have in))))
						(list (cons 'eq fn) (s r " = sx_" c (if (null? (cdr ok)) "" (s " " w)))
							(λ (have) (if end `(mEqTrd ,(by "is_" have) (Lsyl ,(named "sx_" c "_eq") ,(have end))) (by "is_" have)))))
					(if (null? (cdr ok)) '()
						(list (list (cons 'out fn) (typed (cadr t) w)
							(λ (have)
								(let ((p (list 'Lsyl (named "sx_is" (head (cadr t)) "_elE") (by "in_" have))))
									(if end `(mpbid (Lsyl sx_indCong ,(have end)) ,p) p)))))))))

		# the statement of the fact KEY of FN
		(define (stated facts key fn)
			(let ((f (find (λ (f) (equal? (car f) (cons key fn))) facts))) (if f (cadr f) (error "pipeline: no fact" (list key fn)))))
		(define (known facts have fn)
			(λ (key . of)
				(lets ((fn (if (null? of) fn (car of))) (proof (λ (key) (have (stated facts key fn)))))
					(case key
						((octets) (have "sx_isList abs_byte I"))
						((in-set) `(Lsyl sx_indSet ,(proof 'in)))
						((out-set) `(Lsyl sx_indSet ,(proof 'out)))
						(else (proof key))))))

		(define (result v step) (if (null? (cdr (step-ok step))) v (s "(sx_arg1 (" (mm (step-fn step)) " " v "))")))
		# the facts, with the variables of the passes in V, and the text of the program
		(define (compiler-facts c)
			(lets ((name (name-of c)) (parts (compiler-parts c)) (steps (append-map part-steps parts)) (final (last steps #false))
					(end (s (fold result "I" steps) " = O"))
					(heads (let loop ((v "I") (l steps))
						(if (null? l) (list (s "sx_ok " (fold result "I" steps) " = sx_ok O"))
							(cons (s "sx_head (" (mm (step-fn (car l))) " " v ") = sym_" (mm (car (step-ok (car l))))) (loop (result v (car l)) (cdr l))))))
					(n (length heads)) (run (conj heads)))
				(let loop ((parts parts) (v "I") (program #false)
						(facts (append
							(list (list 'run run (λ (have) `(Lsyl ,(named name "run") ,(have (run-of c)))))
								(list 'octets "sx_isList sxt_Nat I" (λ (have) `(Lsyl anl (Lsyl abs_octSeq ,(have "sx_isList abs_byte I"))))))
							(zip (λ (h k) (list 'head h (λ (have) (part k n (have run))))) heads (iota 0 1 n))
							(list (list 'end end (λ (have) `(Lsyl sx_ok_inj1 ,(have (last heads #false)))))))))
					(if (null? parts) (values facts program)
						(lets ((p (car parts)) (fn (step-fn (last (part-steps p) #false)))
								(w facts
									(fold2 (λ (v facts step) (values (result v step) (append facts (step-facts name step v (and (eq? step final) end)))))
										v facts (part-steps p)))
								(program (or program w)) (out (if (null? (cdr parts)) "O" w))
								(fact (if (part-says p)
									(list (cons 'says fn) ((car (part-says p)) w) (λ (have) ((caddr (part-says p)) (known facts have fn))))
									(list (cons 'refines fn) (s "refines (" (means (part-out p) out) ") (" (means (part-in p) v) ")")
										(λ (have) ((part-proof p) (known facts have fn)))))))
							(loop (cdr parts) w program (append facts (list fact))))))))

		(define (fact-proof f) (caddr f))
		(define (proved facts) (filter fact-proof facts))
		(define (compiler-run c)
			(lets ((facts _ (compiler-facts c)) (l (map cadr (proved facts))) (n (length l))
					(place (λ (x) (let loop ((l l) (k 0)) (cond ((null? l) (error "pipeline: nothing gives" x)) ((equal? (car l) x) k) (else (loop (cdr l) (+ k 1))))))))
				(known facts (λ (x) (part (place x) n `(sylc (!! ,(named (name-of c) "facts") d) anl anr)))
					(step-fn (last (part-steps (last (compiler-parts c) #false)) #false)))))

		# each fact is put behind the context once, so that the proof stays short
		(define (facts-proof facts run)
			(let loop ((l facts) (d 1) (seen (list (cons run 1))))
				(if (null? l)
					(let all ((k 2)) (if (= k d) (at d k) `(iand ,(at d k) ,(all (+ k 1)))))
					(lets ((have (λ (x)
							(let ((k (assoc x seen)))
								(cond (k (at d (cdr k))) ((equal? x "sx_isList abs_byte I") (up d)) (else (error "pipeline: nothing gives" x)))))))
						`(Lmpd ,((fact-proof (car l)) have) (exp ,(loop (cdr l) (+ d 1) (cons (cons (cadr (car l)) (+ d 1)) seen))))))))

		(define (compiler-correct u c name)
			(lets ((pre (name-of c)) (facts program (compiler-facts c)) (parts (compiler-parts c)) (run (compiler-run c))
					(steps (append-map part-steps parts)) (l (proved facts))
					(from (s "sx_isList abs_byte I -> " (run-of c) " -> "))
					(says (filter part-says parts)) (passes (remove part-says parts)) (fn (λ (p) (step-fn (last (part-steps p) #false))))
					(source (part-in (car passes)))
					(body (λ (p)
						(s "(" (fold (λ (a b) (s "(" a " /\\ " b ")")) ((car (part-says (car says))) p) (map (λ (x) ((car (part-says x)) p)) (cdr says)))
							" /\\ refines (" (means (part-out (last parts #false)) "O") ") (" (means source p) "))")))
					(join (λ (f l) (fold (λ (a b) (f a b)) (car l) (cdr l))))
					(refused (λ (err) `(,(named pre "if") (mtbir (ax_mp sx_headNode Teqeq1) ,(sx-sym-ne err 'ok)))))
					(errors (reverse (compiler-errors c)))
					(u (fold (λ (u step) (if (has? u (named pre "is_" (mm (car (step-ok step))))) u (add-result u pre step))) u steps))
					(u (add u (named pre "if") 'local '((p wff) (A E O class) (h "~ sx_head E = sym_ok")) "ws_if p A E = sx_ok O -> p /\\ A = sx_ok O"
						`(casesd (exp (iand anr (mEqTrd ,(sym '(Lsyl ws_ifT anr)) anl)))
							(exp (sylc absurd (La1i h) (mEqTrd (Lsyl sx_headEq (mEqTrd ,(sym '(Lsyl ws_ifF anr)) anl)) (La1i sx_headNode)))))))
					(u (add u (named pre "run") 'local '((I O class)) (s (run-of c) " -> " (cadr (car facts)))
						(fold (λ (p err) `(Lsyl (iand anl (Lsyl ,p anr)) ,(refused err))) (refused (car errors)) (cdr errors))))
					(u (add u (named pre "facts") 'local '((I O class) (bound d set)) (s from "(" (conj (map cadr l)) ")") (list 'exp (facts-proof l (run-of c)))))
					(u (add u (named pre "ex") 'local '((A class) (bound x set) (P (wff x)) (q wff) (h "x = A -> (P <-> q)")) "ws_isSet A -> q -> E. x P"
						'(Lcom12 @ !! eximd x @ Lcom12 @ bi2d h)))
					(u (add u (named pre "ref") 'local '((T A B class)) "A = B -> (refines T A <-> refines T B)" '(:steps (by congr))))
					(u (add u (named pre "body") 'local '((I O P Q class) (bound d set)) (s "P = Q -> (" (body "P") " <-> " (body "Q") ")")
						`(aneqd ,(join (λ (a b) `(aneqd ,a ,b)) (map (λ (x) (cadr (part-says x))) says)) (Lsyl ,(named pre "ref") ,(means-eq source))))))
				(add u name 'pub '((I O class) (bound d p set)) (s from "E. p " (body "p"))
					`(exp (Lmpd (iand ,(join (λ (a b) `(iand ,a ,b)) (map (λ (x) (run 'says (fn x))) says))
							,(join (λ (a b) `(sylc refines_trans ,b ,a)) (map (λ (x) (run 'refines (fn x))) passes)))
						(Lsyl (!! ,(named pre "ex") p (!! ,(named pre "body") d)) ,(run 'in-set (fn (car passes)))))))))))
