# The types of the parts of what the compiler is to do, a theorem per form
(define-library (frontend sx baseline proof sim-parts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) open)
		(only (frontend sx baseline proof queue-calls) conj-at)
		(only (frontend sx baseline proof queue-loop) clash-nodes facts)
		(only (frontend sx baseline proof sim-steps) add thm-name)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-queue) F) frontend/sx/baseline/proof/sim-queue:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-parts"))
		(import-unit F frontend/sx/baseline/proof/sim-queue:F)

		# a type is its text and the proof that it is of equal classes
		(define (one t) (cons (string-append "sx_is" t " ") (λ (e) `(Lsyl ,(thm-name "congr_sx_is" t) ,e))))
		(define (list-of t) (cons (string-append "sx_isList sxt_" t " ") (λ (e) `(Lsyl congr_sx_isList (iand ,refl ,e)))))
		(define forms
			(list (cons 'dEval (map one '("SExp" "SEnv" "SKont"))) (cons 'dArgs (map one '("SExp" "SEnv" "SEnv" "SHead" "SKont"))) (cons 'dGive (map one '("SEnv" "SKont")))
				(cons 'dRows (cons (list-of "SRow") (map one '("SExp" "SEnv" "Nat")))) (cons 'dPats (cons (list-of "SAt") (map one '("SEnv" "Nat" "Nat" "Nat" "SExp"))))))
		(define (first n l) (if (= n 0) '() (cons (car l) (first (- n 1) (cdr l)))))
		(define (names form) (first (length (cdr form)) '(a b c d e f)))
		(define (typed F form)
			(let* ((own (car form)) (types (cdr form)) (n (length types)) (args (first n '(D1 D2 D3 D4 D5 D6)))
					(parts (zip (λ (t a) (string-append (car t) (symbol->string a))) types args))
					(part (λ (t i) `(mpbird ,((cdr t) `(Lsyl ,(thm-name "sx_" own "_inj" (string->symbol (number->string i))) ,(snd 'anr))) (Lsyl ,(conj-at n i) ,(fst 'anr))))))
				(add F (thm-name "sks" own "Ty") `((,@args class))
					(string-append "sx_isSDo (sx_" (symbol->string own) (foldr (λ (a s) (string-append " " (symbol->string a) s)) "" args) ") -> "
						(fold (λ (l r) (string-append "(" l " /\\ " r ")")) (car parts) (cdr parts)))
					(apply open (cons '(!! sksSDo a b c d e f m1 m2 m3 m4 m5 m6)
						(map (λ (f) (list (names f) (if (eq? (car f) own) (apply facts (zip part types (iota 1 1 (+ n 1)))) (clash-nodes own (car f) (snd 'anr))))) forms))))))
		(define F (fold typed F forms))))
