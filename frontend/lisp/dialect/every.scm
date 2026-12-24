# Induction on a number K for a wff of K and of names that it quantifies over
(define-library (frontend lisp dialect every)
	(import (owl toplevel) (only (core form) assert-text def-text) (only (frontend sx text terms) at up))
	(export every induct)
	(begin
		(define (sym s . more) (string->symbol (foldr str "" (cons s more))))
		(define (add u kind name text proof) (put u 'decls (cons (list kind name 'local text proof) (get u 'decls '()))))
		(define (add-theorem u name binders stmt proof) (add u 'theorem name (assert-text "theorem" name binders stmt) (cons proof binders)))
		(define (typed names . type) (if (null? names) '() (list (append names type))))
		(define (applied name args) (fold (λ (s a) (str s " " a)) (str name) args))
		# in the unit U, for BODY of K and XS and the classes FIXED, `NAMEAll FIXED K`: BODY for all XS; and NAMEAt, BODY from it for
		# classes XS, with the proofs that these are sets
		(define (every u name fixed xs body)
			(lets ((all (applied (sym name "All") fixed)) (ys (map (λ (x) (sym x "1")) xs)) (n (length xs)) (hyps (map (λ (x) (sym "h" x)) xs))
					(join (λ (ps link) (let loop ((ps ps)) (if (null? (cdr ps)) (car ps) (link (car ps) (loop (cdr ps)))))))
					(eqs (join (map (λ (x) (str (sym x "1") " = " x)) xs) (λ (p q) (str p " /\\ (" q ")"))))
					(is (join (map (λ (i) (at n i)) (iota 1 1 (+ n 1))) (λ (p q) `(iand ,p ,q))))
					(of (λ (xs) (str "(" (apply body (cons "K" xs)) ")")))
					(u (add u 'def (sym name "All") (def-text (sym name "All") (append (typed fixed 'class) (list '(K class) (cons 'dummy (append xs '(set))))) 'wff
						(str (foldr (λ (x s) (str "A. " x " " s)) "" xs) (of xs))) #false))
					(u (add-theorem u (sym name "AllC") (append (typed fixed 'class) '((K K2 class))) (str "K = K2 -> (" all " K <-> " all " K2)") '(:steps (by congr))))
					(u (add-theorem u (sym name "OneC") (append (typed (append fixed (cons 'K xs)) 'class) (typed ys 'set)) (str eqs " -> (" (of ys) " <-> " (of xs) ")") '(:steps (by congr)))))
				(add-theorem u (sym name "At")
					(append (typed (append fixed (cons 'K xs)) 'class) (list (cons 'bound (append ys '(set)))) (zip (λ (x h) (list h (str "xSet " x))) xs hyps))
					(str all " K -> " (of xs))
					(foldr (λ (y p) `(!! opsUse ,(car y) (La1i ,(cdr y)) ,p))
						`(mpbid (Lsyl ,(sym name "OneC") ,is) ,(fold (λ (p y) `(Lsyl (!! eal ,y) ,p)) (up n) ys)) (zip cons ys hyps)))))
		# NAMEOf: `NAMEAll FIXED K` for each number K, from proofs ZERO of BODY at 0 and STEP of it at `ms k` from `pNat k /\ NAMEAll FIXED k`;
		# BINDERS are those of FIXED, and BOUNDS more names that the proofs bind. With G a wff, both are behind it
		(define (induct u name binders fixed xs bounds g zero step)
			(lets ((hyp? (λ (b) (string? (cadr b)))) (hyps (filter hyp? binders)) (binders (remove hyp? binders)) (c (sym name "AllC")) (each (λ (p) (foldr (λ (x p) `(!! iald ,x ,p)) p xs))) (all (str "pNat K -> " (applied (sym name "All") fixed) " K")))
				(add-theorem u (sym name "Of") (append binders (list '(K class) (cons 'bound (append '(j k) xs bounds '(set)))) hyps) (if g (str g " -> " all) all)
					(if g `(!! interpIndD j k ,c ,c ,c ,c ,(each zero) (exp ,(each step)))
						`(ax_mp tru (!! interpIndD j k ,c ,c ,c ,c ,(each `(La1i ,zero)) (exp (Lsyl ,(each step) (anim1 anr)))))))))))
