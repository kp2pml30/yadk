# Regions of the arena with more ends than those of the parts: `(between F TAG EXTRAS)` gives F with the lemmas of the order, named by TAG, the text of
# what is given, and what `by-parts` is for the parts. An extra (X BEFORE BEHIND) is a class that is not below BEFORE, an extra or a part, and not above the part
# BEHIND, if that isn't #false; BEFORE is what comes right before it. Given is `(pNat A /\ pNat Q) /\ (EXTRA /\ (EXTRA .. ))`, each
# `(pNat X /\ ~ paLT X BEFORE) /\ ~ paLT BEHIND X`, or without the end
(define-library (frontend lisp reader proof orders)
	(import (owl toplevel)
		(backend object proof tac)
		(only (backend baseline proof regions) regions)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof arena) parts part-at))
	(export between)
	(begin
		(define str string-append)
		(define (cat . xs) (string->symbol (apply str xs)))
		(define (inner lemma) `(Lsyl ,lemma anl))
		(define (between F tag extras)
			(define names (map car extras))
			(define extra? (λ (x) (memq x names)))
			(define (text x) (if (extra? x) (symbol->string x) (str "(lrc_" (symbol->string x) " A Q)")))
			# the ends in their order
			(define all
				(fold (λ (xs e) (foldr (λ (x r) (if (eq? x (cadr e)) (cons x (cons (car e) r)) (cons x r))) '() xs)) (map cat parts) extras))
			(define (line e)
				(let ((low (str "(pNat " (text (car e)) #" /\ ~ paLT " (text (car e)) " " (text (cadr e)) ")"))) (if (caddr e) (str "(" low #" /\ ~ paLT " (text (caddr e)) " " (text (car e)) ")") low)))
			(define given (str #"(pNat A /\ pNat Q) /\ " (foldr (λ (e r) (if r (str "(" (line e) #" /\ " r ")") (line e))) #false extras)))
			(define (line-of x)
				(let loop ((es extras) (p 'anr)) (cond ((eq? (car (car es)) x) (if (null? (cdr es)) p (fst p))) (else (loop (cdr es) (snd p))))))
			(define (low-of x) (if (caddr (assq x extras)) (fst (line-of x)) (line-of x)))
			(define (nat x) (if (extra? x) (fst (low-of x)) (inner (cat "lrc_nat_" (symbol->string x)))))
			# X and Y next to each other
			(define (next x y)
				(cond ((extra? y) (snd (low-of y))) ((extra? x) (snd (line-of x))) (else (inner (cat "lrc_" (symbol->string x) "_to_" (symbol->string y))))))
			(define binders (append '(A Q) names))
			(define (up-name x) (cat tag "_up_" (symbol->string x)))
			(define (pair-name x y) (cat tag "_" (symbol->string x) "_to_" (symbol->string y)))
			(define paired
				(let loop ((F F) (before '()) (xs all) (pairs '()))
					(if (null? xs) (cons F pairs)
						(let ((y (car xs)))
							(if (null? before) (loop F (list y) (cdr xs) pairs)
								(let* ((b (car before))
										(F (fold (λ (F x) (add-theorem F (pair-name x y) (list (append binders '(class))) (str given " -> ~ paLT " (text y) " " (text x))
											(if (eq? x b) (next b y) `(Lsyl lrcPartsUpTo (iand (iand (iand ,(nat x) ,(nat b)) ,(nat y)) (iand ,(pair-name x b) ,(next b y))))))) F before)))
									(loop F (cons y before) (cdr xs) (append (map (λ (x) (cons (cons x y) (pair-name x y))) before) pairs))))))))
			(define (up x) (if (extra? x) (up-name x) `(Lsyl ,(cat "lrc_up_" (symbol->string x)) (iand (Lsyl anl anl) anr))))
			(define done
				(fold (λ (F e)
					(let ((x (car e)) (b (cadr e)))
						(add-theorem F (up-name x) (list (append binders '(K class))) (str "(" given #") /\ (pNat K /\ ~ paLT blc_size_reader K) -> ~ paLT " (text x) " (pAdd A K)")
							`(Lsyl lrcPartsUpTo (iand (iand (iand (sylc pAddNat (Lsyl anl (Lsyl anl anl)) (Lsyl anl anr)) ,(inner (nat b))) ,(inner (nat x))) (iand ,(up b) ,(inner (snd (low-of x))))))))) (car paired) extras))
			(list done given (regions part-at (part-at "reader") '(Lsyl anl anl) (map (λ (x) (list x (nat x) (up x))) all) (cdr paired))))
))
