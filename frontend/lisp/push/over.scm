# A theorem over sets, for classes that are sets: `N` as `NAt`, with a hypothesis `hV` for each variable V
(define-library (frontend lisp push over)
	(import (owl toplevel) (only (core form) assert-text) (only (frontend sx text terms) at))
	(export over-classes)
	(begin
		(define (set-name v) (string->symbol (str v "1")))
		# STMT with the names VS for the sets
		(define (over-sets vs stmt)
			(let ((word (λ (w) (let ((v (string->symbol (list->string w)))) (string->list (str (if (memq v vs) (set-name v) v)))))))
				(let loop ((l (string->list stmt)) (w '()) (out '()))
					(let ((done (λ () (if (null? w) out (append (reverse (word (reverse w))) out)))))
						(cond
							((null? l) (list->string (reverse (done))))
							((memq (car l) '(#\space #\( #\))) (loop (cdr l) '() (cons (car l) (done))))
							(else (loop (cdr l) (cons (car l) w) out)))))))
		(define (add u name binders stmt proof) (put u 'decls (cons (list 'theorem name 'local (assert-text "theorem" name binders stmt) (cons proof binders)) (get u 'decls '()))))
		# the unit U with this of the theorem `(NAME VS STMT)`, whose first binders are FIXED, for `fold`
		(define (over-classes fixed)
			(λ (u row)
				(lets ((name (car row)) (vs (cadr row)) (stmt (caddr row)) (n (length vs)) (cong (string->symbol (str name "C")))
						(classes (map (λ (v) (list v 'class)) (append fixed vs))) (hyp (λ (v) (string->symbol (str "h" v))))
						(all-eqs (foldr (λ (v s) (let ((e (str (set-name v) " = " v))) (if s (str e " /\\ (" s ")") e))) #false vs)))
					(add
						(add u cong (append classes (map (λ (v) (list (set-name v) 'set)) vs)) (str all-eqs " -> ((" (over-sets vs stmt) ") <-> (" stmt "))") '(:steps (by congr)))
						(string->symbol (str name "At")) (append classes (map (λ (v) (list (hyp v) (str "xSet " v))) vs)) stmt
						(list 'ax_mp 'tru
							(foldr (λ (v p) `(!! opsUse ,(set-name v) (La1i ,(hyp v)) ,p))
								`(mpbid (Lsyl ,cong ,(let loop ((i 1)) (if (= i n) (at n i) `(iand ,(at n i) ,(loop (+ i 1)))))) (La1i ,name))
								vs))))))))
