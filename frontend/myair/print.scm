# Blocks as YAIR text: 1 item in a line, the arms of a branch deeper than it
(define-library (frontend myair print)
	(import (owl toplevel) (only (frontend myair expand) block-name block-params block-items strip))
	(export print-blocks)
	(begin
		# each has the characters R behind it
		(define (text s r) (foldr cons r (string->list s)))
		# deeper than 16 no line is moved further: the text of a deep nest would be quadratic
		(define (line depth r) (cons #\newline (foldr cons r (map (λ (_) #\tab) (iota 0 1 (min depth 16))))))
		(define (item i depth r)
			(define (arm items r)
				(line (+ depth 1)
					(text "("
						(if (null? items) (text ")" r)
							(item (car items) (+ depth 2) (foldr (λ (i r) (line (+ depth 2) (item i (+ depth 2) r))) (text ")" r) (cdr items)))))))
			(if (eq? (car i) 'branch)
				(text (str "(branch " (cadr i)) (arm (caddr i) (arm (cadddr i) (text ")" r))))
				(text (str i) r)))
		(define (print-block b r)
			(text (str "\n(block " (block-name b) " " (map (λ (p) (list (car p) (cdr p))) (block-params b)))
				(foldr (λ (i r) (line 1 (item i 1 r))) (text ")\n" r) (map strip (block-items b)))))
		(define (print-blocks bs) (list->string (foldr print-block '() bs)))))
