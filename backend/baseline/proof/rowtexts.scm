# The texts of the rows of both halves: a row's item and record, its lift, and the classes and sets that a text names
(define-library (backend baseline proof rowtexts)
	(import (owl toplevel)
		(only (model amd64 mem sem) bkM-lt)
		(backend object proof tac)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) offset))
	(export named-in hyp item-of record-of lifts made opens-not)
	(begin
		(define str string-append)
		(define (tokens s)
			(let loop ((cs (string->list s)) (word '()) (out '()))
				(let ((put (if (null? word) out (cons (string->symbol (list->string (reverse word))) out))))
					(cond ((null? cs) put) ((memq (car cs) '(32 40 41)) (loop (cdr cs) '() put)) (else (loop (cdr cs) (cons (car cs) word) out))))))
		# those of XS that TEXT names, in the order of XS
		(define (named-in text xs) (let ((ts (tokens text))) (filter (λ (x) (memq x ts)) xs)))
		(define (hyp v) (string->symbol (str "h" (symbol->string v))))

		# --The item of the op OP with FIELDS, its record with COUNT words, and what the machine does with them. What the loop knows is `Y`, then what the row makes KNOWN
		(define (item-of op fields) (str "(blt_put blc_" (mm0-name op) (foldr (λ (f r) (str " " (car f) r)) "" fields) ")"))
		(define (record-of item count) (str "(blt_with " item " " count " X)"))
		(define (lifts op item count js steps)
			(λ (known-as grown y y-then)
				(str "blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs (blr_lispPlaces A) (" known-as " A) (" grown " A) Lo " item " " count " X Is " y " Un " js " " y-then
					" Rn " steps " mz bln_" (mm0-name (str "row-" (substring op 3 (string-length op)))) " P L R N b")))
		(define (made known) (str "(yb_set Y blr_lispKey " known ")"))

		# an item of OP starts no block
		(define (opens-not op fields-set top-set)
			(let ((op-is (offset (str "blc_" op))))
				`(Lsyl (blz_opensNot ,(num op-is) ,fields-set ,top-set ,@(map (λ (o) (ne op-is (offset o))) '("blc_op-block" "blc_any-block" "blc_op-start")) ,(bkM-lt (offset "blc_op-rest") op-is)) (La1i tru))))
	))
