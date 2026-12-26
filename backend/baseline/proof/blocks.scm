# The blocks of the compiler as terms, from code.scm. backend/baseline/tests/blocks.scm writes that and blocks.mm0
#
# Of the block NAME, `next-record` as `next_record` and `a+1` as `a_1`: `bln_NAME` is its number, `blb_NAME` its body, in which other blocks
# are named by their `bln_`, and `blb_at_NAME` says that a program with `blb_has` has it. `blf_FIELD` is the offset of a field of the arena,
# `blf_STRUCT_FIELD` that of another struct, `blc_NAME` the number of a `define` and `blc_size_STRUCT` a size: lemmas use these names only
(define-library (backend baseline proof blocks)
	(import (owl toplevel)
		(core file)
		(only (core form) def-text assert-text)
		(only (frontend sx baseline proof blocks) body-text number-text types-text)
		(only (backend baseline proof code) baseline-numbers baseline-rows baseline-code)
		(prefix (only (frontend sx baseline proof blocks) F) frontend/sx/baseline/proof/blocks:))
	(export F baseline-statements table-rows mm0-name code-text code-types)
	(begin
		(define str string-append)
		(define (mm0-name s) (list->string (map (λ (c) (if (memq c '(#\- #\+)) #\_ c)) (string->list s))))
		(define (named prefix s) (str prefix (mm0-name s)))
		(define (code-types ts) (types-text (map (λ (t) (if (eq? (car t) 'bBv) (cons 'oBv (cdr t)) t)) ts)))
		# the body K, where LABEL gives the name of a block's number
		(define (joined parts) (list->string (foldr (λ (s r) (append (string->list s) r)) '() parts)))
		(define (text label k)
			(define (jump k) (let ((s (body-text 0 (list 'oJump 0 (caddr k)) #false))) (substring s 11 (string-length s))))
			# the text of K without that of what follows, which is a hole here, and its last parenthesis
			(define (front k at) (let ((s (body-text 0 k (cons (list-ref k at) "")))) (substring s 0 (- (string-length s) 1))))
			(joined
				(let go ((k k) (out '()))
					(define (with op) (cons (str "(yb_let " (number-text (cadr k)) " " op " ") (go (cadddr k) (cons ")" out))))
					(case (car k)
						# a body that has a name
						((oName) (cons (cadr k) out))
						((oJump) (cons (str "(yb_jump " (label (cadr k)) (jump k)) out))
						((oBranch) (cons (str "(yb_branch " (number-text (cadr k)) " ") (go (caddr k) (cons " " (go (cadddr k) (cons ")" out))))))
						((oDo) (cons (front k 2) (go (caddr k) (cons ")" out))))
						((oLet)
							(let* ((f (caddr k)) (g (if (eq? (car f) 'oB) (cadr f) f)))
								(case (car g)
									((oAddr) (with (str "(yb_addr " (label (cadr g)) ")")))
									((bWord) (with (str "(code_ptr_word " (number-text (cadr g)) ")")))
									((bCode) (with (str "(code_ptr_code " (code-types (cadr g)) " " (number-text (caddr g)) ")")))
									(else (cons (front k 3) (go (cadddr k) (cons ")" out)))))))
						(else (cons (body-text 0 k #false) out))))))
		(define (label-of names) (λ (n) (or (get names n #false) (number-text n))))
		(define (numbers-names bs) (fold (λ (ff b) (put ff (cadr b) (named "bln_" (car b)))) empty bs))
		(define label (label-of (numbers-names baseline-code)))
		# the text of a body of code.scm
		(define (code-text k) (text label k))
		# as many as go in 1 definition
		(define group 20)
		(define (groups bs) (if (null? bs) '() (if (< (length bs) (+ group 1)) (list bs) (cons (take bs group) (groups (drop bs group))))))
		(define (both xs) (if (null? (cdr xs)) (car xs) (str "(" (car xs) " /\\ " (both (cdr xs)) ")")))
		(define (has b) (str "pr " (named "bln_" (car b)) " (pr " (types-text (caddr b)) " " (named "blb_" (car b)) ") e. P"))
		(define (lasts i p) (if (= i 0) p `(Lsyl anr ,(lasts (- i 1) p))))
		# the rows (NUMBER . BLOCK) of the table NAME among ROWS, each (TABLE NUMBER . BLOCK)
		(define (table-rows name rows) (map cdr (filter (λ (r) (equal? (car r) name)) rows)))
		(define (row-text r) (str "(K = " (number-text (car r)) " /\\ B = " (named "bln_" (cdr r)) ")"))
		(define (either xs) (if (null? (cdr xs)) (car xs) (str "(" (car xs) " \\/ " (either (cdr xs)) ")")))
		# (KIND NAME BINDERS SORT FORMULA PROOF) for the NUMBERS, each (NAME . NUMBER), the ROWS and the blocks BS, each (NAME NUMBER TYPES BODY).
		# `blb_row K B` says that the op K has the block B in the table of the sink
		(define (baseline-statements numbers rows bs)
			(let* ((label (label-of (numbers-names bs))) (gs (groups bs)) (count (length gs))
					(part (λ (i) (str "blb_part_" (number->string i)))) (step (λ (i n) (λ (p) (if (= i (- n 1)) (lasts i p) `(Lsyl anl ,(lasts i p)))))))
				(append
					(map (λ (n) (list 'def (mm0-name (car n)) '() 'class (number-text (cdr n)) #false)) numbers)
					(map (λ (b) (list 'def (named "bln_" (car b)) '() 'class (number-text (cadr b)) #false)) bs)
					(map (λ (b) (list 'def (named "blb_" (car b)) '() 'class (text label (cadddr b)) #false)) bs)
					(list (list 'def "blb_row" '((K B class)) 'wff (either (map row-text (table-rows "rows" rows))) #false))
					(zip (λ (i g) (list 'def (part i) '((P class)) 'wff (both (map has g)) #false)) (iota 0 1 count) gs)
					(list (list 'def "blb_has" '((P class)) 'wff (both (map (λ (i) (str (part i) " P")) (iota 0 1 count))) #false))
					(foldr append '()
						(zip (λ (i g) (zip (λ (j b) (list 'theorem (named "blb_at_" (car b)) '((P class)) #false (str "blb_has P -> " (has b))
								((step j (length g)) ((step i count) 'Lid)))) (iota 0 1 (length g)) g))
							(iota 0 1 count) gs)))))
		(define F (unit "backend/baseline/proof/blocks"))
		(import-unit F frontend/sx/baseline/proof/blocks:F)
		(define (add u d)
			(let ((name (string->symbol (cadr d))))
				(put u 'decls (cons
					(if (eq? (car d) 'def)
						(list 'def name 'pub (def-text name (caddr d) (cadddr d) (list-ref d 4)) #false)
						(list 'theorem name 'pub (assert-text "theorem" (cadr d) (caddr d) (list-ref d 4)) (cons (list-ref d 5) (caddr d))))
					(get u 'decls '())))))
		(define F (fold add F (baseline-statements baseline-numbers baseline-rows baseline-code)))
))
