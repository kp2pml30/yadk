# The compiler's code as terms of `model/yair/raw`, from code.scm. ../tests/code.scm writes that and code.mm0
#
# Of the block NAME, `next-record` as `next_record` and `a+1` as `a_1`: `bln_NAME` is its number, `blb_NAME` its body, in which other blocks are named by their
# `bln_`, and `blb_at_NAME` says that a program with `blb_has` has it. `blf_FIELD` is the offset of a field of the arena, `blf_STRUCT_FIELD` that of
# another struct, `blc_NAME` the number of a `define` and `blc_size_STRUCT` a size
(define-library (backend baseline proof terms)
	(import (owl toplevel)
		(core file)
		(only (core form) def-text assert-text))
	(export mm0-name number-text types-text body-text labels code-statements statement-text with-statements)
	(begin
		(define str string-append)
		(define (joined parts) (list->string (foldr (λ (s r) (foldr cons r (string->list s))) '() parts)))
		(define (mm0-name s) (list->string (map (λ (c) (if (memv c '(#\- #\+)) #\_ c)) (string->list s))))
		(define (named prefix s) (str prefix (mm0-name s)))
		(define (power-of-2? n) (and (> n 0) (= (band n (- n 1)) 0)))
		(define (number-text n)
			(cond
				((= n 0) "mz")
				((power-of-2? n) (str "u" (number->string n 16)))
				(else (str (if (even? n) "(Tb0 " "(Tb1 ") (number-text (quotient n 2)) ")"))))
		(define (call name args) (str "(" name (foldr (λ (a r) (str " " a r)) "" args) ")"))
		# what has the positions from 1 on, as the parameters of a block do
		(define (list-text f xs) (if (null? xs) "mz" (call "sxd_from1" (list (foldr (λ (x r) (call "sxd_cons" (list (f x) r))) "mz" xs)))))
		(define (types-text ts)
			(list-text (λ (t) (if (eq? (car t) 'bBv) (call "yb_bv" (list (number-text (cadr t)))) (call "yb_code" (list (types-text (cadr t)))))) ts))
		# the ops that are their name and these of their fields; the others are the width of an operand
		(define ops
			'((bConst "yb_const" 1 2) (bEq "yb_eq" 1 2) (bLtu "yb_ltu" 1 2) (bZext "yb_zext" 1 2) (bTrunc "yb_trunc" 1 2) (bShl "yb_shl" 2 3) (bLshr "yb_lshr" 1 2)
				(bAdd "yb_add" 2 3) (bSub "yb_sub" 2 3) (bMul "yb_mul" 2 3) (bDivu "yb_divu" 1 2) (bRemu "yb_remu" 1 2) (bAnd "yb_and" 1 2) (bOr "yb_or" 1 2) (bXor "yb_xor" 1 2)
				(bShlBy "yb_shlBy" 2 3) (bLshrBy "yb_lshrBy" 2 3) (bAshrBy "yb_ashrBy" 2 3) (bAshr "yb_ashr" 2 3) (bLts "yb_lts" 2 3) (bSext "yb_sext" 1 2)
				(bDivs "yb_divs" 2 3) (bRems "yb_rems" 2 3) (bWord "code_ptr_word" 1) (bForget "ym_forget" 1 2)
				(bRead "linux_amd64_read" 1 2 3) (bWrite "linux_amd64_write" 1 2 3) (bList "linux_amd64_list" 1 2 3) (bMmap "linux_amd64_mmap" 1)))
		(define (op-text label f)
			(define (at i) (number-text (list-ref f i)))
			(case (car f)
				((bAddr) (call "yb_addr" (list (label (cadr f)))))
				((bCode) (call "code_ptr_code" (list (types-text (cadr f)) (at 2))))
				((bLoad) (call "ym_load" (list (at 1) (at 2) "u1" "ord_na")))
				((bStore) (call "ym_store" (list (at 1) (at 2) "u1" (at 3) "ord_na")))
				(else
					(let ((o (assq (car f) ops)))
						(if (not o) (error "code: no op of the machine:" f))
						(call (cadr o) (map at (cddr o)))))))
		# the body K, where LABEL gives the text of a block's number
		(define (body-text label k)
			(joined
				(let go ((k k) (r '()))
					(define (at i) (number-text (list-ref k i)))
					(case (car k)
						((bLet) (ilist "(yb_let " (at 1) " " (op-text label (caddr k)) " " (go (cadddr k) (cons ")" r))))
						((bDo) (ilist "(yb_do " (op-text label (cadr k)) " " (go (caddr k) (cons ")" r))))
						((bBranch) (ilist "(yb_branch " (at 1) " " (go (caddr k) (cons " " (go (cadddr k) (cons ")" r))))))
						((bJump) (cons (call "yb_jump" (list (label (cadr k)) (list-text number-text (caddr k)))) r))
						((bJumpInd) (cons (call "yb_jumpInd" (list (at 1) (list-text number-text (caddr k)))) r))
						((bExit) (cons (call "linux_amd64_exit" (list (at 1))) r))
						(else (error "code: no body:" k))))))
		# the text of a block's number among the blocks BS, each (NAME NUMBER TYPES BODY)
		(define (labels bs)
			(let ((names (fold (λ (ff b) (put ff (cadr b) (named "bln_" (car b)))) empty bs)))
				(λ (n) (or (get names n #false) (error "code: no block" n)))))

		# as many blocks as go in 1 definition
		(define group 32)
		(define (groups bs) (if (<= (length bs) group) (list bs) (cons (take bs group) (groups (drop bs group)))))
		(define (nested op xs) (if (null? (cdr xs)) (car xs) (str "(" (car xs) " " op " " (nested op (cdr xs)) ")")))
		(define (has b) (str "pr " (named "bln_" (car b)) " (pr " (types-text (caddr b)) " " (named "blb_" (car b)) ") ∈ P"))
		(define (row-text r) (str "(K = " (number-text (car r)) " ∧ B = " (named "bln_" (cdr r)) ")"))
		# part I of N of a conjunction, behind the proof P of an implication of it
		(define (part-proof i n p)
			(let loop ((j i) (p p)) (if (> j 0) (loop (- j 1) `(Lsyl anr ,p)) (if (= i (- n 1)) p `(Lsyl anl ,p)))))
		(define (append-all ls) (foldr append '() ls))
		# (KIND NAME BINDERS SORT FORMULA PROOF) for the NUMBERS, each (NAME . NUMBER), the TABLES, each (NAME BLOCK ...), and the blocks BS
		(define (code-statements numbers tables bs)
			(lets ((label (labels bs)) (gs (groups bs)) (count (length gs)) (part (λ (i) (str "blb_part_" (number->string i)))))
				(append-all
					(list
						(map (λ (n) (list 'def (mm0-name (car n)) '() 'class (number-text (cdr n)) #false)) numbers)
						(map (λ (b) (list 'def (named "bln_" (car b)) '() 'class (number-text (cadr b)) #false)) bs)
						(map (λ (b) (list 'def (named "blb_" (car b)) '() 'class (body-text label (cadddr b)) #false)) bs)
						(map (λ (t) (list 'def (named "blb_" (car t)) '((K B class)) 'wff (nested "∨" (map row-text (zip cons (iota 0 1 (length (cdr t))) (cdr t)))) #false)) tables)
						(zip (λ (i g) (list 'def (part i) '((P class)) 'wff (nested "∧" (map has g)) #false)) (iota 0 1 count) gs)
						# not "blb_has": a library with the symbol of another one's literal is not cached
						(list (list 'def (named "blb_" "has") '((P class)) 'wff (nested "∧" (map (λ (i) (str (part i) " P")) (iota 0 1 count))) #false))
						(append-all
							(zip (λ (i g)
									(zip (λ (j b)
											(list 'theorem (named "blb_at_" (car b)) '((P class)) #false (str "blb_has P → " (has b)) (part-proof j (length g) (part-proof i count 'Lid))))
										(iota 0 1 (length g)) g))
								(iota 0 1 count) gs))))))
		(define (statement-text d)
			(if (eq? (car d) 'def) (def-text (string->symbol (cadr d)) (caddr d) (cadddr d) (list-ref d 4)) (assert-text "theorem" (cadr d) (caddr d) (list-ref d 4))))
		# the unit U with the statements DS
		(define (with-statements u ds)
			(put u 'decls
				(fold (λ (l d) (cons (list (car d) (string->symbol (cadr d)) 'pub (statement-text d) (and (eq? (car d) 'theorem) (cons (list-ref d 5) (caddr d)))) l))
					(get u 'decls '()) ds)))
))
