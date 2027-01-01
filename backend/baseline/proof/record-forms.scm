# What the invariants beside `yr_I` say of a block, as formulas: `kept.scm` has the definitions, and `safe.scm` proves what is said of ends
#
#   (same-term MEM)           `yj_same`: what is only read, the open branches and the changes are in MEM as in M
#   (ends-of BLOCK MEM TO ARGS)   what is so where BLOCK goes to TO with ARGS: of the op of the item, and `yj_same`, or for a block that writes a branch or a change what these are then
#   (more-of BLOCK)           what a block needs besides `yv_at_BLOCK`: (CONDITION FORMULA ...), where the condition is one of the walk or #false;
#                             (kept-more-of BLOCK) for what is said of its ends by `ends-of`
#   (rows-of BLOCK)           (BLOCK FORMULA ...) for each block that this one may jump to by the table `rows`, where the last formula is on the word of the row
(define-library (backend baseline proof record-forms)
	(import (owl toplevel)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof terms) mm0-name)
		(only (backend baseline proof code) compiler-tables)
		(only (backend baseline proof facts) field number-of ops)
		(only (backend baseline proof formulas) sym arena-size all-of))
	(export row-blocks over-item in-arena at rows-at op-at open change row-facts op held read-parts tables-term tables-body records-term records-body same-term same-body ends-of more-of kept-more-of more-wff rows-of the-rows rows-body word-is dispatched)
	(begin
		(define (in-arena n) (list 'pAdd 'A (num n)))
		(define (at mem n) (list 'yw_get mem (in-arena n)))
		(define (behind x n) (list 'pAdd x (num n)))
		(define (at-least x y) (list 'wn (list 'paLT x y)))
		(define rows-at (field "rows"))
		(define op-at (field "current")) # the op of the item
		# the parts of the arena that nothing writes from the first `next` on
		(define read-parts
			(list (cons (field "order") (+ (field "order") 96)) (cons rows-at (+ (field "used") 1128)) (cons (field "args") (field "places")) (cons (field "known") arena-size)))
		(define (tables-term mem) (list 'yj_tables 'M mem 'A))
		(define (tables-body mem) (all-of (map (λ (p) (list 'yv_alike 'M mem (in-arena (car p)) (in-arena (cdr p)))) read-parts)))
		(define (records-term mem) (list 'yj_records 'M mem 'A 'Opens 'Out))
		(define (same-word mem n) (list 'wceq (at mem n) (at 'M n)))
		(define open (field "open"))
		(define change (field "change"))
		(define (records-body mem) (all-of (list (same-word mem open) (same-word mem change) (list 'yv_alike 'M mem 'Opens 'Out))))
		(define (same-term mem) (list 'yj_same 'M mem 'A 'Opens 'Out))
		(define (same-body mem) (all-of (list (tables-term mem) (records-term mem))))

		(define Open (at 'M open))
		(define Change (at 'M change))
		(define entry (list 'pAdd (behind 'X4 64) (list 'pMul 'X5 (num 8)))) # of the registers in a branch, at `first_arm_82`
		(define writers
			(list
				(cons 'assign
					(λ (mem to args)
						(if (eq? mem 'M) #false
							(list (tables-term mem) (same-word mem open) (list 'wceq (at mem change) (behind Change 24)) (list 'yv_alike 'M mem 'Opens Change)
								(list 'wceq (list 'yw_get mem Change) 'X2) (list 'wceq (list 'yw_get mem (behind Change 8)) '(yw_get M X2))
								(list 'wceq (list 'yw_get mem (behind Change 16)) (list 'yw_get 'M (behind 'X2 8)))))))
				(cons 'undo
					(λ (mem to args)
						(if (eq? to 'undo) #false (list (tables-term mem) (list 'wceq (at mem open) 'X3) (list 'wceq (at mem change) 'X4) (list 'yv_alike 'M mem 'Opens 'Out)))))
				(cons 'first_arm
					(λ (mem to args)
						(if (not (eq? to 'save)) #false
							(list (tables-term mem) (list 'wceq (at mem open) (behind Open 160)) (same-word mem change) (list 'yv_alike 'M mem 'Opens Open) (list 'yv_alike 'M mem 'Opens_end 'Out)
								(list 'wceq (list 'yw_get mem Open) Change) (at-least (list 'yw_get mem (behind Open 48)) 'Out)
								(at-least 'End (behind (list 'yw_get mem (behind Open 48)) 8)) (at-least (num 4096) (list 'yw_get mem (behind Open 56)))))))
				(cons 'save (λ (mem to args) (list (same-term mem) (if (eq? to 'first_arm_82) (at-least (num 11) (car args)) (at-least 'X1 (num 12))))))
				(cons 'first_arm_82
					(λ (mem to args)
						(list (tables-term mem) (same-word mem open) (same-word mem change) (list 'yv_alike 'M mem 'Opens entry) (list 'yv_alike 'M mem (behind entry 8) 'Out)
							(at-least (num 65535) (list 'yw_get mem entry)))))))
		# these write the text of a refusal over the item
		(define over-item '(digits refused_18))
		# what is so at the end of the block NAME in MEM, where TO comes with the arguments ARGS
		(define (ends-of name mem to args)
			(let ((p (assq name writers)))
				(append (cond ((memq to over-item) '()) ((memq to '(next_record_127 enter)) (list (list 'yv_op (at mem op-at)))) (else (list (same-word mem op-at)))) (or (and p ((cdr p) mem to args)) (list (same-term mem))))))
		(define mark (list 'yw_get 'M (list 'yw_sub (num 64) Open (num 160))))
		(define last (list 'yw_sub (num 64) 'X1 (num 24)))
		(define place (list 'yw_get 'M last))
		(define places (field "places"))
		# a link X of a chain: twice how far behind `out` the site is, 0 or 1 at the end
		(define (behind-out x) (list 'yw_add (num 64) (at 'M (field "out")) (list 'yw_lshr (num 64) (num 1) x)))
		(define (site-of x) (at-least 'End (behind (list 'pAdd 'Out (list 'yw_lshr (num 64) (num 1) x)) 8)))
		(define first-site (list 'yw_get 'M (list 'yw_add (num 64) (at 'M (field "blocks")) (list 'yw_shl (num 64) (num 3) 'X2))))
		(define more
			(list
				(list 'second_arm (list #false (at-least mark 'Opens_end) (at-least Change mark) (list 'yl_div (num 24) 'Opens_end mark)))
				(list 'undo
					(list '(wn (wceq X1 X4)) (at-least last 'X4) (at-least place (in-arena places)) (at-least (in-arena (+ places 65536)) (behind place 16)) (list 'yl_div (num 16) (in-arena places) place)
						(list 'yv_kind (list 'yw_get 'M (behind last 8)) (list 'yw_get 'M (behind last 16)) 'Count)))
				(list 'sink_arm (list #false (at-least (list 'yw_get 'M (behind Open 48)) 'Out) (at-least 'End (behind (list 'yw_get 'M (behind Open 48)) 8))))
				(list 'restore
					(list (list 'paLT 'X1 (num 12)) (at-least (num 65535) (list 'yw_get 'M (list 'pAdd (behind 'X3 64) (list 'pMul 'X1 (num 8))))))
					(list #false (at-least (num 4096) (list 'yw_get 'M (behind 'X3 56)))))
				(list 'resolve (list (list 'wn (list 'paLT 'X1 (num 2))) (site-of (list 'yw_trunc (num 64) (num 32) (list 'yw_get 'M (behind-out 'X1))))))
				(list 'sink_block_246 (list (list 'wceq (list 'yw_trunc (num 64) (num 1) first-site) '(mz)) (site-of first-site)))
				(list 'free_43 (list (list 'wceq 'X1 (num 1)) '(paLT X3 X4)) (list '(wceq X1 (mz)) (list 'paLT 'X4 (num 12))))))
		(define (more-of name) (let ((p (assq name more))) (if p (cdr p) '())))
		(define (kept-more-of name) (if (eq? name 'first_arm_82) (list (list #false (at-least (num 11) 'X1))) (more-of name)))
		(define (more-wff ms) (all-of (map (λ (m) (if (car m) (list 'wi (car m) (all-of (cdr m))) (all-of (cdr m)))) ms)))

		(define (row k) (sym (mm0-name (list-ref (cdr (car compiler-tables)) k))))
		(define the-rows (foldr (λ (r all) (append (map (λ (k) (cons k (row k))) (iota (car r) 1 (+ 1 (cdr r)))) all)) '() ops))
		(define (word-is k) (list 'wceq (at 'M (+ rows-at (* 8 k))) (list 'yw_word 'L (list (sym "bln_" (symbol->string (row k)))))))
		(define dispatched (append (map car the-rows) (list (number-of "blc_op_arm") (number-of "blc_op_finish"))))
		(define row-blocks (map row dispatched))
		(define rows-body (all-of (map word-is dispatched)))
		(define op (at 'M op-at))
		(define held (at 'M (field "held")))
		# a test that waits is that of a branch
		(define (row-facts k) (cons (list 'wceq op (num k)) (if (= k (number-of "blc_op_branch")) '() (list (list 'wceq held (num 0))))))
		(define (rows-of name)
			(case name
				((go) (map (λ (p) (cons (cdr p) (append (row-facts (car p)) (list (list 'wceq (list 'yw_get 'M (list 'pAdd (in-arena rows-at) (list 'pMul op (num 8)))) (list 'yw_word 'L (list (sym "bln_" (symbol->string (cdr p)))))))))) the-rows))
				((undo) (list (list (row (number-of "blc_op_arm")) (word-is (number-of "blc_op_arm")))))
				((finish_34) (list (list (row (number-of "blc_op_finish")) (word-is (number-of "blc_op_finish")))))
				(else '())))
))
