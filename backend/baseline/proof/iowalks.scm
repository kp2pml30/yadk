# The ways of the rows that call Linux: `free`, `take`, the arguments to their registers, MOV eax and SYSCALL with rax to the new register, and `given`
#
# (transfer-ways OP K) are those of `read` and `write`, which `transfer` has in common, for the number K of the call; the fd, the place and the length are Y, Z and Lw
(define-library (backend baseline proof iowalks)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) saved ok-goal)
		(only (backend baseline proof rowchains) item-items)
		(only (backend baseline proof itemfree) behind-text)
		(only (backend baseline proof endtexts) call-word)
		(only (backend baseline proof aluwalks) item three names name-items way-name at-block frame behind-way next-way add-ways)
		(only (backend baseline proof divwalks) register parts results)
		(prefix (only (backend baseline proof itemfree) F) backend/baseline/proof/itemfree:)
		(prefix (only (backend baseline proof divwalks) F) backend/baseline/proof/divwalks:))
	(export F transfer-ways mmap-ways mmap-constants)
	(begin
		(define F (unit "backend/baseline/proof/iowalks"))
		(import-unit F backend/baseline/proof/itemfree:F)
		(import-unit F backend/baseline/proof/divwalks:F)
		(define some-reg '((below Rv 16)))

		# from the start of the block FIRST to `free`, which goes back to ROW at K
		(define (free-way first row items through k kept)
			(list (way-name first #false) first (append item items) '((at A 0)) through '(span A "head-frame" "args") (frame "free" row k kept) (ok-goal "free" '("A"))))
		# from the block of ROW at K: the call of Linux, and rax to the register, which the frame of CALLER has as its last word behind the words KEPT
		(define (call-way row k caller kept number to)
			(list (way-name row k) (at-block row k)
				(append parts (append item (append (zip (λ (v i) (list 'load 'A (saved caller i) v)) (append kept (list register)) (iota 1 1 (+ 2 (length kept))))
					(cons '(here 16) (append (item-items 'Qa "a" 'X) (behind-text 'Qa))))))
				'((at A 0)) '() '(out 16 (A "head-frame" "args"))
				(append `((low 0 7 ,(number-text (call-word number)) #false) (low 7 3 ,results blw_divResults (U V))) (append (frame "given" row to '()) '((load A "pos" (at O 10)))))
				(ok-goal "given" (list "A" "X" (number-text 64)))))
		(define (named ways op) (map (λ (w) (cons (string-append (car w) op) (cdr w))) ways))

		(define (transfer-ways op k)
			(define row "transfer")
			(define (move-way at caller q field v reg to)
				(behind-way row at (if (equal? caller "take") '(Rv) '()) caller (if (equal? caller "take") (list k) (list k 'Rv)) (append some-reg (item-items q field v)) "move" (list (number-text reg) (symbol->string v)) to (list k 'Rv)))
			(named
				(list
					(free-way (string-append "sink-" op) row (append three (name-items 'Qd "d" 'Lw)) '("transfer") 150 (list k))
					(behind-way row 150 '() "free" (list k) '() "take" '() 141 (list k))
					(move-way 141 "take" 'Qb "b" 'Y 7 128) (move-way 128 "move" 'Qc "c" 'Z 6 115) (move-way 115 "move" 'Qd "d" 'Lw 2 102)
					(call-way row 102 "move" (list k) k 97) (next-way row 97))
				op))

		# the calls of `emit-constant` of `mmap`: (AT REGISTER VALUE), where AT is the block behind the call in front
		(define mmap-constants (list '(126 7 0) '(117 2 3) '(108 10 #x4022) (list 99 8 (- (expt 2 64) 1)) '(90 9 0)))
		(define mmap-ways
			(let ((row "sink-mmap"))
				(append
					(list
						(free-way row row names '() 140 '())
						(behind-way row 140 '() "free" '() '() "take" '() 135 '())
						(behind-way row 135 '(Rv) "take" '() (append some-reg (item-items 'Qb "b" 'Y)) "move" (list (number-text 6) "Y") 126 '(Rv)))
					(append
						(map (λ (c) (behind-way row (car c) '() (if (= (car c) 126) "move" "emit-constant") '(Rv) some-reg "emit-constant" (map number-text (cdr c)) (- (car c) 9) '(Rv))) mmap-constants)
						(list (call-way row 81 "emit-constant" '() 9 76) (next-way row 76))))))
		(define F (fold add-ways F (list (transfer-ways "read" 0) (transfer-ways "write" 1) mmap-ways)))
))
