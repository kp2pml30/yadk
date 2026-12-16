(import (out mmb) (out link))

(define (main sys)
	(case (string->symbol (cadr (command-line sys)))
		((statement-length) (stmt-head 6 (- #xffffffff 4)))
		((command-operand) (cmd #x12 (+ #xffffffff 1)))
		((header) (u32 (+ #xffffffff 1)))
		((index) (u64 (<< 1 64))))
	0)
