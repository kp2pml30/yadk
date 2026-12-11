(import (owl toplevel) (only (core tactic) result-ok? result-value)
	(only (R3.1.2 fg rules) call-cc xre-cc xre-cw))

(define (check tactic expected)
	(let ((r (tactic empty)))
		(unless (and (result-ok? r) (equal? (result-value r) expected))
			(error "unexpected congruence proof" (result-value r)))))

# Probe rules inherited across epochs even when no current milestone proof uses them
(define (main args)
	(check (call-cc '(ir_pair X Y) 'X) '(Lmpd (La1i mEqId) (Lsyl ir_pairEq Lid)))
	(check (xre-cc '(ir_pair X Y) 'X) '(Lmpd (La1i mEqId) (Lsyl ir_pairEq Lid)))
	(check (xre-cw '(ir_valid X Y Z) 'X) '(Lsyl fgx_validP Lid))
	0)
