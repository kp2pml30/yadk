# Tactics of the steps of this directory's proofs. Facts are conjuncts of the left side of `G -> C`
(define-library (backend amd64 step auto)
	(import (owl toplevel)
		(core file)
		(only (model yair irData) ir_numSet ir_numNe)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:))
	(export F form? facts fact pick-term tags-ne apart)
	(begin
		(define F (unit "backend/amd64/step/auto"))
		(import-unit F backend/amd64/step/inv:F)
		(define (form? x head) (and (pair? x) (eq? (car x) head)))
		# facts, a proof `at` of each: the conjuncts of `x`, outermost first
		(define (facts x at)
			(let loop ((queue (list (cons x at))) (out '()))
				(if (null? queue) (reverse out)
					(lets ((f (car queue)) (x (car f)))
						(loop
							(if (form? x 'wa)
								(append (cdr queue)
									(list (cons (cadr x) (if (eq? (cdr f) 'Lid) 'anl `(Lsyl anl ,(cdr f))))
										(cons (caddr x) (if (eq? (cdr f) 'Lid) 'anr `(Lsyl anr ,(cdr f))))))
								(cdr queue))
							(cons f out))))))
		(define (fact goal fs)
			(let ((f (find (λ (f) (equal? (car f) goal)) fs))) (and f (cdr f))))
		# a proof of `G -> goal` from the facts: conjunctions and implications in parts, an equality either way,
		# the first alternative that holds
		(define (pick-term g goal)
			(define fs (facts g 'Lid))
			(define (pick goal)
				(or (fact goal fs)
					(and (form? goal 'wa)
						(let ((a (pick (cadr goal))))
							(and a (let ((b (pick (caddr goal)))) (and b `(iand ,a ,b))))))
					(and (form? goal 'wi)
						(let ((p (pick-term `(wa ,g ,(cadr goal)) (caddr goal)))) (and p `(exp ,p))))
					(and (form? goal 'or)
						(let ((a (pick (cadr goal))))
							(if a `(Lsyl orl ,a) (let ((b (pick (caddr goal)))) (and b `(Lsyl orr ,b))))))
					(and (form? goal 'wceq)
						(if (equal? (cadr goal) (caddr goal)) '(La1i mEqId)
							(let ((a (fact (list 'wceq (caddr goal) (cadr goal)) fs))) (and a `(opsSym ,a)))))))
			(pick goal))
		(tactic F pick
			(λ (goal ctx args cert)
				(let ((p (and (form? goal 'wi) (pick-term (cadr goal) (caddr goal)))))
					(if p (values p #f) (values #f "the facts do not give it")))))
		# The catalog's heads: tag, and whether the payload is nothing, 1 set or a pair of sets
		(define tags
			'((ir_fConst1 0 1) (ir_fConst64 1 1) (ir_fEq64 2 0) (ir_fAdd64 3 0) (ir_fSub64 4 0) (ir_fZext8 5 0) (ir_fLoad8 6 0)
				(ir_fGet 7 1) (ir_fAddr 8 2) (ir_fMem 9 1) (ir_fTable 10 2) (ir_fLtU64 11 0) (ir_fTrunc8 12 0) (ir_fShr32 13 0)
				(ir_fShl32 14 0) (ir_fLoad64 15 0) (ir_eStore8 0 0) (ir_eSet 1 1) (ir_eStore64 2 0)))
		(define (tag-set k) (case k ((14) 'ir_catS14) ((15) 'ir_catS15) (else (ir_numSet k))))
		# `~ A = B` for heads of tags `i`, `j` with payloads of setness `s`, `t`
		(define (tags-ne i s j t) `(ir_pairNe1 ,(tag-set i) ,s ,(tag-set j) ,t ,(ir_numNe i j)))
		(define (tag-of x)
			(let ((t (and (pair? x) (assq (car x) tags))))
				(and t (cons (cadr t) (list-ref '(ir_czIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet)) (caddr t))))))
		# `~ A = B` for operations, or effects, of different kinds
		(define (apart a b)
			(let ((a (tag-of a)) (b (tag-of b)))
				(and a b (not (= (car a) (car b)))
					(tags-ne (car a) (cdr a) (car b) (cdr b)))))
		(tactic F apart
			(λ (goal ctx args cert)
				(let ((p (and (form? goal 'wn) (form? (cadr goal) 'wceq) (apart (cadr (cadr goal)) (caddr (cadr goal))))))
					(if p (values p #f) (values #f "not 2 different kinds")))))
		# Anything from the same operation being of 2 kinds
		(theorem F p4c_clash ((G P wff) (X A B class) (ne #"~ A = B") (a #"G -> X = A") (b #"G -> X = B")) #"G -> P"
			(proof (Lsyl (absurd ne) (mEqTrd (opsSym a) b))))))
