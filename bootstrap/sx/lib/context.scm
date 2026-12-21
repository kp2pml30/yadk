# Proof helpers of the Nat bridges, over proofs in a context G (left-nested conjunctions):
#   (an 'l 'r ..)        the conjunct at a path, outermost step first
#   (tr P ..) (sym P)    chains of G -> A = B, and its reverse
#   (mp* L P1 ..)        G -> C from a curried L: H1 -> .. -> C and G -> Hi
#   (cong E M)           (E' . G -> E = E' or G -> (E <-> E')) for a term or wff E, M an alist T -> (T' . G -> T = T')
#   (inf E)              E as MM0 text
(define-library (bootstrap sx lib context)
	(import (owl toplevel))
	(export an tr sym mp* cong inf)
	(begin
		(define (an . ps) (fold (λ (acc p) (let ((s (if (eq? p 'l) 'anl 'anr))) (if acc (list 'Lsyl s acc) s))) #f ps))
		(define (tr . ps) (fold (λ (acc p) (cond ((not p) acc) (acc (list 'mEqTrd acc p)) (else p))) #f ps))
		(define (sym p) (list 'Lsyl 'Teqcom p))
		(define (mp* f . ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl f (car ps)) (cdr ps)))
		(define (app lemma ps)
			(case (length ps)
				((1) (list 'Lsyl lemma (car ps)))
				(else (fold (λ (acc p) (list 'Lmpd p acc)) (list 'sylc lemma (car ps) (cadr ps)) (cddr ps)))))
		(define term-eq
			'((ws_pr . ws_prEq) (sx_node . sx_nodeEq) (ws_fst . ws_fstEq) (ws_snd . ws_sndEq) (sx_arg1 . sxx_arg1Eq)
				(sx_head . sx_headEq) (natv . natvEq) (ms . Tsuceq) (Tb0 . Tb0eq) (Tb1 . Tb1eq) (pAdd . pAddEq) (pMul . pMulEq) (word_div . sxa_divEq) (bk_sum . sxa_bkSumEq)))
		(define (eq-lemma h) (cond ((assq h term-eq) => cdr) (else (string->symbol (string-append (symbol->string h) "Eq")))))
		(define (cong e m)
			(cond
				((assoc e m) => cdr)
				((or (not (pair? e)) (null? (cdr e)) (eq? (car e) 'cv)) (cons e #f))
				(else
					(lets ((rs (map (λ (a) (cong a m)) (cdr e)))
							(e2 (cons (car e) (map car rs))))
						(if (not (any cdr rs))
							(cons e #f)
							(let ((ps (let loop ((rs rs) (as (cdr e))) (if (null? rs) (quote ()) (cons (or (cdr (car rs)) (if (memq (car e) '(wi wa wo wb wn)) '(La1i biid) '(La1i mEqId))) (loop (cdr rs) (cdr as)))))))
								(cons e2
									(case (car e)
										((wceq) (list 'Teqeqd (car ps) (cadr ps)))
										((wi) (list 'imeqd (car ps) (cadr ps)))
										((wa) (list 'aneqd (car ps) (cadr ps)))
										((wo) (list 'oreqd (car ps) (cadr ps)))
										((wb) (list 'bieqd (car ps) (cadr ps)))
										((wn) (list 'noteqd (car ps)))
										((sx_isNat sx_isBool sx_isOrdering) (list 'Lsyl 'sx_indCong (car ps)))
										((sx_isList sx_isc_IrList) (list 'Lsyl 'sx_indCong (cadr ps)))
										((wcel) (list 'Lsyl 'sxx_elEq (car ps)))
										((x_at) (list 'Lsyl 'x_atCong (cadr ps)))
										((pNat) (list 'Lsyl 'bNatCong (car ps)))
										((paLT) (list 'bitrd (list 'Lsyl 'word_ltCongL (car ps)) (list 'Lsyl 'ordLtCongR (cadr ps))))
										(else (app (eq-lemma (car e)) ps))))))))))
		(define infix '((wceq . "=") (wi . "->") (wa . "/\\") (wo . "\\/") (wb . "<->") (wcel . "e.")))
		(define (inf e)
			(cond
				((symbol? e) (symbol->string e))
				((eq? (car e) 'cv) (symbol->string (cadr e)))
				((null? (cdr e)) (symbol->string (car e)))
				((assq (car e) infix) => (λ (o) (string-append "(" (inf (cadr e)) " " (cdr o) " " (inf (caddr e)) ")")))
				((eq? (car e) 'wn) (string-append "~ " (inf (cadr e))))
				(else (string-append "(" (symbol->string (car e)) (apply string-append (map (λ (a) (string-append " " (inf a))) (cdr e))) ")"))))))
