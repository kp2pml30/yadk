# What holds at the start of each block from `compile` to the first `next`, as definitions made from start-shape.scm, and the rules that only these blocks need
(define-library (backend baseline proof start-state)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof code) compiler-blocks)
		(only (backend baseline proof facts) field)
		(only (backend baseline proof formulas) start-parts state-body state-at def-of facts-def run-names add-decls decls-text all-of)
		(only (backend baseline proof start-shape) start-shapes)
		(only (backend baseline proof targets) target)
		(only (backend baseline proof terms) mm0-name)
		(only (backend baseline proof walk) term->text)
		(only (backend baseline proof number-proofs) num)
		(only (backend baseline proof closed) picked)
		(rename (only (backend baseline proof states) theorem name-with) (theorem named))
		(backend baseline proof record-forms)
		(prefix (only (logic nat peano graph) F) logic/nat/peano/graph:)
		(prefix (only (backend baseline proof rows) F) backend/baseline/proof/rows:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/start-state"))
		(import-unit F logic/nat/peano/graph:F)
		(import-unit F backend/baseline/proof/rows:F)
		(define str string-append)
		(define text term->text)
		(define F
			(add-decls F
				(let ((split (list-ref start-parts 2)))
					(ilist (def-of (car split) (cadr split) (all-of ((caddr split) 'M)))
						(def-of 'ys_state (cons 'M run-names) (all-of (state-body 'compile 'M)))
						(foldr (λ (b r) (if (null? (cdr b)) r (cons (facts-def (car b)) r))) '() start-shapes)))))
		(define F (target F (find (λ (b) (equal? (mm0-name (car b)) "compile_1331")) compiler-blocks)))

		(theorem F pub ys_parameter ((Q wff) (E I W X Y class) (e #"Q → X = Y") (h #"Q → yz_is E I W X")) #"Q → yz_is E I W Y" (proof (c #"X = Y → (yz_is E I W X ↔ yz_is E I W Y)" (by congr)) (by taut c e h)))
		# as those of low.scm, for the 64 octets of a record
		(theorem F pub yx_shifted_6 ((Q wff) (T U class) (n #"Q → pNat T") (m #"pNat U") (h #"Q → paLT (pMul T u40) (pMul (pAdd U u1) u40)")) #"Q → ¬ paLT U T"
			(proof (l #"(pNat T ∧ pNat U) ∧ paLT U T → ¬ paLT (pMul T u40) (pMul (pAdd U u1) u40)" (by lia :cert ((0 64)))) (by taut n m h l)))
		# the lowest bits of a number, X = N * C + R
		(theorem F pub ys_trunc_is ((K X C N R D class) (k #"yb_bits K mz") (l #"¬ paLT u40 K") (c #"pow2 K = C") (b #"yb_bits u40 X") (nc #"pNat C") (n #"pNat N") (nr #"pNat R") (p #"pMul N C = D") (s #"pAdd D R = X") (h #"paLT R C"))
			#"yw_trunc u40 K X = R"
			(proof
				(i #"yb_bits u40 X → yb_bits K (yw_trunc u40 K X) ∧ paRem X (pow2 K) (yw_trunc u40 K X)" (yx_trunc_is k l Lid))
				(p1 #"pNat (pow2 K)" word_powNat)
				(e #"pow2 K = C → (paRem X (pow2 K) R ↔ paRem X C R)" (by congr))
				(d #"pMul N C = D → pAdd (pMul N C) R = pAdd D R" (by congr))
				(t #"pAdd (pMul N C) R = X" (Teqtr (ax_mp p d) s))
				(r #"paRem X C R" (gWrap mEqId t h n))
				(o #"pNat (pow2 K) → pNat (yw_trunc u40 K X) → pNat R → paRem X (pow2 K) (yw_trunc u40 K X) → paRem X (pow2 K) R → yw_trunc u40 K X = R" word_remUnique)
				(by taut i p1 e c b nr r o (yb_bits K (yw_trunc u40 K X)))))

		# --The table `rows` is kept where only its own words have to be as before
		(define (offset k) (+ rows-at (* 8 k)))
		(define rows-end (field "used"))
		(define table (list 'yv_alike 'S 'M (in-arena rows-at) (in-arena rows-end)))
		(define (same-row k)
			(define r (in-arena (offset k)))
			(named (name-with "ys_row_same_" k) 'local (list '(Q wff) '(S M A class) (list 'n "Q → pNat A") (list 'a (str "Q → " (text table)))) (str "Q → " (text (list 'wceq (list 'yw_get 'M r) (list 'yw_get 'S r))))
				(list ':steps
					(list 'x (str "pNat A → pNat (" (text r) ")") '(by lia))
					(list 'l (str "pNat A → ¬ paLT (" (text r) ") (" (text (in-arena rows-at)) ")") '(by lia))
					(list 'u (str "pNat A → ¬ paLT (" (text (in-arena rows-end)) ") (pAdd (" (text r) ") u8)") '(by lia))
					'(yv_alike_at a (yv_inside_is (Lsyl x n) (Lsyl l n) (Lsyl u n))))))
		(define F (add-decls F (map same-row dispatched)))
		(define F
			(add-decls F
				(list
					(named 'ys_rows_then 'pub (list '(Q wff) '(L S M A class) '(n "Q → pNat A") '(r "Q → yj_rows L S A") (list 'a (str "Q → " (text table)))) "Q → yj_rows L M A"
						(list ':steps
							(list 'd (str "Q → " (text rows-body))
								(let loop ((ks dispatched)) (let ((h (list 'mEqTrd (list (name-with "ys_row_same_" (car ks)) 'n 'a) (list 'Lsyl (name-with "yj_row_at_" (car ks)) 'r)))) (if (null? (cdr ks)) h (list 'iand h (loop (cdr ks)))))))
							'd)))))
		(define mm0 (decls-text F '("../../../logic/nat/peano/graph.mm0" "rows.mm0") "Written by `../tests/safe.sh`: what holds at the start of each block from `compile` to the first `next`"))
))
