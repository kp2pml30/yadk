# That a literal is the integer A - B
(define-library (frontend lisp source numbers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (logic word lia) lia-add lia-mul)
		(prefix (only (frontend lisp source facts) F) frontend/lisp/source/facts:))
	(export F value is-diff)
	(begin
		(define F (unit "frontend/lisp/source/numbers"))
		(import-unit F frontend/lisp/source/facts:F)
		(theorem F lmnDiffC ((Z A B C D class)) #"A = C /\ B = D -> (lp_diff Z A B <-> lp_diff Z C D)" (proof (by congr)))
		(define n= (sym (snd 'anr)))
		(define (diff side rest)
			`(ax_mp tru ,(el '(La1i hn) (el-ex '(n1) (leaf
				`(iand (iand (La1i ha) (La1i hb)) (Lsyl (!! iex n1) (iand ,(fst 'anr) ,(list side `(iand (sylc xPairEq ,refl ,n=) ,rest))))))))))
		(theorem F lmnDiffNat ((A B N class) (ha #"pNat A") (hb #"pNat B") (hn #"pNat N") (h #"pAdd B N = A")) #"lp_diff (lp_nat N) A B"
			(diff 'orld (tr '(La1i (Teqcom h)) `(Lsyl Taddeq2 ,n=))))
		(theorem F lmnDiffNeg ((A B N class) (ha #"pNat A") (hb #"pNat B") (hn #"pNat N") (h #"pAdd A (ms N) = B")) #"lp_diff (lp_neg N) A B"
			(diff 'orrd (tr '(La1i (Teqcom h)) `(Lsyl Taddeq2 (Lsyl Tsuceq ,n=)))))

		# A sum or product of literals with its value and the proof that it is
		(define (value t)
			(if (number? t) (cons t 'mEqId)
				(lets ((a (value (cadr t))) (b (value (caddr t))) (both (λ (eq) `(ax_mp ,(cdr b) (ax_mp ,(cdr a) ,eq)))))
					(if (eq? (car t) '+)
						(cons (+ (car a) (car b)) `(Teqtr ,(both 'pAddEq) ,(lia-add (car a) (car b))))
						(cons (* (car a) (car b)) `(Teqtr ,(both 'pMulEq) ,(lia-mul (car a) (car b))))))))
		# that the integer X is A - B
		(define (is-diff x a b)
			(let ((n (cdr x)))
				(if (= (car x) 8)
					`(lmnDiffNat ,(nat a) ,(nat b) ,(nat n) ,(lia-add b n))
					`(lmnDiffNeg ,(nat a) ,(nat b) ,(nat n) (Teqtr (Taddeq2 ,(suc n)) ,(lia-add a (+ n 1)))))))
		(theorem F lmnTest1 () #"lp_diff (lp_nat u2) (Tb1 u2) (Tb1 u1)" (is-diff '(8 . 2) 5 3))
		(theorem F lmnTest2 () #"lp_diff (lp_neg u2) mz (Tb1 u1)" (is-diff '(9 . 2) 0 3))))
