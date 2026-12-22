# Closed numerals of the model: num N, its pNat by nat, and ms, pAdd, pMul and paLT of numerals
(define-library (backend amd64-bootstrap proof sx lits)
	(import (owl toplevel))
	(export lit num nat suc add mul lt)
	(begin
		(define (lit n) (if (= n 0) '(sx_Z) (list (if (even? n) 'sx_B0 'sx_B1) (lit (quotient n 2)))))
		(define (num n) (cond ((= n 0) '(mz)) ((even? n) (list 'Tb0 (num (quotient n 2)))) (else (list 'Tb1 (num (quotient n 2))))))
		(define (nat n) (if (= n 0) 'pZeroNat (list (if (even? n) 'gd0 'gd1) (nat (quotient n 2)))))
		(define (suc n)
			(cond
				((= n 0) '(ax_mp Tb10 Teqcom))
				((even? n) (list 'Tsucb0 (nat (quotient n 2))))
				(else `(mEqTr (Tsucb1 ,(nat (quotient n 2))) (ax_mp ,(suc (quotient n 2)) Tb0eq)))))
		(define (add a b)
			(cond
				((= a 0) `(Tadd01 ,(nat b)))
				((= b 0) `(Tadd0 ,(nat a)))
				(else
					(lets ((x (quotient a 2)) (y (quotient b 2)) (nx (nat x)) (ny (nat y)))
						(cond
							((and (even? a) (even? b)) `(mEqTr (Taddb00 ,nx ,ny) (ax_mp ,(add x y) Tb0eq)))
							((even? a) `(mEqTr (Taddb01 ,nx ,ny) (ax_mp ,(add x y) Tb1eq)))
							((even? b) `(mEqTr (Taddb10 ,nx ,ny) (ax_mp ,(add x y) Tb1eq)))
							(else `(mEqTr (Taddb11 ,nx ,ny) (ax_mp (mEqTr (ax_mp ,(add x y) Tsuceq) ,(suc (+ x y))) Tb0eq))))))))
		(define (mul m n)
			(cond
				((= n 0) `(Tmul0 ,(nat m)))
				((= m 0) `(Tmul01 ,(nat n)))
				((= n 1) `(mEqTr (ax_mp Tb10 Tmuleq2) (Tmul12 ,(nat m))))
				(else
					(lets ((b (quotient n 2)) (ev `(mEqTr (Tmuladd ,(nat m) ,(nat b) ,(nat b)) (ax_mp ,(mul m b) Tb0eq))))
						(if (even? n) ev
							`(mEqTr (TmulS2 ,(nat m) ,(nat (* 2 b))) (mEqTr (ax_mp ,ev Taddeq1) ,(add (* m (* 2 b)) m))))))))
		(define (lt a b) `(gLt ,(nat (- b a 1)) (mEqTr (ax_mp ,(suc a) Taddeq1) ,(add (+ a 1) (- b a 1)))))))
