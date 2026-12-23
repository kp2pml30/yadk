# Proofs about texts written out: the atoms of a list of octets
(define-library (frontend sx text literal)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (logic word lia) lia-add lia-mul)
		(prefix (only (frontend sx text rules) F) frontend/sx/text/rules:))
	(export F num n text tset name numeral nat-set)
	(begin
		(define F (unit "frontend/sx/text/literal"))
		(import-unit F frontend/sx/text/rules:F)

		# -- The numbers of SX, from the bits up
		(theorem F sxlNz ((X N class) (h #"sx_isNat X /\ natv X = N") (g #"~ N = mz")) #"~ X = sx_Z"
			'(mt (mEqTrd (opsSym (La1i (ax_mp h anr))) (mEqTrd natvEq (La1i natv_Z))) g))
		(theorem F sxlNatZ () #"sx_isNat sx_Z /\ natv sx_Z = mz" '(ax_mp tru (iand (La1i sx_isNat_Z) (La1i natv_Z))))
		(theorem F sxlNat0 ((X N class) (h #"sx_isNat X /\ natv X = N") (g #"~ N = mz")) #"sx_isNat (sx_B0 X) /\ natv (sx_B0 X) = Tb0 N"
			'(ax_mp h @ iand (sylc sx_isNat_B0 anl (La1i (sxlNz h g))) (mEqTrd (sylc natv_B0 anl (La1i (sxlNz h g))) (Lsyl Tb0eq anr))))
		(theorem F sxlNat1 ((X N class) (h #"sx_isNat X /\ natv X = N")) #"sx_isNat (sx_B1 X) /\ natv (sx_B1 X) = Tb1 N"
			'(ax_mp h @ iand (Lsyl sx_isNat_B1 anl) (mEqTrd (Lsyl natv_B1 anl) (Lsyl Tb1eq anr))))
		(define (num k)
			(cond
				((= k 0) 'sxlNatZ)
				((odd? k) (list 'sxlNat1 (num (quotient k 2))))
				(else (list 'sxlNat0 (num (quotient k 2)) (ne (quotient k 2) 0)))))

		# -- Texts as lists of octets. All proofs are of G -> .., for any G
		(define (n k) (list 'La1i (num-set k)))
		(define (text cs) (foldr (λ (c r) `(sylc sxrSeqCons ,(n c) ,r)) '(La1i sxrSeq0) cs))
		(define (tset cs) (list 'Lsyl 'sxrSeqSet (text cs)))
		# the octets that end a name here: a space and `)`
		(define (inner-cases d)
			(lets ((is (λ (b) (leaf (not= d b 'anl 'anr)))) (in (λ (b e) (leaf (outside d b e 'anl 'anr)))))
				`(eori (eori (eori (eori ,(in 97 122) ,(in 65 90)) ,(is 95)) ,(in 48 57))
					(eori (eori ,(is 42) ,(is 43)) (eori ,(is 45) (eori ,(is 62) ,(is 63)))))))
		(theorem F sxlInner41 ((C class) (Q wff)) #"sxt_inner C -> C = sxt_close -> Q" (inner-cases 41))
		(theorem F sxlInner32 ((C class) (Q wff)) #"sxt_inner C -> C = sxt_space -> Q" (inner-cases 32))
		(define (stop cs)
			(if (null? cs) '(La1i (!! nexi c @ !! nexi k @ mt (opsSym anl) (sxrConsNe xSetS)))
				`(La1i (!! nexi c @ !! nexi k @ ax_mp
					(sylc ,(if (= (car cs) 41) 'sxlInner41 'sxlInner32) anr (sylc sxrHead ,(text (cdr cs)) (opsSym anl))) inot))))
		# the value of a digit, and that it is one
		(define (value b c) (cond ((= b 256) c) ((< c 58) (- c 48)) (else (- c 87))))
		(define (letter c) `(orld (orld ,(within 97 c 122))))
		(define (digit b c)
			(cond
				((= b 256) (nth-or 0 3 `(iand ,refl (iand (orld (orld ,(letter c))) ,refl))))
				((< c 58)
					(nth-or 1 3 `(iand ,(list (if (= b 10) 'orld 'orrd) refl) (iand ,(within 48 c 57) (opsSym (La1i ,(lia-add (- c 48) 48)))))))
				(else
					(nth-or 2 3 `(iand ,refl (orld (iand ,(within 97 c 102) ,(to `(La1i ,(lia-add c 10)) `(La1i ,(lia-add (- c 87) 97))))))))))
		(define (number b n cs) (fold (λ (n c) (+ (* b n) (value b c))) n cs))
		# the digits CS behind the number K, then REST
		(define (run b k cs rest)
			(if (null? cs) `(!! sxrStop c k ,(n b) ,(n k) ,(text rest) ,(stop rest))
				(lets ((c (car cs)) (v (value b c)) (l (+ (* b k) v)))
					`(sxrMore ,(n b) ,(n k) ,(n c) ,(n v) ,(text (append (cdr cs) rest)) ,(n (number b l (cdr cs))) ,(tset rest)
						(La1i (Teqtr (Taddeq1 ,(lia-mul b k)) ,(lia-add (* b k) v))) ,(digit b c) ,(run b l (cdr cs) rest)))))
		(define (nat-set k) `(La1i (ax_mp (ax_mp ,(num k) anl) sx_indSet)))
		(define (name cs rest)
			(let ((k (number 256 0 cs)))
				`(sxrAtomName ,(n (car cs)) ,(tset (append (cdr cs) rest)) ,(n k) ,(nat-set k) ,(letter (car cs)) (La1i ,(num k))
					,(run 256 (car cs) (cdr cs) rest))))
		(define (numeral b cs rest)
			(lets ((k (number b 0 cs)) (c (car cs)) (v (value b c)))
				`(,(if (= b 10) 'sxrAtomDecimal 'sxrAtomHex) ,(n c) ,(tset (append (cdr cs) rest)) ,(n v) ,(n k) ,(nat-set k) ,(digit b c)
					,@(if (= b 10) (list (within 48 c 57)) '()) (La1i ,(num k)) ,(run b v (cdr cs) rest))))
))
