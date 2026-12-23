# Proof terms for the relations of grammar.mm0, as in model/yair/bottom/example.scm: `(at d i)` proves Pi in
# A /\ P1 /\ ... /\ Pd, `(up d)` proves A
(define-library (frontend sx text terms)
	(import (owl toplevel) (only (logic word lia) lia-nat lia-add))
	(export up at fst snd open tr el el-ex el-or leaf ex gets tr2 sym to eqs pair pair* all nth-or nat suc lt ne num-set refl note
		within not= outside cases* down downs split clash)
	(begin
		(define (up k) (cond ((= k 0) 'Lid) ((= k 1) 'anl) (else (list 'Lsyl (up (- k 1)) 'anl))))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		# an eliminated proof P, and K : P -> G -> Q
		(define (el p k) (list 'Lmpd p (list 'Lcom12 k)))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (el-or ks) (fold (λ (l r) (list 'eori l r)) (car ks) (cdr ks)))
		(define (leaf body) (list 'Lcom12 (list 'exp body)))
		# G -> Q from P : G -> a disjunction, a CASE of it `(NAMES BODY)` for E. NAMES R, where BODY : G /\ R -> Q
		(define (open p . cases) (el p (el-or (map (λ (c) (el-ex (car c) (leaf (cadr c)))) cases))))
		(define (note p body) (list 'Lmpd p (list 'exp body)))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		# a set (NAME PROOF) for each class, PROOF that it is one from A, D facts behind A before the 1st
		(define (gets d xs body)
			(if (null? xs) body
				`(!! opsUse ,(caar xs) (Lsyl ,(cadar xs) ,(up d)) ,(gets (+ d 1) (cdr xs) body))))
		(define (tr2 a b) (list 'sylc 'Teqtr3 a b))
		(define (sym p) (list 'opsSym p))
		(define (tr a b) (list 'mEqTrd a b))
		(define (to a b) (list 'mEqTrd a (sym b)))
		(define (eqs p) (list 'Lsyl '(bi2i mSetEq) p))
		(define (pair a b) (list 'sylc 'ws_prEq a b))
		(define (pair* . xs) (let ((r (reverse xs))) (fold (λ (t x) (pair x t)) (car r) (cdr r))))
		(define (all names p) (foldr (λ (x p) `(!! exeqd ,x ,p)) p names))
		(define (nth-or i n p)
			(if (= n 1) p (if (= i (- n 1)) (list 'orrd p) (list 'orld (nth-or i (- n 1) p)))))
		(define nat lia-nat)
		(define (suc n)
			(let ((h (quotient n 2)))
				(cond
					((= n 0) '(Teqcom Tb10))
					((even? n) (list 'Tsucb0 (nat h)))
					(else (list 'Teqtr (list 'Tsucb1 (nat h)) (list 'Tb0eq (suc h)))))))
		(define (lt a b)
			(let ((d (- (- b a) 1)))
				(list 'gLt (nat d) (list 'Teqtr (list 'Taddeq1 (suc a)) (lia-add (+ a 1) d)))))
		(define (ne a b)
			(if (< a b) (list 'xLtNe (nat a) (lt a b)) (list 'mt 'Teqcom (list 'xLtNe (nat b) (lt b a)))))
		(define (num-set k) (list 'xSetN (nat k)))
		(define refl '(La1i mEqId))

		# -- Octets. A closed proof of `~ paLT A B`, for A >= B
		(define (nlt a b) (if (= a b) (list 'ordIrrefl (nat a)) (list 'sxrLtAsym (nat b) (lt b a))))
		# G -> C is in B .. E, for a literal C
		(define (within b c e)
			(let ((le (λ (a b) `(La1i (mpbir (ax_mp ,(suc b) ordLtCongR) ,(lt a (+ b 1)))))))
				`(iand ,(le b c) ,(le c e))))
		# anything, from C = the literal N by P, and by Q: C = the literal M; C in B .. E, where N is not
		(define (not= n m p q) `(sylc absurd (La1i ,(ne n m)) ,(tr2 p q)))
		(define (outside n b e p q)
			`(sylc absurd
				,@(if (< n b)
					(list `(La1i ,(nlt b (+ n 1))) `(mpbid (Lsyl ordLtCongR (mEqTrd (Lsyl Tsuceq ,p) (La1i ,(suc n)))) ,(fst q)))
					(list `(La1i ,(nlt n (+ e 1))) `(mpbid (La1i (ax_mp ,(suc e) ordLtCongR)) (mpbid (Lsyl word_ltCongL ,p) ,(snd q)))))))
		# G -> Q by cases of a disjunction P, each with its fact behind G
		(define (cases* p l r) `(Lmpd ,p (eord (exp ,l) (exp ,r))))
		(define (down p) (list 'Lsyl p 'anl))
		(define (downs d p) (if (= d 0) p (list 'Lsyl p (up d))))
		# G -> Q by the cases of P, a disjunction nested as the pairs of T: K of a leaf, of the proof of its case, and of how many
		# facts are behind G there
		(define (split t p k)
			(let loop ((t t) (p p) (d 0))
				(if (pair? t) (cases* p (loop (car t) 'anr (+ d 1)) (loop (cdr t) 'anr (+ d 1))) (k t p d))))
		# anything, from 2 facts of 1 octet that exclude each other, P by the tree S and Q by the tree T: `(= N)`, `(in B E)`,
		# `(or S T)`, and `(fst T)` or `(snd T)` for a conjunction of which only that part is used. C proves that it is a natural
		(define (clash s t p q c)
			(case (car s)
				((or) (cases* p (clash (cadr s) t 'anr (down q) (down c)) (clash (caddr s) t 'anr (down q) (down c))))
				((fst) (clash (cadr s) t (fst p) q c))
				((snd) (clash (cadr s) t (snd p) q c))
				(else
					(cond
						((not (memq (car t) '(= in))) (clash t s q p c))
						((eq? (car s) '=)
							(if (eq? (car t) '=) (not= (cadr s) (cadr t) p q) (outside (cadr s) (cadr t) (caddr t) p q)))
						((eq? (car t) '=) (clash t s q p c))
						((< (caddr t) (cadr s)) (clash t s q p c))
						(else `(sylc (sxuApart ,(nat (caddr s)) ,(lt (caddr s) (cadr t))) ,c (iand ,(snd p) ,(fst q))))))))))
