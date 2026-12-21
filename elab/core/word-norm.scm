# Proof preterms, not a solver or an extension to refine. The caller supplies facts
# in one deduction context G and imports the theorems used by those preterms.
(define-library (core word-norm)
	(import (owl toplevel))
	(export wn-atom wn-zero wn-lit wn-add wn-normal wn-nat wn-eq
		wn-wrap-add wn-wrap-cong wn-wrap-id wn-cancel64 wn-cancel64-zero wn-cancel64-suffix
		wn-page wn-page-fact wn-page-round)
	(begin
		(define mod64 18446744073709551616)
		(define page-size 4096)
		(define (word-literal? n) (and (integer? n) (<= 0 n) (< n mod64)))
		(define zero-key '(lit 0))
		(define zero-nat '(La1i pZeroNat))
		(define (wn-atom key nat) (and nat (list 'atom key nat)))
		(define (wn-zero key eq) (and eq (list 'zero key eq)))
		(define (wn-lit n) (and (word-literal? n) (list 'lit n)))
		(define (wn-add l r) (and l r (list 'add l r)))
		(define (wn-page e q) (and e (symbol? q) (list 'page e q)))

		(define (nat-add l r) `(sylc pAddNat ,l ,r))
		(define (chain l r) (cond ((not l) r) ((not r) l) (else `(mEqTrd ,l ,r))))
		(define (add-cong l r)
			(cond ((and l r) `(Taddeqd ,l ,r)) (l `(Lsyl Taddeq1 ,l)) (r `(Taddeq2d ,r)) (else #f)))

		# Property lower is the negated strict comparison; le is word_le X (x_pageUp X).
		# q names the existential binder in the specification, not a page quotient.
		(define (wn-page-fact nx q property)
			(and nx (symbol? q)
				(let ((s `(Lsyl (!! x_pageUpSpec ,q) ,nx)))
					(case property
						((nat) `(Lsyl anll ,s))
						((aligned) `(Lsyl anlr ,s))
						((lower) `(Lsyl anrl ,s))
						((upper) `(Lsyl anrr ,s))
						((le) `(Lmpd (sylc word_compare (Lsyl anll ,s) ,nx)
							(eord (exp anr) (exp (sylc absurd (anwl (Lsyl anrl ,s)) anr)))))
						(else #f)))))

		(define (wn-nat e nat)
			(and e
				(case (car e)
					((atom) (caddr e))
					((zero) `(mpbird (Lsyl bNatCong ,(caddr e)) ,zero-nat))
					((lit) `(La1i ,(nat (cadr e))))
					((add) (nat-add (wn-nat (cadr e) nat) (wn-nat (caddr e) nat)))
					((page) (wn-page-fact (wn-nat (cadr e) nat) (caddr e) 'nat)))))

		# Internal NF nodes retain the naturality of their children for reassociation.
		# The accompanying equality is #f on identity edges, never a reflexive detour.
		(define (node key nat) (list key nat))
		(define (node-key x) (car x))
		(define (node-nat x) (cadr x))
		(define (node-add l r)
			(list (list 'add (node-key l) (node-key r)) (nat-add (node-nat l) (node-nat r)) l r))
		(define (join-nf l r)
			(cond
				((equal? (node-key l) zero-key) (cons r `(Dadd01 ,(node-nat r))))
				((equal? (node-key r) zero-key) (cons l `(Dadd02 ,(node-nat l))))
				((eq? (car (node-key l)) 'add)
					(let* ((a (caddr l)) (b (cadddr l)) (rest (join-nf b r)))
						(cons (node-add a (car rest))
							(chain `(Daddass ,(node-nat a) ,(node-nat b) ,(node-nat r)) (add-cong #f (cdr rest))))))
				(else (cons (node-add l r) #f))))
		(define (normal e nat)
			(case (car e)
				((atom) (cons (node (list 'atom (cadr e)) (caddr e)) #f))
				((zero) (cons (node zero-key zero-nat) (caddr e)))
				((lit) (cons (node e (wn-nat e nat)) #f))
				((add)
					(let* ((l (normal (cadr e) nat)) (r (normal (caddr e) nat)) (out (join-nf (car l) (car r))))
						(cons (car out) (chain (add-cong (cdr l) (cdr r)) (cdr out)))))
				((page)
					(let* ((arg (normal (cadr e) nat)) (n (car arg)) (q (caddr e)))
						(cons (node (list 'page (node-key n)) (wn-page-fact (node-nat n) q 'nat))
							(and (cdr arg) `(p4cX_puD ,(cdr arg))))))))
		(define (wn-normal e nat)
			(and e (let* ((out (normal e nat)) (n (car out))) (list (node-key n) (node-nat n) (cdr out)))))
		(define (wn-eq l r nat)
			(and l r
				(let ((a (normal l nat)) (b (normal r nat)))
					(and (equal? (node-key (car a)) (node-key (car b)))
						(or (chain (cdr a) (and (cdr b) `(opsSym ,(cdr b)))) '(La1i mEqId))))))

		(define (wn-wrap-cong e) (and e `(Lsyl bkM_wrapCong ,e)))
		# lt must bound the whole argument of wrap, not its summands separately.
		(define (wn-wrap-id nx lt) (and nx lt `(sylc bkM_wrapId ,nx ,lt)))
		(define (wn-wrap-add a b nat add mul lt)
			(and (word-literal? a) (word-literal? b)
				(let* ((t (+ a b)) (q (quotient t mod64)) (r (modulo t mod64)) (m (* q mod64))
						(eq (chain `(Lsyl Taddeq1 (La1i ,(mul q mod64))) `(La1i ,(add m r)))))
					(chain (wn-wrap-cong `(La1i ,(add a b)))
						`(Lsyl bkM_wrapEq
							(iand (La1i ,(nat r)) (iand (La1i ,(lt r mod64)) (word_quoI (La1i ,(nat q)) ,eq))))))))

		(define mod64-nat '(La1i word_mod64Nat))
		(define (wrap-rem n)
			`(Lsyl
				(Lmpd (ax_mp word_m64Positive (ax_mp word_mod64Nat word_remTotal))
					(!! opsElim _ (exp (mpbird
						(Lsyl word_remCongR (Lsyl bkM_wrapEq (iand (Lsyl indNatCv anrl) anrr))) anrr))))
				,n))
		# Optional rem/nat preterms replace the two inline lemmas as a pair.
		# rem proves pNat X -> paRem X word_mod64 (a64_wrap X); nat proves
		# G -> pNat (a64_wrap (pAdd B S)). The inline proof leaves three set
		# metavariables for the caller to name with with-dummies.
		(define (wn-cancel64 nb ws wt eq . lemmas)
			(and nb ws wt eq (or (null? lemmas) (and (= (length lemmas) 2) (cadr lemmas) (car lemmas)))
				(let* ((ns `(Lsyl anl ,ws)) (nt `(Lsyl anl ,wt)) (bs (nat-add nb ns)) (bt (nat-add nb nt))
						(rem (if (null? lemmas) wrap-rem (lambda (n) `(Lsyl ,(car lemmas) ,n))))
						(nw (if (null? lemmas) '(La1i pTheNat) (cadr lemmas)))
						(ms `(word_modSym (word_modRem ,mod64-nat ,bs ,(rem bs))))
						(mt `(word_modRem ,mod64-nat ,bt (mpbird (Lsyl word_remCongR ,eq) ,(rem bt)))))
					`(word_canon ,mod64-nat ,ns ,nt (Lsyl anr ,ws) (Lsyl anr ,wt)
						(bkS_smodCancel ,mod64-nat ,nb ,ns ,nt
							(word_modTr ,mod64-nat ,bs ,nw ,bt ,ms ,mt))))))
		(define (wn-cancel64-zero nb wv eq . lemmas)
			(and nb wv eq
				(apply wn-cancel64 (append (list nb wv '(La1i (iani pZeroNat word_m64Positive))
					(chain eq (wn-wrap-cong `(opsSym (Dadd02 ,nb))))) lemmas))))
		(define (wn-cancel64-suffix nb ws wt eq . lemmas)
			(and nb ws wt eq
				(apply wn-cancel64 (append (list nb ws wt
					(chain (wn-wrap-cong `(Daddcom ,nb (Lsyl anl ,ws)))
						(chain eq (wn-wrap-cong `(Daddcom (Lsyl anl ,wt) ,nb))))) lemmas))))

		# Compute a candidate rounded literal, then prove alignment and both bounds.
		# Input is a word-sized natural; the rounded result need not fit in a word.
		(define (wn-page-round x q a nat add mul lt)
			(and (word-literal? x) (symbol? q) (symbol? a) (not (eq? q a))
				(let* ((k (quotient (+ x (- page-size 1)) page-size)) (r (* page-size k)) (hi (+ x page-size))
						(nx `(La1i ,(nat x))) (nk `(La1i ,(nat k))) (nr `(La1i ,(nat r)))
						(m `(La1i ,(mul page-size k)))
						(aligned `(mpbid (!! exeqd ,q (aneq2d (Teqeq1d ,m))) (Lsyl (!! x_puMul ,q ,a) ,nk)))
						(lower `(mpbid (noteqd (Lsyl word_ltCongL (La1i ,(add x (- r x)))))
							(sylc bkS_fnlt ,nx (La1i ,(nat (- r x))))))
						(upper `(mpbird (Lsyl ordLtCongR (La1i ,(add x page-size))) (La1i ,(lt r hi)))))
					`(Lsyl (!! x_puEq ,q) (iand ,nx (iand ,nr (iand ,aligned (iand ,lower ,upper))))))))))
