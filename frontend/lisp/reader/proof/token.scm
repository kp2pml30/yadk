# What is being read: the token of the arena against that of the machine
(define-library (frontend lisp reader proof token)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push letters) number)
		(prefix (only (frontend lisp reader proof consts) F) frontend/lisp/reader/proof/consts:))
	(export F pieces)
	(begin
		(define F (unit "frontend/lisp/reader/proof/token"))
		(import-unit F frontend/lisp/reader/proof/consts:F)
		(define (pair p q) `(sylc xPairEq ,p ,q))
		(define (cat . xs) (string->symbol (foldr (λ (x s) (str x s)) "" xs)))
		(define nil-set (tset '(0 . 0)))

		(def F lrn_signed ((S C class)) wff #"S = mz /\ C = sxt_plus \/ S = u1 /\ C = sxt_minus")
		(def F lrn_constToken ((W X class) (dummy l m set)) wff #"E. l E. m (X = lr_const l /\ (lrn_spells mz W m /\ lrn_behind sxt_hash l m))")
		(def F lrn_signToken ((S W X class) (dummy s set)) wff #"E. s (X = lr_sign s /\ (lrn_signed S s /\ lrn_spells mz W (lp_c s lm_nil)))")
		(def F lrn_numberToken ((S N X class) (dummy s n set)) wff
			#"E. s E. n ((X = lr_num s n /\ N = n) /\ (lrn_signed S s /\ (pNat n /\ ~ paLT u20000000 n)))")
		(def F lrn_wordToken ((W X class) (dummy l set)) wff #"E. l (X = lr_word l /\ (lrn_spells mz W l /\ lrn_plain l))")
		(def F lrn_textToken ((T P G X class) (dummy l n set)) wff
			#"E. l E. n ((X = lr_text lr_double l /\ (pNat n /\ P = pAdd (ms G) n)) /\ lrn_stretch T (ms G) n l)")
		(def F lrn_token ((T P R G N S W X class)) wff
			(flat #"((R = mz /\ X = lr_none \/ R = u1 /\ X = lr_line) \/ (R = u2 /\ X = lr_hash \/ R = Tb1 u1 /\ X = lr_dot)) \/
				(((R = u4 /\ lrn_constToken W X \/ R = Tb1 u2 /\ lrn_signToken S W X) \/
					(R = Tb0 (Tb1 u1) /\ lrn_numberToken S N X \/ R = Tb1 (Tb1 u1) /\ lrn_wordToken W X)) \/ R = u8 /\ lrn_textToken T P G X)"))
		(def F lrn_state ((M B Y T P R G N S W O L E X K class) (dummy a j set)) wff
			(flat #"(lrn_token T P R G N S W X /\ lrn_owns Y) /\
				((~ R = Tb1 u1 -> lrn_top M B (lrn_leafs Y T) O L E K) /\ (R = Tb1 u1 -> E. a E. j lrn_pointed M B (lrn_leafs Y T) O L E K a j))"))

		# -- The rows, by their numbers
		(define rows '(((0 . 1) . (2 . 3)) . (((4 . 5) . (6 . 7)) . 8)))
		(define pieces
			'("X = lr_none" "X = lr_line" "X = lr_hash" "X = lr_dot" "lrn_constToken W X" "lrn_signToken S W X" "lrn_numberToken S N X" "lrn_wordToken W X"
				"lrn_textToken T P G X"))
		(define (has? t n) (if (pair? t) (or (has? (car t) n) (has? (cdr t) n)) (= t n)))
		(define (into n t p) (if (pair? t) (if (has? (car t) n) `(orld ,(into n (car t) p)) `(orrd ,(into n (cdr t) p))) p))
		(define (out-of n t p)
			(if (pair? t) (cases* p (out-of n (car t) 'anr) (out-of n (cdr t) 'anr))
				(if (= t n) `(Lsyl anr ,p) `(sylc absurd (La1i ,(ne n t)) (Lsyl anl ,p)))))
		(define F
			(fold (λ (u n)
					(let ((token (str "lrn_token T P " (number n) " G N S W X")) (piece (list-ref pieces n)))
						(add-theorem (add-theorem u (cat "lrnTokenPut" n) '((T P G N S W X class)) (str piece " -> " token) (into n rows `(iand ,refl Lid)))
							(cat "lrnTokenOf" n) '((T P G N S W X class)) (str token " -> " piece) (out-of n rows 'Lid))))
				F (iota 0 1 9)))
		(theorem F lrnTokenC ((T P R G N S W X Y class)) #"X = Y -> (lrn_token T P R G N S W X <-> lrn_token T P R G N S W Y)" (proof (by congr)))

		# -- Each token from its parts
		(theorem F lrnConstTokenC ((W X L M K N class)) (flat #"L = K /\ M = N -> (X = lr_const L /\ (lrn_spells mz W M /\ lrn_behind sxt_hash L M) <->
			X = lr_const K /\ (lrn_spells mz W N /\ lrn_behind sxt_hash K N))") (proof (by congr)))
		(theorem F lrnConstPut ((W L M class) (hl #"xSet L") (hm #"xSet M")) #"lrn_spells mz W M /\ lrn_behind sxt_hash L M -> lrn_constToken W (lr_const L)"
			`(!! xPut l1 hl (!! xPut m1 hm (mpbird (Lsyl lrnConstTokenC (iand ,(at 2 1) ,(at 2 2))) (iand ,refl ,(up 2))))))
		(theorem F lrnSignTokenC ((X S W A C class)) (flat #"A = C -> (X = lr_sign A /\ (lrn_signed S A /\ lrn_spells mz W (lp_c A lm_nil)) <->
			X = lr_sign C /\ (lrn_signed S C /\ lrn_spells mz W (lp_c C lm_nil)))") (proof (by congr)))
		(theorem F lrnSignPut ((S W class) (s set)) #"lrn_signed S s /\ lrn_spells mz W (lp_c s lm_nil) -> lrn_signToken S W (lr_sign s)"
			`(!! xPut s1 xSetS (mpbird (Lsyl lrnSignTokenC anr) (iand ,refl anl))))
		(theorem F lrnNumberTokenC ((X V S A N C M class)) (flat #"A = C /\ N = M -> ((X = lr_num A N /\ V = N) /\ (lrn_signed S A /\ (pNat N /\ ~ paLT u20000000 N)) <->
			(X = lr_num C M /\ V = M) /\ (lrn_signed S C /\ (pNat M /\ ~ paLT u20000000 M)))") (proof (by congr)))
		(theorem F lrnNumFrom ((S A class) (n set) (ha #"xSet A")) #"lrn_signed S A /\ (pNat n /\ ~ paLT u20000000 n) -> lrn_numberToken S n (lr_num A n)"
			`(!! xPut s1 ha (!! xPut n1 xSetS (mpbird (Lsyl lrnNumberTokenC (iand ,(at 2 1) ,(at 2 2))) (iand (iand ,refl ,refl) ,(up 2))))))
		(theorem F lrnNumPut ((S class) (s n set)) #"lrn_signed S s /\ (pNat n /\ ~ paLT u20000000 n) -> lrn_numberToken S n (lr_num s n)"
			`(!! xPut s1 xSetS (!! xPut n1 xSetS (mpbird (Lsyl lrnNumberTokenC (iand ,(at 2 1) ,(at 2 2))) (iand (iand ,refl ,refl) ,(up 2))))))
		(theorem F lrnWordTokenC ((W X L K class)) (flat #"L = K -> (X = lr_word L /\ (lrn_spells mz W L /\ lrn_plain L) <->
			X = lr_word K /\ (lrn_spells mz W K /\ lrn_plain K))") (proof (by congr)))
		(theorem F lrnWordPut ((W L class) (hl #"xSet L")) #"lrn_spells mz W L /\ lrn_plain L -> lrn_wordToken W (lr_word L)"
			`(!! xPut l1 hl (mpbird (Lsyl lrnWordTokenC anr) (iand ,refl anl))))
		(theorem F lrnTextTokenC ((T P G X L N K M class)) (flat #"L = K /\ N = M ->
			((X = lr_text lr_double L /\ (pNat N /\ P = pAdd (ms G) N)) /\ lrn_stretch T (ms G) N L <->
				(X = lr_text lr_double K /\ (pNat M /\ P = pAdd (ms G) M)) /\ lrn_stretch T (ms G) M K)") (proof (by congr)))
		(theorem F lrnQuotedPut ((T P G N L class) (hl #"xSet L") (hn #"xSet N"))
			#"(pNat N /\ P = pAdd (ms G) N) /\ lrn_stretch T (ms G) N L -> lrn_textToken T P G (lr_text lr_double L)"
			`(!! xPut l1 hl (!! xPut n1 hn (mpbird (Lsyl lrnTextTokenC (iand ,(at 2 1) ,(at 2 2))) (iand (iand ,refl ,(fst (up 2))) ,(snd (up 2)))))))
))
