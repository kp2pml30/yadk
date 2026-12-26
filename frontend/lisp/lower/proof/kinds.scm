# The tests of the runtime on a word say what kind of value it is
(define-library (frontend lisp lower proof kinds)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(prefix (only (frontend lisp lower proof truth) F) frontend/lisp/lower/proof/truth:)
		(prefix (only (frontend lisp lower proof ints) F) frontend/lisp/lower/proof/ints:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/kinds"))
		(import-unit F frontend/lisp/lower/proof/truth:F)
		(import-unit F frontend/lisp/lower/proof/ints:F)

		(define (lit n)
			(case n
				((0) "mz") ((1) "u1") ((2) "u2") ((4) "u4") ((8) "u8") ((16) "u10")
				(else (str "(Tb" (remainder n 2) " " (lit (quotient n 2)) ")"))))
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define (sym s . more) (string->symbol (foldr str "" (cons s more))))
		(define two31 (expt 2 31))

		# -- Remainders

		(theorem F lzRemValC ((W M R C class)) #"R = C -> (paRem W M R <-> paRem W M C)" (proof (by congr)))
		(theorem F lzLowC ((W V B class)) #"W = V -> (paLT W B <-> paLT V B)" (proof (by congr)))
		(theorem F lzRemOfQuo ((G wff) (W M R Q class) (n #"G -> pNat Q") (e #"G -> pAdd (pMul Q M) R = W") (l #"G -> paLT R M")) #"G -> paRem W M R" '(iand l (word_quoI n e)))
		# (NAME WORD QUOTIENT, by 2, of odd words; LAST, of 8 or 16 in WORD): the remainders of a word that counts N
		(define rows
			(let ((low (λ (name c) (list name (str "pAdd (pMul u8 N) " (lit c)) (str "(pAdd (pMul u4 N) " (lit (quotient c 2)) ")") "N" 8 c)))
					(const (λ (name n) (list name (lit n) (lit (quotient n 2)) (lit (quotient n 8)) 8 (remainder n 8))))
					(high (λ (name c) (list name (str "pAdd u80000000 (pAdd (pMul u10 N) " (lit c) ")") (str "(pAdd u40000000 (pAdd (pMul u8 N) " (lit (quotient c 2)) "))")
						"(pAdd u8000000 N)" 16 c))))
				(list (const "Nil" 5) (const "False" 13) (const "True" 21) (low "Prim" 3) (low "Sym" 1) (high "Pair" 1) (high "Typed" 7) (high "Bytes" 5) (high "Clo" 3))))
		(define F
			(fold
				(λ (u row)
					(lets ((of (λ (i) (list-ref row i))) (name (of 0)) (word (of 1)) (half (of 2)) (last (of 3)) (big (of 4)) (c (of 5))
							(quo (λ (u part q m r)
								(add-theorem u (sym "lzQuo" name part) '((N class)) (str "pNat N -> pNat " q " /\\ pAdd (pMul " q " " (lit m) ") " (lit r) " = " word) '(:steps (by lia)))))
							(u (quo u "2" half 2 1)) (u (quo u "8" last big c))
							(rem (λ (part m r) (let ((q `(Lsyl ,(sym "lzQuo" name part) anl)))
								`(lzRemOfQuo ,(fst q) (mEqTrd ,(snd q) (opsSym anr)) (La1i ,(bkM-lt r m)))))))
						(add-theorem u (sym "lzRems" name) '((N W class)) (str "pNat N /\\ W = " word " -> paRem W u2 u1 /\\ paRem W " (lit big) " " (lit c))
							`(iand ,(rem "2" 2 1) ,(rem "8" big c)))))
				F rows))
		(theorem F lzHeapHigh ((N C W class)) #"(pNat N /\ pNat C) /\ W = pAdd u80000000 (pAdd (pMul u10 N) C) -> ~ paLT W u80000000" (proof (by lia :cert ((0 -1)))))
		(theorem F lzRemE ((W M R class) (bound q set)) #"paRem W M R -> paLT R M /\ E. q (finiteNat q /\ pAdd (pMul q M) R = W)" 'Lid)
		(theorem F lzQuoOf1 ((Q W class)) #"pNat Q /\ pAdd (pMul Q u8) u1 = W -> pNat (pMul u4 Q) /\ pAdd (pMul (pMul u4 Q) u2) u1 = W" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lzQuoOf3 ((Q W class)) #"pNat Q /\ pAdd (pMul Q u8) (Tb1 u1) = W -> pNat (pAdd (pMul u4 Q) u1) /\ pAdd (pMul (pAdd (pMul u4 Q) u1) u2) u1 = W"
			(proof (by lia :cert (#false ((0 1))))))
		(define (odd quo)
			(uses '(q) (snd '(!! lzRemE q))
				(let ((p `(Lsyl ,quo (iand (Lsyl indNatCv ,(fst 'anr)) ,(snd 'anr))))) `(lzRemOfQuo ,(fst p) ,(snd p) (La1i ,(bkM-lt 1 2))))))
		(theorem F lzOddQuo1 ((W class) (bound q set)) #"paRem W u8 u1 -> paRem W u2 u1" (odd 'lzQuoOf1))
		(theorem F lzOddQuo3 ((W class) (bound q set)) #"paRem W u8 (Tb1 u1) -> paRem W u2 u1" (odd 'lzQuoOf3))
		(theorem F lzQuoHigh3 ((Q W class)) #"pNat Q /\ pAdd (pMul Q u10) (Tb1 u1) = W -> pNat (pAdd (pMul u8 Q) u1) /\ pAdd (pMul (pAdd (pMul u8 Q) u1) u2) u1 = W"
			(proof (by lia :cert (#false ((0 1))))))
		(theorem F lzQuoHigh5 ((Q W class)) #"pNat Q /\ pAdd (pMul Q u10) (Tb1 u2) = W -> pNat (pAdd (pMul u8 Q) u2) /\ pAdd (pMul (pAdd (pMul u8 Q) u2) u2) u1 = W"
			(proof (by lia :cert (#false ((0 1))))))
		(theorem F lzOddQuoHigh3 ((W class) (bound q set)) #"paRem W u10 (Tb1 u1) -> paRem W u2 u1" (odd 'lzQuoHigh3))
		(theorem F lzOddQuoHigh5 ((W class) (bound q set)) #"paRem W u10 (Tb1 u2) -> paRem W u2 u1" (odd 'lzQuoHigh5))
		(theorem F lzOddHigh3 ((W class)) #"paRem W u10 (Tb1 u1) -> paRem W u2 u1" (named 'lzOddQuoHigh3))
		(theorem F lzOddHigh5 ((W class)) #"paRem W u10 (Tb1 u2) -> paRem W u2 u1" (named 'lzOddQuoHigh5))
		(theorem F lzOdd1 ((W class)) #"paRem W u8 u1 -> paRem W u2 u1" (named 'lzOddQuo1))
		(theorem F lzOdd3 ((W class)) #"paRem W u8 (Tb1 u1) -> paRem W u2 u1" (named 'lzOddQuo3))

		# -- Integers

		(theorem F lzNatDiff ((V A B class) (bound n set)) #"(pNat n /\ V = lp_nat n) /\ (pNat B /\ A = pAdd B n) -> lp_diff V A B"
			`(Lsyl (!! lzDiffI n) (iand (iand (mpbird (Lsyl bNatCong ,(snd 'anr)) (sylc pAddNat ,(fst 'anr) ,(fst 'anl))) ,(fst 'anr))
				(Lsyl (!! iex n) (iand (Lsyl lit_fin ,(fst 'anl)) (orld (iand ,(snd 'anl) ,(snd 'anr))))))))
		(theorem F lzNegDiff ((V A B class) (bound n set)) #"(pNat n /\ V = lp_neg n) /\ (pNat A /\ B = pAdd A (ms n)) -> lp_diff V A B"
			`(Lsyl (!! lzDiffI n) (iand (iand ,(fst 'anr) (mpbird (Lsyl bNatCong ,(snd 'anr)) (sylc pAddNat ,(fst 'anr) (Lsyl pSuccNat ,(fst 'anl)))))
				(Lsyl (!! iex n) (iand (Lsyl lit_fin ,(fst 'anl)) (orrd (iand ,(snd 'anl) ,(snd 'anr))))))))
		(theorem F lzIsIntI ((V class) (bound a b set)) #"E. a E. b lp_diff V a b -> lp_isInt V" 'Lid)
		(define (is-int a b body) `(Lsyl (!! lzIsIntI a b) (!! xPut a ,a (!! xPut b ,b ,body))))
		(theorem F lzNatInt ((V class) (bound n a b set)) #"pNat n /\ V = lp_nat n -> lp_isInt V"
			(is-int 'xSetS (num 0) `(Lsyl (!! lzNatDiff n) (iand ,(up 2) (iand (mpbird (Lsyl bNatCong anr) ,(nat 0))
				(mEqTrd anlr (mEqTrd (opsSym (Dadd01 ,(fst (up 2)))) (opsSym (Lsyl Taddeq1 anr)))))))))
		(theorem F lzNegInt ((V class) (bound n a b k set)) #"pNat n /\ V = lp_neg n -> lp_isInt V"
			`(!! opsUse k (Lsyl lzWordSet (Lsyl pSuccNat anl))
				,(is-int (num 0) 'xSetS `(Lsyl (!! lzNegDiff n) (iand ,(up 3) (iand (mpbird (Lsyl bNatCong anlr) ,(nat 0))
					(mEqTrd anr (mEqTrd ,(snd (up 2)) (mEqTrd (opsSym (Dadd01 (Lsyl pSuccNat ,(fst (up 3))))) (opsSym (Lsyl Taddeq1 anlr)))))))))))
		(theorem F lzDigitsNumber ((D N X class)) "lz_digits D N X -> pNat X" '(Lsyl anr anl))
		(theorem F lzEvenNat ((N W class)) #"pNat N /\ W = pMul u2 N -> pNat N /\ pAdd (pMul N u2) mz = W" (proof (by lia :cert (#false ((0 -1))))))
		(theorem F lzEvenNeg ((N D W class))
			#"(pNat N /\ pNat D) /\ (pAdd W (pMul u2 (ms N)) = u80000000 /\ (pAdd (ms N) D = u20000000 /\ pNat W)) -> pNat (pAdd D u20000000) /\ pAdd (pMul (pAdd D u20000000) u2) mz = W"
			(proof (by lia :cert (#false ((0 -1) (1 2))))))

		# -- The kinds, with what the tests see of the word

		(def F local lzAPrim ((V class) (dummy n set)) wff #"E. n V = lm_prim n")
		(def F local lzASym ((V class) (dummy m set)) wff #"E. m V = lp_sym m")
		(def F local lzABytes ((V class) (dummy s set)) wff #"E. s V = lp_bytes s")
		(def F local lzAClo ((V class) (dummy n b r g set)) wff #"E. n E. b E. r E. g V = lm_clo n b r g")
		(theorem F lzPrimI ((V class) (bound n set)) #"(E. n V = lm_prim n) -> lzAPrim V" 'Lid)
		(theorem F lzSymI ((V class) (bound m set)) #"(E. m V = lp_sym m) -> lzASym V" 'Lid)
		(theorem F lzBytesI ((V class) (bound s set)) #"(E. s V = lp_bytes s) -> lzABytes V" 'Lid)
		(theorem F lzCloI ((V class) (bound n b r g set)) #"(E. n E. b E. r E. g V = lm_clo n b r g) -> lzAClo V" 'Lid)
		(define (region high?)(if high? "~ paLT W u80000000" "paLT W u80000000"))
		(define (entry name) (let loop ((l rows)) (if (string=? (caar l) name) (car l) (loop (cdr l)))))
		(define (rems name) (let ((r (cddddr (entry name)))) (str "(paRem W u2 u1 /\\ paRem W " (lit (car r)) " " (lit (cadr r)) ")")))
		(define (facts name high? word) (str "(" (region high?) " /\\ (" (rems name) " /\\ " word "))"))
		(define (known high? word) (λ (name) (facts name high? (str "W = " word))))
		(define none "T.")
		# (NAME VALUE HIGH? WORD): WORD is a number or a text if the kind has 1 word
		(define kinds
			'(("Nil" "v = lm_nil" #false 5) ("False" "v = lm_false" #false 13) ("True" "v = lp_true" #false 21)
				("Prim" "lzAPrim v" #false #false) ("Sym" "lzASym v" #false #false) ("Int" "lp_isInt v" #false #false)
				("Pair" "lz_aPair v" #true "lz_isPair") ("Typed" "lz_aTyped v" #true "lz_isTyped")
				("Bytes" "lzABytes v" #true #false) ("Clo" "lzAClo v" #true #false) ("Wide" "lp_isInt v" #true #false)))
		(define (integer? name) (or (string=? name "Int") (string=? name "Wide")))
		(define (same-kind? a b) (or (string=? a b) (and (integer? a) (integer? b))))
		(define (word-text w) (if (number? w) (lit w) w))
		(define (kind-text k)
			(let ((name (car k)) (word (cadddr k)))
				(str "((" (cadr k) ") /\\ " (if (integer? name) (str "(" (region (caddr k)) " /\\ paRem W u2 mz)") (facts name (caddr k) (if word (str "W = " (word-text word)) none))) ")")))
		(define (any-of texts) (fold (λ (a b) (str a " \\/ " b)) (car texts) (cdr texts)))
		(define all-kinds (any-of (map kind-text kinds)))
		(define (index name) (let loop ((l kinds) (i 0)) (if (string=? (caar l) name) i (loop (cdr l) (+ i 1)))))
		(define (as name p) (dis (index name) (length kinds) p))

		(theorem F lzSmallE ((Y V W class) (bound n m set))
			(flat #"lz_small Y V W -> paLT W u80000000 /\ (
				(V = lm_nil /\ W = Tb1 u2 \/ (V = lm_false /\ W = Tb1 (Tb0 (Tb1 u1)) \/ V = lp_true /\ W = Tb1 (Tb0 (Tb1 u2)))) \/
				E. n (pNat n /\ (
					(V = lm_prim n /\ W = pAdd (pMul u8 n) (Tb1 u1) \/ E. m ((V = lp_sym m /\ pr m n e. Y) /\ W = pAdd (pMul u8 n) u1)) \/
					paLT n u20000000 /\ (V = lp_nat n /\ W = pMul u2 n \/ V = lp_neg n /\ pAdd W (pMul u2 (ms n)) = u80000000))))") 'Lid)
		(theorem F lzSymRow ((Y V W N class) (bound m set)) #"E. m ((V = lp_sym m /\ pr m N e. Y) /\ W = pAdd (pMul u8 N) u1) -> lzASym V /\ W = pAdd (pMul u8 N) u1"
			`(!! eex m (iand (Lsyl (!! lzSymI m) ,(ex '(m) '(Lsyl anl anl))) anr)))
		(theorem F lzSmallKind((Y W class) (v set) (bound n m d a b k set)) (str "pNat W /\\ lz_small Y v W -> " all-kinds)
			(let*
				((open '(Lsyl (!! lzSmallE n m) anr)) (low (λ (d) (fst `(Lsyl (!! lzSmallE n m) (Lsyl anr ,(up d))))))
					(const (λ (name d) (as name `(iand ,(fst 'anr) (iand ,(low d) (iand (Lsyl ,(sym "lzRems" name) (iand ,(nat 0) ,(snd 'anr))) ,(snd 'anr)))))))
					(counted (λ (name d value word n) (as name `(iand ,value (iand ,(low d) (iand (Lsyl ,(sym "lzRems" name) (iand ,n ,word)) (La1i tru)))))))
					(zero (λ (thm) `(lzRemOfQuo ,(fst thm) ,(snd thm) (La1i ,(bkM-lt 0 2))))))
				(split-ex (snd open)
					(split 'anr (const "Nil" 2) (split 'anr (const "False" 3) (const "True" 3)))
					'(n)
					(let ((n (λ (d) `(Lsyl anl (Lsyl anr ,(up d))))))
						(split (snd 'anr)
							(split 'anr
								(counted "Prim" 3 `(Lsyl (!! lzPrimI n) ,(ex '(n) (fst 'anr))) (snd 'anr) (n 2))
								(let ((row '(Lsyl (!! lzSymRow m) anr))) (counted "Sym" 3 (fst row) (snd row) (n 2))))
							(split (snd 'anr)
								(as "Int" `(iand (Lsyl (!! lzNatInt n a b) (iand ,(n 2) ,(fst 'anr)))
									(iand ,(low 3) ,(zero `(Lsyl lzEvenNat (iand ,(n 2) ,(snd 'anr)))))))
								(as "Int" `(iand (Lsyl (!! lzNegInt n a b k) (iand ,(n 2) ,(fst 'anr)))
									(iand ,(low 3) ,(uses '(d) `(Lsyl (!! lzLtE d) ,(fst (snd 'anl)))
										(zero `(Lsyl lzEvenNeg (iand (iand ,(n 3) (Lsyl indNatCv ,(fst 'anr)))
											(iand ,(snd (snd 'anl)) (iand ,(snd 'anr) (Lsyl anl ,(up 4)))))))))))))))))
		(theorem F lzCountNat0 ((N R class)) #"pNat N /\ R = mz -> pNat (pAdd (pMul u2 N) R)" (proof (by lia)))
		(theorem F lzCountNat1 ((N R class)) #"pNat N /\ R = u1 -> pNat (pAdd (pMul u2 N) R)" (proof (by lia)))
		(theorem F lzCountOdd ((Q W class) (bound r n set)) (str "lz_ofCount Q W -> " (region #true) " /\\ (" (rems "Clo") " /\\ T.)")
			`(!! eex r (!! eex n ,(note
				(let ((n (fst (snd (fst 'anl))))) (split (snd (snd 'anl)) `(Lsyl lzCountNat0 (iand ,n anr)) `(Lsyl lzCountNat1 (iand ,n anr))))
				`(iand (Lsyl lzHeapHigh (iand (iand anr ,(nat 3)) ,(snd 'anl))) (iand (Lsyl lzRemsClo (iand anr ,(snd 'anl))) (La1i tru)))))))
		(define (wide-even last)
			(let ((q (str "(pAdd u40000000 (pAdd (pMul u8 N) " last "))")))
				(str "W = pAdd u80000000 (pAdd (pMul u10 N) (pAdd u2 (pMul u8 P))) -> pNat " q #" /\ pAdd (pMul " q " u2) mz = W")))
		(theorem F lzWideQuo0 ((N P W class)) (str #"(pNat N /\ P = mz) /\ " (wide-even "u1")) (proof (by lia :cert (#false ((0 -8) (1 -1))))))
		(theorem F lzWideQuo1 ((N P W class)) (str #"(pNat N /\ P = u1) /\ " (wide-even "(Tb1 u2)")) (proof (by lia :cert (#false ((0 -8) (1 -1))))))
		(theorem F lzWideKindOf ((H X W class) (v set) (bound n m b p d x y k set)) (str #"lz_wide H X v W -> lp_isInt v /\ (" (region #true) #" /\ paRem W u2 mz)")
			(let*
				((digits (pth 'anl 'anr 'anl)) (nat-n `(Lsyl lzDigitsCount ,digits)) (signs (pth 'anl 'anr 'anr)) (word (pth 'anr 'anl 'anr)) (in (λ (p) `(Lsyl ,p anl)))
					(even (λ (thm) (let ((q `(Lsyl ,thm (iand (iand ,(in nat-n) ,(fst 'anr)) ,(in word))))) `(lzRemOfQuo ,(fst q) ,(snd q) (La1i ,(bkM-lt 0 2)))))))
				(foldr (λ (x p) `(!! eex ,x ,p))
					`(iand
						,(let ((nat-b `(Lsyl lzDigitsNumber ,(in digits)))) (split signs `(Lsyl (!! lzNatInt b x y) (iand ,nat-b ,(snd 'anr))) `(Lsyl (!! lzNegInt b x y k) (iand ,nat-b ,(snd 'anr)))))
						(iand
							(Lsyl lzHeapHigh (iand (iand ,nat-n (sylc pAddNat ,(nat 2) (sylc pMulNat ,(nat 8) (Lsyl lzSignNat ,signs)))) ,word))
							,(split signs (even 'lzWideQuo0) (even 'lzWideQuo1))))
					'(n m b p d))))
		(theorem F lzWideKind ((H X W class) (v set)) (str #"lz_wide H X v W -> lp_isInt v /\ (" (region #true) #" /\ paRem W u2 mz)") (named '(!! lzWideKindOf q1 q2 q3 q4 q5 q6 q7 q8)))
		(define (ways p cases) `(Lmpd ,p ,(fold (λ (a b) `(eord ,a ,b)) (car cases) (cdr cases))))
		(theorem F lzKindOf ((Y H X W class) (v set) (bound n m d a b k s r g r1 n1 set)) (str "pNat W /\\ lz_kind Y H X v W -> " all-kinds)
			(let*
				((heap (λ (name last value n word eq) (as name `(iand ,value (iand (Lsyl lzHeapHigh (iand (iand ,n ,(nat last)) ,word))
						(iand (Lsyl ,(sym "lzRems" name) (iand ,n ,word)) ,eq))))))
					(one (λ (name last) `(exp ,(heap name last (fst 'anr) (nat 0) (snd 'anr) (snd 'anr))))))
				(ways 'anr (list
					'(exp (Lsyl (!! lzSmallKind n m d a b k) (iand (Lsyl anl anl) anr))) (one "Pair" 1) (one "Typed" 7)
					(case-ex '(s n) (heap "Bytes" 5 `(Lsyl (!! lzBytesI s) ,(ex '(s) (pth 'anr 'anl 'anl))) `(Lsyl lzOctetsNat ,(pth 'anr 'anl 'anr 'anr)) (snd 'anr) '(La1i tru)))
					(case-ex '(n b r g) (as "Clo" `(iand (Lsyl (!! lzCloI n b r g) ,(ex '(n b r g) (fst 'anr))) (Lsyl (!! lzCountOdd r1 n1) ,(snd 'anr)))))
					`(exp ,(as "Wide" '(Lsyl lzWideKind anr)))))))

		# -- The tests

		(theorem F lzPrimProc ((v set)) #"lzAPrim v -> lp_isProc v" '(:steps (by decide)))
		(theorem F lzCloProc ((v set)) #"lzAClo v -> lp_isProc v" '(:steps (by decide)))
		(define object "lz_storeOnce H /\\ (lz_rep Y C H x v /\\ lz_word H x W)")
		(define (under p d) (if (= d 0) p `(Lsyl ,p ,(up d))))
		(define (unique m a b p q) `(Lmpd ,q (Lmpd ,p (Lmpd ,(nat b) (Lmpd ,(nat a) (La1i (ax_mp ,(bkM-nat m) word_remUnique)))))))
		(define (high? k) (caddr k))
		# what is known of the word: (region HIGH? PROOF), (rem M R PROOF), (is N PROOF)
		(define (of-kind k p)
			(if (integer? (car k))
				(list (list 'region (high? k) (fst p)) (list 'rem 2 0 (snd p)))
				(let ((r (cddddr (entry (car k)))) (word (cadddr k)))
					(append (list (list 'region (high? k) (fst p)) (list 'rem 2 1 (pth p 'anr 'anl 'anl)) (list 'rem (car r) (cadr r) (pth p 'anr 'anl 'anr)))
						(if (number? word) (list (list 'is word (pth p 'anr 'anr))) '())))))
		# a proof of any goal, if a fact of XS and 1 of YS exclude each other
		(define (clash xs ys)
			(fold
				(λ (found x)
					(fold
						(λ (found y)
							(cond
								(found found)
								((not (eq? (car x) (car y))) #false)
								((eq? (car x) 'region)
									(cond ((eq? (cadr x) (cadr y)) #false) ((cadr x) `(sylc absurd ,(caddr x) ,(caddr y))) (else `(sylc absurd ,(caddr y) ,(caddr x)))))
								((eq? (car x) 'is)
									(if (= (cadr x) (cadr y)) #false `(sylc absurd (La1i ,(ne (cadr x) (cadr y))) ,(tr2 (caddr x) (caddr y)))))
								((or (not (= (cadr x) (cadr y))) (= (caddr x) (caddr y))) #false)
								(else `(sylc absurd (La1i ,(ne (caddr x) (caddr y))) ,(unique (cadr x) (caddr x) (caddr y) (cadddr x) (cadddr y))))))
						found ys))
				#false xs))
		(define kind-of (λ (name) (list-ref kinds (index name))))
		# (NAME P WAY N KIND): the test of the word that WAY and N say holds for values of KIND only, those with P
		(define tests
			'(("Nil" "v = lm_nil" is #false "Nil") ("False" "v = lm_false" is #false "False") ("True" "v = lp_true" is #false "True")
				("Pair" "lz_aPair v" is #false "Pair") ("Typed" "lz_aTyped v" is #false "Typed") ("Int" "lp_isInt v" even 0 "Int")
				("Symbol" "lzASym v" low 1 "Sym") ("Prim" "lp_isProc v" low 3 "Prim")
				("Closure" "lp_isProc v" high 3 "Clo") ("Bytes" "lzABytes v" high 5 "Bytes")))
		(define (given way)
			(case way
				((is) "T.") ((even) "(pNat R /\\ paRem W u2 R)")
				(else (str "(pNat R /\\ (" (region (eq? way 'high)) " /\\ paRem W " (if (eq? way 'high) "u10" "u8") " R))"))))
		# what the premise says, from its proof P, and then what the test adds, from its proof Q
		(define (of-given way p) (if (or (eq? way 'low) (eq? way 'high)) (list (list 'region (eq? way 'high) (pth p 'anr 'anl))) '()))
		(define (of-test way n kind p q)
			(let ((rem (λ (rem) `(mpbid (Lsyl lzRemValC ,q) ,rem))))
				(case way
					((is)
						(let* ((k (kind-of kind)) (r (cddddr (entry kind))) (both `(Lsyl ,(sym "lzRems" kind) (iand ,(nat 0) ,q))))
							(append
								(list (list 'rem 2 1 (fst both)) (list 'rem (car r) (cadr r) (snd both))
									(list 'region (high? k) (if (high? k) `(Lsyl lzHeapHigh (iand (iand ,(nat 0) ,(nat (cadr r))) ,q))
										`(mpbird (Lsyl lzLowC ,q) (La1i ,(bkM-lt (cadddr k) two31))))))
								(if (high? k) '() (list (list 'is (cadddr k) q))))))
					((even) (list (list 'rem 2 0 (rem (snd p)))))
					(else
						(let ((r (rem (pth p 'anr 'anr))))
							(append (list (list 'rem (if (eq? way 'low) 8 16) n r))
								(list (list 'rem 2 1 `(Lsyl ,(sym (if (eq? way 'low) "lzOdd" "lzOddHigh") (str n)) ,r)))))))))
		(define (equal way n kind)
			(case way
				((is) (let ((w (cadddr (kind-of kind)))) (str "W = " (word-text w))))
				(else (str "R = " (lit n)))))
		(define F
			(fold
				(λ (u test)
					(lets ((name (car test)) (p (cadr test)) (way (caddr test)) (n (cadddr test)) (kind (car (cddddr test)))
							(pre (λ (d) (under '(Lsyl anr anl) d)))
							# the kinds that the premise alone doesn't exclude
							(others (filter (λ (k) (not (or (same-kind? (car k) kind) (clash (of-given way 'anr) (of-kind k 'anr))))) kinds))
							(no (sym "lzNo" name))
							(u(add-theorem u no '((v set)) (str "(" (any-of (map (λ (k) (str "(" (cadr k) ")")) others)) ") /\\ (" p ") -> mz = u1") '(:steps (by decide))))
							(place (λ (k q) (dis (let loop ((l others) (i 0)) (if (eq? (car l) k) i (loop (cdr l) (+ i 1)))) (length others) q)))
							(yes (cond ((string=? name "Prim") 'lzPrimProc) ((string=? name "Closure") 'lzCloProc) (else 'Lid)))
							(leaf
								(λ (k)
									(let* ((of (λ (d) (of-kind k (snd (under 'anr d))))) (value (fst '(Lsyl anr anl))) (excluded (clash (of-given way (pre 0)) (of 0))))
										(cond
											(excluded excluded)
											((same-kind? (car k) kind)
												`(ibid (exp (Lsyl ,yes ,value))
													(exp ,(if (eq? way 'is) (snd (snd (snd '(Lsyl anr anl))))
														(let ((r (find (λ (x) (and (eq? (car x) 'rem) (= (cadr x) (case way ((even) 2) ((low) 8) (else 16))))) (of 1)))
																(p (if (eq? way 'even) (snd (pre 1)) (snd (snd (pre 1))))))
															`(Lmpd ,(cadddr r) (Lmpd ,p (Lmpd ,(nat n) (Lmpd ,(fst (pre 1)) (La1i (ax_mp ,(bkM-nat (cadr r)) word_remUnique)))))))))))
											(else
												`(ibid (exp ,(clash (append (of-test way n kind (pre 1) 'anr) (of-given way (pre 1))) (of 1)))
													(exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl ,no (iand ,(place k value) anr)))))))))))
						(add-theorem u (sym "lzTold" name) (if (eq? way 'is) '((v set) (W class)) '((v set) (W R class)))
							(str "(" all-kinds ") /\\ " (given way) " -> (" (equal way n kind) " <-> " p ")")
							(ways 'anl (map (λ (k) `(exp ,(leaf k))) kinds)))))
				F tests))
		# no value with P has its word there
		(define F
			(fold
				(λ (u test)
					(lets ((name (car test)) (p (cadr test)) (far (caddr test)) (there (filter (λ (k) (eq? (high? k) far)) kinds)) (no (sym "lzFar" name))
							(u (add-theorem u no '((v set)) (str "(" (any-of (map (λ (k) (str "(" (cadr k) ")")) there)) ") /\\ (" p ") -> mz = u1") '(:steps (by decide))))
							(place (λ (k q) (dis (let loop ((l there) (i 0)) (if (eq? (car l) k) i (loop (cdr l) (+ i 1)))) (length there) q))))
						(add-theorem u (sym "lzNever" name) '((v set) (W class)) (str "(" all-kinds ") /\\ " (region far) " -> ~ (" p ")")
							(ways 'anl (map (λ (k) `(exp ,(or
								(clash (list (list 'region far (snd 'anl))) (list (list 'region (high? k) (fst (snd 'anr)))))
								`(Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl ,no (iand ,(place k '(Lsyl anl (Lsyl anr anl))) anr))))))))
								kinds)))))
				F '(("Symbol" "lzASym v" #true) ("Bytes" "lzABytes v" #false))))

		# -- Of an object

		(theorem F lzKindsOf ((Y C H W class) (x v set)) (str object " -> " all-kinds)
			(named '(Lsyl (!! lzKindOf q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11) (iand (Lsyl lz_wordNat (Lsyl anr anr)) lz_repKind))))
		(define (told name) `(Lsyl ,name (iand lzKindsOf (La1i tru))))
		(theorem F pub lz_wordNil ((Y C H W class) (x v set)) (str object " -> (W = Tb1 u2 <-> v = lm_nil)") (told 'lzToldNil))
		(theorem F pub lz_wordFalse ((Y C H W class) (x v set)) (str object " -> (W = Tb1 (Tb0 (Tb1 u1)) <-> v = lm_false)") (told 'lzToldFalse))
		(theorem F pub lz_wordTrue ((Y C H W class) (x v set)) (str object " -> (W = Tb1 (Tb0 (Tb1 u2)) <-> v = lp_true)") (told 'lzToldTrue))
		(theorem F pub lz_wordPair ((Y C H W class) (x v set)) (str object " -> (W = lz_isPair <-> lz_aPair v)") (told 'lzToldPair))
		(theorem F pub lz_wordTyped ((Y C H W class) (x v set)) (str object " -> (W = lz_isTyped <-> lz_aTyped v)") (told 'lzToldTyped))
		(define (told-of name) `(Lsyl ,name (iand (Lsyl lzKindsOf anl) anr)))
		(theorem F pub lz_wordInt ((Y C H W R class) (x v set)) (str "(" object ") /\\ " (given 'even) " -> (R = mz <-> lp_isInt v)") (told-of 'lzToldInt))
		(theorem F pub lz_wordSymbol ((Y C H W R class) (x v set) (bound m set)) (str "(" object ") /\\ " (given 'low) " -> (R = u1 <-> E. m v = lp_sym m)") (told-of 'lzToldSymbol))
		(theorem F pub lz_highSymbol ((Y C H W class) (x v set) (bound m set)) (str "(" object ") /\\ " (region #true) " -> ~ E. m v = lp_sym m") (told-of 'lzNeverSymbol))
		(theorem F pub lz_wordPrim ((Y C H W R class) (x v set)) (str "(" object ") /\\ " (given 'low) " -> (R = Tb1 u1 <-> lp_isProc v)") (told-of 'lzToldPrim))
		(theorem F pub lz_wordClosure ((Y C H W R class) (x v set)) (str "(" object ") /\\ " (given 'high) " -> (R = Tb1 u1 <-> lp_isProc v)") (told-of 'lzToldClosure))
		(theorem F pub lz_wordBytes ((Y C H W R class) (x v set) (bound s set)) (str "(" object ") /\\ " (given 'high) " -> (R = Tb1 u2 <-> E. s v = lp_bytes s)") (told-of 'lzToldBytes))
		(theorem F pub lz_lowBytes ((Y C H W class) (x v set) (bound s set)) (str "(" object ") /\\ " (region #false) " -> ~ E. s v = lp_bytes s") (told-of 'lzNeverBytes))
))
