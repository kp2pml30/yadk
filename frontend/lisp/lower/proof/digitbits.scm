# The digits of a number and the ops of each bit: what the loop `each-digit` computes at 1 place is the digit of the result there
(define-library (frontend lisp lower proof digitbits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp lower proof rows) lit)
		(prefix (only (frontend lisp lower proof masks) F) frontend/lisp/lower/proof/masks:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/digitbits"))
		(import-unit F frontend/lisp/lower/proof/masks:F)
		(define d32 (lit 32))
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define (natv p) `(Lsyl indNatCv ,p))
		(define (mul a b) `(sylc pMulNat ,a ,b))
		(define (add a b) `(sylc pAddNat ,a ,b))
		(define (sym p) `(opsSym ,p))
		(define (tr . l) (let loop ((l l)) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(loop (cdr l))))))
		(define (on-left p) `(Lsyl Taddeq1 ,p))
		(define (on-right p) `(Lsyl Taddeq2 ,p))
		(define (times-left p) `(Lsyl Tmuleq1 ,p))
		(define (times-right p) `(Lsyl Tmuleq2 ,p))
		(define base '(La1i lzBaseNat))
		(define weight '(La1i lzWeightNat))
		(define V 'xSetS)
		(define pow-n '(La1i word_powNat))
		(define one '(La1i powOneNat))
		(define base-pos `(La1i ,(bkM-lt 0 (expt 2 32))))

		# -- Digit J of a number

		(theorem F ldbWeight ((J class)) (str "pNat J -> lz_weight J = pow2 (pMul " d32 " J)")
			(named `(mEqTrd (opsSym (Lsyl (ax_mp lzPow32 (ax_mp word_powNat word_powBase)) Lid)) (opsSym (Lsyl (ax_mp ,(bkM-nat 32) (ax_mp ,(bkM-nat 2) word_powMul)) Lid)))))
		(define digit-text #"(pNat J /\ (pNat C /\ paLT C lz_base)) /\ E. l E. h (((pNat l /\ pNat h) /\ paLT l (lz_weight J)) /\ X = pAdd l (pMul (pAdd C (pMul h lz_base)) (lz_weight J)))")
		(def F lz_digitIs ((X J C class) (dummy l h set)) wff digit-text)
		(theorem F ldbDigitE ((X J C class) (bound l h set)) (str "lz_digitIs X J C -> " digit-text) 'Lid)
		(theorem F ldbDigitI ((X J C class) (bound l h set)) (str digit-text " -> lz_digitIs X J C") 'Lid)
		(define at-bit (str #"lz_digitIs X J C /\ (pNat I /\ paLT I " d32 ")"))
		(theorem F ldbBit ((X J C I class) (bound l h set)) (str at-bit " -> (yb_bit X (pAdd (pMul " d32 " J) I) <-> yb_bit C I)")
			(uses '(l h) '(Lsyl anr (Lsyl (!! ldbDigitE l h) anl))
				(let*
					((digit `(Lsyl (!! ldbDigitE l h) ,(fst (up 1)))) (j (pth digit 'anl 'anl)) (c (pth digit 'anl 'anr 'anl)) (i (pth (up 1) 'anr 'anl)) (l (pth 'anr 'anl 'anl 'anl)) (h (pth 'anr 'anl 'anl 'anr))
						(w `(Lsyl ldbWeight ,j)))
					`(bitrd (Lsyl lbiBitC (iand ,(tr (snd 'anr) (on-right (times-right w))) ,refl))
						(bitrd (Lsyl lbdBitHigh (iand (iand (iand ,l ,(add c (mul h base))) (iand ,(mul (nat 32) j) ,i)) (mpbid (Lsyl ordLtCongR ,w) ,(pth 'anr 'anl 'anr))))
							(bitrd (Lsyl lbiBitC (iand ,(on-right (times-right '(La1i (Teqcom lzPow32)))) ,refl))
								(Lsyl lbdBitLow (iand (iand (iand ,c ,h) (iand ,(nat 32) ,i)) ,(pth (up 1) 'anr 'anr)))))))))
		(theorem F ldbGather ((Y W C H B class)) #"((pNat Y /\ pNat W) /\ (pNat C /\ pNat H)) /\ pNat B -> pAdd (pAdd Y (pMul C W)) (pMul H (pMul W B)) = pAdd Y (pMul (pAdd C (pMul H B)) W)"
			(let ((y (pth 'anl 'anl 'anl)) (w (pth 'anl 'anl 'anr)) (c (pth 'anl 'anr 'anl)) (h (pth 'anl 'anr 'anr)) (b 'anr))
				(tr `(Daddass ,y ,(mul c w) ,(mul h (mul w b)))
					(on-right (tr (on-right (tr (times-right `(Dmulcom ,w ,b)) (sym `(Dmulass ,h ,b ,w)))) (sym `(Daddmul ,c ,(mul h b) ,w)))))))
		(theorem F ldbLessNext ((B M class)) #"(pNat B /\ pNat M) /\ paLT B M -> ~ paLT M (ms B)" (proof (by lia :cert ((0 1)))))
		(theorem F ldbRead ((D N X J C class) (bound l c x h set)) #"lz_digits D N X /\ (paLT J N /\ lz_digitAt D J C) -> lz_digitIs X J C"
			(let ((digits (λ (d) (fst (up d)))) (j (λ (d) (pth (up d) 'anr 'anr 'anl 'anl))))
				(uses '(x h) `(Lsyl (!! lz_digitsFirst x h) (iand anl (iand (Lsyl pSuccNat ,(j 0)) (Lsyl ldbLessNext (iand (iand ,(j 0) (Lsyl anl (Lsyl lz_digitsNat anl))) ,(pth 'anr 'anl))))))
					(uses '(l c) `(Lsyl (!! lz_digitsLast l c) (iand ,(j 1) ,(fst 'anr)))
						(let*
							((low (pth 'anr 'anl 'anl)) (nats `(Lsyl lz_digitsNat ,low)) (l (pth nats 'anr 'anl)) (same `(Lsyl lz_digitOnce (iand ,(pth 'anr 'anl 'anr) ,(pth (up 2) 'anr 'anr)))) (digit (pth (up 2) 'anr 'anr 'anl 'anr)) (h (pth 'anlr 'anr 'anl)))
							`(Lsyl (!! ldbDigitI l h) (iand (iand ,(j 2) ,digit) ,(ex '(l h) `(iand (iand (iand ,l ,h) ,(pth nats 'anr 'anr))
								,(tr (pth 'anlr 'anr 'anr) (on-left (tr (snd 'anr) (on-right (times-left same)))) (on-right (times-right `(Lsyl lzWeightNext ,(j 2))))
									`(Lsyl ldbGather (iand (iand (iand ,l ,weight) (iand ,(fst digit) ,h)) ,base))))))))))))
		(theorem F ldbNoTimes ((Y P class)) #"pNat Y /\ pNat P -> pAdd Y (pMul mz P) = Y" '(mEqTrd (Lsyl Taddeq2 (Dmul01 anr)) (Dadd02 anl)))
		(theorem F ldbWider ((D M Y J class) (bound k set)) #"lz_digits D M Y /\ (pNat J /\ ~ paLT J M) -> paLT Y (lz_weight J)"
			(let ((k (natv (fst 'anr))))
				(split`(sylc word_compare ,(pth 'anr 'anl) (Lsyl anl (Lsyl lz_digitsNat anl)))
					(uses '(k) '(Lsyl (!! lzLeE k) anr)
						(let* ((nats `(Lsyl lz_digitsNat ,(fst (up 2)))) (m (fst nats)) (y (pth nats 'anr 'anl)))
							`(mpbid (Lsyl word_ltCongL (Lsyl ldbNoTimes (iand ,y ,weight)))
								(mpbird (Lsyl ordLtCongR ,(tr `(Lsyl lzWeightC ,(sym (snd 'anr))) `(Lsyl lzWeightAdd (iand ,m ,k))))
									(Lsyl lzDigitOver (iand (iand (iand ,y ,weight) ,(pth nats 'anr 'anr)) (iand ,(nat 0) (mpbird (Lsyl ordLtCongR (Lsyl ldbWeight ,k)) (Lsyl abw_powPos ,(mul (nat 32) k))))))))))
					`(sylc absurd ,(pth (up 1) 'anr 'anr) anr))))
		(theorem F ldbNone ((D M Y J class) (bound l h k x set)) #"lz_digits D M Y /\ (pNat J /\ ~ paLT J M) -> lz_digitIs Y J mz"
			`(Lsyl (!! ldbDigitI l h) (iand (iand ,(fst 'anr) (iand ,(nat 0) ,base-pos)) (!! opsUseNat x (Lsyl ,(pth 'anr 'anl) (Lsyl lz_digitsNat anl)) ,(put-as 'l V (put-as 'h (num 0)
				(let* ((is (tr (at 3 2) (snd (at 3 1)))) (nat-l `(mpbird (Lsyl bNatCong ,(at 3 2)) ,(natv (fst (at 3 1))))))
					`(iand (iand (iand ,nat-l (mpbird (Lsyl bNatCong anr) ,(nat 0))) (mpbird (Lsyl word_ltCongL ,is) (Lsyl (!! ldbWider k) ,(up 3))))
						,(tr (sym is) (sym `(Lsyl ldbNoTimes (iand ,nat-l ,weight)))
							(on-right (times-left (sym (tr (on-right (times-left 'anr)) `(Lsyl ldbNoTimes (iand ,(nat 0) ,base)))))))))))))))

		# -- The lowest J digits of the number O are written

		(define low-text #"E. l E. h ((lz_digits D J l /\ pNat h) /\ O = pAdd l (pMul h (lz_weight J)))")
		(def F lz_lowDigits ((D J O class) (dummy l h set)) wff low-text)
		(theorem F ldbLowE ((D J O class) (bound l h set)) (str "lz_lowDigits D J O -> " low-text) 'Lid)
		(theorem F ldbLowI ((D J O class) (bound l h set)) (str low-text " -> lz_lowDigits D J O") 'Lid)
		(define next-text #"(pNat C /\ paLT C lz_base) /\ E. l E. h ((lz_digits D J l /\ pNat h) /\ O = pAdd l (pMul (pAdd C (pMul h lz_base)) (lz_weight J)))")
		(def F lz_lowNext ((D J O C class) (dummy l h set)) wff next-text)
		(theorem F ldbNextE ((D J O C class) (bound l h set)) (str "lz_lowNext D J O C -> " next-text) 'Lid)
		(theorem F ldbNextI ((D J O C class) (bound l h set)) (str next-text " -> lz_lowNext D J O C") 'Lid)
		(theorem F ldbLowNone ((D O class) (bound l h x set)) "pNat O -> lz_lowDigits D mz O"
			`(Lsyl (!! ldbLowI l h) (!! opsUseNat x Lid ,(put-as 'l (num 0) (put-as 'h V
				(let ((is (tr 'anr (snd (at 3 1)))) (nat-h `(mpbird (Lsyl bNatCong anr) ,(natv (fst (at 3 1))))))
					`(iand (iand (mpbird (Lsyl lzDigitsC (iand ,refl ,(at 3 2))) (La1i lz_digitsNone)) ,nat-h)
						,(tr (sym is) (sym (tr (on-left (at 3 2)) `(Dadd01 ,(mul nat-h weight)) (times-right '(La1i lzWeightNone)) `(Dmul12 ,nat-h)))))))))))
		(theorem F ldbNextC ((D J O C B class)) "C = B -> (lz_lowNext D J O C <-> lz_lowNext D J O B)" (proof (by congr)))
		(theorem F ldbLowNext ((D J O class) (bound c l h k d x y set)) #"lz_lowDigits D J O -> E. c lz_lowNext D J O c"
			(uses '(d k) '(!! ldbLowE d k)
				(uses '(x y) `(Lsyl (!! lz_cutSome y x) (iand ,(pth 'anr 'anl 'anr) (iand ,base ,base-pos)))
					(put-as 'c V
						(let ((x (natv (pth 'anlr 'anl 'anr))) (y (natv (pth 'anlr 'anl 'anl))) (low (at 3 1)))
							`(mpbird (Lsyl ldbNextC anr) (Lsyl (!! ldbNextI d y) (iand (iand ,x ,(pth 'anlr 'anr 'anr)) ,(ex '(d y) `(iand (iand ,(pth low 'anl 'anl) ,y)
								,(tr (snd low) (on-right (times-left `(Lsyl lzCutTurn (iand (iand ,base (iand ,y ,x)) ,(pth 'anlr 'anr 'anl))))))))))))))))
		(theorem F ldbNextIs ((D J O C class) (bound l h set)) "lz_lowNext D J O C -> lz_digitIs O J C"
			(uses '(l h) '(Lsyl anr (!! ldbNextE l h))
				(let ((nats `(Lsyl lz_digitsNat ,(pth 'anr 'anl 'anl))))
					`(Lsyl (!! ldbDigitI l h) (iand (iand ,(fst nats) (Lsyl anl (Lsyl (!! ldbNextE l h) anl)))
						,(ex '(l h) `(iand (iand (iand ,(pth nats 'anr 'anl) ,(pth 'anr 'anl 'anr)) ,(pth nats 'anr 'anr)) ,(snd 'anr))))))))
		(theorem F ldbPut ((D G J O C class) (bound l h m set)) #"lz_lowNext D J O C /\ (lz_digitsBut D G J /\ lz_digitAt G J C) -> lz_lowDigits G (ms J) O"
			(uses '(l h) '(Lsyl anr (Lsyl (!! ldbNextE l h) anl))
				(let*
					((g (λ (d) (up d))) (low (λ (d) (pth (at (+ d 1) 1) 'anl 'anl))) (nats (λ (d) `(Lsyl lz_digitsNat ,(low d)))) (j (λ (d) (fst (nats d)))) (l (λ (d) (pth (nats d) 'anr 'anl))) (h (λ (d) (pth (at (+ d 1) 1) 'anl 'anr)))
						(c (λ (d) (pth `(Lsyl (!! ldbNextE l h) ,(fst (up (+ d 1)))) 'anl 'anl)))
						(more (λ (d) `(Lsyl lz_digitsMore (iand (Lsyl lz_digitsKeep (iand (Lsyl lz_digitsButSame (iand ,(pth (up (+ d 1)) 'anr 'anl) (iand ,(j d) (Lsyl ordIrrefl ,(j d))))) ,(low d))) ,(pth (up (+ d 1)) 'anr 'anr))))))
					`(!! opsUseNat m ,(add (l 0) (mul (c 0) weight)) (Lsyl (!! ldbLowI m h) ,(ex '(m h)
						`(iand (iand (mpbird (Lsyl lzDigitsC (iand ,refl ,(snd 'anr))) ,(more 1)) ,(h 1))
							,(tr (snd (at 2 1)) (sym `(Lsyl ldbGather (iand (iand (iand ,(l 1) ,weight) (iand ,(c 1) ,(h 1))) ,base)))
								(on-left (sym (snd 'anr))) (on-right (times-right (sym `(Lsyl lzWeightNext ,(j 1)))))))))))))
		(theorem F ldbOver ((L W Z O class)) #"((pNat L /\ pNat W) /\ pNat Z) /\ (O = pAdd L (pAdd W Z) /\ paLT O W) -> paLT W W" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F ldbZero ((K class)) #"pNat K /\ ~ paLT mz K -> K = mz" '(casesda anr (sylc absurd anlr (sylc ordNonzero (Lsyl anl anl) anr))))
		(theorem F ldbEnd ((D N O class) (bound l h d set)) #"lz_lowDigits D N O /\ paLT O (lz_weight N) -> lz_digits D N O"
			(uses '(l h) '(Lsyl (!! ldbLowE l h) anl)
				(let*
					((low (λ (d) (pth (at (+ d 1) 1) 'anl 'anl))) (l (λ (d) (pth `(Lsyl lz_digitsNat ,(low d)) 'anr 'anl))) (h (λ (d) (pth (at (+ d 1) 1) 'anl 'anr))) (is (λ (d) (snd (at (+ d 1) 1)))))
					`(casesda
						,(uses '(d) '(Lsyl (!! lzLtE d) anr)
							(let ((d (natv (fst 'anr))))
								`(sylc absurd (Lsyl ordIrrefl ,weight) (Lsyl ldbOver (iand (iand (iand ,(l 2) ,weight) ,(mul weight d)) (iand
									,(tr (is 2) (on-right (tr (times-left (sym (snd 'anr))) `(Dmulcom ,(add one d) ,weight) `(Dmuladd ,weight ,one ,d) (on-left `(Dmul12 ,weight)))))
									,(pth (up 3) 'anr)))))))
						(mpbird (Lsyl lzDigitsC (iand ,refl ,(tr (is 1) (on-right (times-left `(Lsyl ldbZero (iand ,(h 1) anr)))) `(Lsyl ldbNoTimes (iand ,(l 1) ,weight))))) ,(low 1))))))

		# -- The bits of integers, by their numbers and signs

		(theorem F ldbTurnBack ((T A P Z class)) "pNat A /\\ lz_inverse T A P Z -> lz_inverse T Z P A"
			`(iand anl ,(split '(Lsyl lzInverseBit anr)
				`(orld (iand anr ,(sym '(Lsyl lzInverse0 (iand (Lsyl anr anl) anr)))))
				`(orrd (iand anr (mEqTrd (Lsyl Tsuceq (Daddcom ,(pth (up 1) 'anr 'anl) (Lsyl anl anl))) (Lsyl lzInverse1 (iand (Lsyl anr anl) anr))))))))
		(theorem F ldbTurnLow ((T A Z class)) #"(pNat A /\ paLT A lz_base) /\ lz_inverse T A lz_base Z -> paLT Z lz_base"
			(split '(Lsyl lzInverseBit anr)
				`(mpbird (Lsyl word_ltCongL (Lsyl lzInverse0 (iand (Lsyl anr anl) anr))) ,(pth (up 1) 'anl 'anr))
				`(Lsyl lzTurnLow (iand (iand ,(pth (up 1) 'anl 'anl) ,(pth (up 1) 'anr 'anl)) (Lsyl lzInverse1 (iand (Lsyl anr anl) anr))))))
		(define signed #"(pNat N /\ lz_signs X N P)")
		# a bit of the integer at the path in the givens, whose sign is SIDE, by that of its number
		(define (int-bit side . path)
			(let ((int (apply pth (cons (up 1) path))))
				`(bitrd (Lsyl lbiIntC (iand (Lsyl ,(if (= side 0) 'lbdSigns0 'lbdSigns1) (iand ,(snd int) anr)) ,refl)) (Lsyl ,(if (= side 0) 'lbiNat 'lbiNeg) ,(fst int)))))
		(theorem F ldbPast ((X N P I class)) (str signed #" /\ ~ yb_bit N I -> (lp_bit X I <-> P = u1)")
			(split `(Lsyl lbdSignsBit ,(pth 'anl 'anr))
				`(binthd (mpbird (noteqd ,(int-bit 0 'anl)) ,(snd (up 1))) (Lsyl lbdNotOne anr))
				`(bithd (mpbird ,(int-bit 1 'anl) ,(snd (up 1))) anr)))
		(theorem F ldbNoBit ((X N P I class)) (str signed #" /\ (lp_bit X I <-> P = u1) -> ~ yb_bit N I")
			(split `(Lsyl lbdSignsBit ,(pth 'anl 'anr))
				`(mpbid (noteqd ,(int-bit 0 'anl)) (mpbird (noteqd ,(snd (up 1))) (Lsyl lbdNotOne anr)))
				`(mpbid ,(int-bit 1 'anl) (mpbird ,(snd (up 1)) anr))))
		(define (digit-of p) `(Lsyl (!! ldbDigitE l h) ,p))
		(theorem F ldbPlace ((X N P J C S I class) (bound l h set))
			(str "(" signed #" /\ lz_inverse P C lz_base S) /\ (lz_digitIs N J C /\ (pNat I /\ paLT I " d32 ")) -> (lp_bit X (pAdd (pMul " d32 " J) I) <-> yb_bit S I)")
			(let ((bit `(Lsyl (!! ldbBit l h) ,(snd (up 1)))) (inverse (pth (up 1) 'anl 'anr)) (c (pth (digit-of (pth (up 1) 'anr 'anl)) 'anl 'anr 'anl)) (i (pth (up 1) 'anr 'anr)))
				(split `(Lsyl lbdSignsBit ,(pth 'anl 'anl 'anr))
					`(bitrd ,(int-bit 0 'anl 'anl) (bitrd ,bit (Lsyl lbiBitC (iand ,(sym `(Lsyl lzInverse0 (iand ,inverse anr))) ,refl))))
					`(bitrd ,(int-bit 1 'anl 'anl) (bitrd (noteqd ,bit) (bicomd (Lsyl con2b (Lsyl lboFlip (iand (iand (iand ,c ,(fst inverse)) ,(fst i)) (iand ,(snd i)
						,(tr `(DaddS1 ,c ,(fst inverse)) `(Lsyl lzInverse1 (iand ,inverse anr)) '(La1i (Teqcom lzPow32)))))))))))))

		# -- The ops of each bit: name, relation of words, number, 2 bits as text, congruence, row; and that 2 bits that are 0 give 0, by the
		# proofs (S D) and (T D) with D more in the context

		(define (none s d) `(sylc absurd ,(s d) anr))
		(define ops
			(list
				(list "and" "abp_isAnd" "band" (λ (x y) (str x #" /\ " y)) (λ (p q) `(aneqd ,p ,q)) 2 (λ (s t) `(mtd ,(s 0) (exp (Lsyl anl anr)))))
				(list "or" "abp_isOr" "bior" (λ (x y) (str x #" \/ " y)) (λ (p q) `(oreqd ,p ,q)) 3 (λ (s t) `(mtd ,(s 0) (exp ,(split 'anr 'anr (none t 2))))))
				(list "xor" "abp_isXor" "bxor" (λ (x y) (str "~ (" x " <-> " y ")")) (λ (p q) `(noteqd (bieqd ,p ,q))) 4
					(λ (s t) `(Lsyl notnot1 (ibid (exp ,(none s 1)) (exp ,(none t 1))))))))
		(theorem F ldbWide ((N M O class)) #"(pNat N /\ pNat M) /\ pNat O -> (paLT N (pow2 (pAdd N (pAdd M O))) /\ paLT M (pow2 (pAdd N (pAdd M O)))) /\ paLT O (pow2 (pAdd N (pAdd M O)))"
			(let* ((more (add (snd 'anl) 'anr)) (wide `(Lsyl lbiWide (iand ,(fst 'anl) ,more))) (rest `(Lsyl lbiWideSum (iand (iand (iand ,(snd 'anl) anr) ,pow-n) ,(snd wide)))))
				`(iand (iand ,(fst wide) ,(fst rest)) ,(snd rest))))
		(theorem F ldbNotUnder ((I W class)) #"pNat I /\ pNat W -> ~ paLT (pAdd I W) W" (proof (by lia)))
		(define ints #"((pNat N /\ lz_signs X N P) /\ (pNat M /\ lz_signs Y M Q)) /\ (pNat O /\ lz_signs V O R)")
		(define (side x n p a s) (str #"(((pNat " n #" /\ lz_signs " x " " n " " p #") /\ lz_inverse " p " " a " lz_base " s #") /\ lz_digitIs " n " J " a ")"))
		(define digits (str "(" (side "X" "N" "P" "A" "S") #" /\ " (side "Y" "M" "Q" "B" "T") #") /\ " (side "V" "O" "R" "C" "U")))
		(define fits #"(pNat W /\ (paLT N (pow2 W) /\ paLT M (pow2 W)))")
		(define (add-op u op)
			(let*
				((n (λ (s) (string->symbol (str "ldb" s (car op))))) (row (str "lp_bits lp_" (caddr op) " X Y V")) (text (cadddr op)) (cong (list-ref op 4)) (at-k (string->symbol (str "lbo" (list-ref '("And" "Or" "Xor") (- (list-ref op 5) 2)) "At")))
					(bits (λ (p) `(Lsyl anr (Lsyl ,(string->symbol (str "lbiRow" (list-ref op 5) "E")) (iand (Lsyl (bi1i lbiRowsOf) ,p) ,refl)))))
					(sign-text (str "(R = u1 <-> " (text "P = u1" "Q = u1") ")"))
					# the digit at 1 place
					(u
						(let*
							((of (λ (d . path) (apply pth (cons (up (+ 2 d)) (cons 'anl path))))) (x (λ (d) (of d 'anl 'anl))) (y (λ (d) (of d 'anl 'anr))) (v (λ (d) (of d 'anr)))
								(i (λ (d) (natv (fst (at (+ 2 d) 1))))) (less (λ (d) (at (+ 2 d) 2)))
								(place (λ (s) `(Lsyl (!! ldbPlace l h) (iand ,(fst (s 0)) (iand ,(snd (s 0)) (iand ,(i 0) ,(less 0)))))))
								(high (λ (s) (λ (d) (let ((inverse (pth (s d) 'anl 'anr)))
									`(Lsyl lzDigitHigh (iand (iand (iand ,(fst inverse) (Lsyl ldbTurnLow (iand ,(pth (digit-of (snd (s d))) 'anl 'anr) ,inverse))) ,(i d)) ,(less d)))))))
								(k (add (mul (nat 32) (pth (digit-of (snd (x 0))) 'anl 'anl)) (i 0))))
							(add-theorem u (n "Digit") '((X Y V N M O P Q R J A B C S T U class) (bound i l h set)) (str "(" digits #") /\ " row " -> " (cadr op) " u40 S T U")
								`(!! ialda i (casesda
									(bitrd (bicomd ,(place v)) (bitrd (Lsyl ,at-k (iand ,(bits (snd (up 2))) ,k)) ,(cong (place x) (place y))))
									(binthd ,((high v) 0) ,((list-ref op 6) (high x) (high y))))))))
					# the sign, by a bit above all numbers
					(u
						(let*
							((num (λ (k) (list-ref (list (pth 'anl 'anl 'anl 'anl) (pth 'anl 'anl 'anr 'anl) (pth 'anl 'anr 'anl)) k))) (wide `(Lsyl ldbWide (iand (iand ,(num 0) ,(num 1)) ,(num 2))))
								(k (add (num 0) (add (num 1) (num 2))))
								(past (λ (side n less) `(Lsyl ldbPast (iand ,side (Lsyl lbiHigh (iand (iand ,(num n) ,k) ,less)))))))
							(add-theorem u (n "Sign") '((X Y V N M O P Q R class)) (str "(" ints #") /\ " row " -> " sign-text)
								`(bitrd (bicomd ,(past (pth 'anl 'anr) 2 (snd wide))) (bitrd (Lsyl ,at-k (iand ,(bits 'anr) ,k))
									,(cong (past (pth 'anl 'anl 'anl) 0 (pth wide 'anl 'anl)) (past (pth 'anl 'anl 'anr) 1 (pth wide 'anl 'anr))))))))
					# the result has no more bits than both numbers
					(u
						(let*
							((g (λ path (apply pth (cons (up 1) path)))) (w (g 'anr 'anl)) (i (natv 'anr)) (k (add i w)) (x (g 'anl 'anl 'anl 'anl)) (y (g 'anl 'anl 'anl 'anr)) (v (g 'anl 'anl 'anr))
								(past (λ (side less) `(Lsyl ldbPast (iand ,side (Lsyl lboHigh (iand (iand (iand ,(fst side) ,w) ,k) (iand ,less (Lsyl ldbNotUnder (iand ,i ,w))))))))))
							(add-theorem u (n "Fits") '((X Y V N M O P Q R W class) (bound i set)) (str "((" ints #") /\ " row #") /\ " fits " -> paLT O (pow2 W)")
								`(Lsyl lboSize (iand (iand ,(pth 'anl 'anl 'anr 'anl) ,(pth 'anr 'anl)) (!! iald i (exp (Lsyl ldbNoBit (iand ,v
									(bitrd (Lsyl ,at-k (iand ,(bits (g 'anl 'anr)) ,k)) (bitrd ,(cong (past x (g 'anr 'anr 'anl)) (past y (g 'anr 'anr 'anr))) (bicomd (Lsyl ,(n "Sign") ,(g 'anl)))))))))))))))
				u))
		(define F (fold add-op F ops))
))
