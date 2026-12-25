# The sums and the bits behind 1 round of the loops of shifts and bit ops over digits, and the rows for integers of any size
(define-library (frontend lisp lower proof bitdigits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend lisp source fine) add-theorem)
		(prefix (only (frontend lisp lower proof low) F) frontend/lisp/lower/proof/low:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/bitdigits"))
		(import-unit F frontend/lisp/lower/proof/low:F)
		(define (natv p) `(Lsyl indNatCv ,p))
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define pow2n '(La1i word_powNat))
		(define (mul a b) `(sylc pMulNat ,a ,b))
		(define (add a b) `(sylc pAddNat ,a ,b))
		(define (sym p) `(opsSym ,p))
		(define (tr . l) (let loop ((l l)) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(loop (cdr l))))))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(La1i ,f) args))
		(define (on-left p) `(Lsyl Taddeq1 ,p))
		(define (on-right p) `(Lsyl Taddeq2 ,p))
		(define (times-left p) `(Lsyl Tmuleq1 ,p))
		(define (times-right p) `(Lsyl Tmuleq2 ,p))

		# -- The sums of a round

		(theorem F lbdSwap ((A K P class)) #"(pNat A /\ pNat K) /\ pNat P -> pMul (pMul A K) P = pMul (pMul A P) K"
			(let ((a (pth 'anl 'anl)) (k (pth 'anl 'anr)) (p 'anr)) (tr `(Dmulass ,a ,k ,p) (times-right `(Dmulcom ,k ,p)) (sym `(Dmulass ,a ,p ,k)))))
		(theorem F lbdLeftSum ((S C X J A Q D class))
			#"(((pNat S /\ pNat C) /\ (pNat X /\ pNat J)) /\ ((pNat A /\ pNat Q) /\ pNat D)) /\ (pAdd S C = pAdd X J /\ pAdd A C = pAdd Q D) -> pAdd (pAdd S Q) D = pAdd (pAdd X A) J"
			(proof (by lia :cert ((0 1) (1 -1)))))
		(define left-given
			(str #"((((pNat B /\ pNat P) /\ (pNat K /\ pNat S)) /\ ((pNat C /\ pNat X) /\ (pNat J /\ pNat A))) /\ (pNat Q /\ pNat D)) /\ "
				"(pAdd S (pMul C P) = pAdd (pMul X K) J /\\ pAdd (pMul A K) C = pAdd Q (pMul D B))"))
		(theorem F pub lz_leftRound ((B P K S C X J A Q D class)) (str left-given " -> pAdd (pAdd S (pMul Q P)) (pMul D (pMul P B)) = pAdd (pMul (pAdd X (pMul A P)) K) J")
			(let*
				((g (λ path (apply pth (cons 'anl path)))) (b (g 'anl 'anl 'anl 'anl)) (p (g 'anl 'anl 'anl 'anr)) (k (g 'anl 'anl 'anr 'anl)) (s (g 'anl 'anl 'anr 'anr))
					(c (g 'anl 'anr 'anl 'anl)) (x (g 'anl 'anr 'anl 'anr)) (j (g 'anl 'anr 'anr 'anl)) (a (g 'anl 'anr 'anr 'anr)) (q (g 'anr 'anl)) (d (g 'anr 'anr))
					(scaled (tr (sym `(Daddmul ,(mul a k) ,c ,p)) (times-left (snd 'anr)) `(Daddmul ,q ,(mul d b) ,p)
						(on-right (tr `(Dmulass ,d ,b ,p) (times-right `(Dmulcom ,b ,p)))))))
				(tr `(Lsyl lbdLeftSum (iand (iand (iand (iand ,s ,(mul c p)) (iand ,(mul x k) ,j)) (iand (iand ,(mul (mul a k) p) ,(mul q p)) ,(mul d (mul p b)))) (iand ,(fst 'anr) ,scaled)))
					(on-left (tr (on-right `(Lsyl lbdSwap (iand (iand ,a ,k) ,p))) (sym `(Daddmul ,x ,(mul a p) ,k)))))))
		(theorem F lbdRightSum ((X S L R A D U Q class))
			#"(((pNat S /\ pNat L) /\ (pNat R /\ pNat D)) /\ pNat U) /\ (X = pAdd (pAdd S L) R /\ (A = pAdd D U /\ Q = pAdd U L)) -> pAdd X A = pAdd (pAdd (pAdd S Q) D) R"
			(proof (by lia :cert ((0 1) (2 -1) (1 1)))))
		(define right-given
			(str #"((((pNat P /\ pNat K) /\ (pNat T /\ pNat S)) /\ ((pNat L /\ pNat R) /\ (pNat D /\ pNat U))) /\ B = pMul T K) /\ "
				#"(X = pAdd (pMul (pAdd S (pMul L P)) K) R /\ (A = pAdd (pMul D K) U /\ Q = pAdd (pMul U T) L))"))
		(theorem F pub lz_rightRound ((B P K T S L X R A Q D U class))
			(str right-given " -> pAdd X (pMul A (pMul P B)) = pAdd (pMul (pAdd (pAdd S (pMul Q P)) (pMul D (pMul P B))) K) R")
			(let*
				((g (λ path (apply pth (append '(anl anl) path)))) (p (g 'anl 'anl 'anl)) (k (g 'anl 'anl 'anr)) (t (g 'anl 'anr 'anl)) (s (g 'anl 'anr 'anr))
					(l (g 'anr 'anl 'anl)) (r (g 'anr 'anl 'anr)) (d (g 'anr 'anr 'anl)) (u (g 'anr 'anr 'anr))
					(is-b (snd 'anl)) (nat-b `(mpbird (Lsyl bNatCong ,is-b) ,(mul t k))) (pb (mul p nat-b)) (ut (mul u t)) (q (add ut l)) (is-q (pth 'anr 'anr 'anr))
					(nat-q `(mpbird (Lsyl bNatCong ,is-q) ,q))
					(x-is (tr (fst 'anr) (on-left `(Daddmul ,s ,(mul l p) ,k))))
					(a-is (tr (times-left (pth 'anr 'anr 'anl)) `(Daddmul ,(mul d k) ,u ,pb) (on-left `(Lsyl lbdSwap (iand (iand ,d ,k) ,pb)))))
					# U T P K is U P B
					(utpk (tr `(Lsyl lbdSwap (iand (iand ,ut ,p) ,k)) (times-left (tr `(Dmulass ,u ,t ,k) (times-right (sym is-b)))) `(Dmulass ,u ,nat-b ,p) (times-right `(Dmulcom ,nat-b ,p))))
					(q-is (tr (times-left (tr (times-left is-q) `(Daddmul ,ut ,l ,p))) `(Daddmul ,(mul ut p) ,(mul l p) ,k) (on-left utpk))))
				(tr `(Lsyl lbdRightSum (iand (iand (iand (iand ,(mul s k) ,(mul (mul l p) k)) (iand ,r ,(mul (mul d pb) k))) ,(mul u pb)) (iand ,x-is (iand ,a-is ,q-is))))
					(on-left (tr (on-left (sym `(Daddmul ,s ,(mul nat-q p) ,k))) (sym `(Daddmul ,(add s (mul nat-q p)) ,(mul d pb) ,k)))))))

		# -- Signs

		(def F lz_signs ((X N P class)) wff #"P = mz /\ X = lp_nat N \/ P = u1 /\ X = lp_neg N")
		(theorem F lbdNotOne ((P class)) #"P = mz -> ~ P = u1" `(mpbird (noteqd Teqeq1) (La1i ,(ne 0 1))))
		(theorem F lbdNotZero ((P class)) #"P = u1 -> ~ P = mz" `(mpbird (noteqd Teqeq1) (La1i ,(ne 1 0))))
		# the case of a fact FACT about the sign P, which NOT excludes, or the other one
		(define (case-0 fact) (split fact (snd 'anr) `(sylc absurd (Lsyl lbdNotOne ,(snd 'anl)) ,(fst 'anr))))
		(define (case-1 fact) (split fact `(sylc absurd (Lsyl lbdNotZero ,(snd 'anl)) ,(fst 'anr)) (snd 'anr)))
		(theorem F lbdSigns0 ((X N P class)) #"lz_signs X N P /\ P = mz -> X = lp_nat N" (case-0 'anl))
		(theorem F lbdSigns1 ((X N P class)) #"lz_signs X N P /\ P = u1 -> X = lp_neg N" (case-1 'anl))
		(theorem F lbdSignsBit ((X N P class)) #"lz_signs X N P -> P = mz \/ P = u1" (split 'Lid '(orld (Lsyl anl anr)) '(orrd (Lsyl anl anr))))
		(theorem F lbdSignsInt ((X N P class)) #"pNat N /\ lz_signs X N P -> lp_isInt X"
			`(Lsyl lbiIntI (iand anl ,(split 'anr '(orld (Lsyl anr anr)) '(orrd (Lsyl anr anr))))))
		(define (plus d fact) `(Lsyl lbdSigns0 (iand ,fact ,d)))
		(define (minus d fact) `(Lsyl lbdSigns1 (iand ,fact ,d)))

		# -- The rows of the shifts

		(define (row k p) `(Lsyl (bi2i lbiRowsOf) (Lsyl ,(if (= k 0) 'lbiRow0I 'lbiRow1I) (iand ,refl ,p))))
		(define (scaled v x k r p) `(mpbird (Lsyl lbiScaledC (iand (iand ,v ,x) (iand ,k ,r))) ,p))
		(theorem F lbdOneMore ((J M class)) #"pNat J /\ pAdd u1 J = M -> pAdd (ms mz) J = M" (tr '(La1i (Taddeq1 (Teqcom lbiOneIs))) 'anr))
		(define ones #"P = mz /\ J = mz \/ P = u1 /\ pAdd u1 J = pow2 C")
		(theorem F pub lz_shlBig ((X V N C J P class))
			(str #"((pNat N /\ pNat C) /\ pNat J) /\ ((lz_signs X N P /\ lz_signs V (pAdd (pMul N (pow2 C)) J) P) /\ (" ones ")) -> lp_bits lp_shl X (lp_nat C) V")
			(let*
				((g (λ path (apply pth (cons (up 1) path)))) (n (g 'anl 'anl 'anl)) (c (g 'anl 'anl 'anr)) (j (g 'anl 'anr)) (x (g 'anr 'anl 'anl)) (v (g 'anr 'anl 'anr)) (zero (nat 0))
					(left (λ (p) (row 0 `(Lsyl lbiLeftI (iand (iand ,c ,refl) ,p))))))
				(split (pth 'anr 'anr)
					(left (scaled (plus (fst 'anr) v) (plus (fst 'anr) x) refl refl
						`(mpbird (Lsyl lbiScaledC (iand (iand (Lsyl lzNatC ,(on-right (snd 'anr))) ,refl) (iand ,refl ,refl))) (Lsyl lbiScaledNat (iand ,n ,zero)))))
					(left (scaled (minus (fst 'anr) v) (minus (fst 'anr) x) refl refl
						`(Lsyl lbiScaledNeg (iand (iand ,n (iand ,zero ,j)) (Lsyl lbdOneMore (iand ,j ,(snd 'anr))))))))))
		(theorem F pub lz_shrBig ((X V Q C R P class))
			#"((pNat Q /\ pNat C) /\ (pNat R /\ paLT R (pow2 C))) /\ (lz_signs X (pAdd (pMul Q (pow2 C)) R) P /\ lz_signs V Q P) -> lp_bits lp_shr X (lp_nat C) V"
			(let*
				((g (λ (n . path) (apply pth (cons (up n) path)))) (q (λ (n) (g n 'anl 'anl 'anl))) (c (λ (n) (g n 'anl 'anl 'anr))) (r (λ (n) (g n 'anl 'anr 'anl)))
					(x (λ (n) (g n 'anr 'anl))) (v (λ (n) (g n 'anr 'anr)))
					(right (λ (n rest p) (row 1 `(Lsyl lbiRightI (iand (iand ,(c n) ,refl) (iand ,rest ,p)))))))
				(split `(Lsyl lbdSignsBit ,(pth 'anr 'anr))
					(right 1 (g 1 'anl 'anr) (scaled (plus 'anr (x 1)) (plus 'anr (v 1)) refl refl `(Lsyl lbiScaledNat (iand ,(q 1) ,(r 1)))))
					(uses '(d) `(Lsyl (!! lzLtE d) ,(g 1 'anl 'anr 'anr))
						(let* ((d (natv (fst 'anr))) (turn `(Lsyl lbiTurn (iand (iand (iand ,(r 2) ,d) ,pow2n) ,(snd 'anr)))))
							(right 2 `(iand ,d ,(snd turn)) (scaled (minus 'anlr (x 2)) (minus 'anlr (v 2)) refl refl
								`(Lsyl lbiScaledNeg (iand (iand ,(q 2) (iand ,d ,(r 2))) ,(fst turn))))))))))

		# -- The bits of A 2^W + N

		(def F lz_hasBits ((W X class)) wff #"pNat X /\ paLT X (pow2 W)")
		(theorem F lbdTopSplit ((A P E M class)) #"((pNat A /\ pNat P) /\ pNat E) /\ M = pMul (pMul P u2) E -> pMul A M = pMul (pMul (pMul A P) u2) E"
			(let ((a (pth 'anl 'anl 'anl)) (p (pth 'anl 'anl 'anr)) (e (snd 'anl)) (two (nat 2)))
				(tr (times-right 'anr) (sym `(Dmulass ,a ,(mul p two) ,e)) (times-left (sym `(Dmulass ,a ,p ,two))))))
		(define bit-nats #"((pNat N /\ pNat A) /\ (pNat W /\ pNat I)) /\ ")
		(theorem F lbdBitLow ((N A W I class)) (str bit-nats "paLT I W -> (yb_bit (pAdd N (pMul A (pow2 W))) I <-> yb_bit N I)")
			(uses '(d) `(Lsyl (!! lzLtE d) anr) (uses '(s q) `(Lsyl (!! lboCut s q) (iand ,(pth (up 1) 'anl 'anl 'anl) ,(pth (up 1) 'anl 'anr 'anr)))
				(let*
					((g (λ path (apply pth (append (list (up 2) 'anl) path)))) (a (g 'anl 'anr)) (n (g 'anl 'anl)) (s (natv (pth 'anr 'anl 'anl))) (q (natv (pth 'anr 'anl 'anr)))
						(less (pth 'anr 'anr 'anl)) (is (pth 'anr 'anr 'anr)) (k (mul a pow2n))
						(top `(Lsyl lbdTopSplit (iand (iand (iand ,a ,pow2n) ,pow2n) (Lsyl lboPowSplit (iand (iand ,(g 'anr 'anr) ,(natv (fst 'anlr))) ,(snd 'anlr))))))
						(sum (tr `(Daddcom ,n ,(mul a pow2n)) `(Lsyl lboSum (iand (iand (iand ,(mul k (nat 2)) ,pow2n) (iand ,q ,s)) (iand ,top ,is))))))
					`(bitrd (Lsyl lboBitCut (iand (iand ,(add (mul k (nat 2)) q) ,s) (iand ,less ,sum)))
						(bitrd (Lsyl lboOddMore (iand ,k ,q)) (bicomd (Lsyl lboBitCut (iand (iand ,q ,s) (iand ,less ,is))))))))))
		(theorem F lbdBitHigh ((N A W I class)) (str bit-nats "paLT N (pow2 W) -> (yb_bit (pAdd N (pMul A (pow2 W))) (pAdd W I) <-> yb_bit A I)")
			(let ((n (pth 'anl 'anl 'anl)) (a (pth 'anl 'anl 'anr)) (w (pth 'anl 'anr 'anl)) (i (pth 'anl 'anr 'anr)))
				`(bitrd (Lsyl lbiBitC (iand ,refl (Daddcom ,w ,i)))
					(Lsyl lbiShift (iand (iand (iand ,a ,w) (iand ,i ,n)) (iand anr (Daddcom ,n ,(mul a pow2n))))))))

		# -- The rounds and the rows of the ops of each bit

		(def F lz_turned ((W N P T class)) wff #"lz_hasBits W N /\ (P = mz /\ T = N \/ P = u1 /\ (pNat T /\ pAdd (ms N) T = pow2 W))")
		(theorem F lbdTurnedSum ((N T A U M L class)) #"(((pNat N /\ pNat T) /\ (pNat A /\ pNat U)) /\ (pNat M /\ pNat L)) /\ (pAdd (ms N) T = M /\ pAdd (pAdd A U) M = L) -> pAdd (ms (pAdd N A)) (pAdd T U) = L"
			(proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lbdOneOff ((A U M class)) #"(pNat A /\ pNat U) /\ pNat M -> pAdd (pAdd (pMul A M) (pMul U M)) M = pMul (pAdd (ms A) U) M"
			(let ((a (pth 'anl 'anl)) (u (pth 'anl 'anr)) (m 'anr))
				(tr (on-left (sym `(Daddmul ,a ,u ,m))) (sym `(DmulS1 ,(add a u) ,m)) (times-left (sym `(DaddS1 ,a ,u))))))
		(theorem F lbdPowSum ((W D class)) #"pNat W /\ pNat D -> pow2 (pAdd W D) = pMul (pow2 D) (pow2 W)" (tr (mps 'word_powAdd (nat 2) 'anl 'anr) `(Dmulcom ,pow2n ,pow2n)))
		(theorem F lbdFits ((W D N A class)) #"(pNat W /\ pNat D) /\ (lz_hasBits W N /\ lz_hasBits D A) -> lz_hasBits (pAdd W D) (pAdd N (pMul A (pow2 W)))"
			(let* ((n (pth 'anr 'anl 'anl)) (a (pth 'anr 'anr 'anl)) (top (mul a pow2n)))
				`(iand ,(add n top) (mpbird (Lsyl ordLtCongR (Lsyl lbdPowSum anl)) (mpbird (Lsyl word_ltCongL (Daddcom ,n ,top))
					(Lsyl lbiRoom (iand (iand (iand ,a ,pow2n) (iand ,pow2n ,n)) (iand ,(pth 'anr 'anr 'anr) ,(pth 'anr 'anl 'anr)))))))))
		(theorem F lbdTurned0 ((W N P T class)) #"lz_turned W N P T /\ P = mz -> T = N" (case-0 '(Lsyl anr anl)))
		(theorem F lbdTurned1 ((W N P T class)) #"lz_turned W N P T /\ P = u1 -> pNat T /\ pAdd (ms N) T = pow2 W" (case-1 '(Lsyl anr anl)))
		(theorem F lbdTurnedBit ((W N P T class)) #"lz_turned W N P T -> P = mz \/ P = u1" (split 'anr '(orld (Lsyl anl anr)) '(orrd (Lsyl anl anr))))
		(theorem F pub lz_turnedRound ((W D N P T A U class))
			#"(pNat W /\ pNat D) /\ (lz_turned W N P T /\ lz_turned D A P U) -> lz_turned (pAdd W D) (pAdd N (pMul A (pow2 W))) P (pAdd T (pMul U (pow2 W)))"
			(let*
				((low (pth (up 1) 'anr 'anl)) (high (pth (up 1) 'anr 'anr)) (n (pth low 'anl 'anl)) (a (pth high 'anl 'anl))
					(t1 `(Lsyl lbdTurned1 (iand ,low anr))) (u1 `(Lsyl lbdTurned1 (iand ,high anr))) (t (fst t1)) (u (fst u1)))
				`(iand (Lsyl lbdFits (iand anl (iand ,(pth 'anr 'anl 'anl) ,(pth 'anr 'anr 'anl))))
					,(split `(Lsyl lbdTurnedBit ,(pth 'anr 'anl))
						`(orld (iand anr ,(tr (on-left `(Lsyl lbdTurned0 (iand ,low anr))) (on-right (times-left `(Lsyl lbdTurned0 (iand ,high anr)))))))
						`(orrd (iand anr (iand ,(add t (mul u pow2n)) (Lsyl lbdTurnedSum (iand (iand (iand (iand ,n ,t) (iand ,(mul a pow2n) ,(mul u pow2n))) (iand ,pow2n ,pow2n))
							(iand ,(snd t1) ,(tr `(Lsyl lbdOneOff (iand (iand ,a ,u) ,pow2n)) (times-left (snd u1)) (sym `(Lsyl lbdPowSum ,(fst (up 1)))))))))))))))
		(define at-bit #"((pNat W /\ pNat I) /\ (lz_signs X N P /\ lz_turned W N P T)) /\ ")
		(define at-n (pth 'anl 'anr 'anr 'anl 'anl))
		(define at-n1 (pth (up 1) 'anl 'anr 'anr 'anl 'anl))
		(define at-i (pth (up 1) 'anl 'anl 'anr))
		(define at-w (pth (up 1) 'anl 'anl 'anl))
		(define at-turned (pth (up 1) 'anl 'anr 'anr))
		(define (by-bit zero one) (split `(Lsyl lbdSignsBit ,(pth 'anl 'anr 'anl)) zero one))
		(define (as-number of) `(bitrd (Lsyl lbiIntC (iand (Lsyl ,(if (eq? of 'lbiNat) 'lbdSigns0 'lbdSigns1) (iand ,(pth (up 1) 'anl 'anr 'anl) anr)) ,refl)) (Lsyl ,of ,at-n1)))
		(theorem F lbdBit ((W I X N P T class)) (str at-bit "paLT I W -> (lp_bit X I <-> yb_bit T I)")
			(by-bit `(bitrd ,(as-number 'lbiNat) (Lsyl lbiBitC (iand ,(sym `(Lsyl lbdTurned0 (iand ,at-turned anr))) ,refl)))
				(let ((t `(Lsyl lbdTurned1 (iand ,at-turned anr))))
					`(bitrd ,(as-number 'lbiNeg) (bicomd (Lsyl con2b (Lsyl lboFlip (iand (iand (iand ,at-n1 ,(fst t)) ,at-i) (iand ,(snd (up 1)) ,(snd t))))))))))
		(theorem F lbdPast ((W I X N P T class)) (str at-bit "~ paLT I W -> (lp_bit X I <-> P = u1)")
			(let ((none `(Lsyl lboHigh (iand (iand (iand ,at-n1 ,at-w) ,at-i) (iand ,(pth (up 1) 'anl 'anr 'anr 'anl 'anr) ,(snd (up 1)))))))
				(by-bit `(binthd (mpbird (noteqd ,(as-number 'lbiNat)) ,none) (Lsyl lbdNotOne anr)) `(bithd (mpbird ,(as-number 'lbiNeg) ,none) anr))))

		# name, relation of words, number, 2 bits as text, congruence, row
		(define ops
			(list
				(list "and" "abp_isAnd" "band" (λ (x y) (str x #" /\ " y)) (λ (p q) `(aneqd ,p ,q)) 'lbiRow2I)
				(list "or" "abp_isOr" "bior" (λ (x y) (str x #" \/ " y)) (λ (p q) `(oreqd ,p ,q)) 'lbiRow3I)
				(list "xor" "abp_isXor" "bxor" (λ (x y) (str "~ (" x " <-> " y ")")) (λ (p q) `(noteqd (bieqd ,p ,q))) 'lbiRow4I)))
		(define (round-text is)
			(str #"(((pNat W /\ pNat D) /\ (lz_hasBits W X /\ lz_hasBits W Y)) /\ (lz_hasBits W Z /\ ((pNat A /\ pNat B) /\ pNat C))) /\ (" is #" W X Y Z /\ " is " D A B C) -> "
				is " (pAdd W D) (pAdd X (pMul A (pow2 W))) (pAdd Y (pMul B (pow2 W))) (pAdd Z (pMul C (pow2 W)))"))
		(define (row-text op)
			(str #"(pNat W /\ (((lz_signs X N P /\ lz_turned W N P S) /\ (lz_signs Y M Q /\ lz_turned W M Q T)) /\ (lz_signs V O R /\ lz_turned W O R U))) /\ ("
				(cadr op) #" W S T U /\ (R = u1 <-> " ((list-ref op 3) "P = u1" "Q = u1") ")) -> lp_bits lp_" (caddr op) " X Y V"))
		(define (add-round u op)
			(let*
				((is (cadr op)) (cong (list-ref op 4)) (g (λ (d . path) (apply pth (cons (up d) path))))
					(nat-w (λ (d) (g d 'anl 'anl 'anl 'anl)))
					# the number K of X, Y, Z and what is above it
					(low (λ (k d) (case k ((0) (g d 'anl 'anl 'anr 'anl)) ((1) (g d 'anl 'anl 'anr 'anr)) (else (g d 'anl 'anr 'anl)))))
					(high (λ (k d) (case k ((0) (g d 'anl 'anr 'anr 'anl 'anl)) ((1) (g d 'anl 'anr 'anr 'anl 'anr)) (else (g d 'anl 'anr 'anr 'anr)))))
					# behind the givens, that I is a bit of W + D, and the case
					(below (λ (k) `(Lsyl lbdBitLow (iand (iand (iand ,(fst (low k 2)) ,(high k 2)) (iand ,(nat-w 2) ,(natv (fst 'anlr)))) anr))))
					(above (λ (k) `(bitrd (Lsyl lbiBitC (iand ,refl ,(sym (snd 'anr))))
						(Lsyl lbdBitHigh (iand (iand (iand ,(fst (low k 3)) ,(high k 3)) (iand ,(nat-w 3) ,(natv (fst 'anr)))) ,(snd (low k 3)))))))
					(joined (λ (part fact) `(bitrd ,(part 2) (bitrd ,fact (bicomd ,(cong (part 0) (part 1))))))))
				(add-theorem u (string->symbol (str "lbdRound" (car op))) '((W D X Y Z A B C class)) (round-text is)
					`(!! ialda i ,(split (mps 'word_compare (natv (fst 'anr)) (g 1 'anl 'anl 'anl 'anl))
						(uses '(k) '(Lsyl (!! lzLeE k) anr)
							(joined above `(Lmpd (iand ,(fst 'anr) (Lsyl lbdUnder (iand (iand (iand ,(nat-w 3) ,(g 3 'anl 'anl 'anl 'anr)) ,(natv (fst 'anr)))
									(mpbird (Lsyl word_ltCongL ,(snd 'anr)) ,(snd (snd (up 2)))))))
								(Lsyl (!! eal k) ,(g 3 'anr 'anr)))))
						(joined below `(Lmpd (iand ,(fst 'anlr) anr) (Lsyl (!! eal i) ,(g 2 'anr 'anl)))))))))
		(theorem F lbdUnder ((W D K class)) #"((pNat W /\ pNat D) /\ pNat K) /\ paLT (pAdd W K) (pAdd W D) -> paLT K D" (proof (by lia :cert ((0 1)))))
		(define (add-row u op)
			(let*
				((cong (list-ref op 4)) (g (λ (d . path) (apply pth (cons (up d) path))))
					# the number K of X, Y, V
					(number (λ (k d) (case k ((0) (g d 'anl 'anr 'anl 'anl)) ((1) (g d 'anl 'anr 'anl 'anr)) (else (g d 'anl 'anr 'anr)))))
					(int (λ (k) `(Lsyl lbdSignsInt (iand ,(pth (number k 0) 'anr 'anl 'anl) ,(fst (number k 0))))))
					(at (λ (rule) (λ (k) `(Lsyl ,rule (iand (iand (iand ,(g 2 'anl 'anl) ,(natv 'anlr)) ,(number k 2)) anr)))))
					(joined (λ (part fact) `(bitrd ,(part 2) (bitrd ,fact (bicomd ,(cong (part 0) (part 1))))))))
				(add-theorem u (string->symbol (str "lbdRow" (car op))) '((W X Y V N M O P Q R S T U class)) (row-text op)
					`(Lsyl (bi2i lbiRowsOf) (Lsyl ,(list-ref op 5) (iand ,refl (iand (iand (iand ,(int 0) ,(int 1)) ,(int 2))
						(!! iald i (exp (casesda
							,(joined (at 'lbdBit) `(Lmpd (iand ,'anlr anr) (Lsyl (!! eal i) ,(g 2 'anr 'anl))))
							,(joined (at 'lbdPast) (g 2 'anr 'anr))))))))))))
		(define F (fold add-row (fold add-round F ops) ops))
		(theorem F pub lz_andRound ((W D X Y Z A B C class)) (round-text "abp_isAnd") 'lbdRoundand)
		(theorem F pub lz_orRound ((W D X Y Z A B C class)) (round-text "abp_isOr") 'lbdRoundor)
		(theorem F pub lz_xorRound ((W D X Y Z A B C class)) (round-text "abp_isXor") 'lbdRoundxor)
		(theorem F pub lz_bandBig ((W X Y V N M O P Q R S T U class)) (row-text (car ops)) 'lbdRowand)
		(theorem F pub lz_biorBig ((W X Y V N M O P Q R S T U class)) (row-text (cadr ops)) 'lbdRowor)
		(theorem F pub lz_bxorBig ((W X Y V N M O P Q R S T U class)) (row-text (caddr ops)) 'lbdRowxor)
))
