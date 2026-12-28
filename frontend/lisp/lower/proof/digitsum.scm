# The numbers behind the loops of a sum of digits
(define-library (frontend lisp lower proof digitsum)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof digitsof) F) frontend/lisp/lower/proof/digitsof:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/digitsum"))
		(import-unit F frontend/lisp/lower/proof/digitsof:F)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define (tr . l) (let loop ((l l)) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(loop (cdr l))))))
		(define (sym p) `(opsSym ,p))
		(define (times a b) `(sylc pMulNat ,a ,b))
		(define (plus a b) `(sylc pAddNat ,a ,b))

		# -- Turned numbers

		(def F lz_inverse ((T Y P Z class)) wff #"pNat Z /\ (T = mz /\ Z = Y \/ T = u1 /\ ms (pAdd Y Z) = P)")
		(theorem F lzBitBoth ((T class) (Q wff)) #"T = mz /\ T = u1 -> Q" `(sylc absurd (La1i ,(ne 0 1)) (mEqTrd (opsSym anl) anr)))
		(theorem F lzInverseBit ((T Y P Z class)) #"lz_inverse T Y P Z -> T = mz \/ T = u1" (split 'anr `(orld ,(fst 'anr)) `(orrd ,(fst 'anr))))
		(theorem F lzInverse0 ((T Y P Z class)) #"lz_inverse T Y P Z /\ T = mz -> Z = Y"
			(split (pth 'anl 'anr) (snd 'anr) `(Lsyl lzBitBoth (iand ,(snd 'anl) ,(fst 'anr)))))
		(theorem F lzInverse1 ((T Y P Z class)) #"lz_inverse T Y P Z /\ T = u1 -> ms (pAdd Y Z) = P"
			(split (pth 'anl 'anr) `(Lsyl lzBitBoth (iand ,(fst 'anr) ,(snd 'anl))) (snd 'anr)))
		(theorem F lzInverseP ((T Y P Q Z class)) #"P = Q -> (lz_inverse T Y P Z <-> lz_inverse T Y Q Z)" (proof (by congr)))
		(theorem F lzInverseTop ((B X P M class)) #"((pNat B /\ pNat X) /\ pNat P) /\ ms (pAdd B X) = M -> pMul P M = pAdd (pAdd (pMul B P) (pMul X P)) P"
			(let* ((b (pth 'anl 'anl 'anl)) (x (pth 'anl 'anl 'anr)) (p (pth 'anl 'anr)) (sum (plus b x)))
				(tr `(Lsyl Tmuleq2 ,(sym 'anr)) `(Dmulcom ,p (Lsyl pSuccNat ,sum)) `(DmulS1 ,sum ,p) `(Lsyl Taddeq1 (Daddmul ,b ,x ,p)))))
		(theorem F lzInverseSum ((Y U Z W P Q class))
			#"((pNat Y /\ pNat U) /\ (pNat Z /\ pNat W)) /\ (ms (pAdd Y Z) = P /\ Q = pAdd (pAdd U W) P) -> ms (pAdd (pAdd Y U) (pAdd Z W)) = Q" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F pub lz_inverseNext ((T Y P Z B M X class))
			#"((pNat Y /\ pNat B) /\ pNat P) /\ (lz_inverse T Y P Z /\ lz_inverse T B M X) -> lz_inverse T (pAdd Y (pMul B P)) (pMul P M) (pAdd Z (pMul X P))"
			(let*
				((y (pth 'anl 'anl 'anl)) (b (pth 'anl 'anl 'anr)) (p (pth 'anl 'anr)) (z (pth 'anr 'anl 'anl)) (x (pth 'anr 'anr 'anl)) (u1 (λ (p) `(Lsyl ,p anl)))
					(both (λ (rule side) `(Lsyl ,rule (iand ,(pth 'anl 'anr side) anr)))))
				(named `(iand ,(plus z (times x p))
					,(split `(Lsyl lzInverseBit ,(fst 'anr))
						`(orld (iand anr (sylc pAddEq ,(both 'lzInverse0 'anl) (Lsyl Tmuleq1 ,(both 'lzInverse0 'anr)))))
						`(orrd (iand anr (Lsyl lzInverseSum (iand (iand (iand ,(u1 y) ,(u1 (times b p))) (iand ,(u1 z) ,(u1 (times x p))))
							(iand ,(both 'lzInverse1 'anl) (Lsyl lzInverseTop (iand (iand (iand ,(u1 b) ,(u1 x)) ,(u1 p)) ,(both 'lzInverse1 'anr)))))))))))))

		# -- The digits of the sum so far

		(define (body s x z)
			(str "((lz_digits D J " s #" /\ lz_digits E J " x #") /\ (lz_inverse T Y (lz_weight J) " z #" /\ pAdd " s " (pMul C (lz_weight J)) = pAdd (pAdd " x " " z ") I))"))
		(define sums-text (str #"((pNat Y /\ pNat C) /\ pNat I) /\ E. s E. x E. z " (body "s" "x" "z")))
		(def F lz_summed ((D E T I J C Y class) (dummy s x z set)) wff sums-text)
		(theorem F lzSummedE ((D E T I J C Y class) (bound s x z set)) (str "lz_summed D E T I J C Y -> " sums-text) 'Lid)
		(theorem F lzSummedI ((D E T I J C Y class) (bound s x z set)) (str sums-text " -> lz_summed D E T I J C Y") 'Lid)
		(theorem F lzSummedC ((D E T I J C Y S X Z class) (s x z set)) (str #"(s = S /\ x = X) /\ z = Z -> (" (body "s" "x" "z") " <-> " (body "S" "X" "Z") ")") (proof (by congr)))
		(theorem F lzSummedIn ((D E T I J C Y S X Z class) (bound s x z set)) (str #"((pNat Y /\ pNat C) /\ pNat I) /\ " (body "S" "X" "Z") " -> lz_summed D E T I J C Y")
			`(!! opsUseNat s (Lsyl ,(pth 'anr 'anl) (Lsyl lz_digitsNat ,(pth 'anr 'anl 'anl)))
				(!! opsUseNat x (Lsyl ,(pth 'anr 'anl) (Lsyl lz_digitsNat ,(pth 'anl 'anr 'anl 'anr)))
					(!! opsUseNat z ,(pth (up 2) 'anr 'anr 'anl 'anl)
						(Lsyl (!! lzSummedI s x z) (iand ,(fst (up 3)) ,(ex '(s x z) `(mpbird (Lsyl lzSummedC (iand (iand ,(snd (at 3 1)) ,(snd (at 3 2))) ,(snd (at 3 3)))) ,(snd (up 3))))))))))

		(theorem F lzInverseNone () #"ms (pAdd mz mz) = lz_weight mz" (named '(Teqtr (ax_mp (ax_mp pZeroNat pAdd0) Tsuceq) (Teqcom lzWeightNone))))
		(theorem F lzSummedZero ((I class)) #"pNat I -> pAdd mz (pMul I (lz_weight mz)) = pAdd (pAdd mz mz) I"
			`(mEqTrd (Lsyl Taddeq2 (mEqTrd (La1i (ax_mp lzWeightNone Tmuleq2)) (Dmul12 Lid))) (La1i (ax_mp (Teqcom (ax_mp pZeroNat pAdd0)) Taddeq1))))
		(theorem F pub lz_summedNone ((D E T I class)) #"pNat I /\ (T = mz \/ T = u1) -> lz_summed D E T I mz I mz"
			(named `(Lsyl lzSummedIn (iand (iand (iand ,(nat 0) anl) anl)
				(iand (iand (La1i lz_digitsNone) (La1i lz_digitsNone))
					(iand (iand ,(nat 0) ,(split 'anr `(orld (iand anr ,refl)) `(orrd (iand anr (La1i lzInverseNone))))) (Lsyl lzSummedZero anl)))))))

		(define next-given
			(str #"(lz_summed D E T I J C Y /\ (lz_digitsBut D G J /\ lz_digitAt G J Q)) /\ "
				#"((lz_digitAt E J A /\ (pNat B /\ lz_inverse T B lz_base X)) /\ (pNat R /\ pAdd (pAdd A X) C = pAdd Q (pMul R lz_base)))"))
		(theorem F lzSummedNext ((D G E T I J C Y Q A B X R class) (bound s x z s1 x1 z1 set)) (str next-given " -> lz_summed G E T I (ms J) R (pAdd Y (pMul B (lz_weight J)))")
			(uses '(s x z) `(Lsyl anr (Lsyl (!! lzSummedE s x z) ,(pth 'anl 'anl)))
				(let*
					((given (λ path (apply pth (cons 'anl path)))) (here (λ path (apply pth (cons 'anr path)))) (w '(La1i lzWeightNat)) (base '(La1i lzBaseNat)) (value (λ (p) (pth p 'anl 'anr 'anl)))
						(nats `(Lsyl anl (Lsyl (!! lzSummedE s x z) ,(given 'anl 'anl)))) (y (pth nats 'anl 'anl)) (c (pth nats 'anl 'anr)) (i (pth nats 'anr))
						(at-q (given 'anl 'anr 'anr)) (at-a (given 'anr 'anl 'anl)) (j (pth at-q 'anl 'anl)) (q (value at-q)) (a (value at-a)) (b (given 'anr 'anl 'anr 'anl)) (inv (given 'anr 'anl 'anr 'anr))
						(r (given 'anr 'anr 'anl)) (digits-s (here 'anl 'anl)) (digits-x (here 'anl 'anr)) (inv-z (here 'anr 'anl)) (next `(Lsyl lzWeightNext ,j))
						(kept `(Lsyl lz_digitsKeep (iand (Lsyl lz_digitsButSame (iand ,(given 'anl 'anr 'anl) (iand ,j (Lsyl ordIrrefl ,j)))) ,digits-s))))
					`(Lsyl (!! lzSummedIn s1 x1 z1) (iand (iand (iand ,(plus y (times b w)) ,r) ,i)
						(iand (iand (Lsyl lz_digitsMore (iand ,kept ,at-q)) (Lsyl lz_digitsMore (iand ,digits-x ,at-a)))
							(iand (mpbird (Lsyl lzInverseP ,next) (Lsyl lz_inverseNext (iand (iand (iand ,y ,b) ,w) (iand ,inv-z ,inv))))
								(mEqTrd (Lsyl Taddeq2 (Lsyl Tmuleq2 ,next))
									(Lsyl lz_sumRound (iand
										(iand (iand (iand (iand ,base ,w) (iand (Lsyl ,(pth 'anr 'anl) (Lsyl lz_digitsNat ,digits-s)) ,c))
												(iand (iand (Lsyl ,(pth 'anr 'anl) (Lsyl lz_digitsNat ,digits-x)) ,(fst inv-z)) (iand ,a ,(fst inv))))
											(iand ,i (iand ,q ,r)))
										(iand ,(here 'anr 'anr) ,(given 'anr 'anr 'anr))))))))))))
		(theorem F pub lz_summedNext ((D G E T I J C Y Q A B X R class)) (str next-given " -> lz_summed G E T I (ms J) R (pAdd Y (pMul B (lz_weight J)))") (named '(!! lzSummedNext q1 q2 q3 q4 q5 q6)))
))
