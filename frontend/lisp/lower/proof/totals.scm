# The sum of 2 numbers with signs is what `+` and `-` give
(define-library (frontend lisp lower proof totals)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof summed) F) frontend/lisp/lower/proof/summed:)
		(prefix (only (frontend lisp lower proof ready) F) frontend/lisp/lower/proof/ready:)
		(prefix (only (frontend lisp lower proof sums) F) frontend/lisp/lower/proof/sums:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/totals"))
		(import-unit F frontend/lisp/lower/proof/summed:F)
		(import-unit F frontend/lisp/lower/proof/ready:F)
		(import-unit F frontend/lisp/lower/proof/sums:F)
		(define V 'xSetS)
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define never `(La1i ,(ne 0 1)))

		# -- A number with its sign as a difference

		(theorem F lzPartLow ((N A B class) (n set)) #"(pNat N /\ n = N) /\ (A = N /\ B = mz) -> A = pAdd B n" (proof (by lia :cert ((0 -1) (1 1) (2 -1)))))
		(theorem F lzPartHigh ((N A B class) (n set)) #"(pNat N /\ n = N) /\ (A = mz /\ B = ms N) -> B = pAdd A (ms n)" (proof (by lia :cert ((0 -1) (1 -1) (2 1)))))
		(theorem F lzSignsDiff ((X N P A B class) (bound n set)) #"(pNat N /\ lz_signs X N P) /\ lz_parts N P A B -> lp_diff X A B"
			`(!! opsUseNat n ,(pth 'anl 'anl) (Lsyl (!! lzDiffI n) (iand (Lsyl lzPartsNat (iand ,(pth (up 1) 'anl 'anl) ,(snd (up 1)))) ,(ex '(n)
				(let*
					((given '(Lsyl anl anl)) (is `(iand ,(pth given 'anl 'anl) ,(snd '(Lsyl anr anl)))) (parts (snd given)) (value (λ (cong) `(mEqTrd ,(snd 'anr) (Lsyl ,cong (opsSym ,(snd '(Lsyl anr anl))))))))
					`(iand ,(fst 'anr) ,(split (pth 'anl 'anl 'anr)
						`(orld (iand ,(value 'lzNatC) (Lsyl lzPartLow (iand ,is (Lsyl lzPartsLow (iand ,parts ,(fst 'anr)))))))
						`(orrd (iand ,(value 'lzNegC) (Lsyl lzPartHigh (iand ,is (Lsyl lzPartsHigh (iand ,parts ,(fst 'anr)))))))))))))))
		(theorem F lzPartsSome ((A F class) (bound a b n set)) #"pNat A /\ lz_bit F -> E. a E. b lz_parts A F a b"
			(split 'anr
				`(!! opsUseNat n ,(fst 'anl) ,(put-as 'a V (put-as 'b (num 0) `(orld (iand (Lsyl anr ,(up 3)) (iand (mEqTrd ,(at 3 2) ,(snd (at 3 1))) anr))))))
				`(!! opsUseNat n (Lsyl pSuccNat ,(fst 'anl)) ,(put-as 'a (num 0) (put-as 'b V `(orrd (iand (Lsyl anr ,(up 3)) (iand ,(at 3 2) (mEqTrd anr ,(snd (at 3 1)))))))))))
		(theorem F lzDiffersFirst ((F Q R class)) "lz_differs F Q R -> lz_bit F"
			(split 'Lid (split 'anr `(orld ,(pth 'anr 'anl 'anl)) `(orrd ,(pth 'anr 'anl 'anl))) (split 'anr `(orld ,(pth 'anr 'anl 'anl)) `(orrd ,(pth 'anr 'anl 'anl)))))

		# -- The totals

		(define row #"((lz_parts A F a b /\ lz_parts B Q c d) /\ lp_diff X (pAdd (pAdd a c) T) (pAdd b d))")
		(theorem F lzTotalMake ((X A F B Q T class) (bound a b c d set)) (str "E. a E. b E. c E. d " row " -> lz_total X A F B Q T") 'Lid)
		(theorem F lzTotalAt ((X A F B Q T class) (bound a b c d set)) (str row " -> lz_total X A F B Q T") `(Lsyl (!! lzTotalMake a b c d) ,(ex '(a b c d) 'Lid)))
		(theorem F lzTotalSome ((A F B Q D class) (bound x a b c d n set)) #"(pNat A /\ pNat B) /\ (lz_bit F /\ (lz_bit Q /\ lz_bit D)) -> E. x lz_total x A F B Q D"
			(uses '(a b) `(Lsyl (!! lzPartsSome a b n) (iand ,(pth 'anl 'anl) ,(pth 'anr 'anl))) (uses '(c d) `(Lsyl (!! lzPartsSome c d n) (iand ,(pth (up 1) 'anl 'anr) ,(pth (up 1) 'anr 'anr 'anl)))
				(let
					((first `(Lsyl lzPartsNat (iand ,(pth (up 2) 'anl 'anl) ,(at 2 1)))) (last `(Lsyl lzPartsNat (iand ,(pth (up 2) 'anl 'anr) ,(at 2 2)))) (nat-d `(Lsyl anl (Lsyl lzBitWord ,(pth (up 2) 'anr 'anr 'anr)))))
					(map-ex '(x) `(Lsyl (!! lz_diffSome x) (iand (sylc pAddNat (sylc pAddNat ,(fst first) ,(fst last)) ,nat-d) (sylc pAddNat ,(snd first) ,(snd last))))
						`(Lsyl (!! lzTotalAt a b c d) (iand (iand ,(at 3 1) ,(at 3 2)) anr)))))))
		(theorem F pub lz_totalSome ((A F B Q D class) (bound x set)) #"(pNat A /\ pNat B) /\ (lz_bit F /\ (lz_bit Q /\ lz_bit D)) -> E. x lz_total x A F B Q D"
			(named '(!! lzTotalSome x q1 q2 q3 q4 q5)))

		(define signs #"((pNat A /\ pNat B) /\ (lz_signs V A F /\ lz_signs W B Q))")
		# from the place G of SIGNS and that P of the parts: the 1st or the 2nd number as a difference
		(define (diff-of g p side) `(Lsyl (!! lzSignsDiff n) (iand (iand ,(pth g 'anl side) ,(pth g 'anr side)) ,p)))
		(theorem F lzTotalAdd ((V W X A F B Q class) (bound a b c d n set)) (str signs #" /\ lz_total X A F B Q mz -> lp_arith lp_add V W X")
			(uses '(a b c d) '(Lsyl (!! lzTotalE a b c d) anr)
				(let*
					((g (fst (up 1))) (first (diff-of g (pth 'anr 'anl 'anl) 'anl)) (last (diff-of g (pth 'anr 'anl 'anr) 'anr))
						(total `(mpbid (Lsyl lzDiffFrom (Dadd02 (sylc pAddNat ,(fst `(Lsyl lzDiffNats ,first)) ,(fst `(Lsyl lzDiffNats ,last))))) ,(snd 'anr))))
					`(Lsyl (!! lzArithI a b c d) (iand (iand ,first ,last) ,(dis 0 5 `(iand ,refl ,total)))))))
		(theorem F pub lz_totalAdd ((V W X A F B Q class)) (str signs #" /\ lz_total X A F B Q mz -> lp_arith lp_add V W X") (named '(!! lzTotalAdd q1 q2 q3 q4 q5)))

		(theorem F lzTurned0 ((B C D E F class)) #"(pNat B /\ (C = mz /\ D = ms B)) /\ (E = B /\ F = mz) -> pAdd (pAdd C u1) E = pAdd F D" (proof (by lia :cert ((0 1) (1 -1) (2 1) (3 -1)))))
		(theorem F lzTurned1 ((B C D E F class)) #"(pNat B /\ (C = B /\ D = mz)) /\ (E = mz /\ F = ms B) -> pAdd (pAdd C u1) E = pAdd F D" (proof (by lia :cert ((0 1) (1 -1) (2 1) (3 -1)))))
		(theorem F lzTurnedParts ((B Q R C D E F class)) #"(pNat B /\ lz_differs Q u1 R) /\ (lz_parts B R C D /\ lz_parts B Q E F) -> pAdd (pAdd C u1) E = pAdd F D"
			(let*
				((g (up 2)) (one-not `(sylc absurd ,never (opsSym ,(pth 'anr 'anl 'anr))))
					(run (λ (thm r q) `(Lsyl ,thm (iand (iand ,(pth g 'anl 'anl) (Lsyl ,r (iand ,(pth g 'anr 'anl) ,(snd 'anr)))) (Lsyl ,q (iand ,(pth g 'anr 'anr) ,(pth 'anr 'anl 'anl))))))))
				(split (snd 'anl) (split 'anr one-not (run 'lzTurned1 'lzPartsLow 'lzPartsHigh)) (split 'anr (run 'lzTurned0 'lzPartsHigh 'lzPartsLow) one-not))))
		(theorem F lzSubTurn ((A B C D E F class))
			#"((pNat A /\ pNat B) /\ ((pNat C /\ pNat D) /\ (pNat E /\ pNat F))) /\ pAdd (pAdd C u1) E = pAdd F D -> pAdd (pAdd (pAdd A C) u1) (pAdd B E) = pAdd (pAdd A F) (pAdd B D)" (proof (by lia :cert ((0 1)))))
		(theorem F lzTotalSub ((V W X A F B Q R class) (bound a b c d e f n set)) (str "(" signs #" /\ lz_differs Q u1 R) /\ lz_total X A F B R u1 -> lp_arith lp_sub V W X")
			(uses '(a b c d) '(Lsyl (!! lzTotalE a b c d) anr)
				(uses '(e f) `(Lsyl (!! lzPartsSome e f n) (iand ,(pth (up 1) 'anl 'anl 'anl 'anr) (Lsyl lzDiffersFirst ,(pth (up 1) 'anl 'anr))))
					(let*
						((g (pth (up 2) 'anl 'anl)) (total (at 2 1)) (first (diff-of g (pth total 'anl 'anl) 'anl)) (last (diff-of g 'anr 'anr)) (nat-b (pth g 'anl 'anr))
							(ab `(Lsyl lzDiffNats ,first)) (ef `(Lsyl lzDiffNats ,last)) (cd `(Lsyl lzPartsNat (iand ,nat-b ,(pth total 'anl 'anr)))))
						`(Lsyl (!! lzArithI a b e f) (iand (iand ,first ,last) ,(dis 1 5 `(iand ,refl (Lsyl lz_diffShift (iand ,(snd total)
							(iand (iand (sylc pAddNat ,(fst ab) ,(snd ef)) (sylc pAddNat ,(snd ab) ,(fst ef)))
								(Lsyl lzSubTurn (iand (iand ,ab (iand ,cd ,ef)) (Lsyl lzTurnedParts (iand (iand ,nat-b ,(pth (up 2) 'anl 'anr)) (iand ,(pth total 'anl 'anr) anr))))))))))))))))
		(theorem F pub lz_totalSub ((V W X A F B Q R class)) (str "(" signs #" /\ lz_differs Q u1 R) /\ lz_total X A F B R u1 -> lp_arith lp_sub V W X")
			(named '(!! lzTotalSub q1 q2 q3 q4 q5 q6 q7)))
))
