# The numbers of a round of the division: the quotient of 2 words is never too large, and all words fit
(define-library (frontend lisp lower proof guess)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(frontend sx baseline proof tac)
		(only (frontend lisp lower proof polys) poly-nat same-poly)
		(prefix (only (frontend lisp lower proof headed) F) frontend/lisp/lower/proof/headed:)
		(prefix (only (frontend lisp lower proof ints) F) frontend/lisp/lower/proof/ints:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/guess"))
		(import-unit F frontend/lisp/lower/proof/headed:F)
		(import-unit F frontend/lisp/lower/proof/ints:F)
		(define weight '(La1i lzWeightNat))
		(define base '(La1i lzBaseNat))
		(define (tr . l) (let loop ((l l)) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(loop (cdr l))))))
		(define (sym p) `(opsSym ,p))
		(define (times-left p) `(Lsyl Tmuleq1 ,p))
		(define (times-right p) `(Lsyl Tmuleq2 ,p))
		(define (var p) `(Lsyl indNatCv ,p))
		(define (at-up d) (λ path (apply pth (cons (up d) path))))

		# -- Order and products

		(theorem F lguGe ((T S R class)) #"(pNat S /\ pNat R) /\ T = pAdd S R -> ~ paLT T S" (proof (by lia :cert ((0 -1)))))
		(theorem F lguGt ((T S R class)) #"(pNat S /\ pNat R) /\ (T = pAdd S R /\ paLT mz R) -> paLT S T" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lguSome ((C R class)) #"(pNat C /\ pNat R) /\ paLT mz C -> paLT mz (pAdd C R)" (proof (by lia :cert ((0 1)))))
		(theorem F lguLe ((A B class)) #"(pNat A /\ pNat B) /\ ~ paLT A B -> word_le B A" (proof (by lia :cert ((0 1)))))
		(theorem F lguLeE ((A B class) (bound k set)) #"(pNat A /\ pNat B) /\ ~ paLT A B -> E. k (finiteNat k /\ pAdd B k = A)" '(Lsyl (!! lzLeE k) lguLe))
		(theorem F lguLtE ((A B class) (bound k set)) #"paLT A B -> E. k (finiteNat k /\ pAdd (ms A) k = B)" 'Lid)
		(define keep-given #"((pNat A /\ pNat B) /\ pNat C) /\ ~ paLT A B")
		(theorem F lguKeep ((A B C class) (bound k set)) (str keep-given " -> ~ paLT (pMul A C) (pMul B C)")
			(uses '(k) '(Lsyl (!! lguLeE k) (iand (Lsyl anl anl) anr))
				(let* ((g (at-up 1)) (b (g 'anl 'anl 'anr)) (c (g 'anl 'anr)) (k (var (fst 'anr))))
					`(Lsyl lguGe (iand (iand (sylc pMulNat ,b ,c) (sylc pMulNat ,k ,c)) ,(tr (times-left (sym (snd 'anr))) `(Daddmul ,b ,k ,c)))))))
		(theorem F pub lz_timesKeep ((A B C class)) (str keep-given " -> ~ paLT (pMul A C) (pMul B C)") (named '(!! lguKeep q1)))
		(define less-given #"(((pNat A /\ pNat B) /\ pNat C) /\ paLT mz C) /\ paLT A B")
		(theorem F lguLess ((A B C class) (bound k set)) (str less-given " -> paLT (pMul A C) (pMul B C)")
			(uses '(k) '(Lsyl (!! lguLtE k) anr)
				(let* ((g (at-up 1)) (a (g 'anl 'anl 'anl 'anl)) (c (g 'anl 'anl 'anr)) (k (var (fst 'anr))) (kc `(sylc pMulNat ,k ,c)))
					`(Lsyl lguGt (iand (iand (sylc pMulNat ,a ,c) (sylc pAddNat ,c ,kc))
						(iand ,(tr (times-left (sym (snd 'anr))) (same-poly `((a . ,a) (c . ,c) (k . ,k)) '(* (+ (s a) k) c) '(+ (* a c) (+ c (* k c)))))
							(Lsyl lguSome (iand (iand ,c ,kc) ,(g 'anl 'anr)))))))))
		(theorem F pub lz_timesLess ((A B C class)) (str less-given " -> paLT (pMul A C) (pMul B C)") (named '(!! lguLess q1)))
		(theorem F pub lz_timesCancel ((A B C class)) #"((pNat A /\ pNat B) /\ pNat C) /\ paLT (pMul A C) (pMul B C) -> paLT A B"
			'(casesd (exp anr) (exp (sylc absurd (Lsyl lz_timesKeep (iand (Lsyl anl anl) anr)) (Lsyl anr anl)))))
		(theorem F lguCancelLe ((A B C class)) #"(((pNat A /\ pNat B) /\ pNat C) /\ paLT mz C) /\ ~ paLT (pMul A C) (pMul B C) -> ~ paLT A B"
			'(mtd anr (exp (Lsyl lz_timesLess (iand (Lsyl anl anl) anr)))))

		(theorem F lguTimesSome ((A S class) (bound k set)) #"(pNat A /\ pNat S) /\ paLT mz S -> ~ paLT (pMul A S) A"
			(uses '(k) '(Lsyl (!! lguLtE k) anr)
				(let* ((a (pth (up 1) 'anl 'anl)) (k (var (fst 'anr))) (as `((a . ,a) (k . ,k))))
					`(Lsyl lguGe (iand (iand ,a ,(poly-nat as '(* a k)))
						,(tr (times-right (sym (snd 'anr))) `(Lsyl Tmuleq2 (Daddcom (La1i (ax_mp pZeroNat pSuccNat)) ,k)) (same-poly as '(* a (+ k 1)) '(+ a (* a k)))))))))
		(theorem F lguTimesOver ((A S class)) #"(pNat A /\ pNat S) /\ paLT mz S -> ~ paLT (pMul A S) A" (named '(!! lguTimesSome q1)))
		(define one-nat'(La1i (ax_mp pZeroNat pSuccNat)))
		(theorem F lguLtOne ((A class)) #"pNat A /\ paLT A (ms mz) -> A = mz" '(sylc ordLtOne anl anr))
		(theorem F lguNextLe ((A B class)) #"(pNat A /\ pNat B) /\ paLT A B -> ~ paLT B (ms A)" (proof (by lia :cert ((0 1)))))
		(theorem F lguLtC1 ((A B C class)) #"A = B /\ paLT B C -> paLT A C" '(mpbird (Lsyl word_ltCongL anl) anr))
		(theorem F lguThenLt2 ((A B C class)) #"((pNat A /\ pNat B) /\ pNat C) /\ (paLT A B /\ ~ paLT C B) -> paLT A C" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lguThreeLt ((A P Q B class)) #"((pNat A /\ pNat P) /\ (pNat Q /\ pNat B)) /\ ((~ paLT P A /\ paLT P Q) /\ ~ paLT B Q) -> paLT A B" (proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(theorem F lguNoSum ((P L T class)) #"((pNat P /\ pNat L) /\ pNat T) /\ (pAdd P L = mz /\ paLT L T) -> paLT P T" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lguTimesNone ((H T L class)) #"(pNat H /\ (pNat T /\ pNat L)) /\ (pAdd (pMul H T) L = mz /\ paLT L T) -> H = mz"
			(let ((h (pth 'anl 'anl)) (t (pth 'anl 'anr 'anl)))
				`(Lsyl lguLtOne (iand ,h (Lsyl lz_timesCancel (iand (iand (iand ,h ,one-nat) ,t)
					(mpbird (Lsyl ordLtCongR (Dmul11 ,t)) (Lsyl lguNoSum (iand (iand (iand (sylc pMulNat ,h ,t) ,(pth 'anl 'anr 'anr)) ,t) anr)))))))))
		(theorem F lguDigitsC ((D I X Y class)) "X = Y -> (lz_digits D I X <-> lz_digits D I Y)" (proof (by congr)))
		(theorem F lguSumC ((Y H L T Q W V class)) #"T = Q /\ W = V -> pAdd Y (pMul (pAdd (pMul H T) L) W) = pAdd Y (pMul (pAdd (pMul H Q) L) V)" (proof (by congr)))
		(theorem F lguDigitNat ((D I X class)) #"lz_digitAt D I X -> pNat I /\ (pNat X /\ paLT X lz_base)" 'anl)

		(theorem F lguThen ((A B C class)) #"((pNat A /\ pNat B) /\ pNat C) /\ (~ paLT A B /\ ~ paLT B C) -> ~ paLT A C" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lguThenLt ((A B C class)) #"((pNat A /\ pNat B) /\ pNat C) /\ (~ paLT B A /\ paLT B C) -> paLT A C" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lguLeC ((A B C D class)) #"A = C /\ B = D -> (paLT A B <-> paLT C D)" (proof (by congr)))
		# from P, that says NO paLT A B or paLT A B, the same of C and D, each equal to A and B
		(define (not-turned a b p) `(mpbid (noteqd (Lsyl lguLeC (iand ,a ,b))) ,p))
		(define (turned a b p) `(mpbid (Lsyl lguLeC (iand ,a ,b)) ,p))

		(theorem F lguHigh ((X H W Y class)) #"((pNat Y /\ pNat W) /\ X = pAdd Y (pMul H W)) /\ (paLT X W /\ pNat H) -> H = mz"
			`(Lsyl lguLtOne (iand ,(pth 'anr 'anr)
				(Lsyl lz_timesCancel (iand (iand (iand ,(pth 'anr 'anr) (La1i (ax_mp pZeroNat pSuccNat))) ,(pth 'anl 'anl 'anr))
					(Lsyl lguThenLt (iand
						(iand (iand (sylc pMulNat ,(pth 'anr 'anr) ,(pth 'anl 'anl 'anr)) (mpbird (Lsyl bNatCong ,(pth 'anl 'anr)) (sylc pAddNat ,(pth 'anl 'anl 'anl) (sylc pMulNat ,(pth 'anr 'anr) ,(pth 'anl 'anl 'anr)))))
							(sylc pMulNat (La1i (ax_mp pZeroNat pSuccNat)) ,(pth 'anl 'anl 'anr)))
						(iand (Lsyl lguGe (iand (iand (sylc pMulNat ,(pth 'anr 'anr) ,(pth 'anl 'anl 'anr)) ,(pth 'anl 'anl 'anl))
								(mEqTrd ,(pth 'anl 'anr) (Daddcom ,(pth 'anl 'anl 'anl) (sylc pMulNat ,(pth 'anr 'anr) ,(pth 'anl 'anl 'anr))))))
							(mpbird (Lsyl ordLtCongR (Dmul11 ,(pth 'anl 'anl 'anr))) ,(pth 'anr 'anl))))))))))
		(define low-given #"(lz_digits D N X /\ (pNat I /\ ~ paLT N I)) /\ paLT X (lz_weight I)")
		(theorem F lguLowSum ((X Y H W class)) #"((pNat Y /\ pNat W) /\ X = pAdd Y (pMul H W)) /\ H = mz -> Y = X"
			`(opsSym ,(tr (pth 'anl 'anr) `(Lsyl Taddeq2 ,(tr (times-left 'anr) `(Dmul01 ,(pth 'anl 'anl 'anr)))) `(Dadd02 ,(pth 'anl 'anl 'anl)))))
		(theorem F lguLow ((D N X I class) (bound x h set)) (str low-given " -> lz_digits D I X")
			(uses '(x h) '(Lsyl (!! lz_digitsFirst x h) anl)
				(let ((sum `(iand (iand (Lsyl anl (Lsyl anr (Lsyl lz_digitsNat ,(fst 'anr)))) ,weight) ,(pth 'anr 'anr 'anr))))
					`(mpbid (Lsyl lguDigitsC (Lsyl lguLowSum (iand ,sum (Lsyl lguHigh (iand ,sum (iand ,(snd (up 1)) ,(pth 'anr 'anr 'anl))))))) ,(fst 'anr)))))
		(theorem F pub lz_digitsLow ((D N X I class)) (str low-given " -> lz_digits D I X") (named '(!! lguLow q1 q2)))

		# -- Numbers shifted by S, where a digit is S T

		(def F lz_split ((S T class)) wff #"(pNat S /\ pNat T) /\ (paLT mz S /\ pMul T S = lz_base)")
		(theorem F lguSplitE ((S T class)) #"lz_split S T -> (pNat S /\ pNat T) /\ (paLT mz S /\ pMul T S = lz_base)" 'Lid)
		(define (split-of p) (λ path (apply pth (cons `(Lsyl lguSplitE ,p) path))))
		(theorem F lguUpperC ((X H W S T V Q Z class)) #"X = Z /\ (W = V /\ T = Q) -> (paLT (pMul X S) (pMul (ms H) (pMul W (pMul T S))) <-> paLT (pMul Z S) (pMul (ms H) (pMul V (pMul Q S))))"
			(proof (by congr)))
		(define shift-given #"((((pNat Y /\ pNat W) /\ (pNat H /\ pNat L)) /\ (pNat S /\ pNat T)) /\ (paLT mz S /\ paLT Y W)) /\ ((X = pAdd Y (pMul C W) /\ C = pAdd (pMul H T) L) /\ paLT L T)")
		(define shift-nats (λ (g) `((y . ,(g 'anl 'anl 'anl 'anl 'anl)) (w . ,(g 'anl 'anl 'anl 'anl 'anr)) (h . ,(g 'anl 'anl 'anl 'anr 'anl)) (l . ,(g 'anl 'anl 'anl 'anr 'anr))
			(s . ,(g 'anl 'anl 'anr 'anl)) (t . ,(g 'anl 'anl 'anr 'anr)))))
		(define (shift-sum g) (tr (g 'anr 'anl 'anl) `(Lsyl Taddeq2 ,(times-left (g 'anr 'anl 'anr)))))
		(define base-text " (pMul W (pMul T S))")
		(theorem F lguShiftLow ((X Y W C H L S T class)) (str shift-given " -> ~ paLT (pMul X S) (pMul H" base-text ")")
			(let* ((g (at-up 0)) (as (shift-nats g)) (n (λ (e) (poly-nat as e))))
				`(Lsyl lguGe (iand (iand ,(n '(* h (* w (* t s)))) ,(n '(+ (* y s) (* l (* w s)))))
					,(tr (times-left (shift-sum g)) (same-poly as '(* (+ y (* (+ (* h t) l) w)) s) '(+ (* h (* w (* t s))) (+ (* y s) (* l (* w s))))))))))
		(theorem F lguShiftHigh ((X Y W C H L S T class) (bound u v set)) (str shift-given " -> paLT (pMul X S) (pMul (ms H)" base-text ")")
			(uses '(u) `(Lsyl (!! lguLtE u) ,(pth 'anr 'anr)) (uses '(v) `(Lsyl (!! lguLtE v) ,(pth (up 1) 'anl 'anr 'anr))
				(let*
					((g (at-up 2)) (as `((u . ,(var (fst (at 2 1)))) (v . ,(var (fst (at 2 2)))) ,@(shift-nats g))) (n (λ (e) (poly-nat as e)))
						(z '(+ y (* (+ (* h (+ (s l) u)) l) (+ (s y) v)))) (rest '(+ (* v s) (* (+ (s y) v) (* u s)))))
					`(mpbird (Lsyl lguUpperC (iand
							,(tr (shift-sum g) `(Lsyl lguSumC (iand ,(sym (snd (at 2 1))) ,(sym (snd (at 2 2))))))
							(iand ,(sym (snd (at 2 2))) ,(sym (snd (at 2 1))))))
						(Lsyl lguGt (iand (iand ,(n `(* ,z s)) ,(n `(+ s ,rest)))
							(iand ,(same-poly as '(* (s h) (* (+ (s y) v) (* (+ (s l) u) s))) `(+ (* ,z s) (+ s ,rest)))
								(Lsyl lguSome (iand (iand ,(n 's) ,(n rest)) ,(g 'anl 'anr 'anl)))))))))))
		(define under-given #"lz_split S T /\ ((lz_digits D N X /\ lz_under D N C) /\ ((pNat H /\ pNat L) /\ (C = pAdd (pMul H T) L /\ paLT L T)))")
		(define under-goal (λ (h n) (str "~ paLT (pMul X S) (pMul " h " (lz_weight " n #")) /\ paLT (pMul X S) (pMul (ms " h ") (lz_weight " n "))")))
		(theorem F lguGoalC ((X H S W V class)) (str #"W = V -> (~ paLT (pMul X S) (pMul H W) /\ paLT (pMul X S) (pMul (ms H) W) <-> ~ paLT (pMul X S) (pMul H V) /\ paLT (pMul X S) (pMul (ms H) V))") (proof (by congr)))
		(theorem F lguNoneC ((X H S K class)) (str #"(X = mz /\ H = mz) /\ K = mz -> (" (under-goal "H" "K") " <-> " #"~ paLT (pMul mz S) (pMul mz (lz_weight mz)) /\ paLT (pMul mz S) (pMul (ms mz) (lz_weight mz)))") (proof (by congr)))
		(theorem F lguNoneAt ((S class)) #"pNat S -> ~ paLT (pMul mz S) (pMul mz (lz_weight mz)) /\ paLT (pMul mz S) (pMul (ms mz) (lz_weight mz))"
			`(iand (mpbird (noteqd (Lsyl lguLeC (iand (Dmul01 Lid) (Dmul01 ,weight)))) (La1i (ax_mp pZeroNat ordIrrefl)))
				(mpbird (Lsyl lguLeC (iand (Dmul01 Lid) ,(tr `(Dmul11 ,weight) '(La1i lzWeightNone)))) (La1i (ax_mp pZeroNat ordLtSuccSelf)))))
		(theorem F lguUnder ((D N X C S T H L class) (bound k x c u v set)) (str under-given " -> " (under-goal "H" "N"))
			(let* ((g (at-up 0)) (sp (λ (d) (split-of (fst (up d))))) (ds (λ (d) (pth (up d) 'anr 'anl 'anl))) (h (λ (d) (pth (up d) 'anr 'anr 'anl 'anl))) (l (λ (d) (pth (up d) 'anr 'anr 'anl 'anr)))
				(c-is (λ (d) (pth (up d) 'anr 'anr 'anr 'anl))) (l-low (λ (d) (pth (up d) 'anr 'anr 'anr 'anr))))
				(split-ex `(Lsyl (!! lhdUnderE k) ,(pth 'anr 'anl 'anr))
					`(mpbird (Lsyl lguNoneC (iand (iand
							(Lsyl lz_digitsZero (mpbid (Lsyl lzDigitsC (iand ,(fst 'anr) ,refl)) ,(ds 1)))
							(Lsyl lguTimesNone (iand (iand ,(h 1) (iand ,((sp 1) 'anl 'anr) ,(l 1))) (iand (mEqTrd (opsSym ,(c-is 1)) ,(snd 'anr)) ,(l-low 1)))))
							,(fst 'anr)))
						(Lsyl lguNoneAt ,((sp 1) 'anl 'anl)))
					'(k)
					(let ((k `(Lsyl anl (Lsyl lguDigitNat ,(snd 'anr)))))
						(uses '(x c) `(Lsyl (!! lz_digitsLast x c) (iand ,k (mpbid (Lsyl lzDigitsC (iand ,(fst 'anr) ,refl)) ,(ds 1))))
							(let*
								((low (pth 'anr 'anl 'anl)) (nat-x `(Lsyl lz_digitsNat ,low)) (k (pth nat-x 'anl))
									(given `(iand
										(iand (iand (iand (iand ,(pth nat-x 'anr 'anl) ,weight) (iand ,(h 2) ,(l 2))) ,((sp 2) 'anl)) (iand ,((sp 2) 'anr 'anl) ,(pth nat-x 'anr 'anr)))
										(iand (iand ,(tr (snd 'anr) `(Lsyl Taddeq2 ,(times-left `(Lsyl lz_digitOnce (iand ,(pth 'anr 'anl 'anr) ,(snd (at 2 1))))))) ,(c-is 2)) ,(l-low 2))))
									(place `(Lsyl lguGoalC ,(tr `(Lsyl lzWeightC ,(fst (at 2 1))) `(Lsyl lzWeightNext ,k) (times-right (sym ((sp 2) 'anr 'anr)))))))
								`(mpbird ,place (iand (Lsyl lguShiftLow ,given) (Lsyl (!! lguShiftHigh u v) ,given)))))))))
		(theorem F pub lz_shiftedUnder ((D N X C S T H L class)) (str under-given " -> " (under-goal "H" "N")) (named '(!! lguUnder q1 q2 q3 q4 q5)))

		# -- The divisor and the window

		(theorem F lguLeSum ((P Q R T U class)) #"((pNat P /\ pNat Q) /\ pNat R) /\ ((T = pAdd P Q /\ U = pAdd P R) /\ ~ paLT Q R) -> ~ paLT T U" (proof (by lia :cert ((1 1) (2 1) (0 -1)))))
		(theorem F lguLtNot ((A B class)) #"(pNat A /\ pNat B) /\ paLT A B -> ~ paLT B A" (proof (by lia :cert ((0 1)))))
		(theorem F pub lz_divisorOver ((A Y K V S class))
			#"((pNat A /\ pNat Y) /\ ((pNat K /\ pNat V) /\ pNat S)) /\ paLT (pMul Y S) (pMul (ms K) V) -> ~ paLT (pMul (ms (pAdd (pMul A S) K)) V) (pMul (pAdd Y (pMul A V)) S)"
			(let* ((g (at-up 0)) (as `((a . ,(g 'anl 'anl 'anl)) (y . ,(g 'anl 'anl 'anr)) (k . ,(g 'anl 'anr 'anl 'anl)) (v . ,(g 'anl 'anr 'anl 'anr)) (s . ,(g 'anl 'anr 'anr)))) (n (λ (e) (poly-nat as e))) (same (λ (a b) (same-poly as a b))))
				`(Lsyl lguLeSum (iand (iand (iand ,(n '(* a (* v s))) ,(n '(* (s k) v))) ,(n '(* y s)))
					(iand (iand ,(same '(* (s (+ (* a s) k)) v) '(+ (* a (* v s)) (* (s k) v))) ,(same '(* (+ y (* a v)) s) '(+ (* a (* v s)) (* y s))))
						(Lsyl lguLtNot (iand (iand ,(n '(* y s)) ,(n '(* (s k) v))) anr)))))))
		(theorem F pub lz_windowUnder ((C D X H V S class))
			(str #"(((pNat C /\ pNat D) /\ (pNat X /\ pNat H)) /\ (pNat V /\ pNat S)) /\ ~ paLT (pMul X S) (pMul H V) -> "
				"~ paLT (pMul (pAdd (pAdd X (pMul D V)) (pMul C (pMul V lz_base))) S) (pMul (pAdd (pMul (pAdd (pMul C lz_base) D) S) H) V)")
			(let*
				((g (at-up 0)) (as `((b . ,base) (c . ,(g 'anl 'anl 'anl 'anl)) (d . ,(g 'anl 'anl 'anl 'anr)) (x . ,(g 'anl 'anl 'anr 'anl)) (h . ,(g 'anl 'anl 'anr 'anr)) (v . ,(g 'anl 'anr 'anl)) (s . ,(g 'anl 'anr 'anr))))
					(n (λ (e) (poly-nat as e))) (same (λ (a b) (same-poly as a b))) (p '(* (+ (* c b) d) (* s v))))
				`(Lsyl lguLeSum (iand (iand (iand ,(n p) ,(n '(* x s))) ,(n '(* h v)))
					(iand (iand ,(same '(* (+ (+ x (* d v)) (* c (* v b))) s) `(+ ,p (* x s))) ,(same '(* (+ (* (+ (* c b) d) s) h) v) `(+ ,p (* h v)))) anr)))))
		(theorem F pub lz_guessUnder ((R B E Q N S V J class))
			(str #"((((pNat R /\ pNat B) /\ (pNat E /\ pNat Q)) /\ ((pNat N /\ pNat S) /\ (pNat V /\ pNat J))) /\ paLT mz S) /\ "
				#"((~ paLT (pMul Q V) (pMul B S) /\ ~ paLT (pMul R S) (pMul N (pMul J V))) /\ ~ paLT N (pMul E Q)) -> ~ paLT R (pMul (pMul B E) J)")
			(let*
				((g (at-up 0)) (nats (λ path (apply g (append '(anl anl) path)))) (as `((r . ,(nats 'anl 'anl 'anl)) (b . ,(nats 'anl 'anl 'anr)) (e . ,(nats 'anl 'anr 'anl)) (q . ,(nats 'anl 'anr 'anr))
						(n . ,(nats 'anr 'anl 'anl)) (s . ,(nats 'anr 'anl 'anr)) (v . ,(nats 'anr 'anr 'anl)) (j . ,(nats 'anr 'anr 'anr))))
					(n (λ (e) (poly-nat as e))) (same (λ (a b) (same-poly as a b))) (top '(* n (* j v))) (mid '(* (* e q) (* j v))) (end '(* (* (* b e) j) s)))
				`(Lsyl lguCancelLe (iand (iand (iand (iand ,(n 'r) ,(n '(* (* b e) j))) ,(n 's)) ,(g 'anl 'anr))
					(Lsyl lguThen (iand (iand (iand ,(n '(* r s)) ,(n top)) ,(n end)) (iand ,(g 'anr 'anl 'anr)
						(Lsyl lguThen (iand (iand (iand ,(n top) ,(n mid)) ,(n end)) (iand
							(Lsyl lz_timesKeep (iand (iand (iand ,(n 'n) ,(n '(* e q))) ,(n '(* j v))) ,(g 'anr 'anr)))
							,(not-turned (same '(* (* q v) (* e j)) mid) (same '(* (* b s) (* e j)) end)
								`(Lsyl lz_timesKeep (iand (iand (iand ,(n '(* q v)) ,(n '(* b s))) ,(n '(* e j))) ,(g 'anr 'anl 'anl))))))))))))))
		(theorem F pub lz_guessLow ((R B E J class))
			#"((pNat R /\ pNat B) /\ (pNat E /\ pNat J)) /\ (~ paLT R (pMul (pMul B E) J) /\ paLT R (pMul (pMul B J) lz_base)) -> paLT E lz_base"
			(let*
				((g (at-up 0)) (as `((o . ,base) (r . ,(g 'anl 'anl 'anl)) (b . ,(g 'anl 'anl 'anr)) (e . ,(g 'anl 'anr 'anl)) (j . ,(g 'anl 'anr 'anr)))) (n (λ (e) (poly-nat as e))) (same (λ (a b) (same-poly as a b))))
				`(Lsyl lz_timesCancel (iand (iand (iand ,(n 'e) ,(n 'o)) ,(n '(* b j)))
					,(turned (same '(* (* b e) j) '(* e (* b j))) (same '(* (* b j) o) '(* o (* b j)))
						`(Lsyl lguThenLt (iand (iand (iand ,(n '(* (* b e) j)) ,(n 'r)) ,(n '(* (* b j) o))) anr)))))))

		# -- The words

		# A S < T S gives (A + 1) S <= T S
		(theorem F lguNextUnder ((A S T class)) #"((pNat A /\ pNat T) /\ pNat S) /\ paLT (pMul A S) (pMul T S) -> ~ paLT (pMul T S) (pMul (ms A) S)"
			`(Lsyl lz_timesKeep (iand (iand (iand ,(pth 'anl 'anl 'anr) (Lsyl pSuccNat ,(pth 'anl 'anl 'anl))) ,(pth 'anl 'anr)) (Lsyl lguNextLe (iand ,(fst 'anl) (Lsyl lz_timesCancel Lid))))))
		(theorem F lguSumUnder ((P K S Q class)) #"((pNat P /\ pNat K) /\ (pNat S /\ pNat Q)) /\ (~ paLT Q (pAdd P S) /\ paLT K S) -> ~ paLT Q (ms (pAdd P K))" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub lz_divisorFits ((A K S T class))
			#"(lz_split S T /\ (pNat A /\ pNat K)) /\ (paLT (pMul A S) lz_base /\ paLT K S) -> ~ paLT lz_base (ms (pAdd (pMul A S) K))"
			(let*
				((g (at-up 0)) (sp (split-of (g 'anl 'anl))) (as `((a . ,(g 'anl 'anr 'anl)) (k . ,(g 'anl 'anr 'anr)) (s . ,(sp 'anl 'anl)) (t . ,(sp 'anl 'anr)))) (n (λ (e) (poly-nat as e))) (whole (sp 'anr 'anr)))
				`(Lsyl lguSumUnder (iand (iand (iand ,(n '(* a s)) ,(n 'k)) (iand ,(n 's) ,base)) (iand
					,(not-turned whole (same-poly as '(* (s a) s) '(+ (* a s) s))
						`(Lsyl lguNextUnder (iand (iand (iand ,(n 'a) ,(n 't)) ,(n 's)) ,(turned refl (sym whole) (g 'anr 'anl)))))
					,(g 'anr 'anr))))))
		(theorem F lguWordAt ((N class)) "paLT N (pMul u100000000 u100000000) -> paLT N word_mod64" `(bi1i (ax_mp ,(bkM-mul (expt 2 32) (expt 2 32)) ordLtCongR)))
		(theorem F lguWord ((N class)) "paLT N (pMul lz_base lz_base) -> paLT N word_mod64" 'lguWordAt)
		(theorem F lguInner ((D S H B class)) #"((pNat D /\ pNat S) /\ (pNat H /\ pNat B)) /\ (paLT D B /\ paLT H S) -> paLT (pAdd (pMul D S) H) (pMul S B)"
			`(Lsyl lguLtC1 (iand (Daddcom (sylc pMulNat ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr)) ,(pth 'anl 'anr 'anl))
				(Lsyl lzDigitOver (iand (iand (iand ,(pth 'anl 'anr 'anl) ,(pth 'anl 'anl 'anr)) ,(pth 'anr 'anr)) (iand ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anl)))))))
		(theorem F pub lz_windowFits ((A C D H S T class))
			(str #"((lz_split S T /\ (pNat A /\ pNat C)) /\ (pNat D /\ pNat H)) /\ ((paLT (pMul A S) lz_base /\ paLT C (ms A)) /\ (paLT D lz_base /\ paLT H S)) -> "
				"paLT (pAdd (pMul (pAdd (pMul C lz_base) D) S) H) word_mod64")
			(let*
				((g (at-up 0)) (sp (split-of (g 'anl 'anl 'anl))) (as `((o . ,base) (a . ,(g 'anl 'anl 'anr 'anl)) (c . ,(g 'anl 'anl 'anr 'anr)) (d . ,(g 'anl 'anr 'anl)) (h . ,(g 'anl 'anr 'anr)) (s . ,(sp 'anl 'anl)) (t . ,(sp 'anl 'anr))))
					(n (λ (e) (poly-nat as e))) (same (λ (a b) (same-poly as a b))) (whole (sp 'anr 'anr)) (os '(* s o)))
				`(Lsyl lguWord (Lsyl lguThenLt2 (iand (iand (iand ,(n '(+ (* (+ (* c o) d) s) h)) ,(n `(* (s c) ,os))) ,(n '(* o o))) (iand
					,(turned (same `(+ (+ (* d s) h) (* c ,os)) '(+ (* (+ (* c o) d) s) h)) (same `(* ,os (s c)) `(* (s c) ,os))
						`(Lsyl lzDigitOver (iand (iand (iand ,(n '(+ (* d s) h)) ,(n os)) (Lsyl lguInner (iand (iand (iand ,(n 'd) ,(n 's)) (iand ,(n 'h) ,(n 'o))) ,(g 'anr 'anr))))
							(iand ,(n 'c) (Lsyl ordLtSuccSelf ,(n 'c))))))
					,(not-turned (times-left whole) (same '(* (* (s c) s) o) `(* (s c) ,os))
						`(Lsyl lz_timesKeep (iand (iand (iand ,(n '(* t s)) ,(n '(* (s c) s))) ,(n 'o))
							(Lsyl lguThen (iand (iand (iand ,(n '(* t s)) ,(n '(* (s a) s))) ,(n '(* (s c) s))) (iand
								(Lsyl lguNextUnder (iand (iand (iand ,(n 'a) ,(n 't)) ,(n 's)) ,(turned refl (sym whole) (g 'anr 'anl 'anl))))
								(Lsyl lz_timesKeep (iand (iand (iand ,(n '(s a)) ,(n '(s c))) ,(n 's)) (Lsyl lguNextLe (iand (iand ,(n 'c) ,(n '(s a))) ,(g 'anr 'anl 'anr)))))))))))))))))
		(theorem F lguOneLess ((C P Q B class)) #"((pNat C /\ pNat P) /\ (pNat Q /\ pNat B)) /\ ((~ paLT P (pMul C B) /\ paLT P Q) /\ ~ paLT B Q) -> paLT (pMul C B) (pMul (ms mz) B)"
			`(mpbird (Lsyl ordLtCongR (Dmul11 ,(pth 'anl 'anr 'anr))) (Lsyl lguThreeLt (iand
				(iand (iand (sylc pMulNat ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anr 'anr)) ,(pth 'anl 'anl 'anr)) ,(pth 'anl 'anr)) anr))))
		(theorem F pub lz_windowNone ((C D H S T Q class))
			#"((lz_split S T /\ (pNat C /\ pNat D)) /\ (pNat H /\ pNat Q)) /\ (paLT (pAdd (pMul (pAdd (pMul C lz_base) D) S) H) Q /\ ~ paLT lz_base Q) -> C = mz"
			(let*
				((g (at-up 0)) (sp (split-of (g 'anl 'anl 'anl))) (as `((o . ,base) (c . ,(g 'anl 'anl 'anr 'anl)) (d . ,(g 'anl 'anl 'anr 'anr)) (h . ,(g 'anl 'anr 'anl)) (s . ,(sp 'anl 'anl)))) (n (λ (e) (poly-nat as e))) (q (g 'anl 'anr 'anr))
					(sum '(+ (* (+ (* c o) d) s) h)) (cs '(* (* c o) s)))
				`(Lsyl lguLtOne (iand ,(n 'c) (Lsyl lz_timesCancel (iand (iand (iand ,(n 'c) (La1i (ax_mp pZeroNat pSuccNat))) ,base)
					(Lsyl lguOneLess (iand (iand (iand ,(n 'c) ,(n sum)) (iand ,q ,base)) (iand (iand
						(Lsyl lguThen (iand (iand (iand ,(n sum) ,(n cs)) ,(n '(* c o))) (iand
							(Lsyl lguGe (iand (iand ,(n cs) ,(n '(+ (* d s) h))) ,(same-poly as sum `(+ ,cs (+ (* d s) h)))))
							(Lsyl lguTimesOver (iand (iand ,(n '(* c o)) ,(n 's)) ,(sp 'anr 'anl))))))
						,(g 'anr 'anl)) ,(g 'anr 'anr))))))))))
))
