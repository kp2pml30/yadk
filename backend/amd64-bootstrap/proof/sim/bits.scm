# The bits of a number: the bit N is the difference of its rests by 2^N and by 2^(N + 1), so words with the same bits are equal
(define-library (backend amd64-bootstrap proof sim bits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth same ne)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (logic word arith unique) F) logic/word/arith/unique:)
		(prefix (only (logic word pow) F) logic/word/pow:)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sim/bits"))
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F logic/word/arith/unique:F)
		(import-unit F logic/word/pow:F)
		(import-unit F logic/word/lia:F)
		(import-unit F model/yair/bottom/example:F)
		(define (st . xs) (apply string-append xs))
		(define two (bkM-nat 2))
		# F at the proofs of its premises, curried
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		# BODY in the context G /\ X for the proof P of E. XS X
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(foldr (λ (x e) `(!! eex ,x ,e)) `(Lcom12 (exp ,body)) xs))))

		# -- Quotients and rests

		(theorem F abw_quoI ((R M X class) (bound q set)) #"finiteNat q /\ pAdd (pMul q M) R = X -> paQuo X M R" '(!! iex q))
		(theorem F pub abw_remI ((Q R M X class)) #"pNat Q /\ (paLT R M /\ pAdd (pMul Q M) R = X) -> paRem X M R"
			`(iand anrl (!! opsUseNat q anl (Lsyl (!! abw_quoI q) (iand (Lsyl anl anr)
				(mEqTrd (sylc pAddEq (sylc pMulEq (Lsyl anr anr) ,same) ,same) (Lsyl anrr anl)))))))
		(theorem F pub abw_divI ((Q R M X class)) #"pNat R /\ (paLT R M /\ pAdd (pMul Q M) R = X) -> word_div X M Q"
			`(!! opsUseNat r anl (Lsyl (!! iex r) (iand
				(iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (Lsyl anrl anl)))
				(mEqTrd (sylc pAddEq ,same (Lsyl anr anr)) (Lsyl anrr anl))))))
		(theorem F pub abw_divOne ((X M Q R class)) #"(pNat M /\ (pNat Q /\ pNat R)) /\ (word_div X M Q /\ word_div X M R) -> Q = R"
			'(!! word_quoUniqueD r s anll (Lsyl anrl anl) (Lsyl anrr anl) anrl anrr))
		(theorem F abw_twoUp ((R class)) #"(pNat R /\ paLT R u2) /\ ms R = u2 -> R = u1" (proof (by lia :cert ((0 1)))))
		(theorem F abw_twoLow ((R class)) #"(pNat R /\ paLT R u2) /\ paLT (ms R) u2 -> paLT R (ms mz)" (proof (by lia :cert ((1 1)))))
		(theorem F pub abw_two ((R class)) #"pNat R /\ paLT R u2 -> R = mz \/ R = u1"
			'(Lmpd (sylc ordSuccBound anl anr) (eorda (orrd abw_twoUp) (orld (sylc ordLtOne anll abw_twoLow)))))
		(theorem F abw_halfEven ((Q R T class)) #"((pNat R /\ pNat T) /\ pAdd T R = Q) /\ R = mz -> Q = T" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F abw_halfOdd ((Q R T class)) #"((pNat R /\ pNat T) /\ pAdd T R = Q) /\ R = u1 -> Q = ms T" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F abw_halfK ((Q R A class))
			#"(pNat R /\ paLT R u2) /\ (pNat A /\ pAdd (pMul A u2) R = Q) -> pNat A /\ (Q = pMul u2 A \/ Q = ms (pMul u2 A))"
			(let ((sum `(iand (iand anll (sylc pMulNat (La1i ,two) anrl)) (mEqTrd (Lsyl Taddeq1 (Dmulcom (La1i ,two) anrl)) anrr))))
				`(iand anrl (Lmpd (Lsyl abw_two anl) (eorda
					(orld (Lsyl abw_halfEven (iand (Lsyl ,sum anl) anr)))
					(orrd (Lsyl abw_halfOdd (iand (Lsyl ,sum anl) anr))))))))
		(theorem F pub abw_half ((Q class) (bound a set)) #"pNat Q -> E. a (pNat a /\ (Q = pMul u2 a \/ Q = ms (pMul u2 a)))"
			(cases-ex (mps '(!! word_remTotal r) `(La1i ,two) `(La1i ,(bkM-lt 0 2)) 'Lid) '(r)
				`(Lmpd ,(pth 'anr 'anr 'anr) (!! eximd a (exp
					(Lsyl abw_halfK (iand (iand (Lsyl indNatCv ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr 'anl)) (iand (Lsyl indNatCv ,(pth 'anr 'anl)) ,(pth 'anr 'anr)))))))))

		# -- The rest by the next power of 2: K is A P, D is 2 P and T is 2 A P

		(theorem F abw_oddSum ((K P R D T X class))
			#"(((pNat K /\ pNat P) /\ (pNat R /\ paLT R P)) /\ (D = pMul u2 P /\ T = pMul u2 K)) /\ pAdd (pAdd (pMul u2 K) P) R = X -> paLT (pAdd P R) D /\ pAdd T (pAdd P R) = X"
			(proof (by lia :cert (((3 1) (0 -1)) ((2 1) (1 1))))))
		(theorem F abw_evenSum ((K P R D T X class))
			#"(((pNat K /\ pNat P) /\ (pNat R /\ paLT R P)) /\ (D = pMul u2 P /\ T = pMul u2 K)) /\ pAdd (pMul u2 K) R = X -> paLT R D /\ pAdd T R = X"
			(proof (by lia :cert (((3 1) (0 -1)) ((2 1) (1 1))))))
		(define parts #"((pNat A /\ pNat P) /\ (pNat R /\ paLT R P))")
		(define nA (pth 'anl 'anl 'anl)) (define nP (pth 'anl 'anl 'anr)) (define nK `(sylc pMulNat ,nA ,nP))
		(define atoms
			`(iand (iand (iand ,nK ,nP) (Lsyl anr anl))
				(iand (Dmulcom ,nP (La1i ,two)) (mEqTrd (opsSym (Dmulass ,nA ,nP (La1i ,two))) (Dmulcom ,nK (La1i ,two))))))
		(define dbl `(Dmulass (La1i ,two) ,nA ,nP))
		(theorem F abw_remOdd ((A P R X class))
			(st parts #" /\ pAdd (pMul (ms (pMul u2 A)) P) R = X -> paLT (pAdd P R) (pMul P u2) /\ pAdd (pMul A (pMul P u2)) (pAdd P R) = X")
			`(Lsyl abw_oddSum (iand ,atoms
				(mEqTrd (Lsyl Taddeq1 (opsSym (mEqTrd (DmulS1 (sylc pMulNat (La1i ,two) ,nA) ,nP) (Lsyl Taddeq1 ,dbl)))) anr))))
		(theorem F abw_remEven ((A P R X class))
			(st parts #" /\ pAdd (pMul (pMul u2 A) P) R = X -> paLT R (pMul P u2) /\ pAdd (pMul A (pMul P u2)) R = X")
			`(Lsyl abw_evenSum (iand ,atoms (mEqTrd (Lsyl Taddeq1 (opsSym ,dbl)) anr))))
		(theorem F abw_evenRem ((A class)) #"pNat A -> paRem (pMul u2 A) u2 mz"
			`(Lsyl abw_remI (iand Lid (iand (La1i ,(bkM-lt 0 2))
				(mEqTrd (Dadd02 (sylc pMulNat Lid (La1i ,two))) (Dmulcom Lid (La1i ,two)))))))
		(theorem F abw_sucOne ((T class)) "pNat T -> pAdd T u1 = ms T" (proof (by lia)))
		(theorem F abw_oddRem ((A class)) #"pNat A -> paRem (ms (pMul u2 A)) u2 u1"
			`(Lsyl abw_remI (iand Lid (iand (La1i ,(bkM-lt 1 2))
				(mEqTrd (Lsyl Taddeq1 (Dmulcom Lid (La1i ,two))) (Lsyl abw_sucOne (sylc pMulNat (La1i ,two) Lid)))))))
		(theorem F abw_remBy ((X Y M R class)) #"X = Y -> (paRem X M R <-> paRem Y M R)" (proof (by congr)))
		(theorem F abw_modBy ((X M N R class)) #"M = N -> (paRem X M R <-> paRem X N R)" (proof (by congr)))
		(theorem F abw_restBy ((X M R S class)) #"R = S -> (paRem X M R <-> paRem X M S)" (proof (by congr)))
		(theorem F abw_evenNot ((A Q class)) #"pNat A /\ Q = pMul u2 A -> ~ paRem Q u2 u1"
			`(mtd (La1i ,(ne 0 1)) (exp ,(mps 'word_remUnique `(La1i ,two) '(La1i pZeroNat) `(La1i ,(bkM-nat 1))
				'(Lsyl abw_evenRem anll) '(mpbid (Lsyl abw_remBy anlr) anr)))))

		# -- The bit

		(theorem F abw_bitBy ((X M Q P class)) #"Q = P -> (word_div X M Q /\ paRem Q u2 u1 <-> word_div X M P /\ paRem P u2 u1)" (proof (by congr)))
		(theorem F pub abw_bitAt ((X N R Q class))
			#"(pNat Q /\ pNat R) /\ (paLT R (pow2 N) /\ pAdd (pMul Q (pow2 N)) R = X) -> (yb_bit X N <-> paRem Q u2 u1)"
			(let ((div '(Lsyl abw_divI (iand anlr anr))))
				`(ibid
					(Lcom12 (!! eex p (Lcom12 (exp (mpbid
						(Lsyl abw_remBy (Lsyl abw_divOne (iand (iand (La1i word_powNat) (iand ,(pth 'anr 'anl) ,(pth 'anl 'anl 'anl)))
							(iand ,(pth 'anr 'anr 'anl) (Lsyl ,div anl)))))
						,(pth 'anr 'anr 'anr))))))
					(exp (!! opsUseNat p (Lsyl anll anl) (Lsyl (!! iex p) (iand (Lsyl indNatCv (Lsyl anl anr))
						(mpbird (Lsyl abw_bitBy (Lsyl anr anr)) (Lsyl (iand (Lsyl ,div anl) anr) anl)))))))))
		(define next #"((yb_bit X N /\ paRem X (pow2 (ms N)) (pAdd (pow2 N) R)) \/ (~ yb_bit X N /\ paRem X (pow2 (ms N)) R))")
		(theorem F abw_remNextK ((X N R Q A class))
			(st #"((pNat N /\ pNat R) /\ (paLT R (pow2 N) /\ (pNat Q /\ pAdd (pMul Q (pow2 N)) R = X))) /\ (pNat A /\ (Q = pMul u2 A \/ Q = ms (pMul u2 A))) -> " next)
			(let*
				((g (λ path `(Lsyl ,(apply pth path) anl)))
					(sum `(mEqTrd (sylc pAddEq (sylc pMulEq (opsSym anr) ,same) ,same) ,(g 'anl 'anr 'anr 'anr)))
					(ps `(iand (iand ,(g 'anr 'anl) (La1i word_powNat)) (iand ,(g 'anl 'anl 'anr) ,(g 'anl 'anr 'anl))))
					(bit `(Lsyl abw_bitAt (iand (iand ,(g 'anl 'anr 'anr 'anl) ,(g 'anl 'anl 'anr)) (iand ,(g 'anl 'anr 'anl) ,(g 'anl 'anr 'anr 'anr)))))
					(rem (λ (lem) `(mpbird (Lsyl abw_modBy ,(mps 'word_powSucc `(La1i ,two) (g 'anl 'anl 'anl)))
						(Lsyl abw_remI (iand ,(g 'anr 'anl) (Lsyl ,lem (iand ,ps ,sum))))))))
				`(Lmpd ,(pth 'anr 'anr) (eorda
					(orrd (iand (mpbird (noteqd ,bit) (Lsyl abw_evenNot (iand ,(g 'anr 'anl) anr))) ,(rem 'abw_remEven)))
					(orld (iand (mpbird ,bit (mpbird (Lsyl abw_remBy anr) (Lsyl abw_oddRem ,(g 'anr 'anl)))) ,(rem 'abw_remOdd)))))))
		(theorem F pub abw_remNext ((X N R class)) (st #"(pNat N /\ pNat R) /\ paRem X (pow2 N) R -> " next)
			(cases-ex '(Lsyl anr anr) '(q)
				(cases-ex `(Lsyl (!! abw_half a) (Lsyl indNatCv ,(pth 'anr 'anl))) '(a)
					`(Lsyl abw_remNextK (iand
						(iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anr 'anl) (iand (Lsyl indNatCv ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr)))) anr)))))

		# -- Numbers with the same bits

		(def F abp_sameBits ((W X Y class) (dummy i set)) wff #"A. i (word_below W i -> (yb_bit X i <-> yb_bit Y i))")
		# X and Y have the same rest by M
		(def F local abw_both ((X Y M class) (dummy r set)) wff #"E. r (finiteNat r /\ (paRem X M r /\ paRem Y M r))")
		(theorem F abw_bothBy ((W X Y N K class))
			#"N = K -> ((~ paLT W N -> abw_both X Y (pow2 N)) <-> (~ paLT W K -> abw_both X Y (pow2 K)))"
			(proof (by congr)))
		(theorem F abw_bothI ((X Y M R class)) #"pNat R /\ (paRem X M R /\ paRem Y M R) -> abw_both X Y M"
			(let ((by (λ (p) `(mpbird (Lsyl abw_restBy (Lsyl anr anr)) (Lsyl ,p anl)))))
				`(!! opsUseNat r anl (Lsyl (!! iex r) (iand (Lsyl anl anr) (iand ,(by 'anrl) ,(by 'anrr)))))))
		(theorem F abw_bitsJoin ((X Y N R class))
			#"(pNat N /\ pNat R) /\ ((paRem X (pow2 N) R /\ paRem Y (pow2 N) R) /\ (yb_bit X N <-> yb_bit Y N)) -> abw_both X Y (pow2 (ms N))"
			(let*
				((n2 (λ (x) `(Lsyl abw_remNext (iand anl (Lsyl ,x anrl))))) (iff (λ (d) `(Lsyl anrr ,(up d)))) (p (λ (i s) `(Lsyl ,s ,(at 2 i))))
					(sum '(sylc pAddNat (La1i word_powNat) (Lsyl anlr (Lsyl anl anl)))))
				`(Lmpd ,(n2 'anl) (eorda
					(Lmpd (Lsyl ,(n2 'anr) anl) (eorda
						(Lsyl abw_bothI (iand ,sum (iand ,(p 1 'anr) ,(p 2 'anr))))
						(sylc absurd ,(p 2 'anl) (mpbid ,(iff 2) ,(p 1 'anl)))))
					(Lmpd (Lsyl ,(n2 'anr) anl) (eorda
						(sylc absurd ,(p 1 'anl) (mpbird ,(iff 2) ,(p 2 'anl)))
						(Lsyl abw_bothI (iand (Lsyl anlr (Lsyl anl anl)) (iand ,(p 1 'anr) ,(p 2 'anr))))))))))
		(theorem F abw_under ((W N class)) #"(pNat W /\ pNat N) /\ ~ paLT W (ms N) -> paLT N W /\ ~ paLT W N" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F abw_remOne ((X class)) #"pNat X -> paRem X (pow2 mz) mz"
			`(mpbird (La1i (abw_modBy (word_powZero ,two))) (Lsyl abw_remI (iand Lid (iand (La1i (ordLtSuccSelf pZeroNat))
				(mEqTrd (Dadd02 (sylc pMulNat Lid (La1i (pSuccNat pZeroNat)))) (Dmul12 Lid)))))))
		(theorem F abw_bitsUpto ((W X Y class))
			#"(pNat W /\ (pNat X /\ pNat Y)) /\ abp_sameBits W X Y -> pNat W -> ~ paLT W W -> abw_both X Y (pow2 W)"
			`(!! interpIndD x y abw_bothBy abw_bothBy abw_bothBy abw_bothBy
				(a1d (Lsyl abw_bothI (iand (La1i pZeroNat) (iand (Lsyl abw_remOne ,(pth 'anl 'anr 'anl)) (Lsyl abw_remOne ,(pth 'anl 'anr 'anr))))))
				(exp (exp (Lmpd (Lsyl abw_under (iand (iand ,(pth 'anl 'anl 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr)) anr)) (exp
					,(cases-ex `(Lmpd ,(pth 'anr 'anr) ,(pth 'anl 'anl 'anr)) '(r)
						`(Lsyl abw_bitsJoin (iand (iand ,(pth 'anl 'anl 'anl 'anl 'anr) (Lsyl indNatCv ,(pth 'anr 'anl)))
							(iand ,(pth 'anr 'anr)
								(Lmpd (iand (Lsyl powFin ,(pth 'anl 'anl 'anl 'anl 'anr)) ,(pth 'anl 'anr 'anl))
									(Lsyl (!! eal y) ,(pth 'anl 'anl 'anl 'anl 'anl 'anr)))))))))))))
		(theorem F pub abp_bitsEq ((W X Y class))
			#"(pNat W /\ (pNat X /\ pNat Y)) /\ (paLT X (pow2 W) /\ paLT Y (pow2 W)) -> abp_sameBits W X Y -> X = Y"
			(let*
				((g (λ path `(Lsyl ,(apply pth path) (Lsyl anl anl))))
					(is (λ (n l r) (mps 'word_remUnique '(La1i word_powNat) n `(Lsyl indNatCv ,(pth 'anr 'anl)) (mps 'word_remSmall '(La1i word_powNat) n l) r))))
				`(exp ,(cases-ex (mps 'abw_bitsUpto '(iand (Lsyl anl anl) anr) (pth 'anl 'anl 'anl) `(Lsyl ordIrrefl ,(pth 'anl 'anl 'anl))) '(r)
					`(mEqTrd ,(is (g 'anl 'anr 'anl) (g 'anr 'anl) (pth 'anr 'anr 'anl)) (opsSym ,(is (g 'anl 'anr 'anr) (g 'anr 'anr) (pth 'anr 'anr 'anr))))))))))
