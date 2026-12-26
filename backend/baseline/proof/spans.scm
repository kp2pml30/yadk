# Which octets a part of the compiler may change: a set of spans that lies within another one, and a span of the arena by the offsets of its ends
(define-library (backend baseline proof spans)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend baseline proof walk) le)
		(prefix (only (backend baseline proof marks) F) backend/baseline/proof/marks:))
	(export F under-at clear-at)
	(begin
		(define F (unit "backend/baseline/proof/spans"))
		(import-unit F backend/baseline/proof/marks:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		# by `pNat A`: the span of the offsets C to D is within that from V to W, and the word at C is clear of that
		(define (under-at c d v w) `(blm_underIn ,(bkM-nat c) ,(bkM-nat d) ,(bkM-nat v) ,(bkM-nat w) ,(le v c) ,(le d w)))
		(define (clear-at c v w)
			(if (>= c w) `(blm_clearOver ,(bkM-nat c) ,(bkM-nat w) ,(le w c)) `(blm_clearBelow ,(bkM-nat c) ,(bkM-nat v) ,(bkM-add c 8) ,(le (+ c 8) v))))

		(define within #"((pNat X /\ pNat Y) /\ (pNat V /\ pNat W)) /\ (~ paLT X V /\ ~ paLT W Y)")
		(def F blm_under ((X Y T class) (dummy u v set)) wff
			#"E. u E. v (pr u v e. T /\ (((pNat X /\ pNat Y) /\ (pNat u /\ pNat v)) /\ (~ paLT X u /\ ~ paLT v Y)))")
		(def F blm_less ((S T class) (dummy x y set)) wff "A. x A. y (pr x y e. S -> blm_under x y T)")
		(define F (congr-lemmas F '((blm_under 3 #t))))

		# --Within T
		(theorem F blm_underAt1 ((X Y V W T class) (bound u v set)) (str "pr V W e. T /\\ (" within ") -> blm_under X Y T")
			(let* ((nats (on 'anr 'anl 'anl)) (vw (on 'anr 'anl 'anr)) (up2 (λ (p) `(Lsyl ,p anll))) (u '(Lsyl anr anlr)) (v '(Lsyl anr anr)))
				(named `(!! opsUseNat u ,(fst vw) (!! opsUseNat v (Lsyl ,(snd vw) anl) (Lsyl (!! iex u) (Lsyl (!! iex v)
					(iand (Lmpd ,(up2 'anl) (Lsyl xElL (opsSym (sylc xPairEq ,u ,v))))
						(iand (iand ,(up2 nats) (iand (mpbird (Lsyl bNatCong ,u) ,(up2 (fst vw))) (mpbird (Lsyl bNatCong ,v) ,(up2 (snd vw)))))
							(iand (mpbird (noteqd (Lsyl ordLtCongR ,u)) ,(up2 (on 'anr 'anr 'anl))) (mpbird (noteqd ,(congr 'congr_paLT v '(La1i mEqId))) ,(up2 (on 'anr 'anr 'anr)))))))))))))
		(theorem F pub blm_underAt ((X Y V W T class)) (str "pr V W e. T /\\ (" within ") -> blm_under X Y T") (named '(!! blm_underAt1 u v)))
		(theorem F pub blm_underSpan ((X Y V W class) (hV "xSet V") (hW "xSet W")) (str within " -> blm_under X Y (blm_span V W)")
			'(Lsyl blm_underAt (iand (La1i (blm_spanHas hV hW)) Lid)))
		(define (part-in or) (named `(Lsyl (bi2i (!! df_clel z)) (Lsyl (!! eximi z (iand anl (Lsyl blm_andAt (,or anr)))) (bi1i (!! df_clel z))))))
		(theorem F blm_inLeft ((S T A class)) "A e. S -> A e. blm_and S T" (part-in 'orld))
		(theorem F blm_inRight ((S T A class)) "A e. T -> A e. blm_and S T" (part-in 'orrd))
		(define (more in) (named `(!! eximi u (!! eximi v (iand (Lsyl ,in anl) anr)))))
		(theorem F pub blm_underLeft ((X Y S T class)) "blm_under X Y S -> blm_under X Y (blm_and S T)" (more 'blm_inLeft))
		(theorem F pub blm_underRight ((X Y S T class)) "blm_under X Y T -> blm_under X Y (blm_and S T)" (more 'blm_inRight))

		# --A set within another
		(theorem F pub blm_lessSpan ((X Y T class)) "blm_under X Y T -> blm_less (blm_span X Y) T"
			(named `(!! iald x (!! iald y (exp (mpbird ,(congr 'congr_blm_under (fst '(Lsyl blk_spanIs anr)) (snd '(Lsyl blk_spanIs anr)) '(La1i mEqId)) anl))))))
		(theorem F blm_lessAt1 ((S T class) (bound x y set)) #"blm_less S T /\ pr x y e. S -> blm_under x y T" (named '(imp (Lsyl (!! eal y) (!! eal x)))))
		(theorem F pub blm_lessAnd ((S R T class)) #"blm_less S T /\ blm_less R T -> blm_less (blm_and S R) T"
			(named '(!! iald x (!! iald y (exp (Lmpd (Lsyl blh_inBoth anr) (eord
				(exp (Lsyl (!! blm_lessAt1 x y) (iand (Lsyl anl anll) anr))) (exp (Lsyl (!! blm_lessAt1 x y) (iand (Lsyl anr anll) anr))))))))))
		# what is clear of T is clear of S
		(define (clear-less at order)
			(named `(!! iald x (!! iald y (exp (Lmpd (Lsyl (!! blm_lessAt1 x y) (iand ,(on 'anl 'anr) anr)) (!! opsElim u (!! opsElim v (exp
				(Lsyl ,order (iand (iand (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anr 'anr 'anl 'anr)) ,(on 'anr 'anr 'anl 'anl))
					(iand ,(on 'anr 'anr 'anr) (Lsyl (,at xSetS xSetS) (iand ,(on 'anl 'anl 'anl 'anr) anrl))))))))))))))
		(theorem F pub blm_clearLess ((B S T class)) #"(pNat B /\ blm_clear B T) /\ blm_less S T -> blm_clear B S" (clear-less 'blk_clearAt 'blk_less))
		(theorem F pub blm_freeLess ((B S T class)) #"(pNat B /\ blm_free B T) /\ blm_less S T -> blm_free B S" (clear-less 'blk_freeAt 'blk_lessOctet))
		(theorem F pub blm_sameLess ((S T M N class)) #"blm_less S T /\ blm_same S M N -> blm_same T M N"
			(named `(iand
				(!! iald b (!! iald x (exp (Lmpd (iand anrl (Lsyl blm_clearLess (iand anr anll))) (Lsyl (!! eal x) (Lsyl (!! eal b) ,(on 'anl 'anr 'anl)))))))
				(iand ,(on 'anr 'anr 'anl)
					(!! iald b (!! iald x (exp (Lmpd (iand anrl (Lsyl blm_freeLess (iand anr anll))) (Lsyl (!! eal x) (Lsyl (!! eal b) ,(on 'anl 'anr 'anr 'anr)))))))))))

		# --By the offsets from A
		(theorem F blm_addLe ((A C D class)) #"((pNat A /\ pNat C) /\ pNat D) /\ ~ paLT D C -> ~ paLT (pAdd A D) (pAdd A C)" (proof (by lia :cert ((0 1)))))
		(theorem F pub blm_underIn ((A C D V W class) (hC "pNat C") (hD "pNat D") (hV "pNat V") (hW "pNat W") (hL "~ paLT C V") (hR "~ paLT W D"))
			"pNat A -> blm_under (pAdd A C) (pAdd A D) (blm_span (pAdd A V) (pAdd A W))"
			(let ((nat (λ (h) `(sylc pAddNat Lid (La1i ,h)))) (less (λ (c d h) `(Lsyl blm_addLe (iand (iand (iand Lid (La1i ,c)) (La1i ,d)) (La1i ,h))))))
				`(Lsyl (blm_underSpan blm_addSet blm_addSet) (iand (iand (iand ,(nat 'hC) ,(nat 'hD)) (iand ,(nat 'hV) ,(nat 'hW))) (iand ,(less 'hV 'hC 'hL) ,(less 'hD 'hW 'hR))))))
		(theorem F blm_addWord ((A C D E class)) #"((pNat A /\ (pNat C /\ pNat D)) /\ pAdd C u8 = E) /\ ~ paLT D E -> ~ paLT (pAdd A D) (pAdd (pAdd A C) u8)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub blm_clearOver ((A C V W class) (hC "pNat C") (hW "pNat W") (hL "~ paLT C W")) "pNat A -> blm_clear (pAdd A C) (blm_span V (pAdd A W))"
			'(Lsyl blk_clear (orld (Lsyl blm_addLe (iand (iand (iand Lid (La1i hW)) (La1i hC)) (La1i hL))))))
		(theorem F pub blm_clearBelow ((A C E V W class) (hC "pNat C") (hV "pNat V") (hE "pAdd C u8 = E") (hL "~ paLT V E")) "pNat A -> blm_clear (pAdd A C) (blm_span (pAdd A V) W)"
			'(Lsyl blk_clear (orrd (Lsyl blm_addWord (iand (iand (iand Lid (La1i (iani hC hV))) (La1i hE)) (La1i hL))))))

		# --No octet of S is one of T
		(define apart #"((pNat X /\ pNat Y) /\ (pNat V /\ pNat W)) /\ (~ paLT V Y \/ ~ paLT X W)")
		(def F blm_far ((S T class) (dummy x y v w set)) wff
			#"A. x A. y A. v A. w (pr x y e. S /\ pr v w e. T -> ((pNat x /\ pNat y) /\ (pNat v /\ pNat w)) /\ (~ paLT v y \/ ~ paLT x w))")
		(theorem F blm_farAt1 ((S T class) (bound x y v w set))
			#"blm_far S T /\ (pr x y e. S /\ pr v w e. T) -> ((pNat x /\ pNat y) /\ (pNat v /\ pNat w)) /\ (~ paLT v y \/ ~ paLT x w)"
			(named '(imp (Lsyl (!! eal w) (Lsyl (!! eal v) (Lsyl (!! eal y) (!! eal x)))))))
		(theorem F pub blm_farSpan ((X Y V W class)) (str apart " -> blm_far (blm_span X Y) (blm_span V W)")
			(let* ((s '(Lsyl blk_spanIs anrl)) (t '(Lsyl blk_spanIs anrr)) (nat (λ (e) `(Lsyl bNatCong ,e))))
				(named `(!! iald x (!! iald y (!! iald v (!! iald w (exp (mpbird
					(aneqd (aneqd (aneqd ,(nat (fst s)) ,(nat (snd s))) (aneqd ,(nat (fst t)) ,(nat (snd t))))
						(oreqd (noteqd ,(congr 'congr_paLT (fst t) (snd s))) (noteqd ,(congr 'congr_paLT (fst s) (snd t))))) anl)))))))))
		(theorem F pub blm_farAnd ((S R T class)) #"blm_far S T /\ blm_far R T -> blm_far (blm_and S R) T"
			(named '(!! iald x (!! iald y (!! iald v (!! iald w (exp (Lmpd (Lsyl blh_inBoth anrl) (eord
				(exp (Lsyl (!! blm_farAt1 x y v w) (iand (Lsyl anl anll) (iand anr (Lsyl anr anlr))))) (exp (Lsyl (!! blm_farAt1 x y v w) (iand (Lsyl anr anll) (iand anr (Lsyl anr anlr))))))))))))))
		(theorem F pub blm_farBoth ((S T U class)) #"blm_far S T /\ blm_far S U -> blm_far S (blm_and T U)"
			(named '(!! iald x (!! iald y (!! iald v (!! iald w (exp (Lmpd (Lsyl blh_inBoth anrr) (eord
				(exp (Lsyl (!! blm_farAt1 x y v w) (iand (Lsyl anl anll) (iand (Lsyl anl anlr) anr)))) (exp (Lsyl (!! blm_farAt1 x y v w) (iand (Lsyl anr anll) (iand (Lsyl anl anlr) anr)))))))))))))
		(theorem F blm_farOver ((Q Y U class)) #"((pNat Q /\ pNat Y) /\ pNat U) /\ (~ paLT Q U /\ ~ paLT U Y) -> ~ paLT Q Y" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blm_farUnder ((Q X V class)) #"((pNat Q /\ pNat X) /\ pNat V) /\ (~ paLT V (pAdd Q u8) /\ ~ paLT X V) -> ~ paLT X (pAdd Q u8)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub blm_farClear ((S T Q class)) #"blm_far S T /\ (pNat Q /\ blm_under Q (pAdd Q u8) T) -> blm_clear Q S"
			(let* ((f '(Lsyl (!! blm_farAt1 x y u v) (iand (Lsyl anl anll) (iand anlr anrl)))) (nats (fst f)) (q (on 'anl 'anl 'anr 'anl)) (under (on 'anr 'anr 'anr)))
				(named `(!! iald x (!! iald y (exp (Lmpd ,(on 'anl 'anr 'anr) (!! opsElim u (!! opsElim v (exp (Lmpd ,(snd f) (eord
					(exp (orld (Lsyl blm_farOver (iand (iand (iand (Lsyl ,q anl) (Lsyl ,(pth nats 'anl 'anr) anl)) (Lsyl ,(pth nats 'anr 'anl) anl)) (iand (Lsyl ,(fst under) anl) anr)))))
					(exp (orrd (Lsyl blm_farUnder (iand (iand (iand (Lsyl ,q anl) (Lsyl ,(pth nats 'anl 'anl) anl)) (Lsyl ,(pth nats 'anr 'anr) anl)) (iand (Lsyl ,(snd under) anl) anr)))))))))))))))))
))
