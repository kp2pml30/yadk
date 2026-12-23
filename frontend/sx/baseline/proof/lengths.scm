# The length of a list of values, by the pushes of it, is the number of the slots that hold it
(define-library (frontend sx baseline proof lengths)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx text rules) intro)
		(only (frontend sx source tac) the all* tcong)
		(only (frontend sx source match) ind-by hyp-in)
		(frontend sx baseline proof tac)
		(frontend sx baseline proof slots)
		(prefix (only (frontend sx baseline proof slots) F) frontend/sx/baseline/proof/slots:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/lengths"))
		(import-unit F frontend/sx/baseline/proof/slots:F)
		(define V 'xSetS)
		(define (none n) `(La1i ,(num n)))
		(define (tuple . xs) (let ((r (reverse xs))) (fold (λ (t x) `(sylc sxd_prSet ,x ,t)) (car r) (cdr r))))

		# -- 1 list has 1 length

		(theorem F skd_pushNil ((n q r set)) #"skd_push n mz q r -> n = mz" (named (push-inv '(n 0 q . r) (λ (f) (f 'n)) (λ (f) (f 'clash)))))
		(theorem F skd_pushCons ((n v m q r set) (bound k set)) #"skd_push n (pr v m) q r -> E. k (n = ms k /\ skd_push k m (pr (skd_val v) q) r)"
			(named (push-inv '(n (v . m) q . r) (λ (f) (f 'clash))
				(λ (f) `(!! xPut k (! xSetS k1) ,(renamed `((k . anr) (m . (Lsyl ,(f 'm) anl)) (v . (Lsyl ,(f 'v) anl)) (q . (Lsyl ,(f 'q) anl)) (r . (Lsyl ,(f 'r) anl)))
					(λ (lf rl eq) `(iand (mEqTrd (Lsyl ,(f 'n) anl) ,(eq '(ms k))) ,(rl '(skd_push k m (pr (skd_val v) q) r) `(Lsyl ,derived anl))))))))))
		(def F local skd_long ((N L class) (dummy q r set)) wff #"E. q E. r skd_push N L q r")
		(define F (congr-lemmas F '((skd_long 2 #t))))
		(theorem F skdLongAt ((N L class) (bound q r set)) #"skd_long N L <-> E. q E. r skd_push N L q r" (named '(ibii Lid Lid)))
		(theorem F skdLongNil1 ((n set) (bound q r set)) #"skd_long n mz -> n = mz" (uses '(q r) '(bi1i (!! skdLongAt q r)) '(Lsyl skd_pushNil anr)))
		(theorem F skdLongNil ((n set)) #"skd_long n mz -> n = mz" (named 'skdLongNil1))
		(theorem F skdLongI1 ((N L Q class) (s set) (bound q r set) (hQ #"xSet Q")) #"skd_push N L Q s -> skd_long N L"
			`(Lsyl (bi2i (!! skdLongAt q r)) (!! xPut q hQ @ !! xPut r (! xSetS s) ,(renamed `((q . ,(at 2 1)) (r . ,(at 2 2))) (λ (lf rl eq) (rl '(skd_push N L q r) (up 2)))))))
		(theorem F skdLongI ((N L Q class) (s set) (hQ #"xSet Q")) #"skd_push N L Q s -> skd_long N L" (named '(skdLongI1 hQ)))
		(define base `(xSetP ,val-set ,V))
		(theorem F skdLongCons1 ((n v m set) (bound q r k set)) #"skd_long n (pr v m) -> E. k (n = ms k /\ skd_long k m)"
			(uses '(q r) '(bi1i (!! skdLongAt q r)) (map-ex '(k) '(Lsyl (!! skd_pushCons k) anr) `(iand ,(fst 'anr) (Lsyl (skdLongI ,base) ,(snd 'anr))))))
		(theorem F skdLongCons ((n v m set) (bound k set)) #"skd_long n (pr v m) -> E. k (n = ms k /\ skd_long k m)" (named '(!! skdLongCons1 q1 q2 k)))
		(theorem F skdSucEq ((A B class)) #"A = B -> ms A = ms B" (proof (by congr)))
		(def F local skdLenOk ((Y class) (dummy k l c m set)) wff #"A. k A. l A. c A. m (Y = pr k (pr l c) /\ skd_long m l -> k = m)")
		(theorem F skdLenOkC ((X Y class)) #"X = Y -> (skdLenOk X <-> skdLenOk Y)" (all* '(k l c m) '(imeq1d (aneq1d Teqeq1))))
		(theorem F skdLenGet ((C class) (k l m set) (hC #"xSet C")) #"skdLenOk (pr k (pr l C)) /\ skd_long m l -> k = m"
			(get2 `(k l ,(the 'c 'hC) m) '(pr q1 (pr q2 q3)) '(skd_long q4 q2) '(= q1 q4)))
		(theorem F skdLenStep ((bound x z j set) (i y set)) #"A. z (z es. i -> z ec. {x | skdLenOk x}) /\ iterEdge i y skd_pushRule -> skdLenOk y"
			(let ((given (snd (at 2 1))) (names (λ (n) (names-by (fst (at 2 1)) '(k l . c) (lref pushes n) '(k l)))))
				(step '(k l c m) push-at
					(list '(z1) (renamed (names 0) (λ (lf rl eq) (rl '(= k m) `(opsSym (Lsyl skdLongNil ,(lf '(skd_long m l) given)))))))
					(list '(k1 l1 v1 w1 z1) (renamed (names 1) (λ (lf rl eq)
						(rl '(= k m) (uses '(j) `(Lsyl (!! skdLongCons j) ,(lf '(skd_long m l) given))
							`(mEqTrd (Lsyl skdSucEq (Lsyl (skdLenGet (xSetP ,base ,V)) (iand (Lsyl ,(hyp-in 'skdLenOkC) (iand ,(pth (up 1) 'anl 'anl 'anl) ,(pth (up 1) 'anr 'anl))) ,(snd 'anr))))
								(opsSym ,(fst 'anr)))))))))))
		(theorem F skdLenOnly ((Q class) (k l r m set) (hQ #"xSet Q")) #"skd_push k l Q r /\ skd_long m l -> k = m"
			`(Lsyl (skdLenGet (xSetP hQ ,V)) (iand (Lsyl ,(ind-by 'skdLenOkC '(!! skdLenStep x z j)) anl) anr)))

		# -- The slots of a value hold a list of their number: it can be pushed on any stack

		(def F local skd_fits ((N L class) (dummy z r set)) wff #"A. z E. r skd_push N L z r")
		(def F local skd_filled ((P R L class) (dummy n set)) wff #"E. n ((pNat n /\ pAdd P n = R) /\ skd_fits n L)")
		(define F (congr-lemmas F '((skd_fits 2 #t) (skd_filled 3 #t))))
		(theorem F skdFitsAt ((N L class) (bound z r set)) #"skd_fits N L <-> A. z E. r skd_push N L z r" (named '(ibii Lid Lid)))
		(theorem F skdFilledAt ((P R L class) (bound n set)) #"skd_filled P R L <-> E. n ((pNat n /\ pAdd P n = R) /\ skd_fits n L)" (named '(ibii Lid Lid)))
		(theorem F skdFilledI ((P R L N class) (hn #"xSet N")) #"(pNat N /\ pAdd P N = R) /\ skd_fits N L -> skd_filled P R L"
			(named `(Lsyl (bi2i (!! skdFilledAt q1)) (!! xPut q1 hn ,(renamed '((q1 . anr)) (λ (lf rl eq) (rl '(and (and (pNat q1) (= (pAdd P q1) R)) (skd_fits q1 L)) 'anl)))))))
		(theorem F skdFitsZ ((N L Z class) (bound r set) (hz #"xSet Z")) #"skd_fits N L -> E. r skd_push N L Z r"
			(named `(!! opsUse q1 (La1i hz) ,(map-ex '(r) (all-of '(q1) '(Lsyl (bi1i (!! skdFitsAt q1 r)) anl)) (renamed '((q1 . anlr)) (λ (lf rl eq) (lf '(skd_push N L q1 r) 'anr)))))))
		(theorem F skd_pushI0 ((G wff) (Z class) (hz #"G -> xSet Z")) #"G -> skd_push mz mz Z Z"
			(intro 0 2 push-at '() (tuple (none 0) (none 0) 'hz 'hz) '((z1 hz)) (λ (is mem y g) (y (tcong '(0 0 z1 . z1) is)))))
		(theorem F skd_pushI ((G wff) (K L U Z W class) (hk #"G -> xSet K") (hl #"G -> xSet L") (hu #"G -> xSet U") (hz #"G -> xSet Z") (hw #"G -> xSet W")
				(h #"G -> skd_push K L (pr (skd_val U) Z) W"))
			#"G -> skd_push (ms K) (pr U L) Z W"
			(intro 1 2 push-at '(h) (tuple '(Lsyl skvSucSet hk) (tuple 'hu 'hl) 'hz 'hw) '((k1 hk) (l1 hl) (v1 hu) (w1 hw) (z1 hz))
				(λ (is mem y g)
					(let ((is* (λ (x) (if (eq? x 'mk) `(Lsyl skdSucEq ,(is 'k1)) (is x)))))
						`(iand ,(mem 1 `(opsSym ,(tcong '(k1 l1 ((1 . v1) . z1) . w1) is))) ,(y (tcong `(,(the 'mk 'smMsSet) (v1 . l1) z1 . w1) is*)))))))
		(theorem F skdFitsNil ((bound z r set)) #"skd_fits mz mz"
			`(ax_mp tru (Lsyl (bi2i (!! skdFitsAt z r)) (!! iald z @ !! xPut r (! xSetS z)
				,(renamed '((r . anr)) (λ (lf rl eq) (rl '(skd_push (mz) (mz) z r) '(skd_pushI0 (La1i xSetS)))))))))
		(theorem F skdFits0 () #"skd_fits mz mz" (named 'skdFitsNil))
		(theorem F skdFitsS1 ((N L U class) (bound z r set) (hn #"xSet N") (hl #"xSet L") (hu #"xSet U")) #"skd_fits N L -> skd_fits (ms N) (pr U L)"
			`(Lsyl (bi2i (!! skdFitsAt z r)) (!! iald z ,(map-ex '(r) `(!! skdFitsZ r (xSetP (xSetP ,(num 1) hu) ,V))
				`(skd_pushI (La1i hn) (La1i hl) (La1i hu) (La1i ,V) (La1i ,V) anr)))))
		(theorem F skdFitsS ((N L U class) (hn #"xSet N") (hl #"xSet L") (hu #"xSet U")) #"skd_fits N L -> skd_fits (ms N) (pr U L)"
			(named '(skdFitsS1 hn hl hu)))

		(define slot-names '(k s p r l))
		(def F local skd_upto ((H N class) (dummy k s p r l set)) wff #"A. k A. s A. p A. r A. l ((paLT k N /\ pNat p) /\ skt_slots H k s p r l -> skd_filled p r l)")
		(define F (congr-lemmas F '((skd_upto 2 #t))))
		(theorem F skdUptoAt ((H N class) (bound k s p r l set)) #"skd_upto H N <-> A. k A. s A. p A. r A. l ((paLT k N /\ pNat p) /\ skt_slots H k s p r l -> skd_filled p r l)"
			(named '(ibii Lid Lid)))
		(theorem F skdUptoE ((H N P class) (k s r l set) (hp #"xSet P")) #"skd_upto H N /\ ((paLT k N /\ pNat P) /\ skt_slots H k s P r l) -> skd_filled P r l"
			(named (with-sets (zip (λ (n p) (list n `(La1i ,p))) '(q1 q2 q3 q4 q5) `(,V ,V hp ,V ,V))
				(λ (d lf rl eq) (lf '(skd_filled q3 q4 q5) `(Lmpd ,(rl '(and (and (paLT q1 N) (pNat q3)) (skt_slots H q1 q2 q3 q4 q5)) (snd (up d)))
					,(all-of '(q1 q2 q3 q4 q5) `(Lsyl (bi1i (!! skdUptoAt q1 q2 q3 q4 q5)) ,(fst (up d))))))))))
		(theorem F skdSumShift ((P N R class)) #"(pNat P /\ pNat N) /\ pAdd (ms P) N = R -> pAdd P (ms N) = R" (proof (by lia :cert ((0 1)))))
		(theorem F skdSumZ ((N R class)) #"pNat N /\ pAdd mz N = R -> N = R" (proof (by lia :cert ((0 1)))))
		(define next '(ax_mp xSetS skvSucSet))
		(theorem F skdUptoStep ((H N class) (k s p r l set) (bound n m o t q u a b c set))
			#"(skd_upto H N /\ pNat N) /\ ((paLT k (ms N) /\ pNat p) /\ skt_slots H k s p r l) -> skd_filled p r l"
			(let ((inv `(Lsyl (!! skt_slotsE n m o t q u a b) ,(pth 'anr 'anr))) (np (λ (d) (pth (up d) 'anr 'anl 'anr))))
				(el2 (snd inv)
					`(exp ,(renamed `((l . ,(snd 'anr))) (λ (lf rl eq)
						(rl '(skd_filled p r l) `(Lsyl (skdFilledI ,(num 0)) (iand (iand (La1i pZeroNat) (mEqTrd (Dadd02 ,(np 1)) ,(fst 'anr))) (La1i skdFits0)))))))
					(case-ex '(n m o t q u a b)
						(let* ((under (pth 'anr 'anr 'anl 'anr))
									(lt `(Lsyl sktLt (iand (iand (Lsyl (sktSizeE ,next) ,under) (Lsyl anl (Lsyl ,inv anl))) (iand ,(pth 'anl 'anl 'anr) (iand ,(pth 'anr 'anl 'anl 'anr 'anr) ,(pth 'anl 'anr 'anl 'anl)))))))
							(uses '(c) `(Lsyl (bi1i (!! skdFilledAt c)) (Lsyl (skdUptoE ,next) (iand ,(pth 'anl 'anl 'anl) (iand (iand ,lt (Lsyl pSuccNat ,(np 1))) ,under))))
								(renamed `((l . ,(pth (up 1) 'anr 'anr 'anr))) (λ (lf rl eq)
									(rl '(skd_filled p r l) `(Lsyl (skdFilledI ,next) (iand
										(iand (Lsyl pSuccNat ,(pth 'anr 'anl 'anl)) (Lsyl skdSumShift (iand (iand ,(np 2) ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr))))
										(Lsyl (skdFitsS ,V ,V ,(pS V V)) ,(snd 'anr)))))))))))))
		(theorem F skd_uptoStep ((H N class) (k s p r l set)) #"(skd_upto H N /\ pNat N) /\ ((paLT k (ms N) /\ pNat p) /\ skt_slots H k s p r l) -> skd_filled p r l"
			(named 'skdUptoStep))
		(define (upto-by p) `(Lsyl (bi2i (!! skdUptoAt k s p r l)) ,(foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) slot-names)))
		(theorem F skdUptoAll ((H N class) (bound x y k s p r l set)) #"pNat N -> skd_upto H N"
			(let ((c '(Lsyl congr_skd_upto (iand (La1i mEqId) Lid))))
				`(ax_mp tru (!! interpIndD x y ,c ,c ,c ,c
					,(upto-by `(sylc absurd (Lsyl ordZeroLeast (Lsyl sktSize ,(snd 'anr))) ,(pth 'anr 'anl 'anl)))
					(exp ,(upto-by `(Lsyl skd_uptoStep (iand (iand ,(snd (up 1)) ,(pth 'anl 'anl 'anr)) anr))))))))
		(theorem F skdSlotsLen ((H class) (k s r l set) (bound n y set)) #"skt_slots H k s mz r l -> skd_len r l"
			(named (let ((nk '(Lsyl (sktSizeE ,(num 0)) Lid)))
				(uses '(n) `(Lsyl (bi1i (!! skdFilledAt n)) (Lsyl (skdUptoE ,(num 0)) (iand (Lsyl skdUptoAll (Lsyl pSuccNat (sktSizeE ,(num 0)))) (iand (iand (Lsyl sktSuc (sktSizeE ,(num 0))) (La1i pZeroNat)) Lid))))
					(map-ex '(y) `(Lsyl (!! skdFitsZ y ,(num 0)) ,(snd 'anr))
						(renamed `((r . (opsSym (Lsyl skdSumZ ,(fst (snd 'anl)))))) (λ (lf rl eq) (rl '(skd_push r l (mz) y) 'anr))))))))
		(theorem F skd_slotsLen ((H class) (k s r l set)) #"skt_slots H k s mz r l -> skd_len r l" (named 'skdSlotsLen))
		(theorem F skdLenAt ((K L class) (bound y set)) #"skd_len K L <-> E. y skd_push K L mz y" (named '(ibii Lid Lid)))
		(theorem F skdLenSame ((k r l set) (bound y z set)) #"skd_len k l /\ skd_len r l -> k = r"
			(uses '(y) '(Lsyl (bi1i (!! skdLenAt y)) anl) `(Lsyl (skdLenOnly ,(num 0)) (iand anr
				,(uses '(z) `(Lsyl (bi1i (!! skdLenAt z)) ,(snd (up 1))) `(Lsyl (skdLongI ,(num 0)) anr))))))
		(theorem F skd_lenSame ((k r l set)) #"skd_len k l /\ skd_len r l -> k = r" (named 'skdLenSame))
))
