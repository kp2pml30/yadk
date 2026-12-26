# A body of rank 0 in the records is a body of instructions that has code: the induction over the records
(define-library (backend baseline proof bodied)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx lib context) tr mp*)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) el-ex)
		(only (backend baseline proof made) ands priced use-at with)
		(backend object proof tac)
		(prefix (only (backend baseline proof says) F) backend/baseline/proof/says:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/bodied"))
		(import-unit F backend/baseline/proof/says:F)
		(define str string-append)
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define (sym p) `(opsSym ,p))
		(define (set-of lemma n) (fold (λ (p _) `(ax_mp ws_setSet ,p)) lemma (iota 0 1 n)))
		(define (down k p) (if (= k 0) p `(Lsyl ,p ,(up k))))
		(theorem F ble_putOn ((G wff) (A class) (bound x set) (P (wff x)) (s "G -> xSet A") (h #"G /\ x = A -> P")) "G -> E. x P" '(Lmpd s (!! eximd x (exp h))))

		# --What is told of a body: `Fs` has the pairs of a place in the records and the items from there on
		(def F ble_gathers ((O P Fs class) (dummy p t f e q m x r set)) wff
			(str #"A. p A. t A. f A. e A. q A. m A. x A. r ((((blv_record O (blv_at p t) f e (blv_at q m) /\ pNat p) /\ (ble_full O p e /\ (ble_low f /\ ble_says P f))) /\ (x = ble_list O p e /\ pr q r e. Fs)) -> "
				"pr p (pr (blt_with f e x) r) e. Fs)"))
		(define (done p r d x c t m) (str "((pr " p " " r #" e. Fs /\ sx_isBTerm " c #") /\ ble_codes Z Rr En " d " " r " " x " " c " " t " " m ")"))
		(define (inner q m d x) (str "((ble_agrees G " d #" /\ pr " q " " x " e. Fs) -> E. r E. c " (done "P" "r" d x "c" "T" m) ")"))
		(define (behind q m) (str #"((V = blv_at " q " " m #" /\ (pNat " q #" /\ pNat " m #")) /\ A. d A. x " (inner q m "d" "x") ")"))
		(def F ble_behind ((Z Rr En Fs G V P T class) (dummy q m d x r c set)) wff (str "E. q E. m " (behind "q" "m")))
		(theorem F ble_behindAtC ((Z Rr En Fs G V P T class) (q m a b set) (bound d x r c set)) (str #"a = q /\ b = m -> (" (behind "a" "b") " <-> " (behind "q" "m") ")") (proof (by congr)))
		(theorem F ble_behindIs ((Z Rr En Fs G V P T class) (q m set) (bound a b d x r c set)) (str (behind "q" "m") " -> ble_behind Z Rr En Fs G V P T")
			`(!! xPut a xSetS (!! xPut b xSetS (mpbird (Lsyl (!! ble_behindAtC d x r c) (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(define (behind-by names p) `(Lsyl (!! ble_behindIs a1 b1 ,@names r9 c9) ,p))
		(define (starts u p t) (str "(" u " = blv_at " p " " t #" /\ (pNat " p #" /\ pNat " t "))"))
		(def F ble_bodied ((Z Rr En Fs U G V class) (dummy p t set)) wff (str "A. p A. t (" (starts "U" "p" "t") " -> ble_behind Z Rr En Fs G V p t)"))

		(theorem F ble_bodiedAt ((Z Rr En Fs U G V class) (bound p t set)) (str #"ble_bodied Z Rr En Fs U G V /\ " (starts "U" "p" "t") " -> ble_behind Z Rr En Fs G V p t")
			'(Lmpd anr (Lsyl (!! eal t) (Lsyl (!! eal p) anl))))
		(theorem F ble_innerC ((Z Rr En Fs G P T D class) (q m d y x set) (bound r c set)) (str #"d = D /\ y = x -> (" (inner "q" "m" "d" "y") " <-> " (inner "q" "m" "D" "x") ")") (proof (by congr)))
		(theorem F ble_behindOpen ((Z Rr En Fs G P T D class) (q m x set) (bound d y r c set) (hD "xSet D"))
			(str "A. d A. y " (inner "q" "m" "d" "y") #" /\ (ble_agrees G D /\ pr q x e. Fs) -> E. r E. c " (done "P" "r" "D" "x" "c" "T" "m"))
			(named `(Lmpd anr ,(use-at 'd 'hD 'anl `(mpbid (Lsyl (!! ble_innerC r c) (iand anr ,same)) ,(use-at 'y 'xSetS 'anl `(mpbid (Lsyl (!! ble_innerC r c) (iand ,same anr)) anl)))))))
		(theorem F ble_doneC ((Z Rr En Fs D P T R C class) (m x r c set)) (str #"r = R /\ c = C -> (" (done "P" "r" "D" "x" "c" "T" "m") " <-> " (done "P" "R" "D" "x" "C" "T" "m") ")") (proof (by congr)))
		(theorem F ble_doneIs ((Z Rr En Fs D P T R C class) (m x set) (bound r c set) (hR "xSet R") (hC "xSet C")) (str (done "P" "R" "D" "x" "C" "T" "m") " -> E. r E. c " (done "P" "r" "D" "x" "c" "T" "m"))
			(named '(!! xPut r hR (!! xPut c hC (mpbird (Lsyl ble_doneC (iand (Lsyl anr anl) anr)) (Lsyl anl anl))))))
		(theorem F ble_behindUse ((Z Rr En Fs G P T D class) (q m x set) (bound d y a b r c set) (hD "xSet D"))
			(str "A. d A. y " (str "((ble_agrees G d /\\ pr q y e. Fs) -> E. a E. b " (done "P" "a" "d" "y" "b" "T" "m") ")") #" /\ (ble_agrees G D /\ pr q x e. Fs) -> E. r E. c " (done "P" "r" "D" "x" "c" "T" "m"))
			'(Lsyl (!! eex a (!! eex b (!! ble_doneIs r c xSetS xSetS))) (!! ble_behindOpen d y a b hD)))
		(define gather-row #"((((blv_record O (blv_at p t) f e (blv_at q m) /\ pNat p) /\ (ble_full O p e /\ (ble_low f /\ ble_says P f))) /\ (x = ble_list O p e /\ pr q r e. Fs)) -> pr p (pr (blt_with f e x) r) e. Fs)")
		(theorem F ble_gather ((O P Fs class) (bound p t f e q m x r set)) (str #"ble_gathers O P Fs -> " gather-row)
			(foldr (λ (x p) `(Lsyl (!! eal ,x) ,p)) 'Lid '(r x m q e f t p)))
		(theorem F ble_bareGatherC ((O P Fs class) (p t f e q m x r set)) (str #"e = mz /\ x = mz -> (" gather-row #" <-> (((blv_record O (blv_at p t) f mz (blv_at q m) /\ pNat p) /\ (ble_full O p mz /\ (ble_low f /\ ble_says P f))) /\ (mz = ble_list O p mz /\ pr q r e. Fs)"
				" -> pr p (pr (blt_with f mz mz) r) e. Fs))") (proof (by congr)))
		(theorem F ble_gatherBare ((O P Fs class) (bound p t f q m r set))
			#"(ble_gathers O P Fs /\ ((blv_record O (blv_at p t) f mz (blv_at q m) /\ pNat p) /\ (ble_low f /\ ble_says P f))) /\ pr q r e. Fs -> pr p (pr (blt_with f mz mz) r) e. Fs"
			(named `(Lmpd (iand (iand ,(from 0 'anl 'anr 'anl) (iand (La1i ble_fullNone) ,(from 0 'anl 'anr 'anr))) (iand (La1i (ax_mp (ax_mp tru ble_listNone) Teqcom)) anr))
				(!! opsUse e (La1i ,(num 0)) (!! opsUse x (La1i ,(num 0)) (mpbid (Lsyl ble_bareGatherC (iand ,(at 2 1) anr)) (Lsyl (!! ble_gather p t f e q m x r) ,(from 2 'anl 'anl))))))))

		# --1 record: where the next one is
		(theorem F ble_atC ((O U W R E V class)) "U = W -> (blv_record O U R E V <-> blv_record O W R E V)" (proof (by congr)))
		(theorem F ble_toC ((O U R E V W class)) "V = W -> (blv_record O U R E V <-> blv_record O U R E W)" (proof (by congr)))
		(theorem F ble_cursorC ((P Q T S class)) #"P = Q /\ T = S -> blv_at P T = blv_at Q S" (proof (by congr)))
		(theorem F ble_afterNone ((p t set)) #"pNat p /\ pNat t -> pAdd (pAdd p u40) (pMul u8 mz) = pAdd p u40 /\ pAdd t (ms mz) = ms t" (proof (by lia)))
		(define one-record (λ (w) (str "(((" w #" = blv_at q s /\ (pNat q /\ pNat s)) /\ s = ms t) /\ blv_record O (blv_at p t) R mz (blv_at q s))")))
		(theorem F ble_oneRecord ((O R class) (u w p t set) (bound q s set)) (str "blv_record O u R mz w /\\ " (starts "u" "p" "t") " -> E. q E. s " (one-record "w"))
			(let* ((rec `(mpbid (Lsyl ble_atC ,(from 0 'anr 'anl)) anl)) (nat-q `(sylc pAddNat ,(from 0 'anr 'anr 'anl) (La1i ,(bkM-nat 64)))) (nat-s `(Lsyl pSuccNat ,(from 0 'anr 'anr 'anr))))
				(named `(!! ble_putOn q (Lsyl ble_natSet ,nat-q) (!! ble_putOn s ,(down 1 `(Lsyl ble_natSet ,nat-s))
					(Lmpd ,(tr `(Lsyl anl (Lsyl ble_recordAt ,(down 2 rec))) `(Lsyl ble_cursorC (Lsyl ble_afterNone ,(from 2 'anr 'anr))) (sym `(Lsyl ble_cursorC (iand ,(at 2 1) ,(at 2 2)))))
						(exp (iand (iand (iand anr (iand (mpbird (Lsyl blq_natC ,(from 1 'anl 'anr)) ,(down 3 nat-q)) (mpbird (Lsyl blq_natC ,(from 1 'anr)) ,(down 3 nat-s)))) ,(from 1 'anr))
							(mpbid (Lsyl ble_toC anr) ,(down 3 rec))))))))))
		(define at-cursor #"(v = blv_at q m /\ (pNat q /\ pNat m))")
		(theorem F ble_cursorNat ((p t E class)) #"(pNat p /\ pNat t) /\ pNat E -> pNat (pAdd (pAdd p u40) (pMul u8 E)) /\ pNat (pAdd t (ms E))" (proof (by lia)))
		(theorem F ble_cursorOf ((O R E class) (u v p t set) (bound q m set)) (str #"blv_record O u R E v /\ " (starts "u" "p" "t") " -> E. q E. m " at-cursor)
			(let* ((rec `(mpbid (Lsyl ble_atC ,(from 0 'anr 'anl)) anl)) (nats `(Lsyl ble_cursorNat (iand ,(from 0 'anr 'anr) (Lsyl anr (Lsyl ble_recordFields ,rec))))))
				(named `(!! ble_putOn q (Lsyl ble_natSet ,(fst nats)) (!! ble_putOn m ,(down 1 `(Lsyl ble_natSet ,(snd nats))) (iand
					,(tr `(Lsyl anl (Lsyl ble_recordAt ,(down 2 rec))) (sym `(Lsyl ble_cursorC (iand ,(at 2 1) ,(at 2 2)))))
					(iand (mpbird (Lsyl blq_natC ,(at 2 1)) ,(down 2 (fst nats))) (mpbird (Lsyl blq_natC ,(at 2 2)) ,(down 2 (snd nats))))))))))
		(theorem F ble_cursorInj ((Q M class) (v q m set)) #"(v = blv_at q m /\ v = blv_at Q M) /\ (pNat Q /\ pNat M) -> m = M"
			(named `(!! opsUse a (Lsyl ble_natSet ,(from 0 'anr 'anl)) (!! opsUse b (Lsyl ble_natSet ,(from 1 'anr 'anr))
				,(tr `(Lsyl anr (xInjD xSetS xSetS xSetS xSetS ,(tr (sym (from 2 'anl 'anl)) (from 2 'anl 'anr) (sym `(Lsyl ble_cursorC (iand ,(at 2 1) ,(at 2 2))))))) 'anr)))))

		# --The types and the widths behind a value
		(theorem F ble_wideAt ((T W class) (bound m set)) #"ble_wide T W /\ T = yb_bv m -> W = m /\ blv_width m" '(Lmpd anr (Lsyl (!! eal m) anl)))
		(theorem F ble_notC ((X class) (a x set)) "X = x -> (~ a = X <-> ~ a = x)" (proof (by congr)))
		(theorem F ble_isNameC ((a x set)) "a = x -> (blv_isName a <-> blv_isName x)" (proof (by congr)))
		(theorem F ble_agreesSet ((G D X class) (x t w set) (bound a m u set)) #"((ble_agrees G D /\ blv_isName x) /\ X = x) /\ ble_wide t w -> ble_agrees (yb_set G x t) (yb_set D X w)"
			(let ((agrees (from 2 'anl 'anl 'anl)) (name-is (from 2 'anl 'anr)) (cases (λ (v) `(Lsyl (bi1i (smSetAt xSetS ,v)) anr))) (put '(bi2i (smSetAt xSetS xSetS))) (bv `(xSetP ,(num 0) xSetS)))
				`(iand
					(!! iald a (!! iald m (exp (Lmpd ,(cases bv) (eord
						(exp ,(let ((wide `(Lsyl ble_wideAt (iand ,(from 2 'anr) ,(sym (snd 'anr))))))
							`(iand (Lsyl ,put (orld (iand ,(tr (fst 'anr) (sym name-is)) ,(sym (fst wide))))) ,(snd wide))))
						(exp ,(let ((known `(Lsyl ble_agreesAt (iand ,agrees ,(snd 'anr)))))
							`(iand (Lsyl ,put (orrd (iand (mpbird (Lsyl ble_notC ,name-is) ,(fst 'anr)) ,(fst known)))) ,(snd known)))))))))
					(!! iald a (!! iald u (exp (Lmpd ,(cases 'xSetS) (eord
						(exp (mpbird (Lsyl ble_isNameC ,(fst 'anr)) ,(from 2 'anl 'anl 'anr)))
						(exp (Lsyl (ble_agreesName xSetS) (iand ,agrees ,(snd 'anr))))))))))))

		# --A value and an op without one
		(define bodied "ble_bodied Z Rr En Fs ")
		(define given #"(ble_gathers O P Fs /\ pNat Z)")
		(define item-set (pS (pS 'xSetS (num 0) (num 0)) 'xSetS))
		(theorem F ble_bareItemC ((Z Rr En T M C class) (d f e x r z set)) #"e = mz /\ x = mz -> (ble_codes Z Rr En d (pr (blt_with f e x) r) z C T M <-> ble_codes Z Rr En d (pr (blt_with f mz mz) r) z C T M)" (proof (by congr)))
		(define (bare lemma) `(!! opsUse e (La1i ,(num 0)) (!! opsUse x (La1i ,(num 0)) (mpbid (Lsyl ble_bareItemC (iand ,(at 2 1) anr)) (Lsyl ,lemma ,(up 2))))))
		(theorem F ble_letBare ((Z Rr En T M class) (bound d f r z c n o w set))
			(flat #"(ble_codes Z Rr En (yb_set d (natv n) w) r z c (ms T) M /\ pNat T) /\ ((((sx_isBOp o /\ ble_small o) /\ sx_isNat n) /\ sx_isBTerm c) /\ (blt_let d f n o w /\ ble_tested o w)) ->
				ble_codes Z Rr En d (pr (blt_with f mz mz) r) z (sx_bLet n o c) T M") (named (bare '(!! ble_codesLet d f e x r z c n o w))))
		(theorem F ble_doBare ((Z Rr En T M class) (bound d f r y t o set))
			#"(ble_codes Z Rr En d r y t (ms T) M /\ (pNat T /\ (sx_isBOp o /\ ble_small o))) /\ blt_do f o -> ble_codes Z Rr En d (pr (blt_with f mz mz) r) y (sx_bDo o t) T M"
			(named (bare '(!! ble_codesDo d f e x r y t o))))
		(theorem F ble_countsC ((Z Rr En D R X C S T M class)) "S = T -> (ble_codes Z Rr En D R X C S M <-> ble_codes Z Rr En D R X C T M)" (proof (by congr)))
		# the context is ((its facts /\ its record) /\ what is behind it) /\ `given`; then 1 the cursor p t1, 3 the next one z1 s1, 5 the last one q m, 6 the widths d and the items y
		(define (before k)
			`(!! iald p (!! ialda t1 ,(with 'z1 `(Lsyl ble_oneRecord (iand ,(from 1 'anl 'anl 'anr) anr)) (with 's1 'anr
				(with 'q `(Lsyl (!! ble_bodiedAt z1 s1) (iand ,(from 3 'anl 'anr) ,(from 0 'anr 'anl 'anl))) (with 'm 'anr
					(behind-by '(d y) `(iand ,(from 0 'anr 'anl) (!! iald d (!! ialda y ,k)))))))))))
		(define (fact k . path) (apply from (append (list (+ k 6) 'anl 'anl 'anl) path)))
		(define (record-of k) (from (+ k 3) 'anr 'anr))
		(define (place-of k) (from (+ k 5) 'anr 'anr 'anl))
		(define (count-of k) (from (+ k 5) 'anr 'anr 'anr))
		(define (gathered k low mem) `(Lsyl ble_gatherBare (iand (iand ,(from (+ k 6) 'anr 'anl) (iand (iand ,(record-of k) ,(place-of k)) ,low)) ,mem)))
		(define (counted k p) `(mpbid (Lsyl ble_countsC ,(from (+ k 3) 'anr 'anl 'anr)) ,p))
		(define (agrees k) (from k 'anr 'anl))
		(theorem F ble_letBody ((O P Z Rr En Fs class) (bound u g x f v w r t set))
			(str #"(((blv_isName x /\ blv_op P mz g x f r t) /\ blv_record O u r mz w) /\ " bodied #"w (yb_set g x t) v) /\ " given " -> " bodied "u g v")
			(let* ((op (from 2 'anr 'anr)) (value (fst op)) (item (snd op)))
				(named (before
					(with 'n `(Lsyl ble_opMeant (iand (iand (iand ,(agrees 0) ,(fact 0 'anl)) (Lsyl anl (Lsyl ble_recordFields ,(record-of 0)))) ,(fact 0 'anr))) (with 'o 'anr (with 'w1 'anr
						(with 'r1 `(Lsyl (ble_behindUse (abp_setSet xSetS (xSetP sxd_natvSet xSetS))) (iand ,(from 4 'anr 'anr)
								(iand (Lsyl ble_agreesSet (iand (iand (iand ,(agrees 3) ,(fact 3 'anl)) ,(pth 'anr 'anr 'anl 'anl 'anr)) ,(pth 'anr 'anr 'anr 'anl 'anr))) ,(from 3 'anr 'anr))))
							(with 'c1 'anr
								`(Lsyl (ble_doneIs ,item-set ,(set-of 'sx_bLet_set 3)) (iand
									(iand ,(gathered 5 `(iand ,(pth item 'anr 'anl) (Lsyl ble_opSays ,(fact 5 'anr))) (pth 'anr 'anl 'anl)) ,(mp* 'sx_isBTerm_bLet (pth value 'anl 'anl) (pth value 'anr) (pth 'anr 'anl 'anr)))
									(Lsyl ble_letBare (iand (iand ,(counted 5 '(Lsyl anr anr)) ,(count-of 5))
										(iand (iand (iand (iand ,(pth value 'anr) ,(pth item 'anr 'anr 'anl)) ,(pth value 'anl 'anl)) ,(pth 'anr 'anl 'anr)) (iand ,(pth item 'anl 'anl) ,(pth item 'anr 'anr 'anr))))))))))))))))
		(theorem F ble_doBody ((O P Z Rr En Fs class) (bound u g f v w r set))
			(str #"((blv_do mz g f r /\ blv_record O u r mz w) /\ " bodied #"w g v) /\ " given " -> " bodied "u g v")
			(let ((op (from 2 'anr 'anr)))
				(named (before
					(with 'o `(Lsyl ble_doMeant (iand ,(agrees 0) ,(fact 0)))
						(with 'r1 `(Lsyl (ble_behindUse xSetS) (iand ,(from 2 'anr 'anr) ,(from 1 'anr)))
							(with 'c1 'anr
								`(Lsyl (ble_doneIs ,item-set ,(set-of 'sx_bDo_set 2)) (iand
									(iand ,(gathered 3 `(iand ,(pth op 'anr 'anr 'anl) (Lsyl ble_doSays ,(fact 3))) (pth 'anr 'anl 'anl)) ,(mp* 'sx_isBTerm_bDo (fst op) (pth 'anr 'anl 'anr)))
									(Lsyl ble_doBare (iand (iand ,(counted 3 '(Lsyl anr anr)) (iand ,(count-of 3) (iand ,(fst op) ,(pth op 'anr 'anr 'anr)))) ,(pth op 'anr 'anl))))))))))))

		# --A branch: its record, then the 2 arms
		(define branch-record "(blv_put (pAdd mz (Tb1 (Tb1 u4))) mz mz x mz mz mz)")
		(define (branch-put p) `(Lsyl (Lsyl ble_putBare (iand Lid (La1i ,(bkM-nat 19)))) ,p))
		(theorem F ble_branchPutC ((n a c d v set) (N class)) #"n = mz /\ (a = mz /\ (c = mz /\ (d = mz /\ v = mz))) -> blt_put blc_op_branch n a N c d v = blt_put blc_op_branch mz mz N mz mz mz" (proof (by congr)))
		(theorem F ble_branchHasC ((M N class)) "M = N -> blt_put blc_op_branch mz mz M mz mz mz = blt_put blc_op_branch mz mz N mz mz mz" (proof (by congr)))
		(theorem F ble_branchIs ((f x n set)) (str "f = " branch-record #" /\ (blt_isName n /\ natv n = x) -> blt_branch f n")
			(named `(iand ,(from 0 'anr 'anl) ,(foldr (λ (x p) `(!! xPut ,x ,(num 0) ,p))
				(tr (branch-put (from 5 'anl)) `(Lsyl ble_branchHasC ,(sym (from 5 'anr 'anr))) (sym `(Lsyl ble_branchPutC ,(ands (map (λ (k) (at 5 k)) (iota 1 1 6))))))
				'(n1 a1 c1 d1 v1)))))
		(theorem F ble_branchBody ((O P Z Rr En Fs class) (bound u g x f v w t set))
			(str #"((pr x (yb_bv u1) e. g /\ (f = " branch-record #" /\ blv_record O u f mz w)) /\ (" bodied #"w g t /\ " bodied #"t g v)) /\ " given " -> " bodied "u g v")
			(let* ((name (from 4 'anr)) (second (from 2 'anr)) (first 'anr)
					(low `(iand (Lsyl (ble_lowPut ,(num 19) ,(num 0) ,(num 0) xSetS ,(num 0) ,(num 0) ,(num 0) ,(priced 19)) ,(branch-put (from 13 'anl 'anl 'anr 'anl)))
						(Lsyl ble_branchSays ,(from 13 'anl 'anl 'anr 'anl)))))
				(named `(!! iald p (!! ialda t1 ,(with 'z1 `(Lsyl ble_oneRecord (iand ,(from 1 'anl 'anl 'anr 'anr) anr)) (with 's1 'anr
					(with 'z2 `(Lsyl (!! ble_bodiedAt z1 s1) (iand ,(from 3 'anl 'anr 'anl) ,(from 0 'anr 'anl 'anl))) (with 'm2 'anr
						(with 'q `(Lsyl (!! ble_bodiedAt z2 m2) (iand ,(from 5 'anl 'anr 'anr) ,(from 0 'anr 'anl))) (with 'm 'anr
							(behind-by '(d y) `(iand ,(from 0 'anr 'anl) (!! iald d (!! ialda y
								,(with 'n `(Lsyl ble_nameOf (Lsyl (ble_agreesName ,(pS (num 0) (num 1))) (iand ,(agrees 0) ,(from 8 'anl 'anl 'anl))))
									(with 'r2 `(Lsyl (ble_behindUse xSetS) (iand ,(from 2 'anr 'anr) ,(from 1 'anr))) (with 'c2 'anr
										(with 'r1 `(Lsyl (ble_behindUse xSetS) (iand ,(from 6 'anr 'anr) (iand ,(agrees 3) ,(from 0 'anr 'anl 'anl)))) (with 'c1 'anr
											`(Lsyl (ble_doneIs ,item-set ,(set-of 'sx_bBranch_set 3)) (iand
												(iand (Lsyl ble_gatherBare (iand (iand ,(from 13 'anr 'anl) (iand (iand ,(from 10 'anr 'anr) ,(from 12 'anr 'anr 'anl)) ,low)) ,(pth first 'anl 'anl)))
													,(mp* 'sx_isBTerm_bBranch (pth name 'anl 'anl) (pth first 'anl 'anr) (pth second 'anl 'anr)))
												(Lsyl (!! ble_codesBranch d f r1 r2 y c1 c2 n m2) (iand
													(iand (iand (Lsyl anl (mpbid (Lsyl ble_countsC ,(from 10 'anr 'anl 'anr)) ,(pth first 'anr))) ,(pth second 'anr 'anl)) ,(from 12 'anr 'anr 'anr))
													(iand (Lsyl ble_branchIs (iand ,(from 13 'anl 'anl 'anr 'anl) ,name)) ,(pth name 'anl 'anl))))))))))))))))))))))))))

		# --The end
		(theorem F ble_recC ((O U R E V class) (r e set)) #"r = R /\ e = E -> (blv_record O U r e V <-> blv_record O U R E V)" (proof (by congr)))
		(theorem F ble_recPutC ((O U R E V class) (r set)) "r = R -> (blv_record O U r E V <-> blv_record O U R E V)" (proof (by congr)))
		(define (end-put k) (pS `(ble_addZero ,(bkM-nat k)) (num 0) (num 0) 'xSetS (num 0) (num 0) (num 0)))
		(theorem F ble_endCursor ((O P U G K V class) (bound r e set)) "blv_end O P U mz G K V -> E. r E. e blv_record O U r e V"
			(let ((case (λ (names k e-set rec) (el-ex names `(!! xPut r ,(end-put k) (!! xPut e ,e-set (mpbird (Lsyl ble_recC (iand ,(at 2 1) anr)) ,(apply from (cons 2 rec)))))))))
				(named `(eori (eori (eori ,(case '(a1 b1 e1) 20 'xSetS '(anr anl)) ,(case '(a1 c1 s1 e1) 21 'xSetS '(anr anl))) ,(case '(c1) 22 (num 0) '(anr anr)))
					(sylc absurd (La1i ,(ne 0 37)) anl)))))
		(theorem F ble_endAtC ((O P U W G K V class)) "U = W -> (blv_end O P U mz G K V <-> blv_end O P W mz G K V)" (proof (by congr)))
		(theorem F ble_lastC ((Z Rr En D R X C T M N class)) "M = N -> (ble_codes Z Rr En D R X C T M <-> ble_codes Z Rr En D R X C T N)" (proof (by congr)))
		(theorem F ble_lastListC ((L class) (f e c l k set)) "l = k -> ((l = L -> blt_end f e l c) <-> (k = L -> blt_end f e k c))" (proof (by congr)))
		(theorem F ble_lastList ((L class) (f e c k set) (bound l set)) #"A. l (l = L -> blt_end f e l c) /\ k = L -> blt_end f e k c"
			`(Lmpd anr ,(use-at 'l 'xSetS 'anl '(mpbid (Lsyl ble_lastListC anr) anl))))
		(theorem F ble_endBody ((O P Z Rr En Fs K class) (bound u g v set)) (str #"blv_end O P u mz g K v /\ " given " -> " bodied "u g v")
			(let* ((end (from 1 'anr)) (rec (fst end)) (of (snd end)) (record (fst rec)) (nat-e (λ (k) (down k `(Lsyl anr (Lsyl ble_recordFields ,(pth 'anr 'anl 'anl)))))) (start (from 9 'anr 'anr)))
				(named `(!! iald p (!! ialda t1 ,(with 'r0 `(Lsyl ble_endCursor ,(from 1 'anl)) (with 'e0 'anr
					(with 'q `(Lsyl ble_cursorOf (iand anr ,(from 2 'anr))) (with 'm 'anr (behind-by '(d y) `(iand anr (!! iald d (!! ialda y
						,(with 'f `(Lsyl ble_endMeant (iand ,(agrees 0) (mpbid (Lsyl ble_endAtC ,(from 5 'anr 'anl)) ,(from 6 'anl)))) (with 'e 'anr (with 'c 'anr
							(with 'l1 `(Lsyl ble_listSet (iand ,(nat-e 0) ,(pth 'anr 'anl 'anr 'anl)))
								`(Lsyl (ble_doneIs (xSetP (xSetP xSetS (xSetP xSetS xSetS)) xSetS) xSetS) (iand
									(iand (Lmpd (iand (iand (iand (mpbid (Lsyl ble_toC ,(from 5 'anr 'anl)) ,record) ,(fst start)) (iand ,(pth rec 'anr 'anl) (iand ,(pth rec 'anr 'anr)
												(Lsyl ble_endSays (iand ,record (mpbid (Lsyl ble_endAtC ,(from 9 'anr 'anl)) ,(from 10 'anl))))))) (iand anr ,(from 4 'anr 'anr)))
											(Lsyl (!! ble_gather p t1 f e q m l1 y) ,(from 10 'anr 'anl)))
										,(pth of 'anl 'anl 'anl))
									(mpbird (Lsyl ble_lastC (Lsyl ble_cursorInj (iand (iand ,(from 5 'anr 'anl) (Lsyl anl (Lsyl ble_recordAt ,record))) (Lsyl ble_cursorNat (iand ,start ,(nat-e 1))))))
										(Lsyl (!! ble_codesEnd d f e l1 y c) (iand ,(fst of) (iand (Lsyl ble_lastList (iand ,(snd of) anr)) (iand (iand ,(snd start) ,(nat-e 1)) ,(from 10 'anr 'anr)))))))))))))))))))))))))

		# --All bodies: a member of the relation is fine if what it needs is
		(define (fine-row y) (str given " -> A. u A. g A. k A. v (" y " = blv_isBody u g k v -> " bodied "u g v)"))
		(def F local ble_fine ((O P Z Rr En Fs class) (dummy y u g k v set)) class (str "{y | " (fine-row "y") "}"))
		(theorem F ble_fineC ((O P Z Rr En Fs X class) (y set) (bound u g k v set)) (str "y = X -> ((" (fine-row "y") ") <-> (" (fine-row "X") "))") (proof (by congr)))
		(theorem F ble_isBodyC ((U G K V u g k v class)) #"(u = U /\ g = G) /\ (k = K /\ v = V) -> blv_isBody U G K V = blv_isBody u g k v" (proof (by congr)))
		(theorem F ble_bodiedC ((Z Rr En Fs U G V u g v class)) (str #"u = U /\ (g = G /\ v = V) -> (" bodied "u g v <-> " bodied "U G V)") (proof (by congr)))
		(define body-set '(xSetP (xSetP hU hG) (xSetP hK hV)))
		(theorem F ble_fineIn ((O P Z Rr En Fs X class) (bound u g k v set)) (str "X e. ble_fine O P Z Rr En Fs -> " (fine-row "X")) (named '(!! sx_abE y z (!! ble_fineC u g k v))))
		(theorem F ble_fineE ((O P Z Rr En Fs U G K V class) (hU "xSet U") (hG "xSet G") (hK "xSet K") (hV "xSet V")) (str "blv_isBody U G K V e. ble_fine O P Z Rr En Fs -> " given " -> " bodied "U G V")
			(named `(exp (!! opsUse u (La1i hU) (!! opsUse g (La1i hG) (!! opsUse k (La1i hK) (!! opsUse v (La1i hV)
				(mpbid (Lsyl ble_bodiedC (iand ,(at 4 1) (iand ,(at 4 2) ,(at 4 4)))) (Lmpd (Lsyl ble_isBodyC (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4))))
					(Lsyl (!! eal v) (Lsyl (!! eal k) (Lsyl (!! eal g) (Lsyl (!! eal u) (Lmpd ,(from 4 'anr) (Lsyl ble_fineIn ,(from 4 'anl))))))))))))))))
		(theorem F ble_fineMade ((O P Z Rr En Fs U G K V class) (y set) (hU "xSet U") (hG "xSet G") (hK "xSet K") (hV "xSet V"))
			(str "(" given " -> " bodied #"U G V) /\ y = blv_isBody U G K V -> y ec. ble_fine O P Z Rr En Fs")
			(let ((halves `(xInjD (xSetP hU hG) (xSetP hK hV) (xSetP xSetS xSetS) (xSetP xSetS xSetS) anr)))
				(named `(sylc sx_elEq anr (sylc (!! sx_abI y1 z1 (!! ble_fineC u g k v)) (La1i ,body-set)
					(exp (!! iald u (!! iald g (!! iald k (!! iald v (exp (mpbid (Lsyl ble_bodiedC
						(iand (Lsyl anl (xInjD hU hG xSetS xSetS (Lsyl anl ,halves))) (iand (Lsyl anr (xInjD hU hG xSetS xSetS (Lsyl anl ,halves))) (Lsyl anr (xInjD hK hV xSetS xSetS (Lsyl anr ,halves))))))
						(Lmpd ,(from 1 'anr) ,(from 2 'anl))))))))))))))
		(theorem F ble_inFine ((T P class) (i set) (bound z set)) #"A. z (z es. i -> z ec. P) /\ T e. i -> T e. P"
			(named `(!! opsUse t (Lsyl (bi1i (!! df_clel t)) anr)
				(sylc xElL ,(from 0 'anr 'anl) (Lsyl sx_elOf (sylc (!! sx_hypAt z) ,(from 0 'anl 'anl) (Lsyl (bi1i mMember) ,(from 0 'anr 'anr))))))))
		(define s 'xSetS)
		(define (member g-set p) `(Lmpd anr (Lsyl (ble_fineE ,s ,g-set ,s ,s) (Lsyl (!! ble_inFine o1) (iand ,(from 1 'anr) ,p)))))
		(define (row names k-set y p) (el-ex names `(exp (Lsyl (ble_fineMade ,s ,s ,k-set ,s) (iand (exp ,p) ,y)))))
		(define eq (from 0 'anl 'anr))
		(define (know . path) (apply from (append '(1 anl anl) path)))
		(def F local ble_bodyRow ((O P class) (i y set) (dummy u v w g k j x f r t set)) wff
			(flat #"E. u E. g E. k E. v (blv_end O P u mz g k v /\ y = blv_isBody u g k v) \/
				E. u E. g E. x E. f E. k E. v E. w E. r E. t ((((blv_isName x /\ blv_op P mz g x f r t) /\ blv_record O u r mz w) /\ blv_isBody w (yb_set g x t) k v e. i) /\
				y = blv_isBody u g (yb_let x f k) v) \/
				E. u E. g E. f E. k E. v E. w E. r (((blv_do mz g f r /\ blv_record O u r mz w) /\ blv_isBody w g k v e. i) /\ y = blv_isBody u g (yb_do f k) v) \/
				E. u E. g E. x E. k E. j E. v E. w E. t (((pr x (yb_bv u1) e. g /\
				blv_record O u (blv_put (pAdd mz (Tb1 (Tb1 u4))) mz mz x mz mz mz) mz w) /\ (blv_isBody w g k t e. i /\ blv_isBody t g j v e. i)) /\
				y = blv_isBody u g (yb_branch x k j) v)"))
		(theorem F ble_bodyRowC ((O P class) (i y j x set)) #"i = j /\ y = x -> (ble_bodyRow O P i y <-> ble_bodyRow O P j x)" (proof (by congr)))
		(theorem F ble_bodyRowAt ((O P class) (i y set)) "iterEdge i y (blv_bodyRule O P mz) <-> ble_bodyRow O P i y"
			(named `(!! relationAt i1 y1 (exp (Lsyl ble_bodyRowC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F ble_fineRow ((O P Z Rr En Fs class) (i y set) (bound o1 set)) "ble_bodyRow O P i y -> A. o1 (o1 es. i -> o1 ec. ble_fine O P Z Rr En Fs) -> y ec. ble_fine O P Z Rr En Fs"
			(named `(eori (eori (eori
				,(row '(u g k v) s eq `(Lsyl ble_endBody (iand ,(know) anr)))
				,(row '(u g x f k v w r t) (pS (num 5) s s s) eq `(Lsyl ble_letBody (iand (iand ,(know 'anl) ,(member `(abp_setSet ,s (xSetP ,s ,s)) (know 'anr))) anr))))
				,(row '(u g f k v w r) (pS (num 6) s s) eq `(Lsyl ble_doBody (iand (iand ,(know 'anl) ,(member s (know 'anr))) anr))))
				,(row '(u g x k j v w t) (pS (num 7) s s s) eq
					`(!! opsUse f (La1i ,(end-put 19)) (Lsyl ble_branchBody (iand (iand (iand ,(from 2 'anl 'anl 'anl 'anl) (iand anr (mpbird (Lsyl ble_recPutC anr) ,(from 2 'anl 'anl 'anl 'anr))))
						(iand (Lsyl ,(member s (know 'anr 'anl)) anl) (Lsyl ,(member s (know 'anr 'anr)) anl))) ,(from 1 'anr))))))))
		(theorem F ble_fineAll ((O P Z Rr En Fs X class)) "sx_ind (blv_bodyRule O P mz) X -> X e. ble_fine O P Z Rr En Fs"
			(named '(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! ble_fineRow o1) (bi1i ble_bodyRowAt))))))
		(theorem F pub ble_bodyMeant ((O P Z Rr En Fs U G K V class) (hU "xSet U") (hG "xSet G") (hK "xSet K") (hV "xSet V"))
			(str given #" /\ sx_ind (blv_bodyRule O P mz) (blv_isBody U G K V) -> " bodied "U G V")
			'(Lmpd anl (Lsyl (ble_fineE hU hG hK hV) (Lsyl ble_fineAll anr))))
	))
