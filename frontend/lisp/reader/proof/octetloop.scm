# The first loop over all octets, from what it does with 1 of them: S steps for each, then what stands behind the text goes on. A check that fails goes to `unreadable`
(define-library (frontend lisp reader proof octetloop)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx text terms) up fst snd)
		(only (frontend lisp push ops) use-all)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(prefix (only (frontend lisp reader proof rowstate) F) frontend/lisp/reader/proof/rowstate:)
		(prefix (only (backend baseline proof links) F) backend/baseline/proof/links:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/octetloop"))
		(import-unit F frontend/lisp/reader/proof/rowstate:F)
		(import-unit F backend/baseline/proof/links:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (lift d p) (if (= d 0) p `(Lsyl ,p ,(up d))))
		(define same '(La1i mEqId))
		(define (then a b) `(Lsyl blm_sameThen (iand ,a ,b)))
		(define zero `(La1i ,(bkM-nat 0)))
		(theorem F lrwNatC ((A B class)) "A = B -> (pNat A <-> pNat B)" (proof (by congr)))

		# -- A check that fails: `unreadable` with the reason U, in a memory D that the first loop made of M
		(def F local lrwRefusesAt ((P L R M A Q N D U class) (b set)) wff
			#"blm_same (lrt_writes A Q) M D /\ (pNat U /\ paLT U u40) -> blp_ok P L R bln_unreadable D (sxd_from1 (cgr_w A (cgr_w U mz))) b N")
		(def F local lrwRefuses((P L R M A Q N class) (b set) (dummy m u set)) wff "A. m A. u lrwRefusesAt P L R M A Q N m u b")
		(theorem F lrwRefusesC ((P L R M A Q N D U E V class) (b set)) #"D = E /\ U = V -> (lrwRefusesAt P L R M A Q N D U b <-> lrwRefusesAt P L R M A Q N E V b)" (proof (by congr)))
		(theorem F lrwRefusesSet ((P L R M A Q N class) (m u b set)) "lrwRefuses P L R M A Q N b -> lrwRefusesAt P L R M A Q N m u b" (use-all '(m1 u1) '(m u) 'lrwRefusesC))

		# -- 1 octet: from each memory D made of M, with the octet K of the text, or the end of its last line, in S steps and those that follow
		(def F local lrwOctetAt ((P L R M A Q I H S D K N class) (b set)) wff
			(str #"(blm_same (lrt_writes A Q) M D /\ (lrt_loop P L D A Q I K H /\ (pNat K /\ ~ paLT Q K))) /\ (pNat N /\ (lrwGoesOn P L R D A Q I (ms K) H N b /\ lrwRefuses P L R D A Q N b)) -> "
				"blp_ok P L R bln_next_octet D (sxd_from1 (cgr_w A mz)) b (pAdd S N)"))
		(def F local lrwOctetRuns ((P L R M A Q I H S class) (b set) (dummy m k n set)) wff "A. m A. k A. n lrwOctetAt P L R M A Q I H S m k n b")
		(theorem F lrwOctetC ((P L R M A Q I H S D K N E J O class) (b set)) #"D = E /\ (K = J /\ N = O) -> (lrwOctetAt P L R M A Q I H S D K N b <-> lrwOctetAt P L R M A Q I H S E J O b)" (proof (by congr)))
		(theorem F lrwOctetSet ((P L R M A Q I H S class) (m k n b set)) "lrwOctetRuns P L R M A Q I H S b -> lrwOctetAt P L R M A Q I H S m k n b" (use-all '(m1 k1 n1) '(m k n) 'lrwOctetC))
		(theorem F lrwLoopKC ((P L M A Q I K J H class)) "K = J -> (lrt_loop P L M A Q I K H <-> lrt_loop P L M A Q I J H)" (proof (by congr)))

		# -- With J of the Q + 1 octets left
		(define (steps j) (str "(pAdd (pMul S " j ") N)"))
		(define (ok m n) (str "blp_ok P L R bln_next_octet " m " (sxd_from1 (cgr_w A mz)) b " n))
		(def F local lrwLeftAt ((P L R M A Q I H S N J D K class) (b set)) wff
			(str #"(pNat K /\ pAdd K J = ms Q) /\ (blm_same (lrt_writes A Q) M D /\ lrt_loop P L D A Q I K H) -> " (ok "D" (steps "J"))))
		(def F local lrwLeft ((P L R M A Q I H S N J class) (b set) (dummy m k set)) wff "A. m A. k lrwLeftAt P L R M A Q I H S N J m k b")
		(theorem F lrwLeftAtC ((P L R M A Q I H S N J D K E G class) (b set)) #"D = E /\ K = G -> (lrwLeftAt P L R M A Q I H S N J D K b <-> lrwLeftAt P L R M A Q I H S N J E G b)" (proof (by congr)))
		(theorem F lrwLeftC ((P L R M A Q I H S N J K class) (b set)) "J = K -> (lrwLeft P L R M A Q I H S N J b <-> lrwLeft P L R M A Q I H S N K b)" (proof (by congr)))
		(theorem F lrwLeftSet ((P L R M A Q I H S N J class) (m k b set)) "lrwLeft P L R M A Q I H S N J b -> lrwLeftAt P L R M A Q I H S N J m k b" (use-all '(m1 k1) '(m k) 'lrwLeftAtC))

		(theorem F lrwLeftNat ((S J N class)) (str #"(pNat S /\ pNat N) /\ pNat J -> pNat " (steps "J")) (named '(sylc pAddNat (sylc pMulNat (Lsyl anl anl) anr) (Lsyl anr anl))))
		(theorem F lrwLeftNone ((S N class)) (str #"pNat S /\ pNat N -> " (steps "mz") " = N") (proof (by lia)))
		(theorem F lrwLeftTurned ((S B N class)) #"(pNat S /\ pNat B) /\ pNat N -> pAdd (pAdd B S) N = pAdd S (pAdd B N)" (proof (by lia)))
		(theorem F lrwLeftOne((S J N class)) (str #"(pNat S /\ pNat N) /\ pNat J -> " (steps "(ms J)") " = pAdd S " (steps "J"))
			`(mEqTrd ,(congr 'congr_pAdd '(sylc pMulS (Lsyl anl anl) anr) same) (Lsyl lrwLeftTurned (iand (iand (Lsyl anl anl) (sylc pMulNat (Lsyl anl anl) anr)) (Lsyl anr anl)))))
		(theorem F lrwLeftOver ((S J N class)) (str #"(pNat S /\ pNat N) /\ pNat J -> ~ paLT " (steps "J") " N") (proof (by lia)))
		(theorem F lrwLeftAll ((K Q class)) #"(pNat K /\ pNat Q) /\ pAdd K mz = ms Q -> K = ms Q" (proof (by lia :cert ((0 1)))))
		(theorem F lrwLeftNext ((K J Q class)) #"((pNat K /\ pNat J) /\ pNat Q) /\ pAdd K (ms J) = ms Q -> pAdd (ms K) J = ms Q /\ ~ paLT Q K" (proof (by lia :cert (((0 1)) ((0 1))))))

		(def F local lrwEndsRun((P L R M A Q I H N class) (b set)) wff "lrwGoesOn P L R M A Q I (ms Q) H N b")
		(define given #"((pNat A /\ pNat Q) /\ (pNat S /\ pNat N)) /\ (lrwEndsRun P L R M A Q I H N b /\ (lrwOctetRuns P L R M A Q I H S b /\ lrwRefuses P L R M A Q N b))")

		# what goes on with 1 octet less, for the memory m made of M
		(theorem F lrwLeftGoes ((P L R M A Q I H S N J class) (m k b set) (bound d j set))
			(str #"((lrwLeft P L R M A Q I H S N J b /\ pNat k) /\ (pAdd (ms k) J = ms Q /\ blm_same (lrt_writes A Q) M m)) -> lrwGoesOn P L R m A Q I (ms k) H " (steps "J") " b")
			`(!! iald d (exp (!! opsUse j (Lsyl lrtNatSet (Lsyl pSuccNat ,(on 'anl 'anl 'anr)))
				(Lmpd (iand
						(iand (mpbird (Lsyl lrwNatC anr) (Lsyl pSuccNat ,(on 'anl 'anl 'anl 'anr))) (mEqTrd ,(congr 'congr_pAdd 'anr same) ,(on 'anl 'anl 'anr 'anl)))
						(iand ,(then (on 'anl 'anl 'anr 'anr) (on 'anl 'anr 'anl)) (mpbird (Lsyl lrwLoopKC anr) ,(on 'anl 'anr 'anr))))
					(Lsyl lrwLeftSet ,(on 'anl 'anl 'anl 'anl)))))))
		(theorem F lrwLeftRefuses ((P L R M A Q N T class) (m b set) (bound d u g i set))
			#"((pNat A /\ lrwRefuses P L R M A Q N b) /\ (blm_same (lrt_writes A Q) M m /\ (pNat T /\ ~ paLT T N))) -> lrwRefuses P L R m A Q T b"
			`(!! iald d (!! iald u (exp
				(sylc (!! blr_upto g i xSetS) (iand (Lsyl blr_args2 (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anr 'anl))) ,(on 'anl 'anr 'anr))
					(Lmpd (iand ,(then (on 'anl 'anr 'anl) (on 'anr 'anl)) ,(on 'anr 'anr)) (Lsyl lrwRefusesSet ,(on 'anl 'anl 'anr))))))))

		(theorem F lrwGoesNC ((P L R M A Q I K H N O class) (b set)) "N = O -> (lrwGoesOn P L R M A Q I K H N b <-> lrwGoesOn P L R M A Q I K H O b)" (proof (by congr)))
		(theorem F lrwRefusesNC ((P L R M A Q N O class) (b set)) "N = O -> (lrwRefuses P L R M A Q N b <-> lrwRefuses P L R M A Q O b)" (proof (by congr)))
		(theorem F lrwLeftTurn ((P L R M A Q I H S N J class) (m k b set) (bound d j u g i n set))
			(str "((" given #") /\ (pNat J /\ lrwLeft P L R M A Q I H S N J b)) /\ ((pNat k /\ pAdd k (ms J) = ms Q) /\ (blm_same (lrt_writes A Q) M m /\ lrt_loop P L m A Q I k H)) -> " (ok "m" (steps "(ms J)")))
			(let*
				((giv (on 'anl 'anl)) (nats (pth giv 'anl)) (nat-a (pth nats 'anl 'anl)) (nat-q (pth nats 'anl 'anr)) (nat-j (on 'anl 'anr 'anl)) (nat-k (on 'anr 'anl 'anl)) (same-mem (on 'anr 'anr 'anl))
					(sized `(iand ,(pth nats 'anr) ,nat-j)) (next `(Lsyl lrwLeftNext (iand (iand (iand ,nat-k ,nat-j) ,nat-q) ,(on 'anr 'anl 'anr)))) (nat-t `(Lsyl lrwLeftNat ,sized))
					(goes `(Lsyl (!! lrwLeftGoes d j) (iand (iand ,(on 'anl 'anr 'anr) ,nat-k) (iand ,(fst next) ,same-mem))))
					(refuses `(Lsyl (!! lrwLeftRefuses d u g i) (iand (iand ,nat-a ,(pth giv 'anr 'anr 'anr)) (iand ,same-mem (iand ,nat-t (Lsyl lrwLeftOver ,sized)))))))
				`(mpbird ,(congr 'congr_blp_ok same same same same same same same `(Lsyl lrwLeftOne ,sized))
					(!! opsUse n (Lsyl lrtNatSet ,nat-t)
						(mpbid ,(congr 'congr_blp_ok same same same same same same same (congr 'congr_pAdd same 'anr))
							(Lmpd (iand (iand ,(lift 1 same-mem) (iand ,(lift 1 (on 'anr 'anr 'anr)) (iand ,(lift 1 nat-k) ,(lift 1 (snd next)))))
									(iand (mpbird (Lsyl lrwNatC anr) ,(lift 1 nat-t))
										(iand (mpbird (Lsyl lrwGoesNC anr) ,(lift 1 goes)) (mpbird (Lsyl lrwRefusesNC anr) ,(lift 1 refuses)))))
								(Lsyl lrwOctetSet ,(lift 1 (pth giv 'anr 'anr 'anl)))))))))
		(theorem F lrwLeftEnd ((P L R M A Q I H S N class) (m k b set))
			(str "(" given #") /\ ((pNat k /\ pAdd k mz = ms Q) /\ (blm_same (lrt_writes A Q) M m /\ lrt_loop P L m A Q I k H)) -> " (ok "m" (steps "mz")))
			(let ((all-read `(Lsyl lrwLeftAll (iand (iand ,(on 'anr 'anl 'anl) ,(on 'anl 'anl 'anl 'anr)) ,(on 'anr 'anl 'anr)))))
				`(mpbird ,(congr 'congr_blp_ok same same same same same same same `(Lsyl lrwLeftNone ,(on 'anl 'anl 'anr)))
					(Lmpd (iand ,(on 'anr 'anr 'anl) (mpbid (Lsyl lrwLoopKC ,all-read) ,(on 'anr 'anr 'anr))) (Lsyl lrwGoesOnSet ,(on 'anl 'anr 'anl))))))
		(theorem F lrwLeftRuns ((P L R M A Q I H S N J class) (b set)) (str given " -> pNat J -> lrwLeft P L R M A Q I H S N J b")
			`(!! interpIndD k1 j1 lrwLeftC lrwLeftC lrwLeftC lrwLeftC
				(!! iald m1 (!! iald o1 (exp lrwLeftEnd)))
				(exp (!! iald m1 (!! iald o1 (exp (Lsyl (!! lrwLeftTurn d1 p1 u1 g1 i1 n1) (iand (iand ,(up 3) (iand ,(snd (up 2)) ,(snd (up 1)))) anr))))))))

		(theorem F lrwLeftFirst ((Q class)) "pNat Q -> pAdd mz (ms Q) = ms Q" (proof (by lia)))
		(theorem F lrw_octetLoop ((P L R M A Q I H S N class) (m b set))
			(str "(" given #") /\ (blm_same (lrt_writes A Q) M m /\ lrt_loop P L m A Q I mz H) -> " (ok "m" (steps "(ms Q)")))
			(let ((nat-q (on 'anl 'anl 'anl 'anr)))
				`(!! opsUse k1 (Lsyl lrtNatSet ,zero)
					(Lmpd (iand (iand (mpbird (Lsyl lrwNatC anr) ,zero) (mEqTrd ,(congr 'congr_pAdd 'anr same) ,(lift 1 `(Lsyl lrwLeftFirst ,nat-q)))) (iand ,(on 'anl 'anr 'anl) (mpbird (Lsyl lrwLoopKC anr) ,(on 'anl 'anr 'anr))))
						(Lsyl lrwLeftSet ,(lift 1 `(sylc lrwLeftRuns anl (Lsyl pSuccNat ,nat-q))))))))
))
