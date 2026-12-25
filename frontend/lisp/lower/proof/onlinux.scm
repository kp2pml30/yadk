# Linux as the platform of the runtime
(define-library (frontend lisp lower proof onlinux)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof hosts) F) frontend/lisp/lower/proof/hosts:)
		(prefix (only (frontend lisp lower proof onread) F) frontend/lisp/lower/proof/onread:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/onlinux"))
		(import-unit F frontend/lisp/lower/proof/hosts:F)
		(import-unit F frontend/lisp/lower/proof/onread:F)
		(define V 'xSetS)

		# -- What 1 write may do
		(define (row x) (str "E. f E. b E. n E. r (" x #" = pr (pr f (pr b n)) (pr r (linux_amd64_writeEvent f b r)) /\ (linux_amd64_count n r \/ linux_amd64_error r))"))
		(def F lz_linuxWrites ((dummy x f b n r set)) class (str "{x | " (row "x") "}"))
		(def F local lzWroteRow ((X class) (dummy f b n r set)) wff (row "X"))
		(theorem F lzWroteRowC ((X Z class)) #"X = Z -> (lzWroteRow X <-> lzWroteRow Z)" (proof (by congr)))
		(theorem F lzWroteRowE ((X class) (bound f b n r set)) (str "lzWroteRow X -> " (row "X")) 'Lid)
		(theorem F lzWroteRowI ((X class) (bound f b n r set))
			#"X = pr (pr f (pr b n)) (pr r (linux_amd64_writeEvent f b r)) /\ (linux_amd64_count n r \/ linux_amd64_error r) -> lzWroteRow X" (ex '(f b n r) 'Lid))
		(theorem F lzWroteIn1 ((x1 set) (bound x f b n r set)) (str "x1 ec. lz_linuxWrites <-> " (row "x1"))
			`(!! mBeta x (!! exeqd f (!! exeqd b (!! exeqd n (!! exeqd r (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))))
		(theorem F lzWroteIn ((x1 set)) #"x1 ec. lz_linuxWrites <-> lzWroteRow x1" '(!! lzWroteIn1 x f b n r))
		(theorem F lzWroteOf ((X class)) #"X e. lz_linuxWrites -> lzWroteRow X"
			(uses '(x) '(bi1i (!! df_clel x)) `(mpbid (Lsyl lzWroteRowC ,(fst 'anr)) (Lsyl (bi1i lzWroteIn) ,(snd 'anr)))))
		(theorem F lzWroteInto ((X class) (hX #"xSet X")) #"lzWroteRow X -> X e. lz_linuxWrites"
			'(!! opsUse x (La1i hX) (Lsyl (bi2i (!! df_clel x)) (Lsyl (!! iex x) (iand anr (Lsyl (bi2i lzWroteIn) (mpbird (Lsyl lzWroteRowC anr) anl)))))))
		(theorem F lzWroteC ((F G class) (b c n m r k e set))
			#"(F = G /\ (b = c /\ n = m)) /\ r = k -> ((e = linux_amd64_writeEvent F b r /\ (linux_amd64_count n r \/ linux_amd64_error r)) <-> (e = linux_amd64_writeEvent G c k /\ (linux_amd64_count m k \/ linux_amd64_error k)))"
			(proof (by congr)))
		(define PLACE (pS V V V))
		(theorem F lzWroteTo1 ((F class) (b n r e set) (bound f1 b1 n1 r1 set) (hF #"xSet F"))
			#"pr (pr F (pr b n)) (pr r e) e. lz_linuxWrites -> e = linux_amd64_writeEvent F b r /\ (linux_amd64_count n r \/ linux_amd64_error r)"
			(uses '(f1 b1 n1 r1) '(Lsyl (!! lzWroteRowE f1 b1 n1 r1) lzWroteOf)
				(let ((place `(xSetP hF ,(pS V V))))
					(note `(xInjD ,place ,(pS V V) ,PLACE ,(pS V (num 1) V V V) ,(fst 'anr))
						(note `(xInjD hF ,(pS V V) ,V ,(pS V V) ,(fst 'anr))
							(note `(xInjD ,V ,V ,V ,(pS (num 1) V V V) ,(snd (at 2 1)))
								`(mpbird (Lsyl lzWroteC (iand (iand ,(fst (at 3 2)) (xInjD ,V ,V ,V ,V ,(snd (at 3 2)))) ,(fst 'anr)))
									(iand ,(snd 'anr) ,(pth (up 3) 'anr 'anr)))))))))
		(theorem F lzWroteTo ((F class) (b n r e set) (hF #"xSet F"))
			#"pr (pr F (pr b n)) (pr r e) e. lz_linuxWrites -> e = linux_amd64_writeEvent F b r /\ (linux_amd64_count n r \/ linux_amd64_error r)" '(!! lzWroteTo1 f1 b1 n1 r1 hF))
		(theorem F lzWroteSame ((X class) (f b n r g c m k set))
			#"(f = g /\ (b = c /\ n = m)) /\ r = k -> ((X = pr (pr f (pr b n)) (pr r (linux_amd64_writeEvent f b r)) /\ (linux_amd64_count n r \/ linux_amd64_error r)) <-> (X = pr (pr g (pr c m)) (pr k (linux_amd64_writeEvent g c k)) /\ (linux_amd64_count m k \/ linux_amd64_error k)))"
			(proof (by congr)))
		(theorem F lzWroteRowAt ((X class) (f b n r set) (bound f1 b1 n1 r1 set))
			#"X = pr (pr f (pr b n)) (pr r (linux_amd64_writeEvent f b r)) /\ (linux_amd64_count n r \/ linux_amd64_error r) -> lzWroteRow X"
			(wits `((f1 ,V) (b1 ,V) (n1 ,V) (r1 ,V)) `(Lsyl (!! lzWroteRowI f1 b1 n1 r1)
				(mpbird (Lsyl lzWroteSame (iand (iand ,(at 4 1) (iand ,(at 4 2) ,(at 4 3))) ,(at 4 4))) ,(up 4)))))
		(theorem F lzWroteFrom ((f b n r e set) (bound f1 b1 n1 r1 set))
			#"e = linux_amd64_writeEvent f b r /\ (linux_amd64_count n r \/ linux_amd64_error r) -> pr (pr f (pr b n)) (pr r e) e. lz_linuxWrites"
			`(Lsyl (lzWroteInto (xSetP ,PLACE ,(pS V V))) (Lsyl (!! lzWroteRowAt f1 b1 n1 r1) (iand (Lsyl xEq2 (Lsyl xEq2 anl)) anr))))

		# -- The outcomes
		(theorem F lzFewer ((N class)) #"pNat N /\ ~ paLT u10000 N -> pNat N /\ ~ paLT u100000000 N" (proof (by lia :cert (#false ((0 1))))))
		(define (not-moved p q) `(Lsyl inot (exp (sylc absurdr ,p ,q))))
		(theorem F lzLinuxRest ((f b n r e set))
			#"(pNat n /\ ~ paLT u10000 n) /\ (e = linux_amd64_writeEvent f b r /\ (linux_amd64_count n r \/ linux_amd64_error r)) -> pNat r /\ (io_moved n r /\ e = linux_amd64_writeEvent f b r \/ ~ io_moved n r /\ (r = mz \/ paLT n r))"
			(let* ((few (λ (d) `(Lsyl lzFewer ,(fst (up d))))) (is (λ (d) (pth (up d) 'anr 'anl))) (over (λ (d p) `(Lsyl sklErrLt (iand ,(few d) ,p)))))
				(split (snd 'anr)
					`(iand ,(fst 'anr) (casesd
						(exp (orrd (iand ,(not-moved (at 2 1) `(Lsyl sklOver (iand (La1i pZeroNat) ,(pth 'anr 'anl 'anl)))) (orld anr))))
						(exp (orld (iand
							(iand (iand (Lsyl sklPos (iand ,(fst (at 2 1)) anr)) ,(snd (at 2 1))) (mtd ,(snd (at 2 1)) (exp ,(over 3 'anr))))
							,(is 2))))))
					`(iand (Lsyl sklErrNat anr) (orrd (iand ,(not-moved (at 2 1) (snd 'anr)) (orrd ,(over 1 'anr))))))))
		(theorem F lzLinuxOutcome ((f m a n r e set) (bound b f1 b1 n1 r1 set))
			#"(pNat n /\ ~ paLT u10000 n) /\ linux_amd64_writeRel m f a n r e -> lz_outcome lz_linuxWrites f (bytes_slice m a n) n r e"
			`(!! opsUse b (Lsyl abp_scSliceSet ,(fst 'anr))
				(mpbid (Lsyl lzOutcomeC anr)
					,(note `(iand (mEqTrd ,(pth (up 1) 'anr 'anr 'anl) (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))))) ,(pth (up 1) 'anr 'anr 'anr))
						`(iand (Lsyl (!! lzWroteFrom f1 b1 n1 r1) anr) (Lsyl lzLinuxRest (iand ,(fst (up 2)) anr)))))))
		(theorem F lzLinuxCase ((F class) (b n r e set) (hF #"xSet F"))
			#"lz_outcome lz_linuxWrites F b n r e -> e = linux_amd64_writeEvent F b r /\ (io_moved n r \/ (r = mz \/ linux_amd64_error r))"
			(note '(Lsyl (lzWroteTo hF) anl)
				`(iand ,(fst 'anr)
					,(split (pth (up 1) 'anr 'anr) `(orld ,(fst 'anr))
						(split (snd 'anr) '(orrd (orld anr))
							(split (snd (at 3 1)) `(sylc absurdr ,(at 3 2) ,(pth 'anr 'anr)) '(orrd (orrd anr))))))))
		(define event-ne `(La1i (xPairNe ,(num 1))))
		(theorem F lzLinuxFailsAt ((F S T class) (g h set) (bound b n r e set) (hF #"xSet F")) #"lz_failsBy lz_linuxWrites F S T g h -> lk_fails F S T g h"
			(uses '(b n r e) 'Lid
				(note `(Lsyl (lzLinuxCase hF) ,(pth 'anr 'anl 'anr 'anl))
					`(Lsyl (!! lzFailsI b n r) (iand
						(iand ,(pth (at 2 1) 'anl 'anl)
							,(split (snd 'anr) `(sylc absurdr anr ,(pth (at 3 1) 'anl 'anr 'anr)) 'anr))
						,(split (snd (at 2 1))
							`(sylc absurdr ,(fst 'anr) (mpbird (noteqd (Lsyl Teqeq1 ,(fst (at 3 2)))) ,event-ne))
							`(mEqTrd ,(snd 'anr) (Lsyl xEq1 ,(fst (at 3 2))))))))))
		(theorem F pub lz_linuxFails ((F S T class) (g h set) (hF #"xSet F")) #"lz_failsBy lz_linuxWrites F S T g h -> lk_fails F S T g h" '(!! lzLinuxFailsAt b n r e hF))
		(theorem F lzLinuxTellsAt ((S class) (g h set) (bound t i set)) #"lz_tellsBy lz_linuxWrites S g h -> lk_tells S g h"
			(map-ex '(t i) 'Lid `(iand ,(fst 'anr) (Lmpd ,(snd 'anr) (orim2d (exp (Lsyl (lz_linuxFails ,(num 2)) anr)))))))
		(theorem F pub lz_linuxTells ((S class) (g h set)) #"lz_tellsBy lz_linuxWrites S g h -> lk_tells S g h" '(!! lzLinuxTellsAt t i))

		# -- The op of `put`
		(define write "(linux_amd64_write u1 u2 (Tb1 u1))")
		(theorem F lzLinuxDoes ((P class) (h m g f a n set) (bound v i q e r e1 w e2 r1 n1 c1 f1 a1 x1 p1 b set))
			(str "T. -> lz_writeDoes " write " lz_linuxWrites P h m g f a n")
			(let ((known (λ (p) `(iand (La1i (iani ,V ,V)) (iand ,(pth p 'anl)
						(iand (iand ,(pth p 'anr 'anl 'anl 'anl) ,(pth p 'anr 'anl 'anr)) (iand ,(pth p 'anr 'anr 'anl 'anl) ,(pth p 'anr 'anr 'anr))))))))
				`(exp (iand (Lsyl (!! skvWriteSome v i q e r e1 w e2) ,(known 'anr))
					(!! iald v (!! iald i (!! iald q (!! iald e (exp
						,(map-ex '(r) `(Lsyl (!! skvWriteOnly v i q e r r1 n1 c1 f1 a1 x1 p1) (iand ,(known '(Lsyl anr anl)) anr))
							`(iand (iand ,(fst 'anr) ,(pth 'anr 'anr 'anr))
								(Lsyl (!! lzLinuxOutcome b f1 b1 n1 r1) (iand ,(pth (at 3 1) 'anr 'anr 'anl) ,(pth 'anr 'anr 'anl))))))))))))))
		(theorem F lzLinuxOp ((P class) (bound h m g f a n v i q e r e1 w e2 r1 n1 c1 f1 a1 x1 p1 b set)) (str "T. -> lz_writeOp " write " lz_linuxWrites P")
			'(!! iald h (!! iald m (!! iald g (!! iald f (!! iald a (!! iald n (!! lzLinuxDoes v i q e r e1 w e2 r1 n1 c1 f1 a1 x1 p1 b))))))))
		(theorem F lzIsPutC ((O K V P class)) #"O = K -> (lz_isPut O V P <-> lz_isPut K V P)" (proof (by congr)))
		(theorem F lzLinuxIsPut ((P class)) (str "lz_hasLinux P -> lz_isPut " write " lz_linuxWrites P")
			(with-dummies () '(iand lzHas_49 (Lsyl (!! lzLinuxOp h m g f a n v i q e r e1 w e2 r1 n1 c1 f1 a1 x1 p1 b) (La1i tru)))))
		(theorem F lzLinuxPutAt ((P class) (bound o set)) #"lz_hasLinux P -> lz_canPut lz_linuxWrites P"
			(put-as 'o (pS (num 4) (num 1) (num 1) (num 2) (num 3)) '(mpbird (Lsyl lzIsPutC anr) (Lsyl lzLinuxIsPut anl))))
		(theorem F pub lz_linuxPut ((P class)) #"lz_hasLinux P -> lz_canPut lz_linuxWrites P" '(!! lzLinuxPutAt o))

		# -- The op of `get`
		(theorem F lzLinuxAllC ((F G H class) (e g h set)) #"e = F /\ (g = G /\ h = H) -> (lk_event e g h <-> lk_event F G H)" (proof (by congr)))
		(theorem F lzLinuxHasAt ((F G H class) (bound e g h set) (hF #"xSet F") (hG #"xSet G") (hH #"xSet H")) #"lk_event F G H -> pr F (pr G H) e. lz_linuxCalls"
			(wits '((e hF) (g hG) (h hH))
				(let ((eqs `(iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))))
					`(mpbid (Lsyl skrElL ,(cong2 (at 3 1) (cong2 (at 3 2) (at 3 3)))) (Lsyl (bi2i lz_linuxCallsAt) (mpbird (Lsyl lzLinuxAllC ,eqs) ,(up 3)))))))
		(theorem F lzLinuxHas ((F G H class) (hF #"xSet F") (hG #"xSet G") (hH #"xSet H")) #"lk_event F G H -> pr F (pr G H) e. lz_linuxCalls" '(!! lzLinuxHasAt e g h hF hG hH))
		(define limits #"((pNat n /\ paLT mz n) /\ ~ paLT u10000 n)")
		(theorem F lzLinuxEventC ((F G E class) (e set)) #"e = E -> (lk_event F G (pr e G) <-> lk_event F G (pr E G))" (proof (by congr)))
		(theorem F lzLinuxGot ((g n r e d set)) (str limits #" /\ (e = linux_amd64_readEvent mz n r d /\ (~ paLT n r /\ bytes_seq d r)) -> pr (lm_in d) (pr g (pr e g)) e. lz_linuxCalls")
			`(Lsyl (lzLinuxHas (xSetP ,(num 3) ,V) ,V (xSetP ,V ,V)) (mpbird (Lsyl lzLinuxEventC ,(fst 'anr)) (Lsyl lz_inEvent (iand ,(fst 'anl) (iand ,(snd 'anl) ,(snd 'anr)))))))
		(theorem F lzReadNoneC ((n r d set)) #"d = mz -> linux_amd64_readEvent mz n r d = linux_amd64_readEvent mz n r mz" (proof (by congr)))
		(theorem F lzLinuxNotGot ((g h n r e d set))
			(str "(" limits #" /\ (e = linux_amd64_readEvent mz n r d /\ (linux_amd64_error r /\ d = mz))) /\ (e = mz /\ h = g \/ ~ e = mz /\ h = pr e g) -> pr lm_inFailed (pr g h) e. lz_linuxCalls")
			(let ((is (λ (d) (pth (up d) 'anl 'anr 'anl))))
				(split 'anr
					`(sylc absurdr ,(fst 'anr) (mpbird (noteqd (Lsyl Teqeq1 ,(is 1))) (La1i (xPairNe ,(num 0)))))
					`(Lsyl (lzLinuxHas ,(pS (num 5) (num 0)) ,V ,V)
						(mpbird (Lsyl lzEventC3 (mEqTrd ,(snd 'anr) (Lsyl xEq1 (mEqTrd ,(is 1) (Lsyl lzReadNoneC ,(pth (up 1) 'anl 'anr 'anr 'anr))))))
							(Lsyl lz_inFailedEvent (iand ,(pth (up 1) 'anl 'anl 'anl 'anr) ,(pth (up 1) 'anl 'anr 'anr 'anl))))))))
		(define took-text (str "(" limits #" /\ ((bytes_seq w n /\ q = seq_write m a w n) /\ e = linux_amd64_readEvent mz n r d)) /\ "))
		(define lim (pth 'anl 'anl))
		(define took (pth 'anl 'anr 'anl))
		(define read-is (pth 'anl 'anr 'anr))
		(theorem F lzLinuxTookAll ((m a n r q e d set) (bound w g set)) (str took-text #"(linux_amd64_count n r /\ d = bytes_slice w mz r) -> lz_tookIn lz_linuxCalls m a n r q e")
			(with-dummies (d1) (let*
				((few (pth 'anr 'anl 'anr)) (is-seq `(mpbird (Lsyl xSeqC ,(snd 'anr)) (Lsyl skmTakeSeq (iand (Lsyl anl ,took) ,(fst 'anr)))))
					(has `(mpbid (Lsyl skrElL (Lsyl xEq1 (Lsyl xEq2 ,(snd 'anr)))) (Lsyl lzLinuxGot (iand ,lim (iand ,read-is (iand ,few ,is-seq)))))))
				`(iand ,(pth 'anr 'anl 'anl) (orld (iand ,few (Lsyl (!! iex w)
					(iand ,took (iand (mpbird (noteqd (Lsyl Teqeq1 ,read-is)) (La1i (xPairNe ,(num 0)))) (!! iald g ,has))))))))))
		(theorem F lzLinuxTookNone ((m a n r q e d set) (bound w g h set)) (str took-text #"(linux_amd64_error r /\ d = bytes_empty) -> lz_tookIn lz_linuxCalls m a n r q e")
			(let ((over `(Lsyl sklErrLt (iand (Lsyl lzFewer (iand (Lsyl ,(fst 'anl) ,lim) (Lsyl anr ,lim))) ,(fst 'anr)))))
				`(iand (Lsyl sklErrNat ,(fst 'anr)) (orrd (iand ,over (iand (orrd (Lsyl (!! iex w) ,took))
					(!! iald g (!! iald h (exp (Lsyl lzLinuxNotGot (iand (Lsyl (iand ,lim (iand ,read-is anr)) anl) anr)))))))))))
		(theorem F lzLinuxTook ((m a n r q e set) (bound w d g h set)) (str limits #" /\ linux_amd64_readRel m mz a n r q e -> lz_tookIn lz_linuxCalls m a n r q e")
			(uses '(w d) (snd 'anr)
				(let ((known `(iand ,(fst (up 2)) (iand ,(pth (up 1) 'anr 'anl) ,(pth (up 1) 'anr 'anr 'anl)))))
					(split (pth 'anr 'anr 'anr) `(Lsyl (!! lzLinuxTookAll w g) (iand ,known anr)) `(Lsyl (!! lzLinuxTookNone w g h) (iand ,known anr))))))
		(define read "(linux_amd64_read u4 (Tb1 u2) u1)")
		(theorem F lzLinuxReads ((P class) (h m g a n set) (bound v i q e r q1 e1 w1 d1 j1 b1 r1 n1 c1 f1 a1 x1 p1 w d g1 h1 set))
			(str "T. -> lz_readDoes " read " lz_linuxCalls P h m g a n")
			(let ((known (λ (p) `(iand (La1i (iani ,V ,V)) (iand ,(pth p 'anl)
						(iand (iand (La1i pZeroNat) ,(pth p 'anr 'anl 'anl)) (iand ,(pth p 'anr 'anl 'anr 'anl) ,(pth p 'anr 'anr 'anr))))))))
				`(exp (iand (Lsyl (!! skvReadSome v i q e r q1 e1 w1 d1 j1 b1) ,(known 'anr))
					(!! iald v (!! iald i (!! iald q (!! iald e (exp
						,(map-ex '(r) `(Lsyl (!! skvReadOnly v i q e r r1 n1 c1 f1 a1 x1 p1) (iand ,(known '(Lsyl anr anl)) anr))
							`(iand ,(fst 'anr) (Lsyl (!! lzLinuxTook w d g1 h1) (iand (iand ,(pth (at 3 1) 'anr 'anl 'anr) ,(pth (at 3 1) 'anr 'anr 'anl)) ,(snd 'anr))))))))))))))
		(theorem F lzLinuxReadOp ((P class) (bound h m g a n v i q e r q1 e1 w1 d1 j1 b1 r1 n1 c1 f1 a1 x1 p1 w d g1 h1 set)) (str "T. -> lz_readOp " read " lz_linuxCalls P")
			'(!! iald h (!! iald m (!! iald g (!! iald a (!! iald n (!! lzLinuxReads v i q e r q1 e1 w1 d1 j1 b1 r1 n1 c1 f1 a1 x1 p1 w d g1 h1)))))))
		(theorem F lzIsGetC ((O Q E P class)) #"O = Q -> (lz_isGet O E P <-> lz_isGet Q E P)" (proof (by congr)))
		(theorem F lzLinuxIsGet ((P class)) (str "lz_hasLinux P -> lz_isGet " read " lz_linuxCalls P")
			(named '(iand lzHas_45 (Lsyl (!! lzLinuxReadOp q1 q2 q3 q4 q5 q6 q7 q8 q9 qa qb qc qd qe qf qg qh qi qj qk ql qm qn qo qp qq qr) (La1i tru)))))
		(theorem F lzLinuxGetAt ((P class) (bound o set)) #"lz_hasLinux P -> lz_canGet lz_linuxCalls P"
			(put-as 'o (pS (num 4) (num 0) (num 4) (num 5) (num 1)) '(mpbird (Lsyl lzIsGetC anr) (Lsyl lzLinuxIsGet anl))))

		# -- The host
		(theorem F lzLinuxNoneFits ((n r set)) #"r = mz /\ n = u1 -> (pNat n /\ ~ paLT u10000 n) /\ (pNat r /\ ~ paLT n r)" (proof (by lia :cert ((#false ((1 1))) (#false ((0 1)))))))
		(theorem F lzLinuxNone ((f b n r e set) (bound f1 b1 n1 r1 set))#"(r = mz /\ n = u1) /\ e = linux_amd64_writeEvent f b r -> lz_outcome lz_linuxWrites f b n r e /\ ~ io_moved n r"
			(let ((how '(iand anr (orld (Lsyl anr (Lsyl lzLinuxNoneFits anl))))))
				`(iand
					(iand (Lsyl (!! lzWroteFrom f1 b1 n1 r1) ,how) (Lsyl lzLinuxRest (iand (Lsyl anl (Lsyl lzLinuxNoneFits anl)) ,how)))
					,(not-moved (pth (up 1) 'anl 'anl) `(Lsyl sklOver (iand (La1i pZeroNat) ,(pth 'anr 'anl 'anl)))))))
		(theorem F lzLinuxFallC ((F class) (f b n r e set)) #"f = F /\ n = u1 -> (lz_outcome lz_linuxWrites f b n r e /\ ~ io_moved n r <-> lz_outcome lz_linuxWrites F b u1 r e /\ ~ io_moved u1 r)" (proof (by congr)))
		(theorem F lzLinuxFall ((F class) (bound b r e f n f1 b1 n1 r1 set) (hF #"xSet F")) #"T. -> lz_mayFall lz_linuxWrites F"
			`(!! iald b ,(wits `((f hF) (n ,(num 1)))
				(put-as 'r (num 0) (put-as 'e (pS (num 1) V V V)
					`(mpbid (Lsyl lzLinuxFallC (iand ,(at 4 1) ,(at 4 2))) (Lsyl (!! lzLinuxNone f1 b1 n1 r1) (iand (iand ,(at 4 3) ,(at 4 2)) anr))))))))
		(theorem F lzLinuxOuts ((g k set) (bound c t h e set))
			#"lk_writes u1 c t g h /\ (t = c /\ k = h \/ ~ t = c /\ lz_failsBy lz_linuxWrites u1 c t h k) -> lk_event (lm_out c t) g k"
			(wits `((e (xSetP ,(num 2) ,(pS V V))))
				`(mpbid (Lsyl lzEventC1 anr) (Lsyl (!! lzEventOut c t h) (iand (iand anr ,(fst 'anl))
					(Lmpd ,(snd 'anl) (orim2d (exp (iand ,(fst 'anr) (Lsyl (lz_linuxFails ,(num 1)) ,(snd 'anr)))))))))))
		(theorem F lzLinuxHost ((bound c t g h k n b r e f f1 b1 n1 r1 set)) #"T. -> lz_host lz_linuxCalls lz_linuxWrites"
			(let*
				((every (λ (names body) (foldr (λ (x p) `(!! iald ,x ,p)) body names)))
					(has (λ (event event-set history-set) `(Lsyl (lzLinuxHas ,event-set ,V ,history-set) ,event))) (then (λ (n) `(xSetP (xSetP ,(num 60) ,(num n)) ,V))))
				`(iand
					(iand ,(every '(g) (has '(La1i lzOkIs) (pS (num 0) (num 0)) (then 0)))
						,(every '(t n g h) `(exp ,(has '(Lsyl lz_gaveUpAfter anr) (pS (num 4) (num 0)) (then 2)))))
					(iand
						(iand ,(every '(c g h) `(exp ,(has '(Lsyl lz_told (Lsyl lz_linuxTells anr)) `(xSetP ,(num 1) ,V) (then 1))))
							,(every '(c t g h k) `(exp ,(has '(Lsyl (!! lzLinuxOuts c t h e) anr) `(xSetP ,(num 2) ,(pS V V)) V))))
						(iand (!! lzLinuxFall b r e f n f1 b1 n1 r1 ,(num 1)) (!! lzLinuxFall b r e f n f1 b1 n1 r1 ,(num 2)))))))
		(theorem F pub lz_linuxHost () #"lz_host lz_linuxCalls lz_linuxWrites" '(ax_mp tru (!! lzLinuxHost c t g h k n b r e f f1 b1 n1 r1)))
		(theorem F pub lz_linuxHosts ((P class)) #"lz_hasLinux P -> lz_hosts lz_linuxCalls lz_linuxWrites P"
			'(iand (La1i lz_linuxHost) (iand lz_linuxPut (!! lzLinuxGetAt o))))
		))
