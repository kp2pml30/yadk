# Linux as the platform of the runtime
(define-library (frontend lisp lower proof onlinux)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof fails) F) frontend/lisp/lower/proof/fails:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/onlinux"))
		(import-unit F frontend/lisp/lower/proof/fails:F)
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

		# -- What the steps allow
		(theorem F lzMadeBy ((A T E class) (s g h e set))
			#"e = E -> (pr A (pr e (pr s (pr g (pr e h)))) e. T <-> pr A (pr E (pr s (pr g (pr E h)))) e. T)" (proof (by congr)))
		(theorem F lzLinuxMayAt ((P T F S class) (s g set) (bound t h b n r e set) (hF #"xSet F")) #"lz_hasLinux P /\ lz_mayWrite T s F S g -> lz_mayPut lz_linuxWrites P T s F S g"
			`(iand (Lsyl lz_linuxPut anl)
				,(foldr (λ (x p) `(!! iald ,x ,p))
					`(exp ,(note `(Lsyl (lzLinuxCase hF) ,(pth 'anr 'anl 'anr 'anr))
						`(mpbird (Lsyl lzMadeBy ,(fst 'anr))
							(Lmpd (iand ,(pth (at 2 1) 'anl 'anl) (iand ,(pth (at 2 1) 'anl 'anr 'anl) ,(snd 'anr))) (Lsyl (!! lzMayAt t h b n r) ,(snd (up 2)))))))
					'(t h b n r e))))
		(theorem F pub lz_linuxMayPut ((P T F S class) (s g set) (hF #"xSet F")) #"lz_hasLinux P /\ lz_mayWrite T s F S g -> lz_mayPut lz_linuxWrites P T s F S g"
			'(!! lzLinuxMayAt t h b n r e hF))
		(define tell-text #"lz_hasLinux P /\ (pr s (pr (lm_err c) mz) e. M /\ bytes_seq c L) -> lz_mayTell lz_linuxWrites P (lz_callStep lz_linuxCalls M) s c g")
		(theorem F lzLinuxTellAt ((P M L class) (bound s c g h set)) tell-text
			`(iand (Lsyl (lz_linuxMayPut ,(num 2)) (iand anl (Lsyl (!! lz_mayWriteErr s c g) anr)))
				(!! iald h (exp (Lsyl (lz_exitsWith (xSetP ,(num 1) ,V) ,(num 1) (xPairNe ,(num 1))) (iand ,(pth 'anl 'anr 'anl) (Lsyl lz_told (Lsyl lz_linuxTells anr))))))))
		(theorem F pub lz_linuxTell ((P M L class) (bound s c g set)) tell-text '(!! lzLinuxTellAt s c g h))
		(theorem F lzMayFailWith ((M class) (s set) (bound c n set)) #"lz_mayFail M s -> bytes_seq c n -> pr s (pr (lm_err c) mz) e. M" (all-of '(c n) 'Lid))
		(theorem F lzLinuxCanTellAt ((P M class) (bound s g c n set)) #"lz_hasLinux P /\ lz_mayFail M s -> lz_canTell lz_linuxWrites P (lz_callStep lz_linuxCalls M) s"
			`(!! iald g (!! iald c (!! iald n (exp (Lsyl (!! lz_linuxTell s c g)
				(iand ,(fst 'anl) (iand (Lmpd anr (Lsyl (!! lzMayFailWith c n) ,(snd 'anl))) anr))))))))
		(theorem F pub lz_linuxCanTell ((P M class) (bound s set)) #"lz_hasLinux P /\ lz_mayFail M s -> lz_canTell lz_linuxWrites P (lz_callStep lz_linuxCalls M) s"
			'(!! lzLinuxCanTellAt s g c n))
		))
