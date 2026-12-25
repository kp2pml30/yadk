# All copies together take no more than the objects of before
(define-library (backend collector proof least)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(only (backend collector proof facts) inv)
		(prefix (only (backend collector proof room) F) backend/collector/proof/room:)
		(prefix (only (backend collector proof cells) F) backend/collector/proof/cells:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/least"))
		(import-unit F backend/collector/proof/room:F)
		(import-unit F backend/collector/proof/cells:F)
		(define str string-append)

		# --The number behind the old half is no object, so it has no copy
		(theorem F cgd_next_ ((P W class)) #"pNat P /\ W = ms P -> ~ W = mz" (proof (by lia :cert (gt ((0 -1))))))
		(theorem F cgd_regionEnd_ ((V R B U N class)) #"obl_region V R B U N -> ~ paLT (pAdd U N) V" (proof (by lia :cert ((1 -1)))))
		(theorem F cgd_tileEnd ((V R B Q N class)) #"cgc_tile V R B Q N -> ~ paLT (pAdd Q N) V" (named '(!! eex c (Lsyl cgd_regionEnd_ anr))))
		(theorem F cgd_past_ ((P W Q N class)) #"((pNat P /\ pNat W) /\ (pNat Q /\ pNat N)) /\ (W = ms P /\ ~ paLT (pAdd Q N) W) -> paLT P (pAdd Q N)"
			(proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F cgd_noCopy ((U L C A I F O P T E X Y S G class) (bound w n e r b s d q m h j set))
			(str inv #" /\ (pNat P /\ w = ms P) -> cgr_none F w")
			(let* ((inv-at (λ (d) (fst (up d)))) (next (λ (d) (snd (up d)))) (facts (λ (d) `(Lsyl cgi_facts ,(inv-at d)))) (tile 'anr) (nats `(Lsyl cgi_tileNat ,tile)))
				`(mtd (La1i (notnot1 tru)) (!! opsElim n (exp
					(Lmpd (Lmpd ,(mps '(!! cgi_mapObj w n e) `(Lsyl cgi_map ,(inv-at 1)) 'anr)
							(!! opsElim e (exp ,(mps '(!! cgs_objOf w e r b s d) `(Lsyl cgi_sound ,(facts 2)) `(iand anr (Lsyl cgd_next_ ,(next 2)))))))
						,(elim '(r b s d) `(Lmpd (Lsyl anr ,(mps '(!! cgi_objTile w r b s d q m h j) `(Lsyl cgi_olds ,(inv-at 2)) 'anr)) ,(elim '(q m)
							`(sylc absurd
								,(snd (mps '(!! cgi_apartIn w r b s d q m) `(Lsyl cgi_apart ,(facts 3)) `(iand anlr ,tile)))
								(Lsyl cgd_past_ (iand
									(iand (iand (Lsyl anl ,(next 3)) (Lsyl anl (Lsyl anl ,nats))) (Lsyl anr ,nats))
									(iand (Lsyl anr ,(next 3)) (Lsyl cgd_tileEnd ,tile))))))))))))))

		# --So the places of the copies go into the old half, no 2 to 1
		(theorem F cgd_order_ ((T G X Y S class)) #"(pNat T /\ pNat G) /\ ((pNat X /\ pNat Y) /\ (pAdd X Y = S /\ (~ paLT X T /\ ~ paLT G S))) -> paLT T (ms G)"
			(proof (by lia :cert ((1 1) (0 1) (2 1)))))
		(theorem F cgd_within_ ((T G L X class)) #"((pNat T /\ pNat G) /\ (pNat L /\ pNat X)) /\ (pAdd (ms T) L = ms G /\ paLT X (pAdd T L)) -> paLT X G"
			(proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgd_fits_ ((T G N L class)) #"((pNat T /\ pNat G) /\ (pNat N /\ pNat L)) /\ (pAdd (ms T) L = ms G /\ ~ paLT N L) -> ~ paLT (pAdd T N) G"
			(proof (by lia :cert ((1 1) (0 -1)))))
		(define given (str "((" inv #" /\ cgr_none F w) /\ ((pNat O /\ pNat a) /\ pAdd O a = P)) /\ ((pNat T /\ pNat G) /\ (pNat k /\ pAdd (ms T) k = ms G))"))
		(theorem F cgd_takes ((U L C A I F O P T E X Y S G class) (bound w a k x y v n r b s d q m u i h g j set))
			(str given #" -> seq_win T k x -> E. y (pr x y e. cgr_rel I F w G /\ seq_win O a y)")
			(let* ((base (λ (d . path) (apply pth (cons (up (- d 1)) path)))) (in'(Lsyl cgr_winNat (iand (Lsyl anl (Lsyl anl (Lsyl anr anl))) anr))))
				`(exp (Lmpd
					,(mps '(!! cgi_copyOctet v n r b s d q m x) `(Lsyl cgi_copies ,(base 2 'anl 'anl 'anl)) `(iand (Lsyl anl ,in) (iand (Lsyl anl (Lsyl anr ,in))
						(Lsyl cgd_within_ (iand (iand ,(base 2 'anr 'anl) (iand ,(base 2 'anr 'anr 'anl) (Lsyl anl ,in))) (iand ,(base 2 'anr 'anr 'anr) (Lsyl anr (Lsyl anr ,in))))))))
					,(elim '(v n r b s d q m) `(Lsyl (!! eximi y (iand (Lsyl cgr_relI anl) anr)) ,(mps '(!! cgr_takeOld v n r b s d q m x y u i h g j) (base 3 'anl) 'anr)))))))
		(theorem F cgd_least1 ((U L C A I F O P T E X Y S G class) (bound w a k n x y z v r b s d q m u i h g j e set))
			(str inv #" -> E. n (pAdd O n = P /\ ~ paLT (pAdd T n) G)")
			(let* ((h2 (λ (d . path) (apply pth (cons (at d 2) path)))) (inv-at (λ (d) (up (- d 1)))) (n-g (λ (d) `(Lsyl cgr_natG ,(inv-at d))))
					(n-o (λ (d) (h2 d 'anl 'anl 'anl))) (n-a (λ (d) (h2 d 'anl 'anl 'anr))) (n-t (λ (d) (h2 d 'anl 'anr 'anl))) (sum (λ (d) (h2 d 'anr 'anl 'anl 'anl)))
					(n-p (λ (d) `(mpbid (Lsyl obl_natC ,(sum d)) (sylc pAddNat ,(n-o d) ,(n-a d))))) (n-k (λ (d) `(Lsyl indNatCv ,(fst (at d 3)))))
					(none (λ (d) `(Lsyl (!! cgd_noCopy w n e r b s d q m h j) (iand ,(inv-at d) (iand ,(n-p d) ,(snd (at d 4))))))))
				`(Lmpd (Lsyl (!! cgr_halves a e) Lid) ,(elim '(a e)
					`(Lmpd (Lsyl cgd_order_ (iand (iand ,(n-t 2) ,(n-g 2)) (Lsyl cgi_places ,(inv-at 2)))) ,(elim '(k)
						`(!! xPut n ,V (iand (mEqTrd (Lsyl Taddeq2 anr) (Lsyl ,(sum 3) anl)) (mpbird (noteqd (Lsyl word_ltCongL (Lsyl Taddeq2 anr)))
							(Lsyl (Lsyl cgd_fits_ (iand (iand (iand ,(n-t 3) ,(n-g 3)) (iand ,(n-a 3) ,(n-k 3))) (iand ,(snd (at 3 3))
							(!! opsUseNat w (Lsyl pSuccNat ,(n-p 3)) ,(mps '(!! cgc_pigeon x y z) `(iand (iand ,(n-t 4) ,(n-k 4)) (iand ,(n-o 4) ,(n-a 4))) `(iand
								,(all '(x) `(Lsyl (!! cgd_takes w a k x y v n r b s d q m u i h g j) (iand
									(iand (iand ,(inv-at 4) ,(none 4)) (iand (iand ,(n-o 4) ,(n-a 4)) ,(sum 4)))
									(iand (iand ,(n-t 4) ,(n-g 4)) (iand ,(n-k 4) ,(snd (at 4 3)))))))
								,(all '(x y z) `(Lsyl cgr_relInj (iand ,(inv-at 4) ,(none 4)))))))))) anl))))))))))
		(theorem F pub cgd_least ((U L C A I F O P T E X Y S G class) (bound n set)) (str inv #" -> E. n (pAdd O n = P /\ ~ paLT (pAdd T n) G)") (named 'cgd_least1))))
