# A `ref_new` with room for N digits, before any block of the runtime
(define-library (frontend lisp lower proof digitnew)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) set-of-body)
		(only (frontend lisp lower proof makes) run-make body-of has)
		(only (frontend lisp lower proof lets) known-at shl after)
		(only (frontend lisp lower proof digitloop) far-digit)
		(prefix (only (frontend lisp lower proof makes) F) frontend/lisp/lower/proof/makes:)
		(prefix (only (frontend lisp lower proof digitloop) F) frontend/lisp/lower/proof/digitloop:))
	(export F to-size new-digits)
	(begin
		(define F (unit "frontend/lisp/lower/proof/digitnew"))
		(import-unit F frontend/lisp/lower/proof/digitloop:F)
		(import-unit F frontend/lisp/lower/proof/makes:F)

		(define new-text #"E. d (lz_madeAt H G N d X /\ lz_digits d N mz)")
		(def F lz_newDigits ((H G N X class) (dummy d set)) wff new-text)
		(theorem F lnwE ((H G N X class) (bound d set)) (str "lz_newDigits H G N X -> " new-text) 'Lid)
		(theorem F lnwI ((H G N X class) (bound d set)) (str new-text " -> lz_newDigits H G N X") 'Lid)
		(theorem F lnwC ((H G N X D class) (d set)) #"d = D -> (lz_madeAt H G N d X /\ lz_digits d N mz <-> lz_madeAt H G N D X /\ lz_digits D N mz)" (proof (by congr)))
		(theorem F lnwIn ((H G N X D class) (bound d set) (hD #"xSet D")) #"lz_madeAt H G N D X /\ lz_digits D N mz -> lz_newDigits H G N X"
			`(!! opsUse d (La1i hD) (Lsyl (!! lnwI d) ,(ex '(d) '(mpbird (Lsyl lnwC anr) anl)))))
		(theorem F lnwRoomNat ((N class)) "pNat N -> pNat (lz_room N)" 'lz_digitPlaceNat)
		(theorem F lnwObjC ((H G N D class) (o p set)) #"p = o -> (yo_ofObj o = yo_ofObj p /\ lz_counting H G N D p <-> yo_ofObj o = yo_ofObj o /\ lz_counting H G N D o)" (proof (by congr)))
		(theorem F lnwObj ((H G N D class) (o set) (bound p set)) "lz_counting H G N D o -> lz_madeAt H G N D (yo_ofObj o)"
			`(Lsyl (!! ldlMadeI p) ,(put-as 'p 'xSetS `(mpbird (Lsyl lnwObjC anr) (iand ,refl anl)))))
		(theorem F lnwMade ((H G N W class) (o set) (bound d q p set)) #"((lz_storeOnce H /\ lz_storeOk H) /\ yo_makes H mz W o G) /\ (pNat N /\ W = lz_room N) -> lz_newDigits H G N (yo_ofObj o)"
			(let*
				((nat-n (pth 'anr 'anl)) (is (pth 'anr 'anr)) (nat-w `(mpbird (Lsyl bNatCong ,is) (Lsyl lnwRoomNat ,nat-n)))
					(sized `(iand (iand ,nat-w ,nat-n) (mpbird (noteqd (Lsyl word_ltCongL ,is)) (Lsyl ordIrrefl (Lsyl lnwRoomNat ,nat-n))))))
				`(!! opsUse d (Lsyl skv_repSet (iand ,nat-w (La1i ,(num 0))))
					(Lsyl (!! lnwIn q xSetS) (mpbird (Lsyl lnwC anr)
						(Lsyl (iand (Lsyl (!! lnwObj p) (Lsyl lz_countingMade (iand anl ,sized))) (Lsyl lz_digitsZeros ,sized)) anl))))))
		(theorem F pub lz_newDigitsMade ((H G N W class) (o set))
			#"((lz_storeOnce H /\ lz_storeOk H) /\ yo_makes H mz W o G) /\ (pNat N /\ W = lz_room N) -> lz_newDigits H G N (yo_ofObj o)" (named '(!! lnwMade q1 q2 q3)))

		# the 2 lets of the octets W = `lz_room N` for N digits, by NAT-N, a LOW-N below 2^32 and IS-W
		(define (to-size nat-n low-n is-w)
			(λ (k d env go)
				((far-digit nat-n low-n) k d env (λ (env)
					((shl (λ (d) `(Lsyl pSuccNat ,(nat-n d))) (λ (d) `(mpbird (Lsyl bNatCong ,(is-w d)) (Lsyl lz_digitPlaceNat ,(nat-n d))))
							(λ (d) `(mpbird (Lsyl word_ltCongL ,(is-w d)) (Lsyl ldlPlaceLow (iand ,(nat-n d) ,(low-n d)))))
							(λ (d) `(mEqTrd (Lsyl lzPlaceTimes ,(nat-n d)) (opsSym ,(is-w d)))))
						(after 1 k) d env go)))))
		# the `ref_new` K at depth D for the set W of octets, which goes to its block with a new object, O in the store J, and with the values VALS.
		# E are its octets, and GO, 2 deeper, has first `yo_makes` and then what `lz_newDigits` says of them
		(define (new-digits o j e k d env vals runtime stops store nat-n is-w go)
			(let ((to (list-ref k 3)))
				(run-make o j k (known-at env d) (num 0) 'xSetS vals (set-of-body (body-of to)) (has to (runtime d)) (has 1 (runtime d))
					(all-of '(g) `(Lsyl lz_stopsAt ,(stops d)))
					(uses (list e) `(Lsyl (!! lnwE ,e) (Lsyl lz_newDigitsMade (iand (iand ,(store (+ d 1)) anr) (iand ,(nat-n (+ d 1)) ,(is-w (+ d 1))))))
						(all-of '(g) (go (+ d 2)))))))
))
