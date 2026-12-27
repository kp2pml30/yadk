# The start of a block with objects: its types give the widths and what the typing, the rows and the lowering know of the names
(define-library (backend baseline proof downstarts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(backend object proof tac)
		(only (backend baseline proof made) from same sym with)
		(only (backend baseline proof terms) str V)
		(prefix (only (backend baseline proof entered) F) backend/baseline/proof/entered:)
		(prefix (only (backend baseline proof uplists) F) backend/baseline/proof/uplists:)
		(prefix (only (backend baseline proof downargs) F) backend/baseline/proof/downargs:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/downstarts"))
		(import-unit F backend/baseline/proof/entered:F)
		(import-unit F backend/baseline/proof/uplists:F)
		(import-unit F backend/baseline/proof/downargs:F)
		(define z (num 0))
		(define (pair k) `(xSetP ,(num k) ,z))

		# --What the rows know, Y, is what the words say, A, but for the key of rank 2
		(define args "(blr_args E X H)")
		(define (alike x z y) (str "(~ " x " = blr_lispKey -> (pr " x " " z " e. " y " <-> pr " x " " z " e. A))"))
		(def F local blq_extends ((Y A class) (dummy x z set)) wff (str "A. x A. z " (alike "x" "z" "Y")))
		(theorem F blq_extendsC ((Y Z A class)) "Y = Z -> (blq_extends Y A <-> blq_extends Z A)" (proof (by congr)))
		(theorem F blq_alikeC ((Y A P Z class) (x z set)) (str #"x = P /\ z = Z -> (" (alike "x" "z" "Y") " <-> " (alike "P" "Z" "Y") ")") (proof (by congr)))
		(theorem F blq_extendsAt ((Y A P Z class) (hP "xSet P") (hZ "xSet Z")) #"blq_extends Y A /\ ~ P = blr_lispKey -> (pr P Z e. Y <-> pr P Z e. A)"
			(named `(!! opsUse x1 (La1i hP) (!! opsUse z1 (La1i hZ) (Lmpd ,(from 2 'anr) (mpbid (Lsyl blq_alikeC (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl (!! eal z1) (Lsyl (!! eal x1) ,(from 2 'anl)))))))))
		(theorem F blq_extendsSame ((Y A class)) "Y = A -> blq_extends Y A" (named '(!! iald x1 (!! iald z1 (exp (Lsyl ble_memC anl))))))
		(theorem F blq_extendsSet ((A U class)) "T. -> blq_extends (yb_set A blr_lispKey U) A"
			(named `(!! iald x1 (!! iald z1 (exp (ibid
				(exp (Lmpd (Lsyl (bi1i (obl_setAt ,V ,V)) anr) (eord (exp (sylc absurd ,(from 2 'anr) anrl)) (exp anrr))))
				(exp (Lsyl (bi2i (obl_setAt ,V ,V)) (orrd (iand anlr anr))))))))))
		(theorem F blq_knowsExtends ((Bs H E X B Y class)) (str "blp_knows Bs H E X B Y -> blq_extends Y " args)
			(named `(Lmpd Lid (eord
				(exp ,(with 's1 'anr (with 'n1 'anr (with 'w1 'anr '(mpbird (Lsyl blq_extendsC (Lsyl anr anr)) (Lsyl blq_extendsSet (La1i tru)))))))
				(exp (Lsyl blq_extendsSame (Lsyl anr anr)))))))

		# --Of a name below 2^12 that is only whether it is an argument with an object
		(define (as-arg p z) (str "((blr_isArg E X " p #" /\ " z #" = pr u1 mz) \/ (~ blr_isArg E X " p #" /\ " z " = pr mz mz))"))
		(theorem F blq_keyNames ((N class)) "pNat N -> ~ N = ms N" (proof (by lia)))
		(theorem F blq_knownRow ((E X H Y P Z class) (hP "xSet P") (hZ "xSet Z")) (str "blq_extends Y " args #" /\ blr_isKnown P -> (pr P Z e. Y <-> " (as-arg "P" "Z") ")")
			(named `(bitrd (Lsyl (blq_extendsAt hP hZ) (iand anl (Lsyl blr_keyFar anr))) (bitrd (La1i (!! blr_argsIs x1 z1 hP hZ)) (ibid
				(exp (Lmpd anr (eord (exp anrr) (exp (sylc absurd (Lsyl anl anr) ,(from 2 'anr))))))
				(exp (orld (iand anlr anr))))))))

		# --The lowering
		(define kinds #"(blz_kinds S E X /\ blr_single X)")
		(define extends (str "blq_extends Y " args))
		(define (types-of p) `(Lsyl anl (Lsyl blz_kindsList ,p)))
		(theorem F blq_startTold ((E X H Y S class)) (str kinds #" /\ " extends " -> blq_told (ol_params S (sx_B1 sx_Z)) Y")
			(let* ((name (at 2 1)) (by-type `(Lsyl blq_paramsKnown (iand ,(from 3 'anl) (iand (Lsyl anl ,(at 3 1)) (Lsyl anl (Lsyl anr (Lsyl anr ,(at 3 1))))))))
					(values (λ (k) `(xInjD ,V ,V ,(num k) ,z ,(from 1 'anr 'anr)))) (arg (from 1 'anr 'anl)))
				(named `(iand (sylc ol_paramsTy ,(types-of 'anll) (La1i ,(sxb-isnat 1))) (!! iald y1 (!! iald t1 (!! iald x1 (exp (exp
					(Lmpd (mpbid (Lsyl (blq_knownRow sxd_natvSet (xSetP ,V ,V)) (iand ,(from 2 'anr) (Lsyl blq_isRow (Lsyl anr ,name)))) anr) (eord
						(exp (Lmpd ,by-type (eord (exp (orld (iand ,(fst (values 1)) anrr))) (exp (sylc absurd (Lsyl anl anr) ,arg)))))
						(exp (Lmpd ,by-type (eord (exp (sylc absurd ,arg (Lsyl anl anr))) (exp (orrd (orrd (iand ,(fst (values 0)) anrr))))))))))))))))))

		# --The typing: 1 parameter, at the place J
		(define (param-row w z) (str "((pr (pAdd u2 (ms J)) " w " e. d /\\ pr (ms J) " z #" e. Y) /\ blq_param t " w " " z ")"))
		(theorem F blq_paramRowC ((J Y W Z class) (d t w z set)) (str #"w = W /\ z = Z -> (" (param-row "w" "z") " <-> " (param-row "W" "Z") ")") (proof (by congr)))
		(theorem F blq_paramPut ((J Y W Z class) (d t set) (bound w z set) (hW "xSet W") (hZ "xSet Z")) (str (param-row "W" "Z") " -> E. w E. z " (param-row "w" "z"))
			`(!! xPut w hW (!! xPut z hZ (mpbird (Lsyl blq_paramRowC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F blq_oneUpLia ((N class)) "pNat N -> ms N = pAdd u1 N" (proof (by lia)))
		(theorem F blq_widthIsC ((T W Z class) (m n set)) #"m = n -> (T = sx_oBv m /\ (W = natv m /\ Z = pr mz mz) <-> T = sx_oBv n /\ (W = natv n /\ Z = pr mz mz))" (proof (by congr)))
		(theorem F blq_someWidth ((T class) (n set) (bound m set)) #"T = sx_oBv n -> E. m (T = sx_oBv m /\ (natv n = natv m /\ pr mz mz = pr mz mz))"
			`(!! xPut m ,V (mpbird (Lsyl blq_widthIsC anr) (iand anl (iand ,same ,same)))))
		(theorem F blq_codeIsC ((T class) (r s set)) #"r = s -> (T = sx_oCodeOf r /\ (mz = mz /\ pr mz mz = pr mz mz) <-> T = sx_oCodeOf s /\ (mz = mz /\ pr mz mz = pr mz mz))" (proof (by congr)))
		(theorem F blq_someCode ((T class) (s set) (bound r set)) #"T = sx_oCodeOf s -> E. r (T = sx_oCodeOf r /\ (mz = mz /\ pr mz mz = pr mz mz))"
			`(!! xPut r ,V (mpbird (Lsyl blq_codeIsC anr) (iand anl (iand ,same ,same)))))
		(define placed (str#"(((blr_single X /\ pr J x e. X) /\ (pNat J /\ paLT J E)) /\ (" extends #" /\ blr_isKnown (ms J))) /\ d = blq_widths X E"))
		(theorem F blq_paramMade ((E X H Y J class) (d t x set) (bound w z set) (hJ "xSet J")) (str "(" placed #") /\ blz_kind t x -> E. w E. z " (param-row "w" "z"))
			(let* ((g (λ (d) (from d 'anl))) (word (λ (d) (pth (g d) 'anl 'anl 'anl))) (place (λ (d) (pth (g d) 'anl 'anl 'anr))) (row (λ (d) (pth (g d) 'anl 'anr))) (up1 (λ (d) `(Lsyl blq_oneUpLia ,(fst (place d)))))
					(made (λ (d w-set z-set nat wide arg param)
						`(Lsyl (!! blq_paramPut w z ,w-set ,z-set) (iand (iand
							(Lsyl (blq_widthsArg hJ ,V ,w-set) (iand ,(snd (g d)) (iand (iand ,nat ,(place d)) (iand ,(snd (word d)) ,wide))))
							(mpbird (Lsyl (blq_knownRow (obl_msSetC hJ) ,z-set) ,(row d)) ,arg)) ,param))))
					(no-arg (λ (d narrow) `(orrd (iand (mtd (Lsyl blq_narrowNot ,narrow) (exp (Lsyl blq_argWord (iand (iand ,(word (+ d 1)) (iand ,(fst (place (+ d 1))) ,(up1 (+ d 1)))) anr)))) ,same)))))
				(named `(Lmpd anr (eord
					(exp ,(made 1 (num 64) (pair 1) `(La1i ,(bkM-nat 64)) `(orrd (orld (iand anrr ,same)))
						`(orld (iand (Lsyl (blq_isArgSet hJ) (iand ,(place 1) (iand ,(up1 1) (mpbid (Lsyl ble_elC (iand ,same anrr)) ,(snd (word 1)))))) ,same)) `(orld (iand anrl (iand ,same ,same)))))
					(eord
						(exp ,(with 'n1 'anr (let ((narrow '(Lsyl anr (Lsyl anl (Lsyl anl anr)))) (n '(Lsyl anlr anr)))
							(made 2 'sxd_natvSet (pair 0) `(Lsyl natvNat (Lsyl anl ,n)) `(orld (iand ,narrow (Lsyl anr ,n))) (no-arg 2 narrow) '(orrd (orld (Lsyl (!! blq_someWidth m1) (Lsyl anr anr))))))))
						(exp ,(with 's1 'anr (let* ((zero '(Lsyl anlr anr)) (narrow `(Lsyl blq_zeroNarrow ,zero)))
							(made 2 z (pair 0) '(La1i pZeroNat) `(orld (iand ,narrow ,(sym zero))) (no-arg 2 narrow) `(orrd (orrd (Lsyl (!! blq_someCode r1) (Lsyl anr anr))))))))))))))
		(theorem F blq_fewLia ((J E class)) #"(pNat J /\ paLT J E) /\ (pNat E /\ paLT E u400) -> pNat (ms J) /\ paLT (ms J) u1000" (proof (by lia :cert (#false ((0 1) (1 1))))))
		(theorem F blq_shortC ((E L class)) "L = E -> (paLT L u400 <-> paLT E u400)" (proof (by congr)))
		(define start (str "((" kinds #" /\ " extends #") /\ blq_short S)"))
		(theorem F blq_startParams ((E X H Y S class) (d set)) (str start #" /\ d = blq_widths X E -> blq_params S d Y")
			(let* ((all (λ (d) (from d 'anl 'anl))) (listed `(Lsyl blz_kindsList ,(pth (all 2) 'anl 'anl))) (types (fst listed)) (len (snd listed))
					(at-b `(Lmpd anr (Lsyl (!! blq_kindsAt x1 ,V ,V ,V) ,(pth (all 1) 'anl 'anl))))
					(place `(Lsyl anl (Lsyl (!! blp_typesEachAt t1 c1 ,V) (iand (Lsyl blp_typesOf ,types) ,(from 1 'anr)))))
					(nat `(Lsyl natvNat ,(fst place))) (less `(mpbid (Lsyl ordLtCongR ,len) ,(snd place)))
					(few `(iand (mpbid (Lsyl blq_isNatC ,len) (Lsyl natvNat (sylc list_lenTy ,types (La1i sxt_OTySized)))) (mpbid (Lsyl blq_shortC ,len) ,(from 2 'anl 'anr)))))
				(named `(!! iald b1 (!! iald t1 (!! ialda c1 ,(with 'x1 at-b
					`(Lsyl (!! blq_paramMade w1 z1 sxd_natvSet) (iand
						(iand (iand (iand (iand ,(snd (fst (all 2))) (Lsyl anl anr)) (iand ,nat ,less)) (iand ,(snd (all 2)) (Lsyl blq_fewLia (iand (iand ,nat ,less) ,few)))) ,(from 2 'anr))
						(Lsyl anr anr))))))))))

		# --All of it
		(theorem F blq_keepsSame ((D class)) "T. -> blq_keeps D D" (named '(!! iald y1 (!! ialda w1 anrr))))
		(theorem F blq_seesSame ((Y class)) "T. -> blq_sees Y Y" (named '(!! iald z1 (La1i biid))))
		(theorem F blq_knowsSame ((V class)) "T. -> blq_knows V V" (named '(!! iald y1 (!! ialda z1 anrr))))
		(theorem F pub blq_startReady ((Bs H B E X Y S N class) (d set) (hN "xSet N"))
			(str "(((" kinds #" /\ blp_knows Bs H E X B Y) /\ blq_short S) /\ d = blq_widths X E) /\ (pNat N /\ pr blc_names N e. H) -> "
				#"blq_params S d Y /\ blq_ready N Y d Y d Y (ol_params S (sx_B1 sx_Z))")
			(let ((extends `(Lsyl blq_knowsExtends ,(from 0 'anl 'anl 'anl 'anr))) (kinds (from 0 'anl 'anl 'anl 'anl)))
				`(iand (Lsyl blq_startParams (iand (iand (iand ,kinds ,extends) ,(from 0 'anl 'anl 'anr)) ,(from 0 'anl 'anr)))
					(iand (iand (Lsyl blq_keepsSame (La1i tru)) (Lsyl blq_knowsSame (La1i tru))) (iand (Lsyl blq_startTold (iand ,kinds ,extends))
						(iand (iand anrl (mpbird (Lsyl (blq_extendsAt ,(num 4096) hN) (iand ,extends (La1i (ax_mp ,(bkM-nat 4096) blq_keyNames)))) (Lsyl (blr_argsKeep hN) anrr)))
							(Lsyl blq_seesSame (La1i tru))))))))
	))
