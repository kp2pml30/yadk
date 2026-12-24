# The length of a list of types, and how many `any`s it can have
(define-library (backend collector proof tallies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V nat mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend object proof leword) F) backend/object/proof/leword:)
		(prefix (only (backend collector proof ranks) F) backend/collector/proof/ranks:)
		(prefix (only (backend collector proof picks) F) backend/collector/proof/picks:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/tallies"))
		(import-unit F backend/collector/proof/ranks:F)
		(import-unit F backend/collector/proof/picks:F)
		(import-unit F backend/object/proof/leword:F)
		(define str string-append)

		# --1 position more in front
		(theorem F cgpk_ltUp_ ((J N class)) #"(pNat J /\ pNat N) /\ paLT J N -> paLT (ms J) (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F cgpk_ltDown_ ((J N class)) #"(pNat J /\ pNat N) /\ paLT (ms J) (ms N) -> paLT J N" (proof (by lia :cert ((0 1)))))
		(theorem F cgpk_ltFirst_ ((N class)) #"pNat N -> paLT mz (ms N)" (proof (by lia)))
		(theorem F cgpk_belowMs ((N class) (i j set)) #"(pNat N /\ i = ms j) /\ finiteNat j -> (word_below N j <-> word_below (ms N) i)"
			(let ((is '(Lsyl anr anll)) (nats '(iand (Lsyl indNatCv anlr) (Lsyl anl anll))))
				`(ibid
					(exp (iand (bytes_catFin (Lsyl pSuccNat (Lsyl indNatCv anlr)) (opsSym ,is))
						(mpbird (Lsyl word_ltCongL ,is) (Lsyl cgpk_ltUp_ (iand ,nats anrr)))))
					(exp (iand anlr (Lsyl cgpk_ltDown_ (iand ,nats (mpbid (Lsyl word_ltCongL ,is) anrr))))))))
		(theorem F cgpk_fillsMap ((S R class)) "cgc_fills S R -> abp_ybMap S" (named 'anl))
		(theorem F cgpk_fillsCons ((V M N class) (bound i x y j u set) (hV #"xSet V")) #"cgc_fills M N /\ pNat N -> cgc_fills (sxd_cons V M) (ms N)"
			(let ((at-cons '(!! sxd_consAt j)) (dom (λ (d) `(Lsyl (!! cge_fillsAt j x) ,(pth (up d) 'anl)))) (n-nat (λ (d) (pth (up d) 'anr))))
				(named `(Lsyl (!! cge_fillsMake i x y) (iand (Lsyl obl_mapCons (Lsyl cgpk_fillsMap anl)) ,(all '(i) `(ibid
					(!! opsElim x (exp (Lmpd (Lsyl (bi1i ,at-cons) anr) (eord
						(exp (iand (bytes_catFin (La1i pZeroNat) (opsSym anrl)) (mpbird (Lsyl word_ltCongL anrl) (Lsyl cgpk_ltFirst_ ,(n-nat 2)))))
						(!! opsElim j (exp (Lmpd (mpbid ,(dom 2) (Lsyl (!! iex x) anrr))
							(exp (mpbid (Lsyl cgpk_belowMs (iand (iand ,(n-nat 3) (Lsyl anl anlr)) (Lsyl anl anr))) anr)))))))))
					(exp (casesd
						(exp (!! xPut x hV (mpbird (La1i ,at-cons) (orld (iand anlr anr)))))
						(exp (Lmpd (Lsyl (!! obl_pred j u) (iand (Lsyl anl anlr) anr)) (!! opsElim j (exp
							(Lmpd (mpbird ,(dom 3) (mpbird (Lsyl cgpk_belowMs (iand (iand ,(n-nat 3) ,(pth 'anr 'anl 'anr)) ,(pth 'anr 'anl 'anl))) ,(at 3 1)))
								(!! eximd x (exp (mpbird (La1i ,at-cons) (orrd (Lsyl (!! iex j) (iand ,(pth 'anl 'anr 'anl 'anr) anr))))))))))))))))))))

		# --All lists
		(define len "(natv (list_len N))")
		(define (count b) (str "(natv (cg_count " b " N))"))
		(define anys (count "sx_True"))
		(define others (count "sx_False"))
		(define counted (str "(pNat " len #" /\ (pNat " anys #" /\ pNat " others #")) /\ (~ paLT " len " " anys #" /\ ~ paLT " len " " others ")"))
		(def F local cgpk_tally ((N class)) wff (str "cgc_fills (yod_ty N) " len #" /\ (" counted ")"))
		(define count-eq `(Lsyl natvEq ,(mps 'cg_countEq same 'Lid)))
		(define (below n) `(noteqd ,(congr 'congr_paLT '(Lsyl natvEq list_lenEq) n)))
		(theorem F cgpk_tallyEq ((A B class)) "A = B -> (cgpk_tally A <-> cgpk_tally B)"
			`(aneqd ,(congr 'congr_cgc_fills 'congr_yod_ty '(Lsyl natvEq list_lenEq))
				(aneqd (aneqd (Lsyl obl_natC (Lsyl natvEq list_lenEq)) (aneqd (Lsyl obl_natC ,count-eq) (Lsyl obl_natC ,count-eq))) (aneqd ,(below count-eq) ,(below count-eq)))))
		(theorem F cgpk_tallyNil () "cgpk_tally sx_Nil"
			(let* ((none (λ (eq) `(mEqTrd (La1i (ax_mp (ax_mp sx_isList_Nil ,eq) natvEq)) (La1i natv_Z)))) (zero (λ (eq) `(mpbird (Lsyl obl_natC ,eq) (La1i pZeroNat))))
					(least (λ (eq) `(mpbird (noteqd ,(congr 'congr_paLT '(La1i cgv_lenNil) eq)) (La1i (ordIrrefl ,(bkM-nat 0)))))) (yes (none 'cgv_eq_TrueNil)) (no (none 'cgv_eq_FalseNil)))
				`(ax_mp tru (iand (mpbird ,(congr 'congr_cgc_fills '(La1i yod_tyNil) '(La1i cgv_lenNil)) (Lsyl cge_fillsNone (iand (La1i cge_emptyZero) ,same)))
					(iand (iand ,(zero '(La1i cgv_lenNil)) (iand ,(zero yes) ,(zero no))) (iand ,(least yes) ,(least no)))))))
		(theorem F cgpk_ifOver_ ((Y W class)) #"(pNat Y /\ pNat W) /\ ~ paLT W Y -> ~ paLT (ms W) (ms Y)" (proof (by lia :cert ((0 1)))))
		(theorem F cgpk_ifSame_ ((Y W class)) #"(pNat Y /\ pNat W) /\ ~ paLT W Y -> ~ paLT (ms W) Y" (proof (by lia :cert ((0 1)))))
		(theorem F cgpk_ifOver ((p wff) (Y W class)) #"(pNat Y /\ pNat W) /\ ~ paLT W Y -> ~ paLT (ms W) (ws_if p (ms Y) Y)"
			`(casesd (exp (mpbird (noteqd ,(congr 'congr_paLT same '(Lsyl ws_ifT anr))) (Lsyl cgpk_ifOver_ anl)))
				(exp (mpbird (noteqd ,(congr 'congr_paLT same '(Lsyl ws_ifF anr))) (Lsyl cgpk_ifSame_ anl)))))
		(theorem F cgpk_tallyCons ((o l set) (bound s i x y j u set)) #"(sx_isOTy o /\ sx_isList__OTy l) /\ cgpk_tally l -> cgpk_tally (sx_Cons o l)"
			(let* ((len-is '(Lsyl anl (Lsyl cgv_lenCons anl))) (len-nat '(Lsyl anr (Lsyl cgv_lenCons anl))) (is (λ (count) `(Lsyl (!! ,count s) anl)))
					(old (λ (side) (pth 'anr 'anr 'anl 'anr side))) (bound-by (λ (side) (pth 'anr 'anr 'anr side)))
					(nat-of (λ (count side) `(mpbird (Lsyl obl_natC ,(is count)) (Lsyl cgv_ifNat ,(old side)))))
					(least (λ (count side) `(mpbird (noteqd ,(congr 'congr_paLT len-is (is count))) (Lsyl cgpk_ifOver (iand (iand ,(old side) ,len-nat) ,(bound-by side)))))))
				`(iand (mpbird ,(congr 'congr_cgc_fills '(Lsyl (imp yod_tyCons) anl) len-is) (Lsyl (!! cgpk_fillsCons i x y j u sxd_trSet) (iand (Lsyl anl anr) ,len-nat)))
					(iand (iand (mpbird (Lsyl obl_natC ,len-is) (Lsyl pSuccNat ,len-nat)) (iand ,(nat-of 'cgv_countAny 'anl) ,(nat-of 'cgv_countOther 'anr)))
						(iand ,(least 'cgv_countAny 'anl) ,(least 'cgv_countOther 'anr))))))
		(theorem F cgpk_tallied ((N class) (bound w v o l s i x y j u set)) "sx_isList sxt_OTy N -> cgpk_tally N"
			`(Lsyl (!! sx_abE w v cgpk_tallyEq) (!! sx_isListInd o l (ax_mp cgpk_tallyNil (ax_mp sx_Nil_set (!! sx_abI w v cgpk_tallyEq)))
				(exp (exp (sylc (!! sx_abI w v cgpk_tallyEq) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
					(Lsyl (!! cgpk_tallyCons s i x y j u) (iand (iand (Lsyl sx_isOTy_elE (Lsyl sx_elOf anll)) (Lsyl sx_isList__OTyMem anlr)) (Lsyl (!! sx_abE w v cgpk_tallyEq) (Lsyl sx_elOf anr))))))))))
		(theorem F pub cgpk_typesFill ((N class)) (str "sx_isList sxt_OTy N -> cgc_fills (yod_ty N) " len) (named '(Lsyl anl (!! cgpk_tallied w v o l s i x y j u))))
		(theorem F pub cgpk_counts ((N class)) (str "sx_isList sxt_OTy N -> " counted) (named '(Lsyl anr (!! cgpk_tallied w v o l s i x y j u))))
		))
