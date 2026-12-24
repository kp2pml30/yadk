# The words of the blocks of the program, by a layout of the output
(define-library (backend object proof codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(prefix (only (backend object proof blocks) F) backend/object/proof/blocks:)
		(prefix (only (backend object proof moves) F) backend/object/proof/moves:)
		(prefix (only (backend object proof newstore) F) backend/object/proof/newstore:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/codes"))
		(import-unit F backend/object/proof/blocks:F)
		(import-unit F backend/object/proof/moves:F)
		(import-unit F backend/object/proof/newstore:F)
		(define V 'xSetS)
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		(define lowered-set `(xSetP ,from-set sxd_trSet))
		(define key-set`(xSetP ,from-set ,V))

		(def F obl_words ((X D class) (dummy p w s b k set)) class
			#"relationClass p w (E. s E. b E. k ((sx_isList__OTy s /\ p = pr (sxd_from1 (yod_ty s)) b) /\ (pr b (pr (sxd_from1 (yod_ty s)) k) e. yod_prog X /\ pr (ms b) w e. D)))")
		(theorem F pub obl_from1Inj ((S T class)) #"(sx_isList__OTy S /\ sx_isList__OTy T) /\ sxd_from1 (yod_ty S) = sxd_from1 (yod_ty T) -> S = T"
			'(Lsyl obl_tysInj (iand anl (Lsyl obl_sameFrom (Lsyl obl_sameEq anr)))))
		(theorem F obl_wordsE ((X D class) (s b w set) (bound k set))
			#"pr (pr (sxd_from1 (yod_ty s)) b) w e. obl_words X D -> E. k (pr b (pr (sxd_from1 (yod_ty s)) k) e. yod_prog X /\ pr (ms b) w e. D)"
			(let ((key `(xInjD ,from-set ,V ,from-set ,V (mEqTrd (opsSym anll) ,(pth 'anr 'anl 'anr)))))
				(named `(Lmpd (!! xRelE p1 w1 ,key-set ,V) ,(elim '(p1 w1) `(Lmpd anrr (Lsyl (!! opsElim s1 (!! opsElim b1 (!! eximd k (exp (iand
						(sylc xElL (sylc xPairEq (opsSym ,(snd key)) (Lsyl xEq1 (opsSym ,(fst key)))) (Lsyl anl anrr))
						(sylc xElL (sylc xPairEq (Lsyl Tsuceq (opsSym ,(snd key))) anlr) (Lsyl anr anrr))))))) anrl)))))))
		(theorem F obl_wordsI ((X D class) (s b w k set))
			#"sx_isList__OTy s /\ (pr b (pr (sxd_from1 (yod_ty s)) k) e. yod_prog X /\ pr (ms b) w e. D) -> pr (pr (sxd_from1 (yod_ty s)) b) w e. obl_words X D"
			(named `(Lsyl (!! xRelI p1 w1 ,key-set ,V) (!! xPut p1 ,key-set (!! xPut w1 ,V (iand (iand anlr anr)
				,(put-names '() `((s1 ,V) (b1 ,V) (k1 ,V)) (λ (lf eq) (lf
					'(and (and (sx_isList__OTy s1) (= p1 (pr (sxd_from1 (yod_ty s1)) b1))) (and (wcel (pr b1 (pr (sxd_from1 (yod_ty s1)) k1)) (yod_prog X)) (wcel (pr (ms b1) w1) D)))
					`(iand (iand ,(pth (up 2) 'anl) anlr) (iand ,(pth (up 2) 'anr 'anl) (sylc xElL (sylc xPairEq ,same (opsSym anr)) ,(pth (up 2) 'anr 'anr)))))))))))))

		(theorem F obl_blockIn ((P L S K B class) (w set) (bound k set) (hB #"xSet B") (hK #"xSet K"))
			#"pr B w e. L /\ pr B (pr S K) e. P -> E. k yb_blockAt P L S w k"
			(named (put-names '() '((k hK)) (λ (lf eq) (lf '(yb_blockAt P L S w k)
				(put-names '() '((b1 hB)) (λ (lf2 eq2) (lf2 '(and (wcel (pr b1 w) L) (wcel (pr b1 (pr S K)) P)) 'Lid))))))))
		(theorem F obl_matchedAt ((X Z U S class) (k set) (bound b r t set) (hS #"xSet S"))
			#"(obl_matched X /\ Z = sxd_cons U (sxd_prog (ol_blocks X))) /\ pr b (pr S k) e. yod_prog X -> E. r E. t ((sx_isList__OTy r /\ S = sxd_from1 (yod_ty r)) /\ pr (ms b) (obl_loweredOf r t) e. Z)"
			`(!! opsUse w1 (La1i (xSetP hS ,V)) (Lmpd
				(Lmpd (sylc xElL (Lsyl xEq2 (opsSym anr)) anlr) (Lsyl (!! eal w1) (Lsyl (!! eal b) ,(pth 'anl 'anl 'anl))))
				(!! eximd r (!! eximd t (exp (iand
					(iand ,(pth 'anr 'anl 'anl 'anl) (Lsyl anl (xInjD hS ,V ,from-set sxd_trSet (mEqTrd (opsSym anlr) ,(pth 'anr 'anr 'anl)))))
					(mpbird (Lsyl obl_elR ,(pth 'anl 'anl 'anl 'anr)) (Lsyl (obl_consAfter ,lowered-set) ,(pth 'anr 'anr 'anr))))))))))

		(theorem F pub obl_wordsAre ((X D Z U class)) #"obl_matched X /\ Z = sxd_cons U (sxd_prog (ol_blocks X)) -> obl_codes (obl_words X D) Z D"
			`(!! iald s (!! iald b (!! iald w (exp (exp (Lmpd (Lsyl (!! obl_wordsE k1) anr) (!! opsElim k1 (exp
				(Lmpd (Lsyl (!! obl_matchedAt b r t ,from-set) (iand ,(up 3) anrl)) ,(elim '(r t)
					`(mpbird (!! exeqd k (Lsyl congr_yb_blockAt (iand ,same (iand ,same (iand (Lsyl sxd_from1Eq (Lsyl congr_sxd_ty (Lsyl congr_obl_sig
							(Lsyl obl_from1Inj (iand (iand ,(at 4 1) ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr)))))) (iand ,same ,same))))))
						(Lsyl (!! obl_blockIn k obl_msSet sxd_trSet) (iand ,(snd (at 4 3)) anrr))))))))))))))

		(theorem F obl_matchedAtS ((X Z U class) (b s k set) (bound r t set))
			#"(obl_matched X /\ Z = sxd_cons U (sxd_prog (ol_blocks X))) /\ pr b (pr s k) e. yod_prog X -> E. r E. t ((sx_isList__OTy r /\ s = sxd_from1 (yod_ty r)) /\ pr (ms b) (obl_loweredOf r t) e. Z)"
			`(!! opsUse b1 (La1i ,V) (Lmpd (Lsyl (!! obl_matchedAt b1 r t ,V) (iand (Lsyl anl anl) (sylc xElL (Lsyl xEq1 (opsSym anr)) anlr)))
				(!! eximd r (!! eximd t (exp (iand anrl (sylc xElL (Lsyl xEq1 (Lsyl Tsuceq anlr)) anrr))))))))
		(theorem F obl_blockWord ((P D B V class) (bound w set) (hB #"xSet B") (hV #"xSet V")) #"yb_layout P D /\ pr B V e. P -> E. w (pr B w e. D /\ word_below word_mod64 w)"
			`(sylc ,(of-names '((b1 hB) (v1 hV)) '(imp LAYOUT (imp (wcel (pr b1 v1) P) (ex w (and (wcel (pr b1 w) D) BELOW)))) '(!! abpD_layoutB b1 v1 w)) anl anr))
		(theorem F obl_wordBits((w set)) #"word_below word_mod64 w -> yb_bits u40 w"
			`(iand (La1i (iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64)))) (iand (Lsyl indNatCv anl) (Lsyl (bi2i (ordLtCongR abp_pow64)) anr))))
		(theorem F pub obl_addrIs ((X D Z U class) (b s k set) (bound r w j set))
			#"(obl_matched X /\ Z = sxd_cons U (sxd_prog (ol_blocks X))) /\ yb_layout Z D -> pr b (pr s k) e. yod_prog X -> E. r E. w E. j (((sx_isList__OTy r /\ s = sxd_from1 (yod_ty r)) /\ obl_entry (obl_words X D) (pr s b) w) /\ (pr (ms b) (pr (sxd_from1 (sxd_ty (obl_sig r))) j) e. Z /\ pr (ms b) w e. D))"
			(let* ((entry (λ (d) `(Lsyl obl_wordsI (iand ,(pth (at d 2) 'anl 'anl) (iand (sylc xElL (sylc xPairEq ,same (Lsyl xEq1 ,(pth (at d 2) 'anl 'anr))) ,(at d 1)) anrl))))))
				`(exp (Lmpd (Lsyl (!! obl_matchedAtS r1 t) (iand (Lsyl anl anl) anr)) ,(elim '(r1 t)
					`(Lmpd (Lsyl (!! obl_blockWord w1 obl_msSet ,lowered-set) (iand ,(pth (up 2) 'anr) anrr)) ,(elim '(w1)
						(put-names '() `((r ,V) (w ,V) (j sxd_trSet)) (λ (lf eq) (lf
							'(and (and (and (sx_isList__OTy r) (= s (sxd_from1 (yod_ty r)))) (obl_entry (obl_words X D) (pr s b) w)) (and (wcel (pr (ms b) (pr (sxd_from1 (sxd_ty (obl_sig r))) j)) Z) (wcel (pr (ms b) w) D)))
							`(iand (iand ,(pth (at 3 2) 'anl) (iand (Lsyl obl_wordBits anrr) (sylc xElL (Lsyl xEq1 (Lsyl xEq1 (opsSym ,(pth (at 3 2) 'anl 'anr)))) ,(entry 3))))
								(iand ,(pth (at 3 2) 'anr) anrl))))))))))))
		))
