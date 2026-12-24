# The bodies that end a block, and a branch
(define-library (backend object proof ends)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(backend object proof simtac)
		(backend object proof met)
		(prefix (only (backend object proof values) F) backend/object/proof/values:)
		(prefix (only (backend object proof simnew) F) backend/object/proof/simnew:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/ends"))
		(import-unit F backend/object/proof/values:F)
		(import-unit F backend/object/proof/simnew:F)
		(define tr 'sxd_trSet)
		(define ms2-nat (ms2-set nat))
		(theorem F obl_wordUp ((L A G P Q N X Y class) (t set) (hN #"xSet N") (hX #"xSet X") (hY #"xSet Y"))
			#"obl_env L A G t P Q -> yb_at G Y (yb_bv N) X -> yb_at t (ms (ms Y)) (yb_bv N) X"
			(of-names '((y1 hY)) '(imp ENV (imp (yb_at G y1 T X) (yb_at t (ms (ms y1)) T X))) '(obl_envWord hN hX)))

		# --A branch
		(theorem F obl_srcBranch ((Q C I J class) (h n g r set) (bound c1 i1 j1 k1 set) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"T. -> pr (yo_state h n g (yb_branch C I J)) r e. yo_step Q -> yb_at g C (yb_bv u1) u1 /\ r = pr mz (yo_state h n g I) \/ yb_at g C (yb_bv u1) mz /\ r = pr mz (yo_state h n g J)"
			`(La1i (ax_mp mEqId ,(of-names `((c1 hC) (i1 hI) (j1 hJ) (k1 ,(pS (num 7) 'hC 'hI 'hJ)))
				'(imp (= k1 (yb_branch c1 i1 j1)) (imp (wcel (pr (yo_state h n g k1) r) (yo_step Q))
					(or (and (yb_at g c1 T ONE) (= r (pr ZERO (yo_state h n g i1)))) (and (yb_at g c1 T NONE) (= r (pr ZERO (yo_state h n g j1)))))))
				'obp_branchE))))
		(theorem F pub obl_simBranch ((P D Q L class) (c k j set)) #"yb_layout P D -> obl_sims P D Q L (sx_oBranch c k j)"
			(let* ((form (λ (d . path) (apply pth (cons `(Lsyl obl_formBranch ,(typed d)) path)))) (rest-ty (λ (p) `(sylc ol_termTy ,p ,(binds 2))))
					(text (body-is 2 'obq_termBranch same
						`((c . ,(form 2 'anl)) ((ol_term k e0) . ,(rest-ty (form 2 'anr 'anl))) ((ol_term j e0) . ,(rest-ty (form 2 'anr 'anr))))
						'(sx_bBranch (ol_x c) (ol_term k e0) (ol_term j e0))))
					(case-of (λ (goes bit side)
						`(exp (!! opsUse d1 (La1i ,(pS V V V tr)) ,(mps 'obl_meetsGoes
							(mps `(,goes ,ms2-nat ,tr ,tr) text
								`(iand (iand ,(guard 2) ,(pth (env 2) 'anl 'anl)) ,(mps `(obl_wordUp ,(num 1) ,bit ,nat) (env 2) (pth 'anlr 'anl)))
								(mps 'obl_nextAt (mps 'obl_goodNext `(Lsyl (obl_relGood ,V ,V ,V ,V ,V ,V) (iand ,(pth `(Lsyl obl_inBranch ,(inbody 2)) side) anr)) (store 2)) (env 2)))
							`(sylc xElL (Lsyl xEq2 (mEqTrd ,(pth 'anlr 'anr) (sylc xPairEq ,same (opsSym anr)))) ,(pth (up 2) 'anr))))))))
				(sims `(Lmpd ,(mps `(!! obl_srcBranch c1 i1 j1 k1 ,nat ,tr ,tr) '(La1i tru)
						`(sylc xElL (Lsyl xEq1 ,(congr 'congr_yo_state same same same (mps 'yod_termBranch (form 0 'anl) (form 0 'anr 'anl) (form 0 'anr 'anr)))) ,(step 0)))
					(eord ,(case-of 'obl_goesBranch1 (num 1) 'anl) ,(case-of 'obl_goesBranch0 (num 0) 'anr))))))

		# --An exit: both end, with 1 event
		(theorem F obl_relsEnd ((L A B class)) #"A = mz /\ B = mz -> obl_rels L A B" (named '(orld Lid)))
		(theorem F obl_endRel ((S L class) (b set)) #"b = mz -> pr mz b e. obl_expand S (obl_rel L)"
			`(Lsyl (obl_runEnd ,(num 0)) (Lsyl (!! xRelI a2 b2 ,(num 0) ,V) (!! xPut a2 ,(num 0) (!! xPut b2 ,V
				(iand (iand anlr anr) (Lsyl obl_relsEnd (iand anlr (mEqTrd anr ,(up 2))))))))))
		(define exit-event (pS (num 60) V))
		(theorem F obl_stepExit ((P D C class) (m t w set) (bound m1 t1 c1 w1 set) (hC #"xSet C"))
			#"yb_at t C (yb_bv u40) w -> pr (yb_state m t (linux_amd64_exit C)) (pr (linux_amd64_exitEvent w) mz) e. yb_step P D"
			(of-names `((m1 ,V) (t1 ,V) (c1 hC) (w1 ,V))
				'(imp (yb_at t1 c1 T w1) (wcel (pr (yb_state m1 t1 (linux_amd64_exit c1)) (pr (linux_amd64_exitEvent w1) (mz))) (yb_step P D)))
				'(!! abp_ybExit m1 t1 c1 w1)))
		(theorem F obl_detExit ((P D C class) (m t set) (hC #"xSet C")) #"T. -> abp_ybDet P D t m (linux_amd64_exit C)"
			(named (dis 2 6 (put-names '() '((c hC)) (λ (lf eq) (lf '(= (linux_amd64_exit C) (linux_amd64_exit c)) same))))))
		(theorem F obl_stepFun ((P D K T1 T2 class) (m g set) (hK #"xSet K") (h1 #"xSet T1") (h2 #"xSet T2"))
			#"yb_layout P D -> abp_ybMap g -> abp_ybDet P D g m K -> pr (yb_state m g K) T1 e. yb_step P D -> pr (yb_state m g K) T2 e. yb_step P D -> T1 = T2"
			(of-names '((k hK) (t1 h1) (t2 h2))
				'(imp LAYOUT (imp MAP (imp (abp_ybDet P D g m k) (imp (wcel (pr (yb_state m g k) t1) S) (imp (wcel (pr (yb_state m g k) t2) S) (= t1 t2))))))
				'abp_ybStepFun))
		(theorem F obl_meetsExit ((P D Q L C class) (a b m t w set) (hC #"xSet C"))
			#"(a = yb_state m t (linux_amd64_exit C) /\ (yb_layout P D /\ abp_ybEnv t)) /\ yb_at t C (yb_bv u40) w -> pr b (pr (linux_amd64_exitEvent w) mz) e. yo_step Q -> obl_meets P D Q L a b"
			(let* ((does '(Lsyl (obl_stepExit hC) anlr)) (a-eq (λ (d) (pth (up d) 'anll 'anl)))
					(same-end (mps `(obl_stepFun ,(pS (num 4) (num 3) 'hC) ,(pS V V) ,(pS exit-event (num 0)))
						(pth (up 1) 'anll 'anr 'anl) (pth (up 1) 'anll 'anr 'anr 'anl) '(La1i (ax_mp tru (obl_detExit hC)))
						`(sylc xElL (Lsyl xEq1 ,(a-eq 1)) anr) `(Lsyl ,does anl)))
					(ends `(xInjD ,V ,V ,exit-event ,(num 0) ,same-end)))
				(named `(exp (iand
					(Lsyl (!! obl_canStep p1) ,(put-names '() `((p1 ,(pS exit-event (num 0)))) (λ (lf eq) (lf '(wcel (pr a p1) S) `(sylc xElL (Lsyl xEq1 (opsSym ,(a-eq 0))) ,does)))))
					(!! iald e1 (!! iald c1 (exp ,(put-names '() `((d1 ,(num 0))) (λ (lf eq)
						`(iand ,(lf '(wcel (pr b (pr e1 d1)) (yo_step Q)) `(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(fst ends)))) anlr))
							(sylc xElL (Lsyl xEq1 (opsSym (Lsyl ,(snd ends) anl))) (Lsyl obl_endRel ,(eq 'd1 #f))))))))))))))
		(theorem F obl_srcExit ((Q C class) (h n g r set) (bound c1 k1 w set) (hC #"xSet C"))
			#"T. -> pr (yo_state h n g (linux_amd64_exit C)) r e. yo_step Q -> E. w (yb_at g C (yb_bv u40) w /\ r = pr (linux_amd64_exitEvent w) mz)"
			`(La1i (ax_mp mEqId ,(of-names `((c1 hC) (k1 ,(pS (num 4) (num 3) 'hC)))
				'(imp (= k1 (linux_amd64_exit c1)) (imp (wcel (pr (yo_state h n g k1) r) (yo_step Q)) (ex w (and (yb_at g c1 T w) R))))
				'(!! obp_exitE w)))))
		(theorem F pub obl_simExit ((P D Q L class) (z set)) #"yb_layout P D -> obl_sims P D Q L (sx_oExit z)"
			(let ((form (λ (d) `(Lsyl obl_formExit ,(typed d)))))
				(sims `(Lmpd ,(mps `(!! obl_srcExit c1 k1 w3 ,nat) '(La1i tru)
						`(sylc xElL (Lsyl xEq1 ,(congr 'congr_yo_state same same same `(Lsyl yod_termExit ,(form 0)))) ,(step 0))) ,(elim '(w3)
					(mps `(obl_meetsExit ,ms2-nat)
						`(iand (iand ,(body-is 1 'obq_termExit same `((z . ,(form 1))) '(sx_bExit (ol_x z))) (iand ,(guard 1) ,(pth (env 1) 'anl 'anl)))
							,(mps `(obl_wordUp ,(num 64) ,V ,nat) (env 1) 'anrl))
						'(sylc xElL (Lsyl xEq2 anrr) (Lsyl anr anl))))))))

		# --What is proved as `E. d (r = pr mz d /\ obl_goes ..)`, by the theorem BY with SIDES
		(define (by-goes by sides)
			(sims `(Lmpd ,(mps by `(iand ,sides ,(states-of 0)) (a-is 0) (step 0)) ,(elim '(d3)
				(mps 'obl_meetsGoes 'anrr '(sylc xElL (Lsyl xEq2 anrl) (Lsyl anr anl)))))))
		(theorem F pub obl_simsJump ((X U P D Q L class) (l c set)) #"obl_compiled X U P D Q L -> obl_sims P D Q L (sx_oJump l c)"
			(by-goes '(!! obl_simJump d3) (fst (guard 0))))
		(theorem F pub obl_simsJumpInd ((X U P D Q L class) (y c set)) #"obl_compiled X U P D Q L -> obl_sims P D Q L (sx_oJumpInd y c)"
			(by-goes '(!! obl_simJumpInd d3) (guard 0)))
		(theorem F pub obl_simsNew ((X U P D Q L class) (r b l c z d set)) #"obl_compiled X U P D Q L -> obl_sims P D Q L (sx_oNew r b l c z d)"
			(sims `(Lmpd ,(mps '(!! obl_simNew u3) `(iand ,(fst (guard 0)) ,(states-of 0)) (a-is 0) (step 0)) ,(elim '(u3)
				(mps 'obl_meetsGoes 'anrr `(sylc xElL (Lsyl xEq1 (opsSym ,(b-is 1))) anrl))))))
		(met-let F obl_simsGet obl_letGet ((P D Q L class) (x y i k set)) "yb_layout P D" "x (sx_oGet y i) k"
			(met-lets `(Lmpd ,(mps '(!! obl_goesOnGet d3) `(iand ,(guard 0) ,(states-of 0)) `(iand ,(text-of 0) ,(after-ty 0)) (step 0)) ,(elim '(d3)
				(mps 'obl_metGoes 'anrr '(sylc xElL (Lsyl xEq2 anrl) (Lsyl anr anl)))))))
		))
