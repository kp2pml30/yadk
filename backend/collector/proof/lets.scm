# The lets and dos of a body, beside the memory of the collector
(define-library (backend collector proof lets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(only (backend object proof simtac) V nat mps congr elim guard a-is b-is step)
		(prefix (only (backend collector proof jumps) F) backend/collector/proof/jumps:)
		(prefix (only (backend collector proof stays) F) backend/collector/proof/stays:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/lets"))
		(import-unit F backend/collector/proof/jumps:F)
		(import-unit F backend/collector/proof/stays:F)
		(define str string-append)
		(define tr 'sxd_trSet)
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		(define lowered-set `(xSetP ,from-set ,tr))

		# -- The blocks that an op may name

		(theorem F cgl_matchedAt ((X Y Z S class) (k set) (bound b r t set) (hS "xSet S"))
			#"cgm_matched X Y Z /\ pr b (pr S k) e. yod_prog X -> E. r E. t ((sx_isList__OTy r /\ S = sxd_from1 (yod_ty r)) /\ pr (ms b) (cgm_lowered Y r t) e. Z)"
			`(!! opsUse w1 (La1i (xSetP hS ,V)) (Lmpd ,(mps '(!! cgp_matchedAt b w1 r t) 'anll '(sylc xElL (Lsyl xEq2 (opsSym anr)) anlr))
				(!! eximd r (!! eximd t (exp (iand
					(iand ,(pth 'anr 'anl 'anl 'anl 'anl) (Lsyl anl (xInjD hS ,V ,from-set ,tr (mEqTrd (opsSym anlr) ,(pth 'anr 'anr 'anl)))))
					,(pth 'anr 'anr 'anr))))))))
		(theorem F cgl_codes ((X Y Z D class)) "cgm_matched X Y Z -> obl_codes (obl_words X D) Z D"
			`(!! iald s (!! iald b (!! iald w (exp (exp (Lmpd (Lsyl (!! obl_wordsE k1) anr) (!! opsElim k1 (exp
				(Lmpd (Lsyl (!! cgl_matchedAt b r t ,from-set) (iand ,(up 3) anrl)) ,(elim '(r t)
					`(mpbird (!! exeqd k (Lsyl congr_yb_blockAt (iand ,same (iand ,same (iand (Lsyl sxd_from1Eq (Lsyl congr_sxd_ty (Lsyl congr_obl_sig
							(Lsyl obl_from1Inj (iand (iand ,(at 4 1) ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr)))))) (iand ,same ,same))))))
						(Lsyl (!! obl_blockIn k obl_msSet ,tr) (iand ,(snd (at 4 3)) anrr))))))))))))))
		(theorem F cgl_addrIs ((X Y Z D class) (bound b s k r w j set))
			#"cgm_matched X Y Z /\ yb_layout Z D -> pr b (pr s k) e. yod_prog X -> E. r E. w E. j (((sx_isList__OTy r /\ s = sxd_from1 (yod_ty r)) /\ obl_entry (obl_words X D) (pr s b) w) /\ (pr (ms b) (pr (sxd_from1 (sxd_ty (obl_sig r))) j) e. Z /\ pr (ms b) w e. D))"
			(let ((block (at 3 2)))
				`(exp (Lmpd (Lsyl (!! cgl_matchedAt b r1 t ,V) (iand anll anr)) ,(elim '(r1 t)
					`(Lmpd (Lsyl (!! obl_blockWord w1 obl_msSet ,lowered-set) (iand ,(pth (up 2) 'anr) anrr)) ,(elim '(w1)
						(put-names '() `((r ,V) (w ,V) (j ,tr)) (λ (lf eq) (lf
							'(and (and (and (sx_isList__OTy r) (= s (sxd_from1 (yod_ty r)))) (obl_entry (obl_words X D) (pr s b) w)) (and (wcel (pr (ms b) (pr (sxd_from1 (sxd_ty (obl_sig r))) j)) Z) (wcel (pr (ms b) w) D)))
							`(iand (iand ,(fst block) (iand (Lsyl obl_wordBits anrr) (sylc xElL (Lsyl xEq1 (Lsyl xEq1 (opsSym ,(pth block 'anl 'anr))))
									(Lsyl obl_wordsI (iand ,(pth block 'anl 'anl) (iand (sylc xElL (sylc xPairEq ,same (Lsyl xEq1 ,(pth block 'anl 'anr))) ,(at 3 1)) anrl))))))
								(iand ,(snd block) anrl))))))))))))
		(theorem F cgl_ready ((X Y Z D class)) #"cgm_matched X Y Z /\ yb_layout Z D -> obl_ready Z D (yod_prog X) (obl_words X D)"
			(named '(iand (iand anr (Lsyl cgl_codes anl)) (!! iald b1 (!! iald s1 (!! iald k1 (!! cgl_addrIs b1 s1 k1 r1 w1 j1)))))))

		# -- The state after an op

		(theorem F cgl_meets ((G wff) (P D Q R R2 class) (a z set) (bound a1 e1 d1 c1 set)
				(h #"(G /\ pr z (pr e1 d1) e. yo_step Q) /\ pr a1 d1 e. R -> pr a1 d1 e. R2"))
			"G -> obl_metBy P D Q R a z -> cgm_meets P D Q R2 a z"
			(named `(exp (iand (Lsyl obl_metUb anr) (!! iald e1 (!! iald c1 (exp (Lmpd (Lmpd anr (Lsyl (!! obl_metE e1 c1 d1) anlr))
				(!! eximd d1 (exp (iand anrl (Lmpd anrr (Lsyl (!! obl_expandMore a1 h) (iand (Lsyl anl ,(up 2)) anrl))))))))))))))
		(define extra (λ (i) (str "cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v " i " p q")))
		(theorem F cgl_extraOp ((E L C S A P Q X F class) (i n g v j m c set) (hF "xSet F"))
			#"cgm_extra E L C S A i P Q /\ obl_fitsEnv g -> yo_op X F i n g v j m c -> cgm_extra E L C S A j P Q"
			(of-names '((f1 hF)) '(imp BEFORE (imp (yo_op X f1 i n g v j m c) AFTER)) 'cgm_extraStep))
		(define (stepped s)
			(str "((" (extra "i") #" /\ obl_fitsEnv g) /\ sx_isOTerm (" s ")) -> pr (yo_state i n g (yod_term (" s "))) (pr e d) e. yo_step Q -> E. j E. y (" (extra "j") #" /\ d = pr j y)"))
		(define (after-step step env-set)
			(let ((op (at 3 3)))
				`(exp (!! opsUse r1 (La1i (xSetP ,V ,V)) (Lmpd
					,(mps `(!! ,step v2 n2 i2 e2 yod_opSet) `(iand ,(pth (up 2) 'anr) ,same) '(sylc xElL (Lsyl xEq2 (opsSym anr)) anlr))
					,(elim '(v2 n2 i2 e2) (put-names '() `((j ,V) (y (xSetP ,V (xSetP ,env-set ,tr)))) (λ (lf eq)
						(lf '(and (cgm_extra w L C H v j p q) (= d (pr j y)))
							`(iand ,(mps '(cgl_extraOp yod_opSet)(pth (up 3) 'anl) (fst op))
								,(snd `(xInjD ,V ,V ,V ,(pS V V env-set tr) (mEqTrd (opsSym ,(at 3 2)) ,(pth op 'anr 'anr))))))))))))))
		(theorem F cgl_letStep ((R L Q class) (w v p q i n g e d x f k set) (bound j y set)) (stepped "sx_oLet x f k") (after-step 'obl_letStep `(abp_setSet ,V (xSetP ,nat ,V))))
		(theorem F cgl_doStep ((R L Q class) (w v p q i n g e d f k set) (bound j y set)) (stepped "sx_oDo f k") (after-step 'obl_doStep V))

		# the relation after it, at the text of the rest of the body
		(theorem F cgl_afterRel ((R Y L E class) (k w v p q j y c d set))
			(str #"(((sx_isOTerm k /\ ol_fits k = sx_True) /\ cg_fits (sx_arg2 Y) k = sx_True) /\ (" (extra "j") #" /\ d = pr j y)) /\ pr c d e. obl_after L v p q E (cg_term Y k E) k -> pr c d e. cgm_at R Y L w")
			(let* ((states (λ path (apply pth (cons 'anr path)))) (g-set V)
					(same-store (fst `(xInjD ,V ,(pS V V tr) ,V ,V (mEqTrd (opsSym ,(states 'anr 'anr)) ,(pth 'anl 'anl 'anr 'anr))))))
				`(Lmpd (Lsyl (!! obl_afterE a1 b1) anr) ,(foldr (λ (x p) `(!! opsElim ,x ,p))
					`(exp (sylc xElL (sylc xPairEq (opsSym ,(states 'anr 'anl)) (opsSym ,(states 'anr 'anr)))
						(Lsyl (cgp_atI ,g-set) (iand (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,(states 'anl 'anl)) ,(pth 'anl 'anl 'anl 'anr))
							(iand ,(states 'anl 'anr) (mpbird ,(congr 'congr_cgm_extra same same same same same same-store same same) ,(pth 'anl 'anl 'anr 'anl)))))))
					'(m t h n g)))))

		# -- The simulation, D facts after the states and the step of the ghost

		(define (states . path) (λ (d . more) (apply pth (cons (up d) (cons 'anlr (cons 'anl (append path more)))))))
		(define inbody (states 'anl 'anl))
		(define typed (states 'anl 'anl 'anl 'anl))
		(define binds (states 'anl 'anl 'anr 'anl))
		(define env-fits (states 'anl 'anl 'anr 'anr 'anr))
		(define fits (states 'anl 'anr))
		(define stored (states 'anr 'anl))
		(define held (states 'anr 'anr))
		(define (compiled d . path) (apply pth (append (list (guard d) 'anl 'anr) path)))
		(define (program d) (compiled d 'anr 'anl 'anl))
		(define (ready d) `(Lsyl cgl_ready (iand ,(compiled d 'anl 'anl) ,(pth (guard d) 'anr 'anl))))
		(define (set-by p) `(Lsyl sx_indSet ,p))
		(generate F (λ (env mutation)
			(let ((term (λ (name vars t) (equation env
						(list name (append '(Y) (append vars '(E))) (list '(ws_isSet Y) (list 'sx_isOTerm t) '(ws_isSet E)) (list 'cg_term 'Y t 'E)) 'ol_term 'ol_x 'cg_let 'cg_do 'ol_result)))
					(fits (λ (name vars t) (equation env (list name (cons 'A vars) (list '(ws_isSet A) (list 'sx_isOTerm t)) (list 'cg_fits 'A t))))))
				(list (term 'cgl_termLet '(X P K) '(sx_oLet X P K)) (term 'cgl_termDo '(P K) '(sx_oDo P K))
					(fits 'cgl_fitsLet '(X P K) '(sx_oLet X P K)) (fits 'cgl_fitsDo '(P K) '(sx_oDo P K))))))
		(define (rest-fits eq d) `(mEqTrd (opsSym ,(mps eq (set-by (pth `(Lsyl sx_isProgramInv ,(program d)) 'anr 'anr 'anl)) (typed d))) ,(fits d)))
		(define given #"((cgm_roomed R /\ cgm_compiled X Y Z R N) /\ (yb_layout Z D /\ yb_low (natv (sx_arg1 R)) D))")
		(define (sims s) (str given " -> cgm_sims Z D (yod_prog X) R Y (obl_words X D) (" s ")"))
		# MET with ANY is what the arena gives, TERM-EQ and FITS-EQ are of the lowering, STEP is that of the ghost. F-TY and K-TY are the
		# types of the op and of the rest of the body, K-FITS that the rest fits, E-TY the type of the binds there
		(define (by-op any met term-eq fits-eq step f-ty k-ty k-fits e-ty)
			(let* ((j-ty (mps 'cg_termTy (program 0) (k-ty 0) e-ty))
					(text `(mEqTrd ,(a-is 0) ,(congr 'congr_yb_state same same
						`(Lsyl congr_sxd_term ,(mps term-eq (set-by (program 0)) (typed 0) (set-by (binds 0))))))))
				`(!! cgp_simsI w0 a0 z0 e0 m0 t0 i0 n0 g0 v0 p0 q0 r0 (Lmpd
					,(mps met j-ty (mps any f-ty (ready 0))
						`(iand (iand ,(inbody 0) ,(stored 0)) (iand (iand ,text ,j-ty) ,(b-is 0))) 'anr)
					(!! cgl_meets a1 e1 d1 c1 (Lmpd
						,(mps `(!! ,step j1 y1) `(iand (iand ,(held 2) ,(env-fits 2)) ,(typed 2)) `(sylc xElL (Lsyl xEq1 ,(b-is 2)) anlr))
						,(elim '(j1 y1) `(Lsyl cgl_afterRel (iand (iand (iand (iand ,(k-ty 3) ,(k-fits 3)) ,(rest-fits fits-eq 3)) anr) anlr)))))))))
		(define (let-part . path) (λ (d) (apply pth (cons `(Lsyl obl_formLet ,(typed d)) path))))
		(define (do-part . path) (λ (d) (apply pth (cons `(Lsyl obl_formDo ,(typed d)) path))))
		(theorem F pub cgm_simsLet ((X Y Z R N D class) (x f k set)) (sims "sx_oLet x f k")
			(let ((f-ty ((let-part 'anr 'anl) 0)))
				(by-op 'obl_anyLet 'obl_letsE 'cgl_termLet 'cgl_fitsLet 'cgl_letStep f-ty (let-part 'anr 'anr)
					(λ (d) (snd `(Lsyl obl_fitsLet ,(fst (inbody d)))))
					`(sylc sx_isList_Cons (Lsyl sx_isOBind_el (sylc sx_isOBind_kBind ,((let-part 'anl) 0) (Lsyl ol_resultTy ,f-ty))) ,(binds 0)))))
		(theorem F pub cgm_simsDo ((X Y Z R N D class) (f k set)) (sims "sx_oDo f k")
			(by-op 'obl_anyDo 'obl_dosE 'cgl_termDo 'cgl_fitsDo 'cgl_doStep ((do-part 'anl) 0) (do-part 'anr)
				(λ (d) (pth `(Lsyl obl_inDo ,(inbody d)) 'anl 'anr)) (binds 0)))
		))
