# The step of the output that sets a name of the program
(define-library (backend object proof lets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend object proof temps) F) backend/object/proof/temps:)
		(prefix (only (backend object proof words) F) backend/object/proof/words:)
		(prefix (only (backend object proof ops) F) backend/object/proof/ops:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/lets"))
		(import-unit F backend/object/proof/temps:F)
		(import-unit F backend/object/proof/words:F)
		(import-unit F backend/object/proof/ops:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		# --Values, the form I of obl_val with the terms SPECS for its names
		(define (form i specs t p) (named (dis i 4 (put-names '() specs (λ (lf eq) (lf t p))))))
		(theorem F obl_valWordT ((L A N X class) (hN #"xSet N") (hX #"xSet X")) #"T. -> obl_val L A (pr (yb_bv N) X) (pr (yb_bv N) X)"
			(form 0 '((n hN) (x hX)) '(and (= (pr (yb_bv N) X) (pr (yb_bv n) x)) (= (pr (yb_bv N) X) (pr (yb_bv n) x))) `(iand ,same ,same)))
		(theorem F pub obl_valWordI ((L A N X class) (hN #"xSet N") (hX #"xSet X")) #"obl_val L A (pr (yb_bv N) X) (pr (yb_bv N) X)"
			'(ax_mp tru (obl_valWordT hN hX)))
		(theorem F pub obl_valObjI ((L A O W class) (hO #"xSet O") (hW #"xSet W"))
			#"obl_entry A O W -> obl_val L A (pr yo_any (yo_ofObj O)) (pr (yb_bv u40) W)"
			(form 2 '((o hO) (w hW))
				'(and (obl_entry A o w) (and (= (pr (yo_any) (yo_ofObj O)) (pr (yo_any) (yo_ofObj o))) (= (pr (yb_bv (u40)) W) (pr (yb_bv (u40)) w))))
				`(iand Lid (iand ,same ,same))))
		(theorem F pub obl_valOfCodeI ((L A S B W class) (hS #"xSet S") (hB #"xSet B") (hW #"xSet W"))
			#"obl_entry L (pr S B) W -> obl_val L A (pr yo_any (yo_ofCode S B)) (pr (yb_bv u40) W)"
			(form 3 '((s hS) (b hB) (w hW))
				'(and (obl_entry L (pr s b) w)
					(and (= (pr (yo_any) (yo_ofCode S B)) (pr (yo_any) (yo_ofCode s b))) (= (pr (yb_bv (u40)) W) (pr (yb_bv (u40)) w))))
				`(iand Lid (iand ,same ,same))))
		(theorem F pub obl_valCodeI ((L A B W class) (s set) (hB #"xSet B") (hW #"xSet W"))
			#"sx_isList__OTy s /\ obl_entry L (pr (sxd_from1 (yod_ty s)) B) W -> obl_val L A (pr (yb_code (sxd_from1 (yod_ty s))) B) (pr (yb_code (sxd_from1 (sxd_ty (obl_sig s)))) W)"
			(form 1 `((t ,V) (b hB) (w hW))
				'(and (and (sx_isList__OTy t) (obl_entry L (pr (sxd_from1 (yod_ty t)) b) w))
					(and (= (pr (yb_code (sxd_from1 (yod_ty s))) B) (pr (yb_code (sxd_from1 (yod_ty t))) b))
						(= (pr (yb_code (sxd_from1 (sxd_ty (obl_sig s)))) W) (pr (yb_code (sxd_from1 (sxd_ty (obl_sig t)))) w))))
				`(iand Lid (iand ,same ,same))))

		# --Steps
		(def F obl_next ((S R L A G P Q K class) (m b set) (dummy g set)) wff
			#"A. g (obl_env L A G g P Q -> pr (yb_state m g K) b e. obl_expand S R)")
		(theorem F obl_nextAt ((S R L A G P Q K class) (m b t set)) #"obl_next S R L A G P Q K m b -> obl_env L A G t P Q -> pr (yb_state m t K) b e. obl_expand S R"
			`(exp (!! opsUse g (La1i ,V) (sylc xElL (Lsyl xEq1 (Lsyl congr_yb_state (iand ,same (iand anr ,same)))) ,(mps '(!! eal g) 'anll
				`(mpbird (Lsyl congr_obl_env (iand ,same (iand ,same (iand ,same (iand anr (iand ,same ,same)))))) anlr))))))
		(theorem F pub obl_letGoes
			((P D R L A G B E F K V U Y class) (a b m t x set) (hF #"xSet F") (hK #"xSet K") (hV #"xSet V") (hU #"xSet U")
				(hY #"xSet Y") (hB #"xSet B") (hE #"xSet E"))
			#"a = yb_state m t (yb_let (ms (ms x)) F K) -> yb_layout P D /\ (obl_env L A G t B E /\ ~ x = mz) -> obl_does P D F t m U Y /\ obl_val L A V (pr U Y) -> obl_next (yb_step P D) R L A (yb_set G x V) B E K m b -> obl_goes (yb_step P D) R a b"
			(let ((lay (pth (up 2) 'anr)) (does '(Lsyl anl anlr)))
				`(exp (exp (exp ,(mps '(!! obl_goesLet g obl_ms2Set hF hK (xSetP hU hY)) '(Lsyl anl anll)
					`(iand (iand (Lsyl anl ,lay) (Lsyl anll (Lsyl anl (Lsyl anr ,lay)))) (iand (Lsyl anl ,does) (iand (Lsyl anrl ,does) (La1i (xPairNe hU)))))
					`(!! iald g (exp ,(mps '(obl_nextAt) 'anlr
						(mps '(obl_envSet hV hU hY hB hE) `(Lsyl (Lsyl anr ,lay) anl)
							`(iand anr (iand (Lsyl (Lsyl anrr ,does) anl) (Lsyl (Lsyl anr anlr) anl)))))))))))))
		# from a step to the state it starts in
		(define (as-run set goes)
			`(exp (exp (!! opsUse a (La1i (xSetP ,V (xSetP ,V ,set))) (sylc xElL (Lsyl xEq1 anr) (Lsyl obl_goesRun ,(mps goes 'anr (up 3) (pth (up 2) 'anr) 'anlr)))))))
		(theorem F pub obl_letRun
			((P D R L A G B E F K V U Y class) (b m t x set) (hF #"xSet F") (hK #"xSet K") (hV #"xSet V") (hU #"xSet U")
				(hY #"xSet Y") (hB #"xSet B") (hE #"xSet E"))
			#"yb_layout P D /\ (obl_env L A G t B E /\ ~ x = mz) -> obl_does P D F t m U Y /\ obl_val L A V (pr U Y) -> obl_next (yb_step P D) R L A (yb_set G x V) B E K m b -> pr (yb_state m t (yb_let (ms (ms x)) F K)) b e. obl_expand (yb_step P D) R"
			(as-run (pS (num 5) 'obl_ms2Set 'hF 'hK) '(obl_letGoes hF hK hV hU hY hB hE)))
		(theorem F pub obl_doGoes ((P D R L A G B E F K class) (a b m n t set) (hF #"xSet F") (hK #"xSet K"))
			#"a = yb_state m t (yb_do F K) -> yb_layout P D /\ obl_env L A G t B E -> abp_ybFunOp F /\ yb_op P D F t m mz n mz -> obl_next (yb_step P D) R L A G B E K n b -> obl_goes (yb_step P D) R a b"
			(let ((lay (pth (up 2) 'anr)))
				`(exp (exp (exp ,(mps '(obl_goesDo hF hK) '(Lsyl anl anll) `(iand (iand (Lsyl anl ,lay) (Lsyl anll (Lsyl anr ,lay))) anlr)
					(mps 'obl_nextAt 'anr `(Lsyl anr ,lay))))))))
		(theorem F pub obl_doRun ((P D R L A G B E F K class) (b m n t set) (hF #"xSet F") (hK #"xSet K"))
			#"yb_layout P D /\ obl_env L A G t B E -> abp_ybFunOp F /\ yb_op P D F t m mz n mz -> obl_next (yb_step P D) R L A G B E K n b -> pr (yb_state m t (yb_do F K)) b e. obl_expand (yb_step P D) R"
			(as-run (pS (num 6) 'hF 'hK) '(obl_doGoes hF hK)))))
