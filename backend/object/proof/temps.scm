# Steps of the output that set a name of its own
(define-library (backend object proof temps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend object proof goes) F) backend/object/proof/goes:)
		(prefix (only (backend object proof envs) F) backend/object/proof/envs:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/temps"))
		(import-unit F backend/object/proof/goes:F)
		(import-unit F backend/object/proof/envs:F)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		(def F obl_reads ((L A G P Q Y U X class) (dummy t set)) wff #"A. t (obl_env L A G t P Q -> yb_at t Y U X)")
		(theorem F pub obl_readsWord ((L A G P Q N X class) (a set) (hN #"xSet N") (hX #"xSet X"))
			#"yb_at G a (yb_bv N) X -> obl_reads L A G P Q (ms (ms a)) (yb_bv N) X"
			'(!! iald t (exp (sylc (obl_envWord hN hX) anr anl))))

		(def F obl_then ((S R L A G P Q U X J class) (m b set) (dummy g set)) wff
			#"A. g (obl_env L A G g P Q /\ yb_at g mz U X -> pr (yb_state m g J) b e. obl_expand S R)")
		(theorem F pub obl_tmpGoes
			((P L R L2 A G B E U X F J class) (m t b a set) (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hX #"xSet X")
				(hB #"xSet B") (hE #"xSet E"))
			#"a = yb_state m t (yb_let mz F J) -> (yb_layout P L /\ obl_env L2 A G t B E) /\ (abp_ybFunOp F /\ (yb_op P L F t m (pr U X) m mz /\ pNat X)) -> obl_then (yb_step P L) R L2 A G B E U X J m b -> obl_goes (yb_step P L) R a b"
			(let ((env '(Lsyl anr (Lsyl anl anlr))) (fun '(Lsyl anl (Lsyl anr anlr))) (op '(Lsyl anr (Lsyl anr anlr))))
				`(exp (exp ,(mps `(!! obl_goesLet g ,(num 0) hF hJ (xSetP hU hX)) 'anll
					`(iand (iand (Lsyl anl (Lsyl anl anlr)) (Lsyl anl (Lsyl anl ,env))) (iand ,fun (iand ,(fst op) (La1i (xPairNe hU)))))
					`(!! iald g (exp (Lmpd ,(mps '(obl_envTmp hU hX hB hE) `(Lsyl ,env anl) `(iand anr (Lsyl ,(snd op) anl)))
						(Lsyl (!! eal g) (Lsyl anr anl))))))))))
		(theorem F pub obl_tmpRun
			((P L R L2 A G B E U X F J class) (m t b set) (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hX #"xSet X")
				(hB #"xSet B") (hE #"xSet E"))
			#"(yb_layout P L /\ obl_env L2 A G t B E) /\ (abp_ybFunOp F /\ (yb_op P L F t m (pr U X) m mz /\ pNat X)) -> obl_then (yb_step P L) R L2 A G B E U X J m b -> pr (yb_state m t (yb_let mz F J)) b e. obl_expand (yb_step P L) R"
			(let ((env '(Lsyl anr anll)))
				`(exp ,(mps `(!! obl_runLet g ,(num 0) hF hJ (xSetP hU hX))
					`(iand (iand (Lsyl anl anll) (Lsyl anl (Lsyl anl ,env))) (iand (Lsyl anl anlr) (iand (Lsyl anl (Lsyl anr anlr)) (La1i (xPairNe hU)))))
					`(!! iald g (exp (Lmpd ,(mps '(obl_envTmp hU hX hB hE) `(Lsyl ,env anl) '(iand anr (Lsyl (Lsyl anr (Lsyl anr anlr)) anl)))
						(Lsyl (!! eal g) (Lsyl anr anl)))))))))))
