# A relation that has the next step of the program in it
(define-library (backend collector proof ahead)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V nat mps congr elim)
		(prefix (only (backend collector proof split) F) backend/collector/proof/split:)
		(prefix (only (backend collector proof walk) F) backend/collector/proof/walk:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/ahead"))
		(import-unit F backend/collector/proof/split:F)
		(import-unit F backend/collector/proof/walk:F)
		(define str string-append)
		(def F cgmk_ahead ((P R class) (dummy a b s set)) class #"relationClass a b (E. s (pr b (pr mz s) e. yo_step P /\ pr a s e. R))")
		(def F local cgmk_next ((P R A B class) (dummy s set)) wff #"E. s (pr B (pr mz s) e. yo_step P /\ pr A s e. R)")
		(define F (congr-lemmas F '((cgmk_next 4 #t))))
		(theorem F cgmk_aheadAt ((P R class) (a b set) (bound a1 b1 set)) #"pr a b e. cgmk_ahead P R <-> cgmk_next P R a b"
			(named `(ibii
				(Lsyl (!! eex a1 (!! eex b1 (mpbid ,(congr 'congr_cgmk_next same same 'anll 'anlr) anr))) (!! xRelE a1 b1 ,V ,V))
				(Lsyl (!! xRelI a1 b1 ,V ,V) (!! xPut a1 ,V (!! xPut b1 ,V (iand (iand anlr anr) (mpbird ,(congr 'congr_cgmk_next same same 'anlr 'anr) ,(up 2)))))))))
		(theorem F cgmk_nextE ((P R class) (a b set) (bound s set)) #"cgmk_next P R a b -> E. s (pr b (pr mz s) e. yo_step P /\ pr a s e. R)" 'Lid)
		(theorem F cgmk_nextI ((P R class) (a b s set)) #"pr b (pr mz s) e. yo_step P /\ pr a s e. R -> cgmk_next P R a b"
			(named `(!! xPut s1 ,V (iand (mpbird ,(congr 'congr_wcel `(sylc xPairEq ,same (sylc xPairEq ,same anr)) same) ,(pth (up 1) 'anl))
				(mpbird ,(congr 'congr_wcel `(sylc xPairEq ,same anr) same) ,(pth (up 1) 'anr))))))

		(theorem F cgmk_aheadRun ((S P R class) (c b set) (bound a s set))
			#"pr c b e. obl_expand S (cgmk_ahead P R) -> E. s (pr b (pr mz s) e. yo_step P /\ pr c s e. obl_expand S R)"
			(named `(Lmpd (Lsyl (bi1i (!! obl_expandAt a)) Lid) (!! opsElim a (exp (Lmpd (Lsyl (!! cgmk_nextE s) (Lsyl (bi1i (!! cgmk_aheadAt a1 b1)) anrr))
				(!! eximd s (exp (iand anrl (Lsyl (bi2i (!! obl_expandAt a)) (Lsyl (!! iex a) (iand (Lsyl anl anlr) anrr))))))))))))
		(theorem F pub cgmk_aheadGoes ((S P R class) (a b set) (bound s set))
			#"obl_goes S (cgmk_ahead P R) a b -> E. s (pr b (pr mz s) e. yo_step P /\ obl_goes S R a s)"
			(named `(!! eex c (Lmpd (Lsyl (!! cgmk_aheadRun a1 s) anr) (!! eximd s (exp (iand anrl (Lsyl (!! iex c) (iand (Lsyl anl anl) anrr)))))))))
		(theorem F cgmk_aheadBy1 ((S P R class) (c b s set) (bound a set))
			#"pr b (pr mz s) e. yo_step P -> pr c s e. obl_expand S R -> pr c b e. obl_expand S (cgmk_ahead P R)"
			(named `(exp (Lsyl (bi2i (!! obl_expandAt a)) (Lmpd (Lsyl (bi1i (!! obl_expandAt a)) anr)
				(!! eximd a (exp (iand anrl (Lsyl (bi2i (!! cgmk_aheadAt a1 b1)) (Lsyl cgmk_nextI (iand anll anrr)))))))))))
		(theorem F pub cgmk_aheadBy ((S P R A class) (b s set) (hA #"xSet A"))
			#"pr b (pr mz s) e. yo_step P /\ pr A s e. obl_expand S R -> pr A b e. obl_expand S (cgmk_ahead P R)"
			(named `(Lmpd anr (Lsyl ,(of-names '((c hA)) '(imp (wcel (pr b (pr (mz) s)) (yo_step P)) (imp (wcel (pr c s) (obl_expand S R)) (wcel (pr c b) (obl_expand S (cgmk_ahead P R))))) '(!! cgmk_aheadBy1 a1)) anl))))
		(theorem F pub cgmk_aheadLeads ((P0 L0 P R W M G class) (b s set) (hM #"xSet M") (hG #"xSet G"))
			#"pr b (pr mz s) e. yo_step P /\ cgr_leads P0 L0 R W M G s -> cgr_leads P0 L0 (cgmk_ahead P R) W M G b"
			(named `(Lmpd anr (!! eximd i (exp (iand anrl (Lmpd anrr (!! eximd j (exp (iand anrl
				(exp (Lsyl (cgmk_aheadBy ,(pS 'hM (pS 'hG V))) (iand (Lsyl anl (Lsyl anl anll)) (Lmpd anr ,(pth 'anlr 'anr)))))))))))))
		))))
