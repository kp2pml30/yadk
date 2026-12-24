# From the block that loads the values of a target to the program in that target
(define-library (backend collector proof rejoined)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(only (backend collector proof walktac) bv64)
		(prefix (only (backend collector proof rooted) F) backend/collector/proof/rooted:)
		(prefix (only (backend collector proof reached) F) backend/collector/proof/reached:)
		(prefix (only (backend collector proof reload) F) backend/collector/proof/reload:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/rejoined"))
		(import-unit F backend/collector/proof/rooted:F)
		(import-unit F backend/collector/proof/reached:F)
		(import-unit F backend/collector/proof/reload:F)
		(define str string-append)
		(define word (pS bv64 V))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define (from1 s) `(ax_mp ,s sxd_from1Set))

		# --The environment of the output has numbers
		(define numbered "E. t E. x (v = pr t x /\\ pNat x)")
		(theorem F cgrj_natCons1 ((X M class) (bound a v t x j set) (hX "xSet X")) (str #"((pNat X /\ abp_ybNat M) /\ pr a v e. cgr_w X M) -> " numbered)
			`(Lmpd (Lsyl (bi1i (!! sxd_consAt j)) anr) (eord
				(exp ,(put-names '() `((t ,bv64) (x hX)) (λ (lf eq) (lf '(and (= v (pr t x)) (pNat x)) '(iand anrr (Lsyl anl anll))))))
				(!! opsElim j (exp ,(mps '(!! cgr_nats j v t x) '(Lsyl anr anll) 'anrr))))))
		(theorem F cgrj_envCons ((X M class) (hX "xSet X")) #"pNat X /\ abp_ybEnv M -> abp_ybEnv (cgr_w X M)"
			(named `(iand (Lsyl obl_mapCons anrl) ,(all '(a v) '(exp (Lsyl (!! cgrj_natCons1 a v t x j hX) (iand (iand (Lsyl anl anl) (Lsyl anrr anl)) anr)))))))
		(theorem F cgrj_natFrom1 ((M class) (bound a v t x j set)) (str #"abp_ybNat M /\ pr a v e. sxd_from1 M -> " numbered)
			`(Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anr) (!! opsElim j (exp ,(mps '(!! cgr_nats j v t x) 'anll 'anrr)))))
		(theorem F cgrj_envFrom ((M class)) "abp_ybEnv M -> abp_ybEnv (sxd_from1 M)"
			(named `(iand (Lsyl obl_mapFrom1 anl) ,(all '(a v) '(exp (Lsyl (!! cgrj_natFrom1 a v t x j) (iand (Lsyl anr anl) anr)))))))

		# --The ghost's arguments and the values for them
		(define both #"(cgr_values Z D T H /\ cgr_shown L A E H)")
		(theorem F cgrj_shownTo ((L A E H class) (bound j v w set)) "cgr_shown L A E H -> pr j v e. E -> E. w (obl_val L A v w /\\ pr j w e. H)" (named `(Lsyl ,(inst '(j v)) anl)))
		(theorem F cgrj_shownOf ((L A E H class) (bound j w v set)) "cgr_shown L A E H -> pr j w e. H -> E. v (obl_val L A v w /\\ pr j v e. E)" (named `(Lsyl ,(inst '(j w)) anr)))
		(theorem F cgrj_sized ((Z D T H class) (bound j u w n set))
			#"cgr_values Z D T H -> pr j (pr u w) e. H -> yb_bits u40 w /\ A. n (u = yb_bv n -> yb_bits n w)"
			(named `(exp (Lsyl (iand anl (Lsyl anl anr)) (Lmpd anr (Lsyl ,(inst '(j u w)) (Lsyl anr anl)))))))
		(theorem F cgrj_bitsNat ((N X class)) "yb_bits N X -> pNat X" 'anrl)
		(theorem F cgrj_natAt ((Z D T L A E H class) (bound j w v a b t x n set)) (str both #" /\ pr j w e. H -> E. t E. x (w = pr t x /\ pNat x)")
			`(Lmpd ,(mps '(!! cgrj_shownOf j w v) 'anlr 'anr) (!! opsElim v (exp (Lmpd (Lsyl (!! obl_valPair a b t x) anrl) (!! opsElim a (!! opsElim b
				(!! eximd t (!! eximd x (exp (iand (Lsyl anr anrl)
					(Lsyl cgrj_bitsNat (Lsyl anl ,(mps '(!! cgrj_sized j t x n) (pth (up 1) 'anl 'anl 'anl) `(sylc xElL (Lsyl xEq2 (Lsyl anr anrl)) ,(pth (up 1) 'anl 'anr))))))))))))))))
		(theorem F cgrj_nat ((Z D T L A E H class)) (str both " -> abp_ybNat H") (named (all '(j w) '(exp (!! cgrj_natAt j w v a b t x n)))))
		(theorem F cgrj_sizedWord ((Z D T H class) (bound j x n u set)) "cgr_values Z D T H -> pr j (pr (yb_bv n) x) e. H -> yb_bits n x"
			`(exp (!! opsUse u (La1i ,(pS (num 0) V)) (Lmpd anr (Lsyl (!! eal n) (Lsyl anr ,(mps '(!! cgrj_sized j u x n) 'anll '(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym anr))) anlr))))))))
		(theorem F cgrj_fitsAt ((Z D T L A E H class) (bound j v x n w u set)) (str "((" both #" /\ pr j v e. E) /\ v = pr (yb_bv n) x) -> yb_bits n x")
			`(Lmpd ,(mps '(!! cgrj_shownTo j v w) '(Lsyl anr anll) 'anlr) (!! opsElim w (exp ,(mps '(!! cgrj_sizedWord j x n u) (pth (up 1) 'anl 'anl 'anl)
				`(sylc xElL (Lsyl xEq2 (Lsyl (obl_valWord ,V ,V) (mpbid ,(congr 'congr_obl_val same same '(Lsyl anr anl) same) anrl))) anrr))))))
		(theorem F cgrj_fits ((Z D T L A E H class)) (str both " -> obl_fitsEnv (sxd_from1 E)")
			(named (all '(y v) `(exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anr) (!! opsElim j (exp ,(all '(n x) '(exp (Lsyl (!! cgrj_fitsAt j v x n w u) (iand (iand (Lsyl anl (Lsyl anl anl)) (Lsyl anrr anl)) anr)))))))))))

		# --The names
		(theorem F cgrj_deep ((V1 V2 H class) (j x w set)) #"x = ms j /\ pr j w e. H -> pr (ms (ms x)) w e. sxd_from1 (sxd_cons V1 (sxd_cons V2 H))"
			(named `(Lsyl (!! cgr_fromOf a b (obl_msSetC obl_msSet) ,V) (iand (Lsyl Tsuceq (Lsyl Tsuceq (opsSym anl)))
				(Lsyl (!! cgr_nextOf a b obl_msSet ,V) (iand ,same (Lsyl (obl_consAfter ,V) anr)))))))
		(theorem F cgrj_names ((L A E H V1 V2 class)) "cgr_shown L A E H -> obl_names L A (sxd_from1 E) (sxd_from1 (sxd_cons V1 (sxd_cons V2 H)))"
			(named (all '(x v) `(exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anr) (!! opsElim j (exp (Lmpd ,(mps '(!! cgrj_shownTo j v w) 'anll 'anrr)
				(!! eximd w (exp (iand anrl (Lsyl cgrj_deep (iand (Lsyl anrl anl) anrr)))))))))))))
		(define ms0 '(ax_mp tru cgr_ms0))
		(define words "(sxd_from1 (cgr_w p (cgr_w q H)))")
		(theorem F cgrj_env ((Z D T L A E H class) (p q set)) (str both #" /\ (pNat p /\ pNat q) -> obl_env L A (sxd_from1 E) " words " p q")
			`(iand (iand
					(Lsyl cgrj_envFrom (Lsyl (cgrj_envCons ,V) (iand anrl (Lsyl (cgrj_envCons ,V) (iand anrr (iand (Lsyl cgr_valuesFun anll) (Lsyl cgrj_nat anl)))))))
					(Lsyl cgrj_names anlr))
				(La1i (iani (cgr_from ,(num 0) ,word ,ms0 (cgr_first ,word))
					(cgr_from ,(num 1) ,word (ax_mp tru cgr_ms1) (cgr_next ,(num 0) ,word ,ms0 (cgr_first ,word)))))))

		# --From the ghost to the program, at the start of a block
		(theorem F cgrj_byGhost ((T R Y L A class) (o w b z set) (hA "xSet A")) "cgf_states o w b z -> pr A z e. obl_expand T (cgm_at R Y L w) -> pr A b e. obl_expand T (cgm_rel R Y L)"
			(of-names '((a hA)) '(imp (cgf_states o w b z) (imp (wcel (pr a z) (obl_expand T (cgm_at R Y L w))) (wcel (pr a b) (obl_expand T (cgm_rel R Y L))))) 'cgm_byGhost))
		(theorem F cgrj_okBy1 ((P D R Y L I G class) (o w m b z set) (hG "xSet G")) #"cgf_states o w b z /\ cgr_ok P D (cgm_at R Y L w) I m G z -> cgr_ok P D (cgm_rel R Y L) I m G b"
			(named `(Lmpd anr (!! eximd j (exp (iand anrl (exp ,(mps `(cgrj_byGhost ,(pS V 'hG V)) (pth (up 2) 'anl) `(Lmpd anr ,(pth (up 1) 'anr 'anr))))))))))
		(theorem F cgrj_okBy ((P D R Y L I G Z class) (o w m b z set) (hG "xSet G")) #"(z = Z /\ cgf_states o w b z) /\ cgr_ok P D (cgm_at R Y L w) I m G Z -> cgr_ok P D (cgm_rel R Y L) I m G b"
			`(Lsyl (cgrj_okBy1 hG) (iand anlr (mpbird ,(congr 'congr_cgr_ok same same same same same same 'anll) anr))))
		(theorem F cgrj_leadsBy ((P L R I W M G B class) (hI "xSet I")) #"pr I W e. L /\ cgr_ok P L R I M G B -> cgr_leads P L R W M G B"
			(put-names '() '((i hI)) (λ (lf eq) (lf '(and (wcel (pr i W) L) (cgr_ok P L R i M G B)) 'Lid))))
		(theorem F cgrj_entered ((X Y Z R D L K G T class) (w m i n v p q j set) (bound s set) (hK "xSet K") (hG "xSet G") (hT "xSet T"))
			(str #"((cgm_matched X Y Z /\ obl_fitsEnv G) /\ yo_enters (yod_prog X) K G j) /\ ((obl_store m n i L v p q /\ obl_env L v G T p q) /\ cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q) -> "
				#"E. s ((sx_isList__OTy s /\ yb_types G = sxd_from1 (yod_ty s)) /\ (yb_types T = sxd_from1 (sxd_ty (obl_sig s)) -> cgr_ok Z D (cgm_at R Y L w) (ms K) m T (yo_state i n G j)))")
			(named (of-names '((g hG) (t hT))
				'(imp (and (and (and (cgm_matched X Y Z) (obl_fitsEnv g)) (yo_enters (yod_prog X) K g j)) (and (and (obl_store m n i L v p q) (obl_env L v g t p q)) (cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q)))
					(ex s (and (and (sx_isList__OTy s) (= (yb_types g) (sxd_from1 (yod_ty s)))) (imp (= (yb_types t) (sxd_from1 (sxd_ty (obl_sig s)))) (cgr_ok Z D (cgm_at R Y L w) (ms K) m t (yo_state i n g j))))))
				'(!! cgm_entered s hK))))

		(define given (str #"(((cgm_matched X Y Z /\ yb_layout Z D) /\ (obl_store m n i L v p q /\ cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q)) /\ "
			#"((sx_isList sxt_OTy S /\ pr J (sxd_block (cg_reload S)) e. Z) /\ (pr J W e. D /\ pr (ms N) C e. D))) /\ "
			#"(((cgr_stored Z D m Q O (yod_ty S) F K H /\ (pr mz mz e. F /\ pr mz mz e. K)) /\ (cgr_shown L v E H /\ yb_types E = yod_ty S)) /\ "
			#"(yo_enters (yod_prog X) N (sxd_from1 E) j /\ (z = yo_state i n (sxd_from1 E) j /\ cgf_states o w b z)))"))
		(define (list-of g) (pth g 'anl 'anr 'anl 'anl))
		(define (stored g) (pth g 'anr 'anl 'anl))
		(define (shown g) (pth g 'anr 'anl 'anr))
		(define (values g) `(iand (Lsyl anl ,(fst (stored g))) ,(fst (shown g))))
		(theorem F cgrj_inTarget ((X Y Z R D L N J S E H F K Q O C W class) (w m n i v p q o b j z set) (hN "xSet N") (hE "xSet E") (hH "xSet H"))
			(str given " -> cgr_ok Z D (cgm_rel R Y L) (ms N) m " words " b")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (args (from1 'hE)) (all-words (from1 (cons-set word (cons-set word 'hH))))
					(same-list `(Lsyl obl_from1Inj (iand (iand (Lsyl sx_isList__OTyMem ,(list-of (up 1))) (Lsyl anl anrl)) (mEqTrd (opsSym (Lsyl cgr_typesFrom ,(snd (shown (up 1))))) (Lsyl anr anrl))))))
				(named `(Lsyl (cgrj_okBy ,all-words) (iand ,(pth 'anr 'anr 'anr) (Lmpd
					(Lsyl (!! cgrj_entered s hN ,args ,all-words) (iand
						(iand (iand ,(pth 'anl 'anl 'anl 'anl) (Lsyl cgrj_fits ,(values 'Lid))) ,(pth 'anr 'anr 'anl))
						(iand (iand ,(pth 'anl 'anl 'anr 'anl) (Lsyl cgrj_env (iand ,(values 'Lid) (Lsyl anl (Lsyl obl_storeEnd ,(pth 'anl 'anl 'anr 'anl)))))) ,(pth 'anl 'anl 'anr 'anr))))
					(!! opsElim s (exp (Lmpd (mEqTrd (Lsyl (cgr_endTypes ,V ,V) (iand ,(list-of (up 1)) ,(fst (values (up 1)))))
						(Lsyl sxd_from1Eq (Lsyl congr_sxd_ty (Lsyl congr_obl_sig ,same-list)))) anrr)))))))))
		(theorem F pub cgrj_loaded ((X Y Z R D L N J S E H F K Q O C W class) (w m n i v p q o b j z set)
				(hN "xSet N") (hJ "xSet J") (hE "xSet E") (hH "xSet H") (hQ "xSet Q") (hO "xSet O") (hC "xSet C"))
			(str given " -> cgr_leads Z D (cgm_rel R Y L) W m (sxd_from1 (cgr_w p (cgr_w q (cgr_w Q (cgr_w O (cgr_w C mz)))))) b")
			`(Lsyl (cgrj_leadsBy hJ) (iand ,(pth 'anl 'anr 'anr 'anl) (Lsyl (cgr_reload hQ hO ,V ,V hC)
				(iand (iand (iand ,(pth 'anl 'anl 'anl 'anr) ,(list-of 'Lid)) ,(stored 'Lid)) (iand ,(pth 'anl 'anr 'anl 'anr)
					(Lsyl (cgrj_leadsBy (obl_msSetC hN)) (iand ,(pth 'anl 'anr 'anr 'anr) (cgrj_inTarget hN hE hH)))))))))
		))
