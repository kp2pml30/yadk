# The bodies that end a block, and a branch, beside the memory of the collector
(define-library (backend collector proof jumps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(only (backend object proof text) decoder)
		(only (backend object proof simtac) V nat mps congr elim guard a-is b-is step ms2-set)
		(prefix (only (backend collector proof sims) F) backend/collector/proof/sims:)
		(prefix (only (backend collector proof landed) F) backend/collector/proof/landed:)
		(prefix (only (backend collector proof program) F) backend/collector/proof/program:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/jumps"))
		(import-unit F backend/collector/proof/sims:F)
		(import-unit F backend/collector/proof/landed:F)
		(import-unit F backend/collector/proof/program:F)
		(define str string-append)
		(define tr 'sxd_trSet)
		(define names-set '(ax_mp sxd_spSet sxd_from1Set))
		(define args-set `(obl_argsSetC ,V ,names-set))
		(define types-set `(ax_mp ,args-set (!! abp_sjTypesC s9)))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define front-set `(ax_mp ,(cons-set (num 1) (cons-set (num 2) 'sxd_spSet)) sxd_from1Set))

		# -- The relation with the same E

		(theorem F congr_cg_term ((A1 A2 A3 B1 B2 B3 class)) #"A1 = B1 /\ (A2 = B2 /\ A3 = B3) -> cg_term A1 A2 A3 = cg_term B1 B2 B3"
			(mps 'cg_termEq 'anl (pth 'anr 'anl) (pth 'anr 'anr)))
		(define (body-of s e g) (str "(obl_inBody " s " " e " " g #" /\ cg_fits (sx_arg2 Y) " s " = sx_True)"))
		(define (store-of g) (str #"(obl_store m n i L v p q /\ obl_env L v " g " t p q)"))
		(define extra "cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q")
		(theorem F cgp_atI ((R Y L S C G class) (w m t i n v p q set) (hG "xSet G"))
			(str (body-of "S" "C" "G") #" /\ (" (store-of "G") #" /\ " extra ") -> "
				"pr (yb_state m t (sxd_term (cg_term Y S C))) (yo_state i n G (yod_term S)) e. cgm_at R Y L w")
			(let ((out (pS V V tr)) (of (pS V V 'hG tr)))
				(named `(!! opsUse e1 (Lsyl sx_indSet ,(pth 'anl 'anl 'anr 'anl)) (!! opsUse s1 (Lsyl sx_indSet ,(pth (up 1) 'anl 'anl 'anl 'anl))
					(Lsyl (!! xRelI a1 z1 ,out ,of) (!! xPut a1 ,out (!! xPut z1 ,of (iand (iand anlr anr) (orrd ,(ex '(e1 s1)
						(put-names `((e1 . ,(at 4 1)) (s1 . ,(at 4 2))) `((m1 ,V) (t1 ,V) (i1 ,V) (n1 ,V) (g1 hG) (v1 ,V) (p1 ,V) (q1 ,V)) (λ (lf eq)
							`(iand
								,(lf '(and (and (obl_inBody s1 e1 g1) (= (cg_fits (sx_arg2 Y) s1) (sx_True)))
										(and (and (obl_store m1 n1 i1 L v1 p1 q1) (obl_env L v1 g1 t1 p1 q1)) (cgm_extra w L C1 H1 v1 i1 p1 q1)))
									(up 4))
								,(lf '(and (= A (yb_state m1 t1 (sxd_term (cg_term Y s1 e1)))) (= B (yo_state i1 n1 g1 (yod_term s1)))) '(iand anlr anr))))))))))))))))
		(theorem F cgp_atGood ((T R Y L S C G class) (w i n v p q b set) (hG "xSet G"))
			(str "(" (body-of "S" "C" "G") #" /\ " extra #") /\ b = yo_state i n G (yod_term S) -> obl_good T (cgm_at R Y L w) n i L v G p q (sxd_term (cg_term Y S C)) b")
			`(!! iald n1 (!! iald g1 (exp (Lsyl (obl_runEnd ,(pS V V tr)) (sylc xElL (Lsyl xEq2 (opsSym (Lsyl anr anl)))
				(Lsyl (cgp_atI hG) (iand ,(pth 'anl 'anl 'anl) (iand anr ,(pth 'anl 'anl 'anr))))))))))
		(theorem F cgp_statesEnd ((R Y L E class) (a z set)) #"a = mz /\ z = mz -> cgm_states R Y L E a z" (named '(orld Lid)))
		(theorem F cgp_atEnd ((S R Y L class) (w b set)) "b = mz -> pr mz b e. obl_expand S (cgm_at R Y L w)"
			`(Lsyl (obl_runEnd ,(num 0)) (Lsyl (!! xRelI a2 b2 ,(num 0) ,V) (!! xPut a2 ,(num 0) (!! xPut b2 ,V
				(iand (iand anlr anr) (Lsyl cgp_statesEnd (iand anlr (mEqTrd anr ,(up 2))))))))))
		(theorem F cgp_meetsGoes ((P D Q R class) (a b d set))
			#"obl_goes (yb_step P D) R a d -> pr b (pr mz d) e. yo_step Q -> cgm_meets P D Q R a b"
			(let ((out `(sylc obl_goesStep ,(pth 'anl 'anl) anr)))
				(named `(exp (iand (Lsyl obl_goesUb anl) (!! iald e1 (!! iald c1 (exp ,(put-names '() `((d1 ,V)) (λ (lf eq)
					(lf '(and (wcel (pr b (pr e1 d1)) (yo_step Q)) (wcel (pr c1 d1) R))
						`(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(fst out)))) anlr) ,(snd out)))))))))))))

		# -- In the context there are the premise of the unit, the states and the step of the program, then D facts more

		(define given #"((cgm_roomed R /\ cgm_compiled X Y Z R N) /\ (yb_layout Z D /\ yb_low (natv (sx_arg1 R)) D))")
		(theorem F cgp_simsI ((G wff) (P D Q R Y L S class) (bound w a z e m t i n g v p q r set)
				(k #"(G /\ (((obl_inBody S e g /\ cg_fits (sx_arg2 Y) S = sx_True) /\ ((obl_store m n i L v p q /\ obl_env L v g t p q) /\ cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q)) /\ (a = yb_state m t (sxd_term (cg_term Y S e)) /\ z = yo_state i n g (yod_term S)))) /\ pr z r e. yo_step Q -> cgm_meets P D Q (cgm_at R Y L w) a z"))
			"G -> cgm_sims P D Q R Y L S"
			(foldr (λ (x p) `(!! iald ,x ,p)) '(exp (exp k)) '(w a z e m t i n g v p q r)))
		(define (sims s) (str given " -> cgm_sims Z D (yod_prog X) R Y (obl_words X D) (" s ")"))
		(define (by-sims p) `(!! cgp_simsI w0 a0 z0 e0 m0 t0 i0 n0 g0 v0 p0 q0 r0 ,p))
		(define (states . path) (λ (d . more) (apply pth (cons (up d) (cons 'anlr (cons 'anl (append path more)))))))
		(define inbody (states 'anl 'anl))
		(define fits (states 'anl 'anr))
		(define typed (states 'anl 'anl 'anl 'anl))
		(define binds (states 'anl 'anl 'anr 'anl))
		(define bits (states 'anl 'anl 'anr 'anr 'anr))
		(define stored (states 'anr))
		(define store (states 'anr 'anl 'anl))
		(define env (states 'anr 'anl 'anr))
		(define held (states 'anr 'anr))
		(define (layout d) (pth (guard d) 'anr 'anl))
		(define (compiled d . path) (apply pth (append (list (guard d) 'anl 'anr) path)))
		(define (runs d) `(iand ,(layout d) ,(env d 'anl 'anl)))
		(define (program d) (compiled d 'anr 'anl 'anl))
		(define (set-by p) `(Lsyl sx_indSet ,p))
		# the text of the output is that of K, by EQ from the sets of Y and `e` with the type of the body between
		(define (text-is d eq text)
			`(mEqTrd ,(a-is d) ,(congr 'congr_yb_state same same
				`(mEqTrd (Lsyl congr_sxd_term ,(mps eq (set-by (program d)) (typed d) (set-by (binds d)))) ,text))))
		(generate F (λ (env mutation)
			(let ((term (λ (name vars t) (equation env
					(list name (append '(Y) (append vars '(E))) (list '(ws_isSet Y) (list 'sx_isOTerm t) '(ws_isSet E)) (list 'cg_term 'Y t 'E)) 'ol_term 'ol_x))))
				(list
					(term 'cgp_termBranch '(C K J) '(sx_oBranch C K J)) (term 'cgp_termExit '(C) '(sx_oExit C))
					(term 'cgp_termJump '(B C) '(sx_oJump B C)) (term 'cgp_termJumpInd '(B C) '(sx_oJumpInd B C))
					(equation env '(cgp_fitsBranch (A C K J) ((ws_isSet A) (sx_isOTerm (sx_oBranch C K J))) (cg_fits A (sx_oBranch C K J))))))))

		# -- A branch

		(theorem F cgp_fitsBoth ((A C K J class)) #"(ws_isSet A /\ sx_isOTerm (sx_oBranch C K J)) /\ cg_fits A (sx_oBranch C K J) = sx_True -> cg_fits A K = sx_True /\ cg_fits A J = sx_True"
			`(Lsyl obl_ifThen (mEqTrd (opsSym ,(mps 'cgp_fitsBranch 'anll 'anlr)) anr)))
		(theorem F pub cgm_simsBranch ((X Y Z R N D class) (c k j set)) (sims "sx_oBranch c k j")
			(let* ((form (λ (d . path) (apply pth (cons `(Lsyl obl_formBranch ,(typed d)) path))))
					(rest-ty (λ (p) (mps 'cg_termTy (program 2) p (binds 2))))
					(text (text-is 2 'cgp_termBranch (cdr ((decoder
						`((c . ,(form 2 'anl)) ((cg_term Y k e0) . ,(rest-ty (form 2 'anr 'anl))) ((cg_term Y j e0) . ,(rest-ty (form 2 'anr 'anr)))))
						'(sx_bBranch (ol_x c) (cg_term Y k e0) (cg_term Y j e0))))))
					(sigs `(Lsyl sx_isProgramInv ,(program 2)))
					(both `(Lsyl cgp_fitsBoth (iand (iand ,(set-by (pth sigs 'anr 'anr 'anl)) ,(typed 2)) ,(fits 2))))
					(case-of (λ (goes bit side)
						`(exp (!! opsUse d1 (La1i ,(pS V V V tr)) ,(mps 'cgp_meetsGoes
							(mps `(,goes ,(ms2-set nat) ,tr ,tr) text
								`(iand ,(runs 2) ,(mps `(obl_wordUp ,(num 1) ,bit ,nat) (env 2) (pth 'anlr 'anl)))
								(mps 'obl_nextAt (mps 'obl_goodNext
									`(Lsyl (cgp_atGood ,V) (iand (iand (iand ,(pth `(Lsyl obl_inBranch ,(inbody 2)) side) ,(pth both side)) ,(held 2)) anr)) (store 2)) (env 2)))
							`(sylc xElL (Lsyl xEq2 (mEqTrd ,(pth 'anlr 'anr) (sylc xPairEq ,same (opsSym anr)))) ,(pth (up 2) 'anr))))))))
				(by-sims `(Lmpd ,(mps `(!! obl_srcBranch c1 i1 j1 k1 ,nat ,tr ,tr) '(La1i tru)
						`(sylc xElL (Lsyl xEq1 ,(congr 'congr_yo_state same same same (mps 'yod_termBranch (form 0 'anl) (form 0 'anr 'anl) (form 0 'anr 'anr)))) ,(step 0)))
					(eord ,(case-of 'obl_goesBranch1 (num 1) 'anl) ,(case-of 'obl_goesBranch0 (num 0) 'anr))))))

		# -- An exit: both end, with 1 event

		(define exit-event (pS (num 60) V))
		(theorem F cgp_meetsExit ((P D Q R Y L C class) (w a b m t x set) (hC "xSet C"))
			#"(a = yb_state m t (linux_amd64_exit C) /\ (yb_layout P D /\ abp_ybEnv t)) /\ yb_at t C (yb_bv u40) x -> pr b (pr (linux_amd64_exitEvent x) mz) e. yo_step Q -> cgm_meets P D Q (cgm_at R Y L w) a b"
			(let* ((does '(Lsyl (obl_stepExit hC) anlr)) (a-eq (λ (d) (pth (up d) 'anll 'anl)))
					(same-end (mps `(obl_stepFun ,(pS (num 4) (num 3) 'hC) ,(pS V V) ,(pS exit-event (num 0)))
						(pth (up 1) 'anll 'anr 'anl) (pth (up 1) 'anll 'anr 'anr 'anl) '(La1i (ax_mp tru (obl_detExit hC)))
						`(sylc xElL (Lsyl xEq1 ,(a-eq 1)) anr) `(Lsyl ,does anl)))
					(ends `(xInjD ,V ,V ,exit-event ,(num 0) ,same-end)))
				(named `(exp (iand
					(Lsyl (!! obl_canStep p1) ,(put-names '() `((p1 ,(pS exit-event (num 0)))) (λ (lf eq) (lf '(wcel (pr a p1) S) `(sylc xElL (Lsyl xEq1 (opsSym ,(a-eq 0))) ,does)))))
					(!! iald e1 (!! iald c1 (exp ,(put-names '() `((d1 ,(num 0))) (λ (lf eq)
						`(iand ,(lf '(wcel (pr b (pr e1 d1)) (yo_step Q)) `(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym ,(fst ends)))) anlr))
							(sylc xElL (Lsyl xEq1 (opsSym (Lsyl ,(snd ends) anl))) (Lsyl cgp_atEnd ,(eq 'd1 #f))))))))))))))
		(theorem F pub cgm_simsExit ((X Y Z R N D class) (z set)) (sims "sx_oExit z")
			(let ((form (λ (d) `(Lsyl obl_formExit ,(typed d)))))
				(by-sims `(Lmpd ,(mps `(!! obl_srcExit c1 k1 w3 ,nat) '(La1i tru)
						`(sylc xElL (Lsyl xEq1 ,(congr 'congr_yo_state same same same `(Lsyl yod_termExit ,(form 0)))) ,(step 0))) ,(elim '(w3)
					(mps `(cgp_meetsExit ,(ms2-set nat))
						`(iand (iand
								,(text-is 1 'cgp_termExit `(mEqTrd (Lsyl congr_sxd_term (sylc obq_termExit ,(typed 1) ,(binds 1))) ,(cdr ((decoder `((z . ,(form 1)))) '(sx_bExit (ol_x z))))))
								,(runs 1))
							,(mps `(obl_wordUp ,(num 64) ,V ,nat) (env 1) 'anrl))
						'(sylc xElL (Lsyl xEq2 anrr) (Lsyl anr anl))))))))

		# -- The block that the program enters is the one that the output does

		(theorem F cgp_entersAt ((X Y Z class) (k g set) (bound b w s t set))
			#"(cgm_matched X Y Z /\ obl_fitsEnv g) /\ (pr b w e. yod_prog X /\ w = pr (yb_types g) k) -> E. s E. t ((k = yod_term t /\ (obl_inBody t (ol_params s (sx_B1 sx_Z)) g /\ cg_fits (sx_arg2 Y) t = sx_True)) /\ obl_leads Z g s (ms b) (sxd_term (cg_term Y t (ol_params s (sx_B1 sx_Z)))))"
			(let* ((block (pth 'anr 'anl 'anl)) (s-ty (pth block 'anl 'anl)))
				`(Lmpd (Lmpd ,(pth 'anr 'anl) (Lsyl (!! eal w) (Lsyl (!! eal b) ,(pth 'anl 'anl))))
					(!! eximd s (!! eximd t (exp ,(let* ((both `(xInjD (ax_mp ,V (!! abp_sjTypesC s2)) ,V (ax_mp sxd_trSet sxd_from1Set) sxd_trSet (mEqTrd (opsSym ,(pth 'anl 'anr 'anr)) ,(pth 'anr 'anr 'anl))))
							(params `(iand ,s-ty ,(fst both))))
						`(iand (iand ,(snd both) (iand (iand (iand ,(pth block 'anl 'anr) ,(snd block))
								(iand (Lsyl cgp_paramsTy ,s-ty) (iand (Lsyl obl_paramsKnown ,params) ,(pth 'anl 'anl 'anr)))) ,(pth 'anr 'anl 'anr)))
							(iand ,params ,(pth 'anr 'anr 'anr))))))))))
		(theorem F cgp_entersBody ((X Y Z B G I class) (bound s t set) (hB "xSet B") (hG "xSet G") (hI "xSet I"))
			#"cgm_matched X Y Z /\ (yo_enters (yod_prog X) B G I /\ obl_fitsEnv G) -> E. s E. t ((I = yod_term t /\ (obl_inBody t (ol_params s (sx_B1 sx_Z)) G /\ cg_fits (sx_arg2 Y) t = sx_True)) /\ obl_leads Z G s (ms B) (sxd_term (cg_term Y t (ol_params s (sx_B1 sx_Z)))))"
			`(!! opsUse b1 (La1i hB) (!! opsUse g1 (La1i hG) (!! opsUse k1 (La1i hI) (!! opsUse w1 (La1i (xSetP (ax_mp hG (!! abp_sjTypesC s2)) hI))
				(Lmpd (Lsyl (!! cgp_entersAt b1 w1 s t) (iand (iand ,(pth (up 4) 'anl) (mpbird (Lsyl congr_obl_fitsEnv ,(at 4 2)) ,(pth (up 4) 'anr 'anr)))
						(iand (sylc xElL (sylc xPairEq (opsSym ,(at 4 1)) (opsSym anr)) ,(pth (up 4) 'anr 'anl))
							(mEqTrd anr (opsSym (sylc xPairEq (Lsyl congr_yb_types ,(at 4 2)) ,(at 4 3)))))))
					(!! eximd s (!! eximd t (exp (mpbid (aneqd (aneqd (Lsyl Teqeq1 ,(at 5 3)) (aneqd (Lsyl congr_obl_inBody (iand ,same (iand ,same ,(at 5 2)))) (La1i Lbiid)))
						(Lsyl congr_obl_leads (iand ,same (iand ,(at 5 2) (iand ,same (iand (Lsyl Tsuceq ,(at 5 1)) ,same)))))) anr))))))))))
		(define A "(sxd_from1 (sxd_nats c))")
		(define args (str "(yb_args g " A ")"))
		(define B "(obl_front u1 u2 (sxd_nats (ol_xs c)))")
		(define low "(sxd_from1 (sxd_ty (obl_sig s)))")
		(theorem F cgp_toBlock ((X Y Z R D L K class) (w m t i n g v p q c j d set) (bound s k set) (hK "xSet K"))
			(str #"((cgm_matched X Y Z /\ obl_fitsEnv g) /\ (" (store-of "g") #" /\ " extra #")) /\ (sx_isList sxt_Nat c /\ (yb_argsOk g " A #" /\ yo_enters (yod_prog X) K " args " j)) -> "
				"d = yo_state i n " args " j -> E. s E. k (((sx_isList__OTy s /\\ yb_types " args #" = sxd_from1 (yod_ty s)) /\ "
				"(obl_enters Z L v " args " p q (ms K) k t " B #" /\ yb_types (yb_args t " B ") = " low #")) /\ obl_next (yb_step Z D) (cgm_at R Y L w) L v " args " p q k m d)")
			(let* ((sides (pth 'anl 'anll 'anl)) (states (pth 'anl 'anll 'anr 'anl)) (jump (pth 'anl 'anlr)) (env (pth states 'anr))
					(ok (pth jump 'anr 'anl)) (up-names `(iand ,(pth env 'anl 'anr) (Lsyl obl_xsUp ,(pth jump 'anl))))
					(leads (pth 'anr 'anr)) (block (pth 'anr 'anl)) (ats (pth env 'anr))
					(enters (mps `(obl_entersOf sxd_spSet ,(num 1) ,(num 2) ,V ,V)
						`(iand (iand ,up-names (iand ,ok ,(pth env 'anl 'anl))) (iand ,ats (Lsyl anl ,leads))) (pth leads 'anr)))
					(types `(Lsyl (obl_argsTypes ,(num 1) ,(num 2) ,V ,V)
						(iand (iand ,up-names (iand ,ok ,(pth env 'anl 'anl 'anl))) (iand ,ats (Lsyl anl ,leads)))))
					(next (mps 'obl_goodNext
						`(Lsyl (cgp_atGood ,args-set) (iand (iand ,(pth block 'anr) ,(pth 'anl 'anll 'anr 'anr))
							(mEqTrd (Lsyl anr anl) ,(congr 'congr_yo_state same same same (pth block 'anl)))))
						(pth states 'anl))))
				`(exp (Lmpd
					(Lsyl (!! cgp_entersBody s1 k1 hK ,args-set ,V) (iand ,(pth 'anll 'anl 'anl) (iand ,(pth 'anlr 'anr 'anr) (Lsyl obl_fitsArgs ,(pth 'anll 'anl 'anr)))))
					,(elim '(s1 k1) (put-names '() `((s ,V) (k ,tr)) (λ (lf eq)
						`(iand
							,(lf '(and (and (sx_isList__OTy s) (= TYPES (sxd_from1 (yod_ty s)))) (and (obl_enters P L v ARGS p q K1 k t B) (= LOW (sxd_from1 (sxd_ty (obl_sig s))))))
								`(iand (Lsyl anl ,leads) (iand ,enters ,types)))
							(sylc obl_nextC ,(eq 'k #f) (Lsyl ,next ,(up 2)))))))))))

		# -- The jumps: the step of the program by SRC with the bound names NAMES enters the block K, a set by K-SET, as at the path
		# ENTERS. REST gives the run of the output after 3 assumptions more, the last one of `cgp_toBlock`

		(define (jumps src names form k-set enters rest)
			(let ((step-is (λ (d) `(Lsyl ,src (iand ,(typed d) ,(step d))))))
				(by-sims `(Lmpd ,(snd (step-is 0)) ,(elim names
					`(!! opsUse d1 (La1i ,(pS V V args-set V)) ,(mps 'cgp_meetsGoes
						`(Lmpd ,(mps `(!! cgp_toBlock s1 k1 ,k-set)
								`(iand (iand (iand ,(compiled 2 'anl 'anl) ,(bits 2)) ,(stored 2)) (iand (Lsyl anr (Lsyl ,form ,(typed 2))) (iand ,(fst (step-is 2)) ,(apply pth (cons 'anlr enters)))))
								'anr)
							,(elim '(s1 k1) rest))
						`(sylc xElL (Lsyl xEq2 (mEqTrd ,(pth 'anlr 'anr) (sylc xPairEq ,same (opsSym anr)))) ,(pth (up 2) 'anr)))))))))
		(define (jump-text d eq text) (text-is d eq `(Lsyl ,text (iand ,(typed d) ,(binds d)))))
		(theorem F pub cgm_simsJump ((X Y Z R N D class) (l c set)) (sims "sx_oJump l c")
			(jumps '(!! obl_srcJump j1) '(j1) 'obl_formJump nat '(anl)
				(mps `(obl_goesJump (obl_msSetC ,nat) ,V ,front-set) (jump-text 3 'cgp_termJump 'obl_textJump) `(iand ,(runs 3) ,(pth 'anrl 'anr 'anl)) 'anrr)))
		(theorem F pub cgm_simsJumpInd ((X Y Z R N D class) (y c set)) (sims "sx_oJumpInd y c")
			(let* ((block (λ path (apply pth (cons 'anllr path)))) (value (λ path (apply pth (cons 'anlr path))))
					(same-types `(Lsyl obl_from1Inj (iand (iand ,(value 'anl 'anl 'anl) ,(block 'anl 'anl 'anl)) (mEqTrd (opsSym ,(value 'anl 'anr)) ,(block 'anl 'anl 'anr)))))
					(low-types `(mEqTrd (Lsyl sxd_from1Eq (Lsyl congr_sxd_ty (Lsyl congr_obl_sig ,same-types))) (opsSym ,(block 'anl 'anr 'anr)))))
				(jumps '(!! obl_srcJumpInd b1 j1) '(b1 j1) 'obl_formJumpInd V '(anl anr)
					`(Lmpd ,(mps `(!! obl_envCodeC s2 w1 ,types-set ,V ,nat) (env 3) (pth (up 2) 'anr 'anl 'anl)) ,(elim '(s2 w1)
						`(Lmpd (Lsyl (!! obl_wordsE k2) (sylc xElL (Lsyl xEq1 (Lsyl xEq1 ,(pth 'anr 'anl 'anr))) ,(pth 'anr 'anl 'anl 'anr 'anr))) ,(elim '(k2)
							(mps `(obl_goesJumpInd obl_msSet ,V ,front-set ,(ms2-set nat) ,V) (jump-text 5 'cgp_termJumpInd 'obl_textJumpInd)
								`(iand ,(runs 5) (iand ,(block 'anl 'anr 'anl)
									(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (Lsyl xEq2 ,low-types))) ,(value 'anr)) anrr)))
								(block 'anr)))))))))
		))
