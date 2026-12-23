# From the 2 theorems of the simulation, `sks_go` and `sks_end`, as hypotheses: after a state in the relation the run is safe
(define-library (frontend sx baseline proof next)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) open sym)
		(only (frontend sx source tac) inst ialds exps)
		(only (frontend sx baseline proof sim-steps) add)
		(only (frontend sx baseline proof starts) ENDS)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-start) F) frontend/sx/baseline/proof/sim-start:)
		(prefix (only (frontend sx baseline proof fixed) F) frontend/sx/baseline/proof/fixed:))
	(export F GO END T at-end names all others result-set state-eq)
	(begin
		(define F (unit "frontend/sx/baseline/proof/next"))
		(import-unit F frontend/sx/baseline/proof/fixed:F)
		(import-unit F frontend/sx/baseline/proof/sim-start:F)
		(define V 'xSetS)

		# -- Runs of the source

		(define start "sxm_ev (sxm_call mz (sxm_arg (sxm_var mz) sxm_nil)) (yb_set mz mz W) mz")
		(theorem F skfRanIs ((X W S class) (bound a b set)) (str "sks_ran X W S <-> E. a E. b ((a = " start #" /\ b = S) /\ sxm_to (srd_prog X) a b)") (named '(ibii Lid Lid)))
		(theorem F skfGivesIs ((P W U class) (bound a b set)) (str "sxm_gives P W U <-> E. a E. b ((a = " start #" /\ b = sxm_rt U mz) /\ sxm_to P a b)") (named '(ibii Lid Lid)))
		(theorem F skfTrans ((P class) (s t u set)) #"sxm_to P s t /\ sxm_to P t u -> sxm_to P s u"
			(named '(Lsyl (bi1i ioCAt) (Lsyl (!! ioInd q1 q2 ioCS) (iand (iand (La1i tru) (Lsyl (bi2i ioCAt) anl)) anr)))))
		(theorem F skfToC ((P class) (s t u v set)) #"s = u /\ t = v -> (sxm_to P s t <-> sxm_to P u v)"
			(named '(!! exeqd q1 (bitrd (Lsyl foldInit (Lsyl (bi1i mSetEq) anl)) (Lsyl foldR (Lsyl (bi1i mSetEq) anr))))))
		(theorem F skfRanMore1 ((X W class) (t s set) (bound a b c d set)) #"sks_ran X W t /\ sxm_to (srd_prog X) t s -> sks_ran X W s"
			`(Lsyl (bi2i (!! skfRanIs a b)) ,(uses '(c d) '(Lsyl (bi1i (!! skfRanIs c d)) anl)
				(put-as 'a '(! xSetS c) (put-as 'b '(! xSetS s)
					`(iand (iand (mEqTrd ,(at 2 1) ,(pth (at 3 1) 'anl 'anl)) anr) (mpbird (Lsyl skfToC (iand ,(at 2 1) anr))
						(Lsyl skfTrans (iand (mpbid (Lsyl skfToC (iand ,refl ,(pth (at 3 1) 'anl 'anr))) ,(snd (at 3 1))) (Lsyl anr ,(up 3)))))))))))
		(theorem F skfRanMore ((X W class) (t s set)) #"sks_ran X W t /\ sxm_to (srd_prog X) t s -> sks_ran X W s" (named 'skfRanMore1))
		(theorem F skfRanGives ((X W U class)) #"sks_ran X W (sxm_rt U mz) -> sxm_gives (srd_prog X) W U"
			(named '(Lsyl (bi2i (!! skfGivesIs q1 q2)) (bi1i (!! skfRanIs q1 q2)))))
		# what the source gives is what it is known to have at the end of the input
		(define at-end "(io_at i (sxm_run (srd_prog X) i) a f /\\ sxm_nats a w)")
		(theorem F skfAtRun ((P class) (bound i set) (a f set)) "io_at i (sxm_run P i) a f -> f = sxm_run P a"
			'(Lsyl (!! eex i Lid) (Lmpd (La1i (ax_mp tru (!! xPut i (! xSetS a) anr)))
				(Lsyl (!! exim i) (!! alimi i (exp (mEqTrd (Lmpd anr anl) (Lsyl srdRunC anr))))))))
		(theorem F skfOnlyOut ((X class) (bound i g set) (a f w v set))
			(str #"(sx_isList sxt_SFun X /\ " at-end #") /\ sks_ran X w (sxm_rt v mz) -> skl_only v f")
			`(Lsyl (bi2i (!! sklOnlyIs g)) (!! iald g (exp (mEqTrd (Lsyl (!! skfAtRun i) (Lsyl anl (Lsyl anr (Lsyl anl anl))))
				(Lmpd anr (Lmpd (Lsyl skfRanGives (Lsyl anr anl)) (Lmpd (Lsyl anr (Lsyl anr (Lsyl anl anl))) (Lsyl srd_runIs (Lsyl anl (Lsyl anl anl)))))))))))

		# -- A state in the relation. The names of the parts are those of sim.mm0, but `x` for the number of the slots in use

		(define (rel p)
			(str "E. s E. b (" p " = pr s b /\\ E. a E. f E. w ((" at-end #" /\ b = io_result f mz) /\ E. n E. d E. l E. z E. t ("
				#"((skq_placed Q A n d l /\ sks_sim Q A d z t) /\ sks_ran X w t) /\ E. k E. h E. m E. o E. x ("
				#"(skv_is (yod_prog Q) n (pr skl_ends k) /\ skd_stack h o x z) /\ s = yo_state h m (skd_env o x) k))))"))
		(define names '(i s b a f w n d l z t k h m o x))
		(theorem F skfRelC ((X Q A P R class) (bound i s b a f w n d l z t k h m o x set)) (str "P = R -> ((" (rel "P") ") <-> (" (rel "R") "))") '(!! exeqd s (!! exeqd b (aneq1d Teqeq1))))
		(theorem F skfRelE ((X Q A P class) (bound i s b a f w n d l z t k h m o x p v set)) (str "P e. sks_rel X Q A -> " (rel "P"))
			`(!! sx_abE p v (!! skfRelC ,@names)))
		(define state "yo_state h m (skd_env o x) k")
		(define core
			(str "((" at-end #" /\ ((skq_placed Q A n d l /\ sks_sim Q A d z t) /\ sks_ran X w t)) /\ skv_is (yod_prog Q) n (pr skl_ends k)) /\ skd_stack h o x z"))
		(define env-set '(Lsyl skdEnvSet (Lsyl skd_stackSets anr)))
		(define result-set (pS (num 1) V (num 0)))
		# the state is EQ's right side in place of its environment
		(define (state-eq eq) `(sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,eq ,refl))))
		(theorem F skfRelV ((X Q A class) (bound i s b a f w n d l z t k h m o x p v e set) (y set))
			(str "(" core ") /\\ y = pr (" state ") (io_result f mz) -> y e. sks_rel X Q A")
			(let* ((s-is `(mEqTrd ,(at 2 1) ,(state-eq (at 3 1)))) (of (λ (p) `(Lsyl ,p (Lsyl anl ,(up 3))))))
				`(!! opsUse e (Lsyl ,env-set anl)
					,(wits (list (list 's (pS V V V V)) (list 'b result-set))
						`(sylc (!! sx_abI p v (!! skfRelC ,@names)) (La1i ,V)
							,(ex '(s b) `(iand (mEqTrd (Lsyl anr ,(up 3)) ,(cong2 `(opsSym ,s-is) '(opsSym anr))) ,(ex '(a f w) `(iand (iand ,(of (pth 'anl 'anl 'anl)) anr)
								,(ex '(n d l z t) `(iand ,(of (pth 'anl 'anl 'anr)) ,(ex '(k h m o x) `(iand ,(of '(iand (Lsyl anr anl) anr)) ,s-is)))))))))))))
		(theorem F skfRelI ((X Q A class) (bound i s b a f w n d l z t k h m o x p v e y set))
			(str core " -> pr (" state ") (io_result f mz) e. sks_rel X Q A")
			(let ((y-is `(mEqTrd anr (sylc xPairEq ,(state-eq (at 2 1)) ,refl))))
				`(!! opsUse e ,env-set (!! opsUse y (La1i ,(pS (pS V V V V) result-set))
					(sylc xElL ,y-is (Lsyl (!! skfRelV ,@names p v e) (iand ,(up 2) ,y-is)))))))

		# -- A block that is placed is safe on a stack that fits a state of the source

		(define T "(io_step i (sxm_run (srd_prog X) i))")
		(theorem F skfSafe ((I X Q A class) (bound i s b a f w n d l z t k h m o x p v e e1 y set))
			(str core " -> skr_safe I " T " (yo_step (yod_prog Q)) (sks_rel X Q A) (" state ") (io_result f mz)")
			`(!! opsUse e ,env-set
				(Lmpd (Lsyl (skr_in ,(pS V V V V) ,result-set) (sylc xElL (sylc xPairEq ,(state-eq '(opsSym anr)) ,refl) (Lsyl (!! skfRelI ,@names p v e1 y) anl)))
					(Lsyl skr_safeEq (iand ,(state-eq 'anr) ,refl)))))
		(theorem F skfGoes1 ((I X Q A class) (bound i s b a f w n d l z t k h m o x p v e e1 y set))
			(str at-end #" /\ ((skq_placed Q A n d l /\ sks_sim Q A d z t) /\ sks_ran X w t) -> skd_goes I " T " (yod_prog Q) (sks_rel X Q A) (io_result f mz) n z")
			`(Lsyl (bi2i (!! skdGoesIs k h m o x)) ,(map-ex '(k) `(Lsyl (!! skq_there k) ,(pth 'anr 'anl 'anl))
				`(iand anr ,(ialds '(h m o x) `(exp (!! skfSafe ,@names p v e e1 y)))))))

		# -- The hypotheses, those of stmts.scm at the relation, and what they need

		(define to-more "sxm_to (srd_prog X) t s2")
		(define (goes n z) (str "skd_goes I " T " (yod_prog Q) (sks_rel X Q A) (io_result f mz) " n " " z))
		(define goes-on
			(str #"(A. n2 A. d2 A. l2 A. z2 A. s2 ((skq_placed Q A n2 d2 l2 /\ sks_sim Q A d2 z2 s2) /\ " to-more " -> " (goes "n2" "z2")
				#") /\ A. v2 A. s2 (s2 = sxm_rt v2 mz /\ " to-more " -> " (goes "(Tb0 (Tb1 u2))" "(pr (skd_val v2) mz)") "))"))
		(define rules (str "skd_rules I " T " (yod_prog Q) (sks_rel X Q A) (io_result f mz)"))
		(define GO
			#"((sks_funs X Q A /\ skq_placed Q A n d l) /\ (sks_sim Q A d z t /\ sk_step d l A = sx_mGo c j)) -> E. s (sks_sim Q A c z s /\ sxm_to (srd_prog X) t s)")
		(define END
			(str "(((" rules #" /\ sks_funs X Q A) /\ (skq_placed Q A n d l /\ sk_step d l A = sx_mEnd c j)) /\ (sks_sim Q A d z t /\ " goes-on
				")) -> skd_does I " T " (yod_prog Q) (sks_rel X Q A) (io_result f mz) c z"))
		(define G (str #"(((sx_isList sxt_SFun X /\ skl_blocks (yod_prog Q)) /\ (" rules #" /\ sks_funs X Q A)) /\ " at-end ")"))
		(theorem F skfGoesOn ((I X Q A class) (bound i b a f w t k h m o x p v e e1 y s1 g n2 d2 l2 z2 s2 v2 set))
			(str G #" /\ sks_ran X w t -> " goes-on)
			(let ((base (λ (p) `(Lsyl ,p (Lsyl anl anl)))))
				`(iand
					,(ialds '(n2 d2 l2 z2 s2) `(exp (Lsyl (!! skfGoes1 i s1 b a f w n2 d2 l2 z2 s2 k h m o x p v e e1 y)
						(iand ,(base 'anr) (iand (Lsyl anl anr) (Lsyl skfRanMore (iand (Lsyl anr anl) (Lsyl anr anr))))))))
					,(ialds '(v2 s2) `(exp (Lsyl (! skd_goesLeave i) (iand ,(base (pth 'anl 'anl 'anr)) (Lsyl (!! skfOnlyOut i g)
						(iand (iand ,(base (pth 'anl 'anl 'anl)) ,(base 'anr))
							(mpbid (Lsyl congr_sks_ran (iand ,refl (iand ,refl (Lsyl anl anr)))) (Lsyl skfRanMore (iand (Lsyl anr anl) (Lsyl anr anr)))))))))))))

		# -- What is safe at `D`, on any stack that fits: the block has the body `c`, which does well. By induction over the moves

		(def F local skf_well ((I T P R B N Z class) (dummy c set)) wff #"E. c (skv_is P N (pr skl_ends (yod_term c)) /\ skd_does I T P R B c Z)")
		(theorem F skfWellIs ((I T P R B N Z class) (bound c set)) #"skf_well I T P R B N Z <-> E. c (skv_is P N (pr skl_ends (yod_term c)) /\ skd_does I T P R B c Z)" (named '(ibii Lid Lid)))
		(define (well z) (str "skf_well I T P R B N " z))
		(define (fits z t) (str "(sks_sim Q A D " z " " t " /\\ sks_ran X W " t " -> " (well z) ")"))
		(def F local skf_ok ((G wff) (X Q A I T P R B N W D class) (dummy z t set)) wff (str "G -> A. z A. t " (fits "z" "t")))
		(theorem F skfOkIs ((G wff) (X Q A I T P R B N W D class) (bound z t set))
			(str "skf_ok G X Q A I T P R B N W D <-> (G -> A. z A. t " (fits "z" "t") ")") (named '(ibii Lid Lid)))
		(theorem F skfOkC ((G wff) (X Q A I T P R B N W D E class)) "D = E -> (skf_ok G X Q A I T P R B N W D <-> skf_ok G X Q A I T P R B N W E)" (proof (by congr)))
		(theorem F skfFitsC ((X Q A I T P R B N W D class) (z t y s set)) (str #"z = y /\ t = s -> (" (fits "z" "t") " <-> " (fits "y" "s") ")") (proof (by congr)))
		(theorem F skfOkUse ((G wff) (X Q A I T P R B N W D class) (z t set) (bound z1 t1 set))
			(str #"(skf_ok G X Q A I T P R B N W D /\ G) /\ (sks_sim Q A D z t /\ sks_ran X W t) -> " (well "z"))
			(inst '(z1 t1) '(z t) '(Lmpd (Lsyl anr anl) (Lsyl (bi1i (!! skfOkIs z1 t1)) (Lsyl anl anl))) (λ (h)
				`(Lmpd (Lsyl anr ,(up 2)) (mpbid (Lsyl skfFitsC (iand ,(at 2 1) ,(at 2 2))) ,h)))))
		(def F local skf_moves ((G wff) (X Q A I T P R B N W class) (dummy r d1 l1 set)) class "{r | A. d1 A. l1 (r = pr d1 l1 -> skf_ok G X Q A I T P R B N W d1)}")
		(define moves "skf_moves G X Q A I T P R B N W")
		(define moves-at '(!! aleqd d1 (!! aleqd l1 (imeq1d Teqeq1))))
		(theorem F skfInI ((G wff) (X Q A I T P R B N W class) (d l set) (bound r d1 l1 v1 set)) (str "skf_ok G X Q A I T P R B N W d -> pr d l e. " moves)
			`(sylc (!! sx_abI r v1 ,moves-at) (La1i (xSetP ,V ,V)) (!! iald d1 (!! iald l1 (exp (mpbid (Lsyl skfOkC ,(fst `(xInjD ,V ,V ,V ,V anr))) anl))))))
		(theorem F skfInE ((G wff) (X Q A I T P R B N W L class) (d set) (bound r d1 l1 v1 set)) (str #"xSet L /\ pr d L e. " moves " -> skf_ok G X Q A I T P R B N W d")
			`(!! opsUse d1 (La1i (! xSetS d)) (!! opsUse l1 (Lsyl anl anl)
				(mpbid (Lsyl skfOkC ,(at 2 1)) (Lmpd ,(cong2 (sym (at 2 1)) (sym (at 2 2))) ,(all-of '(d1 l1) `(Lsyl (!! sx_abE r v1 ,moves-at) (Lsyl anr ,(up 2)))))))))
		(define at-rel (str T " (yod_prog Q) (sks_rel X Q A) (io_result f mz)"))
		(define moves-of-g (str "(skf_moves " G " X Q A I " at-rel " n w)"))
		# what the induction gives for the move after the one at hand
		(define (later c j) (str "(sk_step D L A = sx_mGo " c " " j " -> pr " c " (nat_add L (list_len " j ")) e. P)"))
		(def F local skf_later ((A P D L class) (dummy c j set)) wff (str "A. c A. j " (later "c" "j")))
		(theorem F skfLaterIs ((A P D L class) (bound c j set)) (str "skf_later A P D L <-> A. c A. j " (later "c" "j")) (named '(ibii Lid Lid)))
		(theorem F skfLaterC ((A P D L class) (c j u v set)) (str #"c = u /\ j = v -> (" (later "c" "j") " <-> " (later "u" "v") ")") (proof (by congr)))
		(theorem F skfLaterE ((A P D L class) (u v set) (bound c j set)) #"skf_later A P D L /\ sk_step D L A = sx_mGo u v -> pr u (nat_add L (list_len v)) e. P"
			(inst '(c j) '(u v) '(Lsyl (bi1i (!! skfLaterIs c j)) anl) (λ (h)
				`(Lmpd (Lsyl anr ,(up 2)) (mpbid (Lsyl skfLaterC (iand ,(at 2 1) ,(at 2 2))) ,h)))))
		(define bounds '(bound i s b a f w n d l z t k h m o x p v e e1 y s1 g c j r d1 l1 v1 z1 t1 m1 m2 n2 d2 l2 z2 s2 v2 set))
		(define F (add F 'skfStep `((I X Q A class) ,bounds (go ,GO) (end ,END))
			(str #"skq_placed Q A n d l /\ skf_later A " moves-of-g " d l -> pr d l e. " moves-of-g)
			(let*
				((placed `(Lsyl anl ,(up 3))) (g (at 3 1)) (sim (fst (at 3 2))) (ran (snd (at 3 2))) (step '(Lsyl anr anr)) (known (pth g 'anl 'anr)) (types `(Lsyl anl (Lsyl skq_type (Lsyl anl ,(up 2))))))
				`(Lsyl (!! skfInI r d1 l1 v1) (Lsyl (bi2i (!! skfOkIs z t)) (exp ,(ialds '(z t) `(exp
					,(open `(Lsyl (!! skqMoves c j m1 m2) (sxn_syl3 sk_stepTy ,(fst types) ,(pth types 'anr 'anl) ,(pth types 'anr 'anr)))
						(list '() `(sylc absurd (Lsyl skq_never ,placed) anr))
						(list '(c j)
							(uses '(s) `(Lsyl go (iand (iand ,(snd known) ,placed) (iand ,sim ,step)))
								(let ((d (λ (p) `(Lsyl ,p anl))))
									`(Lsyl (!! skfOkUse z1 t1) (iand
										(iand (Lsyl (!! skfInE r d1 l1 v1) (iand
												(Lsyl sx_indSet (Lsyl ,(pth 'anl 'anr 'anl) (Lsyl skq_type (Lsyl skq_next ,(d `(iand ,placed ,step))))))
												(Lsyl (!! skfLaterE m1 m2) (iand (Lsyl anr ,(up 4)) ,(d step)))))
											,(d g))
										(iand (Lsyl anl anr) (Lsyl skfRanMore (iand ,(d ran) (Lsyl anr anr)))))))))
						(list '(c j)
							`(Lsyl (bi2i (!! skfWellIs c)) ,(ex '(c) `(iand (Lsyl skq_body (iand ,placed ,step))
								(Lsyl end (iand (iand ,known (iand ,placed ,step)) (iand ,sim (Lsyl (!! skfGoesOn i b a f w t k h m o x p v e e1 y s1 g n2 d2 l2 z2 s2 v2) (iand ,g ,ran))))))))))))))))))
		(define F (add F 'skfRun `((I X Q A class) ,bounds (d0 l0 z0 t0 set) (go ,GO) (end ,END))
			(str "skq_placed Q A n d0 l0 /\\ (" G #" /\ (sks_sim Q A d0 z0 t0 /\ sks_ran X w t0)) -> "
				"E. c (skv_is (yod_prog Q) n (pr skl_ends (yod_term c)) /\\ skd_does I " at-rel " c z0)")
			`(Lsyl (Lsyl (bi1i (!! skfWellIs c)) (!! skfOkUse z1 t1)) (iand (iand (Lsyl (!! skfInE r d1 l1 v1) (iand (La1i ,V)
				(Lsyl (!! skq_ind d l c j (!! skfStep ,@(cdr (reverse (cdr (reverse bounds)))) go end)) anl))) (Lsyl anl anr)) (Lsyl anr anr)))))

		# -- After a related state

		(theorem F skfSame1 ((P N K class) (k set) (bound w set) (hK #"xSet K")) #"skv_is P N (pr skl_ends k) /\ skv_is P N (pr skl_ends K) -> k = K"
			`(!! opsUse w (La1i (xSetP ,ENDS ,V)) ,(snd `(xInjD ,ENDS ,V ,ENDS hK
				(mEqTrd (opsSym anr) (Lsyl skv_only (iand (Lsyl anr anl) (sylc xElL (sylc xPairEq ,refl (opsSym anr)) (Lsyl skv_val (Lsyl anl anl))))))))))
		(theorem F skf_same ((P N K class) (k set) (hK #"xSet K")) #"skv_is P N (pr skl_ends k) /\ skv_is P N (pr skl_ends K) -> k = K" (named '(skfSame1 hK)))
		(define all (cdr (reverse (cdr (reverse bounds)))))
		(define others '(d0 l0 z0 t0 k0 h0 m0 o0 x0))
		(define related "(((skq_placed Q A n d0 l0 /\\ sks_sim Q A d0 z0 t0) /\\ sks_ran X w t0) /\\ (skv_is (yod_prog Q) n (pr skl_ends k0) /\\ skd_stack h0 o0 x0 z0))")
		(define F (add F 'skfNextAt `((I X Q A class) (bound ,@all ,@others set) (go ,GO) (end ,END))
			(str G " /\\ " related " -> skr_next I " T " (yo_step (yod_prog Q)) (sks_rel X Q A) (yo_state h0 m0 (skd_env o0 x0) k0) (io_result f mz)")
			(uses '(c) `(Lsyl (!! skfRun ,@all go end) (iand ,(pth 'anr 'anl 'anl 'anl) (iand anl (iand ,(pth 'anr 'anl 'anl 'anr) ,(pth 'anr 'anl 'anr)))))
				(let ((same `(Lsyl (skf_same sxd_trSet) (iand (Lsyl (Lsyl anl anr) (Lsyl anr anl)) (Lsyl anl anr)))))
					`(mpbird (Lsyl congr_skr_next (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,refl ,same))) ,refl))))))
						(Lmpd (Lsyl ,(pth 'anr 'anr 'anr) anl) ,(all-of '(h0 m0 o0 x0) '(Lsyl (bi1i (!! skdDoesIs h0 m0 o0 x0)) (Lsyl anr anr)))))))))
		(define compiled #"(sx_isList sxt_SFun X /\ ((skl_blocks (yod_prog Q) /\ skd_blocks (yod_prog Q)) /\ sks_funs X Q A))")
		(define (eexs names p) (foldr (λ (x p) `(!! eex ,x ,p)) p names))
		# A /\ (E. NAMES B) -> C from B -> A -> C, as the names may be nowhere else
		(define (nested names p) `(imp (Lcom12 ,(eexs names p))))
		(define exit-event `(La1i (skl_give2 ,result-set (xPairNe ,(num 1)))))
		(define F (add F 'sksNext1 `((I X Q A class) (bound ,@all ,@others set) (p0 q0 set) (go ,GO) (end ,END))
			(str compiled " /\\ pr p0 q0 e. sks_rel X Q A -> skr_next I " T " (yo_step (yod_prog Q)) (sks_rel X Q A) p0 q0")
			`(imp (Lcom12 (Lsyl ,(eexs '(s b) (nested '(a f w) (nested '(n d0 l0 z0 t0) (nested '(k0 h0 m0 o0 x0) (exps 4
					(let* ((of (λ steps (apply pth (cons 'anr steps)))) (inj `(xInjD ,V ,V ,V ,V ,(at 4 3))) (result (at 4 2)) (blocks (of 'anr 'anl))
							(rules `(Lsyl skd_allRules (iand (iand (iand (La1i ,result-set) ,exit-event) ,(pth blocks 'anl 'anr 'anl)) ,(snd blocks)))))
						`(mpbird (Lsyl congr_skr_next (iand ,refl (iand ,refl (iand ,refl (iand ,refl (iand (mEqTrd ,(fst inj) (Lsyl anr ,(up 4))) (mEqTrd ,(snd inj) ,(snd result))))))))
							(Lsyl (!! skfNextAt ,@all ,@others go end)
								(iand (iand (iand (iand ,(of 'anl) ,(fst blocks)) (iand ,rules ,(of 'anr 'anr))) ,(fst result)) (iand ,(at 4 1) (Lsyl anl ,(up 4))))))))))))
				(!! skfRelE i s b a f w n ,@others p v))))))
))
