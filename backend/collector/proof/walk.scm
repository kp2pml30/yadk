# The bodies of the collector's blocks op by op, on environments that are written out
(define-library (backend collector proof walk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-mul)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(prefix (only (backend object proof goes) F) backend/object/proof/goes:)
		(prefix (only (backend object proof launch) F) backend/object/proof/launch:)
		(prefix (only (backend object proof simjump) F) backend/object/proof/simjump:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/walk"))
		(import-unit F backend/object/proof/launch:F)
		(import-unit F backend/object/proof/goes:F)
		(import-unit F backend/object/proof/simjump:F)
		(define str string-append)
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define word (pS (num 0) (num 64)))
		(define bit (pS (num 0) (num 1)))

		(def F cgr_goes ((P L R M G K B class)) wff #"abp_ybEnv G -> pr (yb_state M G K) B e. obl_expand (yb_step P L) R")
		(def F cgr_ok ((P L R I M G B class) (dummy j set)) wff #"E. j (pr I (pr (yb_types G) j) e. P /\ cgr_goes P L R M G j B)")
		(define F (congr-lemmas F '((cgr_goes 7 #t) (cgr_ok 7 #t))))
		(def F cgr_w ((X M class)) class #"sxd_cons (pr (yb_bv u40) X) M")
		(theorem F pub cgr_enter ((P L R I M G J class) (b set) (hJ #"xSet J"))
			#"pr I (pr (yb_types G) J) e. P -> cgr_goes P L R M G J b -> cgr_ok P L R I M G b"
			`(exp ,(put-names '() '((j hJ)) (λ (lf eq) (lf '(and (wcel (pr I (pr (yb_types G) j)) P) (cgr_goes P L R M G j b)) 'Lid)))))

		# --The ops: on variables for the memory and the environment, then on sets
		(define at-sets '((m hM) (g hG)))
		(define (goes-to m g k) `(cgr_goes P L R ,m ,g ,k b))
		(theorem F cgr_let1 ((P L R X F J U Y class) (m g b set) (bound g2 set) (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hY #"xSet Y"))
			#"yb_layout P L /\ obl_does P L F g m U Y -> cgr_goes P L R m (yb_set g X (pr U Y)) J b -> cgr_goes P L R m g (yb_let X F J) b"
			`(exp (exp ,(mps '(!! obl_runDoes g2 hX hF hJ hU hY) `(iand (iand ,(pth (up 2) 'anl) anr) ,(pth (up 2) 'anr))
				`(!! iald g2 (exp (sylc xElL (Lsyl xEq1 ,(congr 'congr_yb_state same `(opsSym ,(fst 'anr)) same))
					(Lmpd (mpbid (Lsyl abpD_envC ,(fst 'anr)) ,(snd 'anr)) ,(at 3 1)))))))))
		(theorem F pub cgr_let ((P L R M G X F J U Y class) (b set) (hM #"xSet M") (hG #"xSet G") (hX #"xSet X") (hF #"xSet F") (hJ #"xSet J") (hU #"xSet U") (hY #"xSet Y"))
			#"yb_layout P L /\ obl_does P L F G M U Y -> cgr_goes P L R M (yb_set G X (pr U Y)) J b -> cgr_goes P L R M G (yb_let X F J) b"
			(of-names at-sets `(imp (and (yb_layout P L) (obl_does P L F g m U Y)) (imp ,(goes-to 'm '(yb_set g X (pr U Y)) 'J) ,(goes-to 'm 'g '(yb_let X F J))))
				'(!! cgr_let1 g2 hX hF hJ hU hY)))
		(theorem F cgr_do1 ((P L R F J class) (m n g b set) (bound a set) (hF #"xSet F") (hJ #"xSet J"))
			#"yb_layout P L /\ (abp_ybFunOp F /\ yb_op P L F g m mz n mz) -> cgr_goes P L R n g J b -> cgr_goes P L R m g (yb_do F J) b"
			`(exp (exp (!! opsUse a (La1i ,(pS V V (num 6) 'hF 'hJ)) (sylc xElL (Lsyl xEq1 anr)
				(Lsyl obl_goesRun ,(mps '(obl_goesDo hF hJ) 'anr `(iand (iand ,(pth (up 3) 'anl) ,(at 3 2)) ,(pth (up 3) 'anr)) `(Lmpd ,(at 3 2) ,(at 3 1)))))))))
		(theorem F pub cgr_do ((P L R M N G F J class) (b set) (hM #"xSet M") (hN #"xSet N") (hG #"xSet G") (hF #"xSet F") (hJ #"xSet J"))
			#"yb_layout P L /\ (abp_ybFunOp F /\ yb_op P L F G M mz N mz) -> cgr_goes P L R N G J b -> cgr_goes P L R M G (yb_do F J) b"
			(of-names (cons '(n hN) at-sets)
				`(imp (and (yb_layout P L) (and (abp_ybFunOp F) (yb_op P L F g m (mz) n (mz)))) (imp ,(goes-to 'n 'g 'J) ,(goes-to 'm 'g '(yb_do F J))))
				'(!! cgr_do1 a hF hJ)))
		(define (branch run) `(exp (exp ,(mps `(,run hC hI hJ) `(iand (iand ,(pth (up 2) 'anl) anr) ,(pth (up 2) 'anr)) `(Lmpd anr ,(at 2 1))))))
		(define (branch-stmt bit j) `(imp (and (yb_layout P L) (yb_at g C (yb_bv (u1)) ,bit)) (imp ,(goes-to 'm 'g j) ,(goes-to 'm 'g '(yb_branch C I J)))))
		(theorem F cgr_yes1 ((P L R C I J class) (m g b set) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"yb_layout P L /\ yb_at g C (yb_bv u1) u1 -> cgr_goes P L R m g I b -> cgr_goes P L R m g (yb_branch C I J) b" (branch 'obl_runBranch1))
		(theorem F cgr_no1 ((P L R C I J class) (m g b set) (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"yb_layout P L /\ yb_at g C (yb_bv u1) mz -> cgr_goes P L R m g J b -> cgr_goes P L R m g (yb_branch C I J) b" (branch 'obl_runBranch0))
		(theorem F pub cgr_yes ((P L R M G C I J class) (b set) (hM #"xSet M") (hG #"xSet G") (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"yb_layout P L /\ yb_at G C (yb_bv u1) u1 -> cgr_goes P L R M G I b -> cgr_goes P L R M G (yb_branch C I J) b"
			(of-names at-sets (branch-stmt '(u1) 'I) '(cgr_yes1 hC hI hJ)))
		(theorem F pub cgr_no ((P L R M G C I J class) (b set) (hM #"xSet M") (hG #"xSet G") (hC #"xSet C") (hI #"xSet I") (hJ #"xSet J"))
			#"yb_layout P L /\ yb_at G C (yb_bv u1) mz -> cgr_goes P L R M G J b -> cgr_goes P L R M G (yb_branch C I J) b"
			(of-names at-sets (branch-stmt '(mz) 'J) '(cgr_no1 hC hI hJ)))

		# --The arguments of a jump
		(def F cgr_args ((G A W class)) wff #"yb_argsOk G A /\ yb_args G A = W")
		(define F (congr-lemmas F '((cgr_args 3 #t))))
		(theorem F pub cgr_argsNil ((G class)) #"cgr_args G mz mz" (named '(iani obl_okNone (!! obl_noRel i v (!! nexi x (mt anl obl_noPair))))))
		(define given-arg #"(abp_ybEnv G /\ pr A V e. G)")
		(define arg-in #"E. x (pr i x e. sxd_cons A B /\ pr x v e. G)")
		(define arg-out #"pr i v e. sxd_cons V (yb_args G B)")
		(theorem F cgr_consTo ((G A B V class) (i v set) (bound x j set) (hA #"xSet A") (hV #"xSet V")) (str given-arg " -> " arg-in " -> " arg-out)
			`(!! opsElim x (exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j)) anrl) (eord
				(exp (mpbird (Lsyl (obl_consZeroC ,V) anrl) ,(mps `(abpD_mapAt hA ,V hV) (pth (up 2) 'anl 'anl) `(sylc xElL (Lsyl xEq1 anrr) ,(snd (at 2 1))) (pth (up 2) 'anr))))
				(!! opsElim j (exp (mpbird (Lsyl obl_consUp anrl) (Lsyl (bi2i (!! obl_argsAt x ,V ,V)) (Lsyl (!! iex x) (iand anrr ,(snd (at 2 1)))))))))))))
		(theorem F cgr_consOf ((G A B V class) (i v set) (bound x j set) (hA #"xSet A") (hV #"xSet V")) (str given-arg " -> " arg-out " -> " arg-in)
			`(exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j)) anr) (eord
				(exp (!! xPut x hA (iand (mpbird (Lsyl (obl_consZeroC ,V) ,(fst (at 2 1))) anr)
					(sylc xElL (sylc xPairEq (opsSym anr) (opsSym ,(snd (at 2 1)))) ,(pth (up 3) 'anr)))))
				(!! opsElim j (exp (Lmpd (Lsyl (bi1i (!! obl_argsAt x ,V ,V)) anrr) (!! eximd x (exp (iand (mpbird (Lsyl obl_consUp ,(fst (at 2 1))) anrl) anrr))))))))))
		(theorem F cgr_argsUp ((G A V B class) (hA #"xSet A") (hV #"xSet V")) (str given-arg #" -> yb_args G (sxd_cons A B) = sxd_cons V (yb_args G B)")
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i v) `(bitrd (La1i (!! obl_argsAt x ,V ,V)) (ibid (!! cgr_consTo x j hA hV) (!! cgr_consOf x j hA hV)))))))
		(theorem F cgr_okUp ((G A V B class) (hA #"xSet A") (hV #"xSet V")) #"pr A V e. G /\ yb_argsOk G B -> yb_argsOk G (sxd_cons A B)"
			(named `(iand
				,(all '(i x) `(exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j)) anr) (eord
					(exp (!! xPut v hV (sylc xElL (sylc xPairEq (opsSym ,(snd (at 2 1))) (opsSym anr)) ,(pth (up 3) 'anl))))
					(!! opsElim j (exp (sylc (!! obl_okHas j x v) ,(pth (up 2) 'anr) anrr)))))))
				(Lsyl obl_mapCons (Lsyl obl_okMap anr)))))
		(theorem F pub cgr_argsCons ((G A V B W class) (hA #"xSet A") (hV #"xSet V"))
			#"abp_ybEnv G /\ pr A V e. G -> cgr_args G B W -> cgr_args G (sxd_cons A B) (sxd_cons V W)"
			`(exp (iand (Lsyl (cgr_okUp hA hV) (iand anlr anrl)) (mEqTrd (Lsyl (cgr_argsUp hA hV) anl) (sylc sxd_consEq ,same anrr)))))
		(theorem F cgr_argsUp1 ((G B class)) #"T. -> yb_args G (sxd_from1 B) = sxd_from1 (yb_args G B)"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i v) `(bitrd (La1i (!! obl_argsAt x ,V ,V)) (ibid
				(!! opsElim x (exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anrl) (!! opsElim j (exp
					(mpbird (Lsyl obl_fromUp anrl) (Lsyl (bi2i (!! obl_argsAt x ,V ,V)) (Lsyl (!! iex x) (iand anrr ,(snd (at 2 1)))))))))))
				(exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anr) (!! opsElim j (exp (Lmpd (Lsyl (bi1i (!! obl_argsAt x ,V ,V)) anrr)
					(!! eximd x (exp (iand (mpbird (Lsyl obl_fromUp ,(fst (at 2 1))) anrl) anrr))))))))))))))
		(theorem F pub cgr_argsFrom ((G B W class)) #"cgr_args G B W -> cgr_args G (sxd_from1 B) (sxd_from1 W)"
			(named `(iand
				(iand
					,(all '(i x) `(exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anr) (!! opsElim j (exp (sylc (!! obl_okHas j x v) ,(pth (up 2) 'anl) anrr))))))
					(Lsyl obl_mapFrom1 (Lsyl obl_okMap anl)))
				(mEqTrd (La1i (ax_mp tru cgr_argsUp1)) (Lsyl sxd_from1Eq anr)))))

		(theorem F cgr_jump1 ((P L R K B E class) (m g b set) (bound j set) (hK #"xSet K") (hB #"xSet B"))
			#"yb_layout P L /\ (abp_ybEnv g -> cgr_args g B E) -> cgr_ok P L R K m E b -> cgr_goes P L R m g (yb_jump K B) b"
			(let* ((args `(Lmpd ,(at 3 2) ,(pth (up 3) 'anr))) (is (snd args)) (env (at 3 2)))
				`(exp (exp (Lmpd ,(at 2 1) (!! opsElim j (exp ,(mps `(obl_runDet ,(pS (num 8) 'hK 'hB) ,(pS V `(obl_argsSetC ,V hB) V))
					`(iand (iand ,(pth (up 3) 'anl) ,env) (iand (La1i (ax_mp tru (obl_detJump hK hB))) (Lsyl (obl_stepJump hK hB ,V) (iand ,(fst args)
						(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (Lsyl congr_yb_types (opsSym ,is)))) anrl)))))
					`(sylc xElL (Lsyl xEq1 ,(congr 'congr_yb_state same `(opsSym ,is) same))
						(Lmpd (mpbid (Lsyl abpD_envC ,is) (Lsyl (obl_envArgs hB) (iand ,env ,(fst args)))) anrr))))))))))
		(theorem F pub cgr_jump ((P L R M G K B E class) (b set) (hM #"xSet M") (hG #"xSet G") (hK #"xSet K") (hB #"xSet B"))
			#"yb_layout P L /\ (abp_ybEnv G -> cgr_args G B E) -> cgr_ok P L R K M E b -> cgr_goes P L R M G (yb_jump K B) b"
			(of-names at-sets `(imp (and (yb_layout P L) (imp (abp_ybEnv g) (cgr_args g B E))) (imp (cgr_ok P L R K m E b) ,(goes-to 'm 'g '(yb_jump K B))))
				'(!! cgr_jump1 j hK hB)))

		# --Lookups
		(theorem F pub cgr_here ((G X V class) (hX #"xSet X") (hV #"xSet V")) #"pr X V e. yb_set G X V"
			'(ax_mp (ax_mp (iani mEqId mEqId) orl) (bi2i (obl_setAt hX hV))))
		(theorem F pub cgr_there ((G X V A W class) (hX #"xSet X") (hV #"xSet V") (hA #"xSet A") (hW #"xSet W") (n #"~ A = X") (h #"pr A W e. G"))
			#"pr A W e. yb_set G X V" '(ax_mp (ax_mp (iani n h) orr) (bi2i (obl_setAt hA hW))))
		(theorem F pub cgr_past ((G X V A W class) (hX #"xSet X") (hV #"xSet V") (hA #"xSet A") (hW #"xSet W"))
			#"~ A = X -> pr A W e. G -> pr A W e. yb_set G X V" '(exp (Lsyl (bi2i (obl_setAt hA hW)) orr)))
		(theorem F pub cgr_first ((V W class) (hV #"xSet V")) #"pr mz V e. sxd_cons V W"
			`(ax_mp tru (!! opsUse y (La1i ,(num 0)) (sylc xElL (Lsyl xEq1 anr) (mpbird (Lsyl (obl_consZeroC hV) anr) ,same)))))
		(theorem F obl_fromUpC ((M W class) (i y set) (hW #"xSet W")) #"y = ms i -> (pr y W e. sxd_from1 M <-> pr i W e. M)"
			(of-names '((w1 hW)) '(imp HERE (iff (wcel (pr y w1) MAP) (wcel (pr i w1) M))) 'obl_fromUp))
		(theorem F cgr_nextOf((I J V W M class) (bound i j set) (hI #"xSet I") (hV #"xSet V")) #"ms I = J /\ pr I V e. M -> pr J V e. sxd_cons W M"
			`(!! opsUse i (La1i hI) (sylc xElL (Lsyl xEq1 (mEqTrd (Lsyl Tsuceq anr) anll))
				(Lsyl (obl_consAfter hV) (sylc xElL (Lsyl xEq1 (opsSym anr)) anlr)))))
		(theorem F cgr_fromOf ((I J V M class) (bound i j set) (hI #"xSet I") (hV #"xSet V")) #"ms I = J /\ pr I V e. M -> pr J V e. sxd_from1 M"
			`(!! opsUse i (La1i hI) (!! opsUse j (La1i obl_msSet) (sylc xElL (Lsyl xEq1 (mEqTrd ,(at 2 2) (mEqTrd (Lsyl Tsuceq ,(at 2 1)) ,(pth (up 2) 'anl))))
				(mpbird (Lsyl (obl_fromUpC hV) anr) (sylc xElL (Lsyl xEq1 (opsSym ,(at 2 1))) ,(pth (up 2) 'anr)))))))
		(theorem F pub cgr_next ((I J V W M class) (hI #"xSet I") (hV #"xSet V") (n #"ms I = J") (h #"pr I V e. M")) #"pr J V e. sxd_cons W M"
			(named '(ax_mp (iani n h) (!! cgr_nextOf i j hI hV))))
		(theorem F pub cgr_from ((I J V M class) (hI #"xSet I") (hV #"xSet V") (n #"ms I = J") (h #"pr I V e. M")) #"pr J V e. sxd_from1 M"
			(named '(ax_mp (iani n h) (!! cgr_fromOf i j hI hV))))

		# --Types
		(theorem F cgr_typesAt ((G class) (i v set) (bound x set)) #"pr i v e. yb_types G <-> E. x pr i (pr v x) e. G" '(!! obl_typesAt x))
		(theorem F cgr_consE ((V M W class) (i set) (bound j set) (hW #"xSet W")) #"pr i W e. sxd_cons V M -> i = mz /\ W = V \/ E. j (i = ms j /\ pr j W e. M)"
			(of-names '((w1 hW)) '(imp (wcel (pr i w1) (sxd_cons V M)) (or (and (= i (mz)) (= w1 V)) (ex j (and (= i (ms j)) (wcel (pr j w1) M))))) '(bi1i (!! sxd_consAt j))))
		(theorem F cgr_fromE ((M W class) (i set) (bound j set) (hW #"xSet W")) #"pr i W e. sxd_from1 M -> E. j (i = ms j /\ pr j W e. M)"
			(of-names '((w1 hW)) '(imp (wcel (pr i w1) (sxd_from1 M)) (ex j (and (= i (ms j)) (wcel (pr j w1) M)))) '(bi1i (!! sxd_from1At j))))
		(theorem F pub cgr_typesNil () #"yb_types mz = mz" 'obl_typesNone)
		(theorem F cgr_typesUp ((T X M class) (hT #"xSet T") (hX #"xSet X")) #"T. -> yb_types (sxd_cons (pr T X) M) = sxd_cons T (yb_types M)"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i v) `(bitrd (La1i (!! cgr_typesAt x)) (ibid
				(!! opsElim x (exp (Lmpd (Lsyl (!! cgr_consE j ,(pS V V)) anr) (eord
					(exp (mpbird (Lsyl (obl_consZeroC ,V) anrl) ,(fst `(xInjD ,V ,V hT hX anrr))))
					(!! opsElim j (exp (mpbird (Lsyl obl_consUp anrl) (Lsyl (bi2i (!! cgr_typesAt x)) (Lsyl (!! iex x) anrr)))))))))
				(exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j)) anr) (eord
					(exp (!! xPut x hX (mpbird (Lsyl (obl_consZeroC ,(pS V V)) ,(fst (at 2 1))) (sylc xPairEq ,(snd (at 2 1)) anr))))
					(!! opsElim j (exp (Lmpd (Lsyl (bi1i (!! cgr_typesAt x)) anrr)
						(!! eximd x (exp (mpbird (Lsyl (obl_consUpC ,(pS V V)) ,(fst (at 2 1))) anr)))))))))))))))
		(theorem F pub cgr_typesCons ((T X M S class) (hT #"xSet T") (hX #"xSet X")) #"yb_types M = S -> yb_types (sxd_cons (pr T X) M) = sxd_cons T S"
			`(mEqTrd (La1i (ax_mp tru (cgr_typesUp hT hX))) (sylc sxd_consEq ,same Lid)))
		(theorem F cgr_typesUp1 ((M class)) #"T. -> yb_types (sxd_from1 M) = sxd_from1 (yb_types M)"
			(named `(Lsyl (!! obl_relEq a b c d) ,(all '(i v) `(bitrd (La1i (!! cgr_typesAt x)) (ibid
				(!! opsElim x (exp (Lmpd (Lsyl (!! cgr_fromE j ,(pS V V)) anr) (!! opsElim j (exp
					(mpbird (Lsyl obl_fromUp anrl) (Lsyl (bi2i (!! cgr_typesAt x)) (Lsyl (!! iex x) anrr))))))))
				(exp (Lmpd (Lsyl (bi1i (!! sxd_from1At j)) anr) (!! opsElim j (exp (Lmpd (Lsyl (bi1i (!! cgr_typesAt x)) anrr)
					(!! eximd x (exp (mpbird (Lsyl (obl_fromUpC ,(pS V V)) ,(fst (at 2 1))) anr))))))))))))))
		(theorem F pub cgr_typesFrom ((M S class)) #"yb_types M = S -> yb_types (sxd_from1 M) = sxd_from1 S"
			`(mEqTrd (La1i (ax_mp tru cgr_typesUp1)) (Lsyl sxd_from1Eq Lid)))

		# --Jumps to a word
		(def F cgr_leads ((P L R W M G B class) (dummy i set)) wff #"E. i (pr i W e. L /\ cgr_ok P L R i M G B)")
		(define F (congr-lemmas F '((cgr_leads 7 #t))))
		(theorem F cgr_nats ((G class) (bound a v t x set)) #"abp_ybNat G -> pr a v e. G -> E. t E. x (v = pr t x /\ pNat x)" '(Lsyl (!! eal v) (!! eal a)))
		(theorem F cgr_natAt1 ((G class) (a u w set) (bound c v t x set)) #"abp_ybEnv G /\ pr a (pr u w) e. G -> pNat w"
			`(!! opsUse c (La1i ,V) (!! opsUse v (La1i ,(pS V V)) (Lmpd
				,(mps '(!! cgr_nats c v t x) (pth (up 2) 'anl 'anr) `(sylc xElL (sylc xPairEq (opsSym ,(at 2 1)) (opsSym anr)) ,(pth (up 2) 'anr)))
				(!! opsElim t (!! opsElim x (exp (mpbird (Lsyl bNatCong ,(snd `(xInjD ,V ,V ,V ,V (mEqTrd (opsSym anlr) anrl)))) anrr))))))))
		(theorem F cgr_natAt ((G A U W class) (hA #"xSet A") (hU #"xSet U") (hW #"xSet W")) #"abp_ybEnv G /\ pr A (pr U W) e. G -> pNat W"
			(of-names '((a hA) (u hU) (w hW)) '(imp (and (abp_ybEnv G) (wcel (pr a (pr u w)) G)) (pNat w)) '(!! cgr_natAt1 c v t x)))
		(theorem F cgr_jumpInd1 ((P L R B E S W C class) (m g j b set) (hB #"xSet B") (hC #"xSet C") (hW #"xSet W"))
			#"(yb_layout P L /\ yb_blockAt P L S W j) /\ ((yb_types E = S /\ yb_at g C (yb_code S) W) /\ (abp_ybEnv g -> cgr_args g B E)) -> cgr_goes P L R m E j b -> cgr_goes P L R m g (yb_jumpInd C B) b"
			(let* ((h (λ steps (apply pth (cons (up 2) steps)))) (env (at 2 2)) (args `(Lmpd ,env ,(h 'anr 'anr))) (is (snd args))
					(types `(opsSym (mEqTrd (Lsyl congr_yb_types ,is) ,(h 'anr 'anl 'anl)))))
				`(exp (exp ,(mps `(obl_runDet ,(pS (num 9) 'hC 'hB) ,(pS V `(obl_argsSetC ,V hB) V))
					`(iand (iand ,(h 'anl 'anl) ,env) (iand (La1i (ax_mp tru (obl_detJumpInd hC hB))) (Lsyl (obl_stepJumpInd hC hB ,V hW) (iand ,(fst args) (iand
						(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (Lsyl congr_yb_code ,types))) ,(h 'anr 'anl 'anr))
						(mpbid ,(congr 'congr_yb_blockAt same same types same same) ,(h 'anl 'anr)))))))
					`(sylc xElL (Lsyl xEq1 ,(congr 'congr_yb_state same `(opsSym ,is) same))
						(Lmpd (mpbid (Lsyl abpD_envC ,is) (Lsyl (obl_envArgs hB) (iand ,env ,(fst args)))) ,(at 2 1))))))))
		(define jump-stmt (λ (m g j) `(imp (and (and (yb_layout P L) (yb_blockAt P L S W ,j)) (and (and (= (yb_types E) S) (yb_at ,g C (yb_code S) W)) (imp (abp_ybEnv ,g) (cgr_args ,g B E))))
			(imp (cgr_goes P L R ,m E ,j b) (cgr_goes P L R ,m ,g (yb_jumpInd C B) b)))))
		(theorem F cgr_jumpIndC ((P L R B E S W C G class) (m j b set) (hB #"xSet B") (hC #"xSet C") (hW #"xSet W") (hG #"xSet G"))
			#"(yb_layout P L /\ yb_blockAt P L S W j) /\ ((yb_types E = S /\ yb_at G C (yb_code S) W) /\ (abp_ybEnv G -> cgr_args G B E)) -> cgr_goes P L R m E j b -> cgr_goes P L R m G (yb_jumpInd C B) b"
			(of-names '((g hG)) (jump-stmt 'm 'g 'j) '(cgr_jumpInd1 hB hC hW)))
		# the last 2 ops: the word is made a `code` value, and the run goes on where it leads
		(define set-code `(abp_setSet xSetS (xSetP hX ,(pS (pS (num 1) 'hS) 'hW))))
		(theorem F cgr_codeJump1 ((P L R X A S K W E class) (m g b set) (bound i j g2 set)
				(hX #"xSet X") (hA #"xSet A") (hS #"xSet S") (hK #"xSet K") (hW #"xSet W"))
			#"yb_layout P L /\ (yb_at g A (yb_bv u40) W /\ yb_types E = S) -> (abp_ybEnv (yb_set g X (pr (yb_code S) W)) -> cgr_args (yb_set g X (pr (yb_code S) W)) K E) -> cgr_leads P L R W m E b -> cgr_goes P L R m g (yb_let X (code_ptr_code S A) (yb_jumpInd X K)) b"
			(let* ((h (λ steps (apply pth (cons (up 5) steps)))) (block `(Lsyl (obl_blockHere ,V) (iand ,(fst (at 5 4)) (sylc xElL (Lsyl xEq2 (Lsyl xEq1 ,(h 'anr 'anr))) ,(fst (at 5 5)))))))
				`(exp (exp (exp (Lmpd ,(at 3 2) (!! opsElim i (exp (Lmpd ,(snd (at 4 4)) (!! opsElim j (exp (Lmpd ,(at 5 3) ,(mps
					`(!! cgr_let1 g2 hX ,(pS (num 3) (num 1) 'hS 'hA) ,(pS (num 9) 'hX 'hK) ,(pS (num 1) 'hS) hW)
					`(iand ,(h 'anl) ,(mps `(obl_doesCode hA hS hW ,V) `(iand ,(h 'anr 'anl) (Lsyl (cgr_natAt hA ,word hW) (iand ,(at 5 3) ,(h 'anr 'anl)))) block))
					(mps `(cgr_jumpIndC hK hX hW ,set-code) `(iand (iand ,(h 'anl) ,block) (iand (iand ,(h 'anr 'anr) (La1i (cgr_here hX ,(pS (pS (num 1) 'hS) 'hW)))) ,(at 5 1))) (snd (at 5 5))))))))))))))))
		(theorem F pub cgr_codeJump ((P L R M G X A S K W E class) (b set) (hM #"xSet M") (hG #"xSet G") (hX #"xSet X") (hA #"xSet A") (hS #"xSet S")
				(hK #"xSet K") (hW #"xSet W"))
			#"yb_layout P L /\ (yb_at G A (yb_bv u40) W /\ yb_types E = S) -> (abp_ybEnv (yb_set G X (pr (yb_code S) W)) -> cgr_args (yb_set G X (pr (yb_code S) W)) K E) -> cgr_leads P L R W M E b -> cgr_goes P L R M G (yb_let X (code_ptr_code S A) (yb_jumpInd X K)) b"
			(of-names at-sets `(imp (and (yb_layout P L) (and (yb_at g A (yb_bv (u40)) W) (= (yb_types E) S)))
					(imp (imp (abp_ybEnv (yb_set g X (pr (yb_code S) W))) (cgr_args (yb_set g X (pr (yb_code S) W)) K E))
						(imp (cgr_leads P L R W m E b) ,(goes-to 'm 'g '(yb_let X (code_ptr_code S A) (yb_jumpInd X K))))))
				'(!! cgr_codeJump1 i j g2 hX hA hS hK hW)))

		# --For the tactic: the positions, a type, the ops on memory
		(theorem F cgr_ms0 () #"T. -> ms mz = u1" (proof (by lia)))
		(theorem F cgr_ms1 () #"T. -> ms u1 = u2" (proof (by lia)))
		(theorem F cgr_ms2 () #"T. -> ms u2 = Tb1 u1" (proof (by lia)))
		(theorem F cgr_ms3 () #"T. -> ms (Tb1 u1) = u4" (proof (by lia)))
		(theorem F cgr_ms4 () #"T. -> ms u4 = Tb1 u2" (proof (by lia)))
		(theorem F cgr_ms5 () #"T. -> ms (Tb1 u2) = Tb0 (Tb1 u1)" (proof (by lia)))
		(theorem F cgr_ms6 () #"T. -> ms (Tb0 (Tb1 u1)) = Tb1 (Tb1 u1)" (proof (by lia)))
		(theorem F cgr_ms7 () #"T. -> ms (Tb1 (Tb1 u1)) = u8" (proof (by lia)))
		(theorem F cgr_ms8 () #"T. -> ms u8 = Tb1 u4" (proof (by lia)))
		(theorem F cgr_doesLoad ((P L G M A X Y class) (hA #"xSet A") (hX #"xSet X") (hY #"xSet Y"))
			#"yb_at G A (yb_bv u40) X -> mem_raw_loadRel M X u8 Y -> obl_does P L (mem_raw_load A u8) G M (yb_bv u40) Y"
			`(exp (mpbid ,(congr 'congr_obl_does same same same same same `(Lsyl congr_yb_bv (La1i ,(bkM-mul 8 8))) same) ,(mps `(obl_doesLoad hA ,(num 8) hX hY) 'anl 'anr))))
		(theorem F cgr_doesStore ((P L G M A B X Y M2 class) (hA #"xSet A") (hB #"xSet B") (hX #"xSet X") (hY #"xSet Y"))
			#"yb_at G A (yb_bv u40) X /\ yb_at G B (yb_bv u40) Y -> mem_raw_storeRel M X u8 Y M2 -> abp_ybFunOp (mem_raw_store A u8 B) /\ yb_op P L (mem_raw_store A u8 B) G M mz M2 mz"
			`(exp ,(mps `(obl_doesStore hA ,(num 8) hB hX hY) '(iand (Lsyl anl anl) (Lsyl obl_at88 (Lsyl anr anl))) 'anr)))))
