# What the row of a branch needs around the call of `fetch`: its text, the room, and what the call leaves as it is
(define-library (backend baseline proof branchfacts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend object proof eval) equation)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof relate) core-of writes)
		(only (backend baseline proof regions) region-less region-text)
		(only (backend baseline proof secondarm) again-by)
		(prefix (only (backend amd64-baseline proof after) F) backend/amd64-baseline/proof/after:)
		(prefix (only (backend baseline proof branchopen) F) backend/baseline/proof/branchopen:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/branchfacts"))
		(import-unit F backend/amd64-baseline/proof/after:F)
		(import-unit F backend/baseline/proof/branchopen:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define order "bls_order A B C O S")

		# --The test in SX: `fetch`, and a comparison of the register with 0
		(generate F (λ (env mutation) (map (λ (r) (equation env r 'bl_load 'bl_ri 'bl_reg 'bl_cmp)) '((blr_testIs (S C) () (bl_test S (sx_bWord C)))))))
		(define compared "(bl_ri (sx_B1 (sx_B1 (sx_B1 sx_Z))) R (sx_iQuad sx_Z) sx_Nil)")
		(theorem F blr_textOf ((V Ls X Y I J class)) "X = Y -> (blt_text V Ls X I J <-> blt_text V Ls Y I J)" (proof (by congr)))
		(theorem F blr_testEq ((U C R T class)) (str "T = R -> bl_load U C sx_Z (bl_ri (sx_B1 (sx_B1 (sx_B1 sx_Z))) T (sx_iQuad sx_Z) sx_Nil) = bl_load U C sx_Z " compared) (proof (by congr)))
		(theorem F blr_testText ((V Ls S C R I J class))
			(str "R = bl_reg (sx_arg1 S) C sx_Z -> blt_text V Ls (bl_test S (sx_bWord C)) I J -> blt_text V Ls (bl_load (sx_arg1 S) C sx_Z " compared ") I J")
			`(exp (mpbid (Lsyl blr_textOf (mEqTrd (La1i blr_testIs) (Lsyl blr_testEq (opsSym anl)))) anr)))
		# the state in front of the text X, where nothing was to come
		(theorem F blr_coreComes ((J V Vf M A B C O S G I Q H U D X Mi Ls Ad K class))
			#"(bls_core J V M A B C O S G I Q H U D I sx_Nil Ls sx_Nil /\ blt_owed V Vf Ls Ad K I) /\ blt_text Vf Ls X I Mi -> bls_core J V M A B C O S G I Q H U D Mi X Ls sx_Nil"
			(let* ((core (on 'anl 'anl)) (to (core-of core 'to)) (text (on 'anr)) (nat (core-of core 'nat-i)))
				`(iand ,(core-of core 'ground) (iand (iand
						(iand ,(fst to) (iand (iand ,(on 'anr 'anl 'anr) ,(pth to 'anr 'anl 'anr)) (Lmpd ,(snd text) (Lsyl blt_owedText (iand ,(on 'anl 'anr) (iand (iand ,nat ,nat) (Lsyl ordIrrefl ,nat)))))))
						,(core-of core 'pos))
					(iand ,(core-of core 'room) (iand ,(core-of core 'places-type) ,(core-of core 'places)))))))

		# --The comparison has 7 octets
		(theorem F blr_threeFour ((I class)) (str "pNat I -> pAdd (pAdd I (pAdd (ms (ms (ms mz))) u4)) mz = pAdd I " (number-text 7)) (proof (by lia)))
		(theorem F blr_sevenLong ((V E R Ls I class))
			(str #"pNat I /\ ((sx_isList abs_ins " compared #" /\ (ws_isSet Ls /\ ws_isSet sx_Nil)) /\ abl_text V E (ab_puts " compared " Ls sx_Nil) I mz) -> pAdd I " (number-text 7) " = E")
			(let* ((nI 'anl) (sets (on 'anr 'anl 'anr)) (puts `(Lsyl abl_putsRaw ,(on 'anr 'anl))) (list-j (snd (fst puts)))
					(quads `(Lmpd ,(snd sets) (Lmpd ,(fst sets) (Lsyl ab_putsSet (Lsyl sx_indSet ,list-j)))))
					(first `(iand (iand ,(fst (fst puts)) ,quads) (mpbid (Lsyl abl_textEq ,(snd puts)) ,(on 'anr 'anr))))
					(nat (λ (k) (fold (λ (p _) `(Lsyl pSuccNat ,p)) (n 0) (iota 0 1 k))))
					(step (λ (k p) (snd `(Lsyl abl_textRaw (iand (iand ,nI (iand ,(nat k) ,same)) ,p)))))
					(three (step 2 (step 1 (step 0 first))))
					(text `(mpbid (Lsyl abl_textEq (Lsyl abs_appNilT ,(snd (fst three)))) ,(snd three)))
					(end (snd `(Lsyl abl_quadObs (iand (iand (iand ,nI ,(nat 3)) (iand ,list-j ,sets)) ,text))))
					(seven `(sylc pAddNat ,(nat 3) ,(n 4)))
					(is `(Lsyl blr_noText (iand ,sets (iand (sylc pAddNat ,nI ,seven) (Lsyl abl_textOn (iand (iand ,nI ,seven) ,(snd end))))))))
				`(mEqTrd (opsSym (mEqTrd (Lsyl blm_zero (sylc pAddNat ,nI ,seven)) (Lsyl blr_threeFour ,nI))) ,is)))

		# --The room
		(define seven (number-text 7))
		(define six (number-text 6))
		(define rooms #"((((pNat I /\ pNat Q) /\ (pNat In /\ pNat Qn)) /\ pAdd I Q = pAdd In Qn)")
		(theorem F blr_branchRoom ((I Q In Qn class)) (str rooms #" /\ ~ paLT In I) /\ ~ paLT Qn blc_most_octets -> ~ paLT Q (pAdd " (number-text 10) " mz)") (proof (by lia :cert ((0 -1) (1 1) (2 1)))))
		(theorem F blr_branchOn ((I Mi In class)) #"((pNat I /\ pNat Mi) /\ ~ paLT Mi I) /\ pAdd (pAdd Mi u2) u4 = In -> ~ paLT In I" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_branchSum ((I Q P Mi In Qn class))
			(str rooms #" /\ (pNat P /\ pNat Mi)) /\ (pAdd P " seven #" = Mi /\ pAdd (pAdd Mi u2) u4 = In) -> pAdd (pAdd P " seven ") (pAdd " six #" Qn) = pAdd In Qn /\ pAdd I Q = pAdd P (pAdd " seven " (pAdd " six " Qn))")
			(proof (by lia :cert (((1 1) (2 1)) ((0 1) (1 -1) (2 -1))))))

		# --What stays behind the call: the places that `fetch` may write to, and the words of the blocks
		(define arena '(("arena" B)))
		(define called "(blm_and (blm_span (pAdd A blc_size_arena) B) (bls_emits A O S blf_args))")
		(theorem F blr_calledTexts ((A B C O S class)) (str order " -> blm_less " called " (blt_writes A B C S)")
			`(Lsyl blm_lessAnd (iand (Lsyl blm_lessRight ,(region-less 'Lid arena arena)) (Lsyl blm_lessLeft bls_emitsWrites))))
		(define texts (append writes arena))
		(define flat (region-text texts))
		(theorem F blr_textsFlat ((A B C O S class)) (str order " -> blm_less (blt_writes A B C S) " flat) `(Lsyl blm_lessAnd (iand ,(region-less 'Lid writes texts) ,(region-less 'Lid arena texts))))
		(define F (again-by F "Texts" (str "blm_same " flat " M N") texts))
		(theorem F blr_againSelf ((M A class) (bound m x y u set)) "T. -> blr_again M M A"
			(named '(iand (!! iald m (!! iald x (!! iald y (exp (exp anr))))) (!! iald u (iand (exp anr) (exp anr))))))

		# --A name in a register is in 1 of the 16
		(theorem F blr_homedOf ((S Y class) (bound a set)) #"abl_regsOk S /\ sx_isNat Y -> blr_homed (sx_arg1 S) Y"
			(let* ((parts `(Lsyl (Lsyl (bi1i abl_regsParts) anl) anl)) (nat (on 'anl 'anr)) (set '(La1i ws_setSet)))
				(named `(!! iald a (exp (Lsyl anl (Lmpd (Lsyl abl_homesAt (iand ,(pth parts 'anr 'anl) (iand (iand ,set ,nat) anr)))
					(Lsyl abj_slotHome (iand ,(pth parts 'anr 'anr) (iand ,set (Lsyl sx_indSet ,nat)))))))))))

		# --Out of the item and what is given
		(theorem F blr_branchOut ((Fi X class) (bound m a c d v set)) #"blt_branch Fi X -> blt_isName X /\ E. m E. a E. c E. d E. v Fi = blt_put blc_op_branch m a (natv X) c d v" (named 'Lid))
		(theorem F blr_headC ((M T P F G E class)) "F = G -> (blt_head M T P F E <-> blt_head M T P G E)" (proof (by congr)))
))
