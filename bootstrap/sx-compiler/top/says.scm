# What the octets of an ELF of the SX compiler do: the parts that each program's closed theorem has in common
(define-library (bootstrap sx-compiler top says)
	(import (owl toplevel)
		(core file)
		(only (core mm1) with-dummies)
		(frontend sx text terms)
		(only (frontend sx baseline proof tac) put-as uses)
		(only (bootstrap sx pipeline prove) compiler-run)
		(only (bootstrap sx-compiler passes) sx-verified)
		(prefix (only (bootstrap sx-compiler top link) F) bootstrap/sx-compiler/top/link:)
		(prefix (only (frontend sx baseline proof low) F) frontend/sx/baseline/proof/low:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/top/says"))
		(import-unit F bootstrap/sx-compiler/top/link:F)
		(import-unit F frontend/sx/baseline/proof/low:F)
		(define (s . l) (foldr string-append "" l))
		(define (mp* lem p . ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl lem p) ps))

		# -- Octets modulo 256
		(theorem F local scsAtCg ((S class) (i z b set)) #"z = b -> (bytes_at S i z <-> bytes_at S i b)" '(Lsyl edgeR (bi1i mSetEq)))
		# an octet of S is its remainder
		(theorem F local scsSmall ((S N class) (bound i z set)) #"bytes_seq S N /\ bytes_at S i z -> pNat z /\ paRem z word_mod8 z"
			(let ((below '(Lsyl anr (sylc (!! bytes_bound i z) anl anr))))
				`(iand (Lsyl indNatCv ,(fst below)) ,(mp* 'word_remSmall '(La1i word_mod8Nat) `(Lsyl indNatCv ,(fst below)) (snd below)))))
		(theorem F local scsLowAt ((S N class) (bound i b z x k set)) #"bytes_seq S N -> (bytes_at (io_low S) i b <-> bytes_at S i b)"
			(lets ((low '(!! sklLowAt z x k)) (small (λ (z p) `(Lsyl (!! scsSmall i ,z) (iand ,(up 2) ,p)))) (z (small 'z (fst 'anr))))
				`(ibid
					(exp ,(uses '(z) `(Lsyl anr (Lsyl (bi1i ,low) anr))
						`(mpbid (Lsyl scsAtCg ,(mp* 'word_remUnique '(La1i word_mod8Nat) (fst z)
							`(Lsyl indNatCv (Lsyl (Lsyl anl (bi1i ,low)) ,(at 2 1))) (snd z) (snd 'anr))) ,(fst 'anr))))
					(exp (Lsyl (bi2i ,low) (iand (Lsyl anl (Lsyl anr (sylc (!! bytes_bound i b) anl anr)))
						,(put-as 'z 'xSetS `(iand (mpbird (Lsyl scsAtCg anr) ,(at 2 1)) (mpbird (Lsyl word_remCongT anr) ,(snd (small 'b (at 2 1))))))))))))
		(theorem F local scsLowPair ((S class) (t set) (bound i b set)) #"t ec. io_low S -> E. i E. b zOp i b t" (with-dummies (z) 'bytes_cleanRel))
		(define (low-at b) `(!! scsLowAt i ,b z x k))
		(theorem F local scsLowSeq ((S N class) (bound t i b c z x k set)) #"bytes_seq S N -> bytes_seq (io_low S) N"
			`(iand
				(iand
					(iand (iand bytes_nat (La1i (!! ax_gen t (!! scsLowPair i b))))
						(!! iald i (exp (mpbird (!! exeqd b (Lsyl ,(low-at 'b) anl)) (sylc (!! bytes_total i b) anl anr)))))
					(!! iald i (!! iald b (exp (sylc (!! bytes_bound i b) anl (mpbid (Lsyl ,(low-at 'b) anl) anr))))))
				(!! iald i (!! iald b (!! iald c (exp (exp ,(mp* '(!! bytes_unique i b c) (up 2)
					`(mpbid (Lsyl ,(low-at 'b) ,(up 2)) ,(at 2 1)) `(mpbid (Lsyl ,(low-at 'c) ,(up 2)) anr)))))))))
		(theorem F pub scs_low ((S class)) #"x_seq S -> io_low S = S"
			(mp* '(!! bytes_ext i b) '(!! scsLowSeq t i b c z x k) 'Lid `(!! iald i (!! iald b ,(low-at 'b)))))

		# -- A run of the compiler
		(theorem F pub scs_octets ((I O class)) #"sx_isList abs_byte I -> sxv_main I = sx_ok O -> sx_isList sxt_Nat O /\ x_seq (sxd_bytes O)"
			(let ((run (compiler-run sx-verified)))
				(with-dummies (c h s) `(exp (iand ,(run 'out) (Lsyl ,(up 6) (Lsyl abg_file (iand ,(run 'in) ,(run 'eq)))))))))
		(theorem F local scsRead ((I O class)) #"sx_isList abs_byte I -> sxv_main I = sx_ok O -> rd_text I = sx_Some (sx_arg1 (rd_text I))"
			`(exp ,((compiler-run sx-verified) 'eq 'rd-text)))
		(def F scs_ran ((Text Elf P class) (dummy d set)) wff
			#"E. d ((sx_isList abs_byte Text /\ sxv_main Text = sx_ok Elf) /\ (sxt_text (sxd_bytes Text) d /\ ex_program d = sx_Some P))")
		(theorem F pub scs_run
			((Text Elf P class) (t #"sx_isList abs_byte Text") (r #"sxv_main Text = sx_ok Elf") (p #"ex_program (sx_arg1 (rd_text Text)) = sx_Some P"))
			#"scs_ran Text Elf P"
			'(ax_mp (ax_mp p (ax_mp (ax_mp r (ax_mp t scsRead)) (ax_mp t (!! sxt_readerSound d))))
				(Lsyl (!! eximi d (iand (La1i (iani t r)) Lid)) (Lsyl anl anr))))

		# -- What a history says, for the result of the program P on the octets of X
		(define hist "(h ec. elf_regTraces (sxd_bytes Elf) /\\ i = sxd_bytes X) /\\ (io_in h i /\\ io_out h b)")
		(define (wrote o) (s "(~ b = mz -> io_allRead h /\\ io_starts " o " b) /\\ ((io_exits h mz -> io_allRead h /\\ b = " o ") /\\ ~ io_exits h u1)"))
		(define refused "b = mz /\\ (~ io_exits h mz /\\ (io_exits h u1 -> io_allRead h))")
		(theorem F local scsWroteCg ((A B class) (h b set)) (s "A = B -> ((" (wrote "A") ") <-> (" (wrote "B") "))") '(:steps (by congr)))
		(theorem F pub scs_ok ((C Text Elf P X O class) (bound i set) (h b set) (c #"slk_io C") (run #"scs_ran Text Elf P"))
			(s "(sx_isList sxt_Nat X /\\ (sx_isList sxt_Nat O /\\ x_seq (sxd_bytes O))) /\\ sxm_gives (srd_prog P) (slk_val C X) (slk_val C (sx_ok O)) -> "
				hist " -> " (wrote "(sxd_bytes O)"))
			(let ((of (snd (fst (at 2 1)))))
				`(ax_mp run (!! eex d (exp (exp (mpbid (Lsyl scsWroteCg (Lsyl scs_low ,(snd of)))
					,(mp* '(!! slk_correctOk d i c) (up 2) `(iand (iand ,(fst (fst (at 2 1))) ,(fst of)) ,(snd (at 2 1))) 'anr))))))))
		(theorem F pub scs_err ((C Text Elf P X R class) (bound i set) (h b set) (c #"slk_io C") (run #"scs_ran Text Elf P"))
			(s "(sx_isList sxt_Nat X /\\ (slk_ok R /\\ ~ sx_head R = sym_ok)) /\\ sxm_gives (srd_prog P) (slk_val C X) (slk_val C R) -> "
				hist " -> " refused)
			'(ax_mp run (!! eex d (!! slk_correctErr d i c))))
		(theorem F pub scs_givesAt
			((bound x set) (C P X N class) (M (class x)) (g #"sx_isList sxt_Nat x -> sxm_gives (srd_prog P) (slk_val C x) (slk_val C M)") (m #"x = X -> M = N"))
			#"sx_isList sxt_Nat X -> sxm_gives (srd_prog P) (slk_val C X) (slk_val C N)"
			'(!! opsUse x sx_indSet (mpbid (Lsyl srdGivesC (iand (Lsyl slk_valEq anr) (Lsyl slk_valEq (Lsyl m anr))))
				(Lsyl g (mpbird (Lsyl sx_indCong anr) anl)))))

		# -- The compiler itself
		(theorem F local scsErrOk () #"slk_ok sx_err /\ ~ sx_head sx_err = sym_ok"
			'(iani (ax_mp slk_oksNil (slk_okNode (ax_mp sym_err_nat ws_natSet)))
				(ax_mp (ax_mp sym_ok_ne_err (ax_mp Teqcom con3)) (ax_mp (bi1i (ax_mp sx_headNode Teqeq1)) con3))))
		(theorem F pub scs_compiler
			((C Text Elf P X O class) (bound i set) (h b set) (c #"slk_io C") (run #"scs_ran Text Elf P")
				(g #"sx_isList sxt_Nat X -> sxm_gives (srd_prog P) (slk_val C X) (slk_val C (sxv_main X))"))
			(s "sx_isList abs_byte X -> " hist " -> (sxv_main X = sx_ok O -> " (wrote "(sxd_bytes O)")
				") /\\ (sxv_main X = sx_err -> " refused ")")
			(lets ((nats `(Lsyl anl (Lsyl abs_octSeq ,(up 2))))
					(gives `(mpbid (Lsyl srdGivesC (iand ,refl (Lsyl slk_valEq anr))) (Lsyl g ,nats)))
					(says (λ (lem of) `(exp (sylc (!! ,lem i c run) (iand (iand ,nats ,of) ,gives) ,(at 2 1))))))
				`(exp (iand ,(says 'scs_ok `(sylc scs_octets ,(up 2) anr)) ,(says 'scs_err '(La1i scsErrOk))))))
		# from sxv_correct, for the octets I read and B written
		(define (means i b)
			(s "(E. p ((E. d (sxt_text " i " d /\\ ex_program d = sx_Some p) /\\ A. d (sxt_text " i " d -> ex_program d = sx_Some p)) /\\ "
				"refines (elf_regTraces " b ") (sxm_traces (srd_prog p))))"))
		(theorem F local scsMeansCg ((I J A B class) (bound d p set)) (s "I = J /\\ A = B -> (" (means "I" "A") " <-> " (means "J" "B") ")") '(:steps (by congr)))
		(define ok-is "(sx_head R = sym_ok -> R = sx_ok (sx_arg1 R))")
		(theorem F local scsOkCg ((R S class)) (s "R = S -> (" ok-is " <-> (sx_head S = sym_ok -> S = sx_ok (sx_arg1 S)))") '(:steps (by congr)))
		(theorem F local scsOkIs ((R class)) (s "sx_isResult R -> " ok-is)
			`(Lsyl (!! sx_abE u v scsOkCg) (!! sx_isResultInd a
				(ax_mp (ax_mp (ax_mp scsErrOk anr) absurd) (ax_mp sx_err_set (!! sx_abI u v scsOkCg)))
				(sylc (!! sx_abI u v scsOkCg) (La1i (ax_mp ws_setSet sx_ok_set)) (La1i (La1i (ax_mp (ax_mp sx_arg1Node sx_ok_eq) Teqcom)))))))
		(theorem F pub scs_compiles
			((C Text Elf P X class) (bound d p i set) (h b set) (c #"slk_io C") (run #"scs_ran Text Elf P")
				(g #"sx_isList sxt_Nat X -> sxm_gives (srd_prog P) (slk_val C X) (slk_val C (sxv_main X))"))
			(s "sx_isList abs_byte X -> " hist " -> io_exits h mz -> io_allRead h /\\ " (means "i" "b"))
			(lets ((all (λ (k o) `(sylc (! scs_compiler C Text Elf P X ,o i h b c run g) ,(up k) ,(at k 1))))
					(result (λ (k) `(Lsyl sxv_mainTy (Lsyl anl (Lsyl abs_octSeq ,(up k)))))))
				`(exp (exp ,(open `(Lsyl sx_isResultInv ,(result 2))
					(list '() `(sylc absurd ,(fst (snd `(Lmpd anr ,(snd (all 3 'X))))) ,(at 3 2)))
					(list '()
						(note `(Lmpd ,(fst 'anr) (Lsyl scsOkIs ,(result 3)))
							(let ((exit `(Lmpd ,(at 4 2) ,(fst (snd `(Lmpd anr ,(fst (all 4 '(sx_arg1 (sxv_main X))))))))))
								`(iand ,(fst exit)
									(mpbird (Lsyl (!! scsMeansCg d p) (iand ,(snd (fst (at 4 1))) ,(snd exit)))
										(sylc (!! sxv_correct d p) ,(up 4) anr)))))))))))))
