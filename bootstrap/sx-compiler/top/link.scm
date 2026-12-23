# The verified SX compiler and the function of the export that main of its text is: each run of the ELF is one that this allows
(define-library (bootstrap sx-compiler top link)
	(import (owl toplevel)
		(core file)
		(frontend sx text terms)
		(frontend sx source tac)
		(prefix (only (bootstrap sx-compiler top verified) F) bootstrap/sx-compiler/top/verified:)
		(prefix (only (frontend sx link run) F) frontend/sx/link/run:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/top/link"))
		(import-unit F bootstrap/sx-compiler/top/verified:F)
		(import-unit F frontend/sx/link/run:F)
		(define (s . l) (foldr string-append "" l))
		(define (mp* lem p . ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl lem p) ps))
		(define compiled "(sx_isList abs_byte T /\\ sxv_main T = sx_ok E) /\\ (sxt_text (sxd_bytes T) d /\\ ex_program d = sx_Some P)")

		# -- The result of a run is that of M
		(define (result z)
			(s "E. o ((M = sx_ok o /\\ sx_isList sxt_Nat o) /\\ " z " ec. io_ok (sxd_bytes o)) \\/ ~ sx_head M = sym_ok /\\ " z " ec. io_err"))
		(def F slk_out ((bound x set) (M (class x)) (I class) (dummy o z set)) class
			(s "{z | E. x ((sx_isList sxt_Nat x /\\ I = sxd_bytes x) /\\ (" (result "z") "))}"))
		# that Y is in the result, for any name of the bound O
		(def F local slkcRes ((M class) (y set) (dummy o set)) wff (result "y"))
		(theorem F local slkcResIs ((M class) (y set) (bound o set)) (s "slkcRes M y <-> " (result "y")) '(ibii Lid Lid))
		(theorem F local slkcIn ((bound x set) (M (class x)) (I class) (y set))
			#"y ec. slk_out x M I <-> E. x ((sx_isList sxt_Nat x /\ I = sxd_bytes x) /\ slkcRes M y)"
			'(!! mBeta z1 (!! exeqd x (aneq2d (oreqd (!! exeqd o1 (aneq2d clCong)) (aneq2d clCong))))))
		(theorem F local slkcAt ((C P M X I class) (y set) (h #"slk_io C"))
			#"sx_isList sxt_SFun P /\ ((sx_isList sxt_Nat X /\ I = sxd_bytes X) /\ (sxm_gives (srd_prog P) (slk_val C X) (slk_val C M) /\ slk_res M)) -> (y ec. sxm_run (srd_prog P) I <-> slkcRes M y)"
			(lets ((typed (fst (fst 'anr))) (gives (fst (snd 'anr)))
					# the run on I by the theorem LEM, D facts behind the first
					(run (λ (d lem gives last) (tr (downs d `(Lsyl srdRunC ,(snd (fst 'anr)))) (mp* lem (downs d 'anl) (downs d typed) gives last))))
					(ok (λ (d o) # from O : M = 'ok o and its type
							(run d '(slk_runOk h) `(mpbid (Lsyl srdGivesC (iand ,refl (Lsyl slk_valEq ,(fst o)))) ,(downs d gives)) (snd o))))
					(err (λ (d e) (run d '(slk_runErr h) (downs d gives) e)))
					(kinds (λ (d) (downs d `(Lsyl (bi1i (!! slkResIs o1)) ,(snd (snd 'anr))))))
					(to-res (λ (p) `(Lsyl (bi2i (!! slkcResIs o1)) ,p))))
				`(ibid
					(exp ,(open (kinds 1)
						(list '(o1) (to-res `(orld ,(ex '(o1) `(iand anr (mpbid (Lsyl bCEval ,(ok 2 'anr)) ,(down 'anr)))))))
						(list '() (to-res `(orrd (iand ,(snd 'anr) (mpbid (Lsyl bCEval ,(err 2 'anr)) ,(down 'anr))))))))
					(exp ,(open '(Lsyl (bi1i (!! slkcResIs o1)) anr)
						(list '(o1) `(mpbird (Lsyl bCEval ,(ok 2 (fst 'anr))) ,(snd 'anr)))
						(list '()
							(open (kinds 2)
								(list '(o1) `(sylc absurd ,(fst (down 'anr)) ,(tr `(Lsyl sx_headEq ,(fst 'anr)) '(La1i sx_headNode))))
								(list '() `(mpbird (Lsyl bCEval ,(err 3 'anr)) ,(snd (down 'anr)))))))))))
		(theorem F local slkcRun
			((bound x set) (C P class) (M (class x)) (i set) (h #"slk_io C")
				(g #"sx_isList sxt_Nat x -> sxm_gives (srd_prog P) (slk_val C x) (slk_val C M)")
				(r #"sx_isList sxt_Nat x -> slk_res M"))
			#"sx_isList sxt_SFun P -> sxm_run (srd_prog P) i = slk_out x M i"
			(let ((at (λ (t p) `(Lsyl (slkcAt h) (iand ,t (iand ,p (iand (Lsyl g ,(fst p)) (Lsyl r ,(fst p)))))))))
				`(Lsyl (bi2i (!! df_cleq y1)) (!! iald y1 (ibid
					(exp (Lsyl (bi2i (!! slkcIn x))
						(casesd (!! eximd x (exp (iand anr (mpbid ,(at (up 2) 'anr) (Lsyl anr anl)))))
							(exp (sylc absurd (La1i mNoBits) (mpbid (Lsyl bCEval (Lsyl (!! slk_runBad x h) anr)) (Lsyl anr anl)))))))
					(syld (La1i (bi1i (!! slkcIn x))) (Lcom12 (!! eex x (exp (mpbird ,(at 'anr '(Lsyl anl anl)) (Lsyl anr anl)))))))))))

		(theorem F pub slk_resResult ((X class)) #"sx_isResult X -> slk_res X"
			`(Lsyl (!! sx_abE u1 v1 slk_resC) (!! sx_isResultInd a1
				(ax_mp (ax_mp slk_oksNil (slk_resNode (ax_mp sym_err_nat ws_natSet) (ax_mp sym_ok_ne_err (ax_mp Teqcom con3)))) (ax_mp sx_err_set (!! sx_abI u1 v1 slk_resC)))
				(sylc (!! sx_abI u1 v1 slk_resC) (La1i (ax_mp ws_setSet sx_ok_set)) slk_resOk))))

		# -- The histories
		(theorem F local slkcTracesCg ((bound i set) (F G (class i)) (W wff) (e #"W -> F = G")) #"W -> io_traces i F = io_traces i G" '(:steps (by congr)))
		(theorem F local slkcRefinesCg ((A B S class)) #"A = B -> (refines S A <-> refines S B)" '(:steps (by congr)))
		# the program P is the one of the theorem of the compiler
		(theorem F local slkcRuns ((T E P class) (bound d set)) (s compiled " -> refines (elf_traces (sxd_bytes E)) (sxm_traces (srd_prog P))")
			(open '(sylc (!! sxv_correct d p1) (Lsyl anl anl) (Lsyl anr anl))
				(list '(p1)
					(let ((p= `(Lsyl sx_Some_inj1 ,(tr2 `(Lmpd ,(down '(Lsyl anl anr)) (Lsyl (!! eal d) ,(snd (fst 'anr)))) (down '(Lsyl anr anr))))))
						`(mpbid (Lsyl sxve_meansCg (Lsyl sxb_spEq ,p=)) ,(snd 'anr))))))
		# and it is well typed, as the reader of the compiler gave it
		(theorem F local slkcTyped ((T E P class) (bound d set)) (s compiled " -> sx_isList sxt_SFun P")
			(lets ((byte '(Lsyl anl anl)) (run '(Lsyl sxve_run (Lsyl anr anl))) (tR `(Lsyl rd_textTy (Lsyl anl (Lsyl abs_octSeq ,byte))))
					(tX `(Lsyl ex_programTy (Lsyl sx_isDatum_elE (sylc sxce_someTy ,tR ,(fst run)))))
					(read (mp* '(!! sxt_readerSound d) byte `(sylc sxce_some ,tR ,(fst run)) `(sylc sxce_some ,tX ,(fst (snd run))))))
				`(mpbid (Lsyl sx_indCong (Lsyl sx_Some_inj1 ,(tr2 `(Lmpd (Lsyl anl anr) (Lsyl (!! eal d) ,(snd (snd read)))) '(Lsyl anr anr)))) ,(fst read))))
		(theorem F pub slk_correct
			((bound x d i set) (C T E P class) (M (class x)) (h #"slk_io C")
				(g #"sx_isList sxt_Nat x -> sxm_gives (srd_prog P) (slk_val C x) (slk_val C M)")
				(r #"sx_isList sxt_Nat x -> slk_res M"))
			(s compiled " -> refines (elf_traces (sxd_bytes E)) (io_traces i (slk_out x M i))")
			`(mpbid (Lsyl slkcRefinesCg (slkcTracesCg (Lsyl (!! slkcRun x h g r) (!! slkcTyped d)))) (!! slkcRuns d)))

		# -- One history, on the octets I where the result is F
		(define (say f)
			(s "((~ b = mz -> io_allRead h /\\ E. o (" f " = io_ok o /\\ io_starts (io_low o) b)) /\\ "
				"(io_exits h mz -> io_allRead h /\\ E. o (" f " = io_ok o /\\ b = io_low o))) /\\ (io_exits h u1 -> io_allRead h /\\ " f " = io_err)"))
		(theorem F local slkcHist ((bound i o set) (F (class i)) (h b set)) (s "h ec. io_traces i F -> io_in h i -> io_out h b -> " (say "F"))
			(let ((all (mp* '(! io_tracesSay i o F h b h) '(Lsyl anl anl) '(Lsyl anr anl) 'anr)) (err (λ (p) `(iand ,(fst p) ,(fst (snd p))))))
				`(exp (exp (iand ,(fst all) (exp ,(err `(Lmpd anr ,(down (fst (snd all)))))))))))
		(theorem F local slkcSays ((T E P F class) (bound d i o set) (h b set))
			(s "((" compiled ") /\\ sxm_run (srd_prog P) i = F) /\\ (h ec. elf_traces (sxd_bytes E) /\\ (io_in h i /\\ io_out h b)) -> " (say "F"))
			(lets ((all (mp* '(!! slkcHist i o) '(sylc refines_at (Lsyl (!! slkcRuns d) (Lsyl anl anl)) (Lsyl anl anr)) '(Lsyl anl (Lsyl anr anr)) '(Lsyl anr (Lsyl anr anr))))
					(is '(Lsyl anr anl)) (use (λ (p) `(Lmpd anr ,(down p))))
					(out (λ (p) `(exp (iand ,(fst (use p)) (Lmpd ,(snd (use p)) (!! eximd o (exp (iand ,(tr2 (downs 2 is) (fst 'anr)) ,(snd 'anr))))))))))
				`(iand (iand ,(out (fst (fst all))) ,(out (snd (fst all)))) (exp (iand ,(fst (use (snd all))) ,(tr2 (down is) (snd (use (snd all)))))))))
		(theorem F local slkcStartsCg ((A B class) (b set)) #"A = B -> (io_starts (io_low A) b <-> io_starts (io_low B) b)" '(:steps (by congr)))
		(theorem F local slkcLowCg ((A B class)) #"A = B -> io_low A = io_low B" '(:steps (by congr)))
		(define (says run) # the 3 parts of what a history on the octets of X says, from the run on X
			`(Lsyl (!! slkcSays d i o1) (iand (iand (Lsyl anl anl) ,(tr `(Lsyl srdRunC ,(snd (fst 'anr))) run)) (iand (Lsyl anl (Lsyl anl anr)) (Lsyl anr anr)))))
		(define a-run '(Lsyl anr anl))
		(define a-typed '(Lsyl (!! slkcTyped d) (Lsyl anl anl)))
		(theorem F pub slk_correctOk ((C T E P X O class) (bound d i set) (h b set) (c #"slk_io C"))
			(s compiled " -> (sx_isList sxt_Nat X /\\ sx_isList sxt_Nat O) /\\ sxm_gives (srd_prog P) (slk_val C X) (slk_val C (sx_ok O)) -> "
				"(h ec. elf_traces (sxd_bytes E) /\\ i = sxd_bytes X) /\\ (io_in h i /\\ io_out h b) -> "
				"(~ b = mz -> io_allRead h /\\ io_starts (io_low (sxd_bytes O)) b) /\\ "
				"((io_exits h mz -> io_allRead h /\\ b = io_low (sxd_bytes O)) /\\ ~ io_exits h u1)")
			(lets ((all (says (mp* '(slk_runOk c) a-typed (fst (fst a-run)) (snd a-run) (snd (fst a-run)))))
					(use (λ (p) `(Lmpd anr ,(down p))))
					(read (λ (p case) `(exp (iand ,(fst (use p)) ,(open (snd (use p)) (list '(o1) case))))))
					(o= ((at-of (meet '(0 . (the l sxd_spSet)) '(0 . o1) (fst 'anr))) 'o1)))
				`(exp (exp (iand
					,(read (fst (fst all)) `(mpbid (Lsyl slkcStartsCg ,o=) ,(snd 'anr)))
					(iand
						,(read (snd (fst all)) (tr (snd 'anr) `(Lsyl slkcLowCg ,o=)))
						(inotda ,(clashed (meet '(0 . (the l sxd_spSet)) '(1 . 0) (snd (use (snd all))))))))))))
		(theorem F pub slk_correctErr ((C T E P X R class) (bound d i set) (h b set) (c #"slk_io C"))
			(s compiled " -> (sx_isList sxt_Nat X /\\ (slk_ok R /\\ ~ sx_head R = sym_ok)) /\\ sxm_gives (srd_prog P) (slk_val C X) (slk_val C R) -> "
				"(h ec. elf_traces (sxd_bytes E) /\\ i = sxd_bytes X) /\\ (io_in h i /\\ io_out h b) -> b = mz /\\ (~ io_exits h mz /\\ (io_exits h u1 -> io_allRead h))")
			(lets ((all (says (mp* '(slk_runErr c) a-typed (fst (fst a-run)) (snd a-run) (snd (fst a-run)))))
					(use (λ (p) `(Lmpd anr ,(down p))))
					(no (λ (p) (open (snd (use p)) (list '(o1) (clashed (meet '(1 . 0) '(0 . o1) (fst 'anr))))))))
				`(exp (exp (iand (casesd (exp anr) (exp ,(no (fst (fst all))))) (iand (inotda ,(no (snd (fst all)))) (exp ,(fst (use (snd all))))))))))))
