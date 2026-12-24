# What the ELF of the YAIR compiler does, when the SX compiler's ELF was observed to write it
(define-library (bootstrap yair-compiler runs)
	(import (owl toplevel)
		(core file)
		(frontend sx text terms)
		(only (core mm1) with-dummies)
		(only (bootstrap sx-compiler top result) s mp* other)
		(only (bootstrap sx pipeline prove) compiler-run)
		(only (bootstrap sx-compiler passes) sx-verified)
		(only (bootstrap yair-compiler passes) yair-compiler)
		(prefix (only (bootstrap sx-compiler top self-says) F) bootstrap/sx-compiler/top/self-says:)
		(prefix (only (bootstrap yair-compiler correct) F) bootstrap/yair-compiler/correct:)
		(prefix (only (bootstrap yair-compiler link main) F) bootstrap/yair-compiler/link/main:))
	(export F)
	(begin
		(define F (unit "bootstrap/yair-compiler/runs"))
		(import-unit F bootstrap/sx-compiler/top/self-says:F)
		(import-unit F bootstrap/yair-compiler/correct:F)
		(import-unit F bootstrap/yair-compiler/link/main:F)

		# --The program and the export
		(define (at-number c n) `(mEqTr ,c (ax_mp ,n anr)))
		(theorem F local ycr_io () #"slk_io yc_prog_table"
			`(iani yc_prog_names
				(iani (iani (iani ,(at-number 'yc_prog_c_Z 'yc_prog_n0) ,(at-number 'yc_prog_c_B0 'yc_prog_n1))
						(iani ,(at-number 'yc_prog_c_B1 'yc_prog_n2) ,(at-number 'yc_prog_c_Nil 'yc_prog_n3)))
					(iani ,(at-number 'yc_prog_c_Cons 'yc_prog_n4) ,(at-number 'yc_prog_c_ok 'yc_prog_n5)))))
		(theorem F local ycr_gives ((x set)) #"sx_isList sxt_Nat x -> sxm_gives (srd_prog yc_prog) (slk_val yc_prog_table x) (slk_val yc_prog_table (yc_main x))"
			`(!! opsUse v (La1i slk_valSet) (mpbid (Lsyl srdGivesC (iand ,refl anr)) (mpbird (Lsyl yc_prog_gives anl) anr))))
		(theorem F local ycr_givesAt ((X class)) #"sx_isList sxt_Nat X -> sxm_gives (srd_prog yc_prog) (slk_val yc_prog_table X) (slk_val yc_prog_table (yc_main X))"
			'(!! scs_givesAt x ycr_gives yc_mainEq))

		# --The results of the 2 compilers
		(theorem F local ycr_octets ((I O class)) #"sx_isList abs_byte I -> yc_main I = sx_ok O -> sx_isList sxt_Nat O /\ x_seq (sxd_bytes O)"
			(let ((run (compiler-run yair-compiler)))
				(with-dummies (c h s) `(exp (iand ,(run 'out) (Lsyl ,(up 6) (Lsyl abg_file (iand ,(run 'in) ,(run 'eq)))))))))
		(define (ok-is r) (s "(sx_head " r " = sym_ok -> " r " = sx_ok (sx_arg1 " r "))"))
		(theorem F local ycr_okCg ((R S class)) (s "R = S -> (" (ok-is "R") " <-> " (ok-is "S") ")") '(:steps (by congr)))
		(define abI '(!! sx_abI u v ycr_okCg))
		(define is-ok `(sylc ,abI (La1i (ax_mp ws_setSet sx_ok_set)) (La1i (La1i (ax_mp (ax_mp sx_arg1Node sx_ok_eq) Teqcom)))))
		(define (is-set c) (string->symbol (string-append "sx_" (symbol->string c) "_set")))
		(define (refused c) `(ax_mp ,(other c 'ok) (ax_mp ,(is-set c) ,abI)))
		(define (refused2 c) `(exp (sylc ,abI (La1i (ax_mp ws_setSet (ax_mp ws_setSet ,(is-set c)))) (La1i ,(other c 'ok)))))
		(theorem F local ycr_okIs ((R class)) (s "sx_isYcOut R -> " (ok-is "R"))
			`(Lsyl (!! sx_abE u v ycr_okCg) (!! sx_isYcOutInd a b
				,(refused 'ycText) ,(refused 'ycLower) ,(refused 'ycImage) ,is-ok ,(refused2 'ycProgram) ,(refused2 'ycCheck))))
		(theorem F local ycr_elfIs ((R class)) (s "sx_isResult R -> " (ok-is "R"))
			`(Lsyl (!! sx_abE u v ycr_okCg) (!! sx_isResultInd a ,(refused 'err) ,is-ok)))

		(define (nats k) `(Lsyl anl (Lsyl abs_octSeq ,k)))
		(define (hist h elf i x b) (s "(" h " ec. elf_regTraces " elf " /\\ " i " = sxd_bytes " x ") /\\ (io_in " h " " i " /\\ io_out " h " " b ")"))

		# --What the SX compiler's ELF wrote
		(def F yc_observed ((Elf Yc class) (e set) (dummy j g set)) wff
			(s "E. j E. g ((" (hist "g" "(sxd_bytes Elf)" "j" "Yc" "e") ") /\\ io_exits g mz)"))
		(define E "(sx_arg1 (sxv_main Yc))")
		(theorem F local ycr_made
			((Text Elf Yc class) (e set)
				(t #"sx_isList abs_byte Text") (r #"sxv_main Text = sx_ok Elf") (p #"ex_program (sx_arg1 (rd_text Text)) = sx_Some sxv_prog"))
			(s "yc_observed Elf Yc e -> sx_isList abs_byte Yc -> sxv_main Yc = sx_ok " E " /\\ e = sxd_bytes " E)
			(lets ((runs `(sylc (! self_runs Text Elf Yc (sx_arg1 (sxv_main Yc)) j g e t r p) ,(at 2 1) ,(fst (up 2))))
					(exits (snd (up 2))) (result `(Lsyl sxv_mainTy ,(nats (at 2 1)))))
				`(!! eex j (!! eex g (exp ,(open `(Lsyl sx_isResultInv (Lsyl sxv_mainTy ,(nats 'anr)))
					(list '() `(sylc absurd ,(fst (snd `(Lmpd anr ,(snd runs)))) ,exits))
					(list '() (note `(Lmpd ,(fst 'anr) (Lsyl ycr_elfIs ,result))
						`(iand anr ,(snd `(Lmpd (Lsyl ,exits anl) ,(fst (snd `(Lmpd anr (Lsyl ,(fst runs) anl)))))))))))))))
		(theorem F local ycr_ran ((T E P class))
			#"(sx_isList abs_byte T /\ sxv_main T = sx_ok E) /\ ex_program (sx_arg1 (rd_text T)) = sx_Some P -> scs_ran T E P"
			(open (fst (snd (mp* '(!! sxt_readerSound d) (fst 'anl) `(Lsyl ,((compiler-run sx-verified) 'eq 'rd-text) anl) 'anr)))
				(list '(d) (ex '(d) '(iand (Lsyl anl anl) anr)))))

		# --What the ELF of the YAIR compiler does
		(define (wrote o)
			(s "((~ b = mz -> io_allRead h /\\ io_starts " o " b) /\\ ((io_exits h mz -> io_allRead h /\\ b = " o ") /\\ ~ io_exits h u1))"))
		(define says
			(s "(yc_main X = sx_ok O -> " (wrote "(sxd_bytes O)") ") /\\ (~ sx_head (yc_main X) = sym_ok -> "
				"b = mz /\\ (~ io_exits h mz /\\ (io_exits h u1 -> io_allRead h)))"))
		(theorem F local ycr_wroteCg ((A B class) (h b set))
			(s "A = B -> (" (wrote "A") " <-> " (wrote "B") ")")
			'(:steps (by congr)))
		(theorem F local ycr_says ((T E X O class) (bound i set) (h b set))
			(s "scs_ran T E yc_prog -> sx_isList abs_byte X -> " (hist "h" "(sxd_bytes E)" "i" "X" "b") " -> " says)
			(lets ((X (nats (at 3 1))) (gives `(Lsyl ycr_givesAt ,X)) (of `(sylc ycr_octets ,(at 3 1) anr)))
				`(!! eex d (exp (exp (iand
					(exp (mpbid (Lsyl ycr_wroteCg (Lsyl scs_low ,(snd of)))
						,(mp* '(!! slk_correctOk d i ycr_io) (up 3)
							`(iand (iand ,X ,(fst of)) (mpbid (Lsyl srdGivesC (iand ,refl (Lsyl slk_valEq anr))) ,gives)) (at 3 2))))
					(exp ,(mp* '(!! slk_correctErr d i ycr_io) (up 3)
						`(iand (iand ,X (iand (Lsyl (iand sx_indSet sx_isYcOutSized) (Lsyl yc_mainTy ,X)) anr)) ,gives) (at 3 2)))))))))
		(theorem F local ycr_elfCg ((A B X class) (i h b set))
			(s "A = B -> ((" (hist "h" "A" "i" "X" "b") ") <-> (" (hist "h" "B" "i" "X" "b") "))") '(:steps (by congr)))
		(define observed
			(s "sx_isList abs_byte Yc /\\ ex_program (sx_arg1 (rd_text Yc)) = sx_Some yc_prog -> yc_observed Elf Yc e -> sx_isList abs_byte X -> "
				(hist "h" "e" "i" "X" "b") " -> "))
		(theorem F pub yc_runs
			((Text Elf Yc X O class) (bound i set) (e h b set)
				(t #"sx_isList abs_byte Text") (r #"sxv_main Text = sx_ok Elf") (p #"ex_program (sx_arg1 (rd_text Text)) = sx_Some sxv_prog"))
			(s observed says)
			(let ((made `(sylc (ycr_made t r p) ,(at 3 1) ,(fst (up 3)))))
				`(exp (exp (exp ,(mp* '(!! ycr_says i) `(Lsyl ycr_ran (iand (iand ,(fst (up 3)) ,(fst made)) ,(snd (up 3)))) (at 3 2)
					`(mpbid (Lsyl ycr_elfCg ,(snd made)) anr)))))))

		(define (means i b)
			(s "(E. q (((E. d (sxt_text " i " d /\\ yr_program d = sx_yIs q) /\\ A. d (sxt_text " i " d -> yr_program d = sx_yIs q)) /\\ "
				"yk_program q = sx_ykOk) /\\ refines (elf_regTraces " b ") (yt_traces q)))"))
		(theorem F local ycr_meansCg ((I J A B class) (bound d q set)) (s "I = J /\\ A = B -> (" (means "I" "A") " <-> " (means "J" "B") ")") '(:steps (by congr)))
		(theorem F pub yc_compiles
			((Text Elf Yc X class) (bound d q i set) (e h b set)
				(t #"sx_isList abs_byte Text") (r #"sxv_main Text = sx_ok Elf") (p #"ex_program (sx_arg1 (rd_text Text)) = sx_Some sxv_prog"))
			(s observed "io_exits h mz -> io_allRead h /\\ " (means "i" "b"))
			(lets ((runs (λ (o) (mp* `(! yc_runs Text Elf Yc X ,o i e h b t r p) (up 5) (at 5 1) (at 5 2) (at 5 3))))
					(is `(sylc ycr_okIs (Lsyl yc_mainTy ,(nats (at 5 2))) anr))
					(all `(Lmpd ,(at 5 4) ,(fst (snd `(Lmpd ,is ,(fst (runs '(sx_arg1 (yc_main X))))))))))
				`(exp (exp (exp (exp (casesd
					(exp (iand ,(fst all)
						(mpbird (Lsyl (!! ycr_meansCg d q) (iand ,(snd (fst (at 5 3))) ,(snd all))) (sylc (!! yc_correct d q) ,(at 5 2) ,is))))
					(exp (sylc absurd ,(fst (snd `(Lmpd anr ,(snd (runs 'X))))) ,(at 5 4))))))))))))
