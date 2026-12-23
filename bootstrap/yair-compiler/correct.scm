# The verified YAIR compiler: a compile that succeeds went through a value of each pass, and the theorems of the reader, of the
# lowering and of the backend are about these. Of the check of types it says only that it took the program
(define-library (bootstrap yair-compiler correct)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(bootstrap sx-compiler top image)
		(prefix (only (bootstrap yair-compiler lower) F) bootstrap/yair-compiler/lower:)
		(prefix (only (frontend yair text reader) F) frontend/yair/text/reader:))
	(export F yc-run)
	(begin
		(define F (unit "bootstrap/yair-compiler/correct"))
		(import-unit F bootstrap/yair-compiler/lower:F)
		(import-unit F frontend/yair/text/reader:F)

		# --The parts of a run of yc-main that gives octets
		(theorem F local ycc_if ((p wff) (A E O class) (h #"~ sx_head E = sym_ok")) #"ws_if p A E = sx_ok O -> p /\ A = sx_ok O"
			`(casesd (exp (iand anr (mEqTrd ,(sym '(Lsyl ws_ifT anr)) anl)))
				(exp (sylc absurd (La1i h) (mEqTrd (Lsyl sx_headEq (mEqTrd ,(sym '(Lsyl ws_ifF anr)) anl)) (La1i sx_headNode))))))
		(define (refused c) `(ycc_if (mtbir (ax_mp sx_headNode Teqeq1) ,(sx-sym-ne c 'ok))))
		(define D "(sx_arg1 (rd_text I))")
		(define P (s "(sx_arg1 (yr_program " D "))"))
		(define L (s "(yc_lower " P ")"))
		(define A (s "(ab_image (sx_arg1 " L "))"))
		(theorem F local ycc_run ((I O class))
			(s "yc_main I = sx_ok O -> sx_head (rd_text I) = sym_Some /\\ (sx_head (yr_program " D ") = sym_yIs /\\ (sx_head (yk_program "
				P ") = sym_ykOk /\\ (sx_head " L " = sym_Some /\\ (sx_head " A " = sym_Some /\\ sx_ok (sx_arg1 " A ") = sx_ok O))))")
			(foldr (λ (c p) `(Lsyl (sxce_and ,p) ,(refused c))) (refused 'ycImage) '(ycText ycProgram ycCheck ycLower)))

		(define (is x) (s "(sx_head " x " = sym_yIs -> " x " = sx_yIs (sx_arg1 " x "))"))
		(theorem F local ycc_isCg ((A B class)) (s "A = B -> (" (is "A") " <-> " (is "B") ")") '(:steps (by congr)))
		(theorem F local ycc_is ((T X class)) (s "sx_isYRes T X -> " (is "X"))
			(let ((abI '(!! sx_abI w u ycc_isCg)))
				`(Lsyl (!! sx_abE w u ycc_isCg) (!! sx_isYResInd a b
					(sylc ,abI (La1i (ax_mp ws_setSet sx_yIs_set)) (La1i (La1i (ax_mp (ax_mp sx_arg1Node sx_yIs_eq) Teqcom))))
					(exp (sylc ,abI (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_yNo_set))) (La1i ,(other 'yNo 'yIs))))))))
		(theorem F local ycc_taken ((X class)) #"sx_isYkRes X -> sx_head X = sym_ykOk -> X = sx_ykOk"
			`(exp (Lmpd (Lsyl sx_isYkResInv anl) (eord (exp anr)
				(exp (sylc absurd (La1i ,(sx-sym-ne 'ykNo 'ykOk)) (mEqTrd ,(sym '(Lsyl anl anr)) (Lsyl anr anl))))))))

		(define (body p)
			(s "(((E. d (sxt_text (sxd_bytes I) d /\\ yr_program d = sx_yIs " p ") /\\ A. d (sxt_text (sxd_bytes I) d -> yr_program d = sx_yIs " p
				")) /\\ yk_program " p " = sx_ykOk) /\\ refines (elf_traces (sxd_bytes O)) (yt_traces " p "))"))
		(theorem F local ycc_bodyCg ((I O P Q class) (bound d set)) (s "P = Q -> (" (body "P") " <-> " (body "Q") ")")
			(let ((is '(Lsyl Teqeq2 sx_yIs_eq)))
				`(aneqd (aneqd (aneqd (!! exeqd d (aneqd (La1i Lbiid) ,is)) (!! aleqd d (imeqd (La1i Lbiid) ,is))) (Lsyl Teqeq1 yk_programEq))
					(Lsyl ycl_refCg ycl_tracesEq))))
		# from sx_isList abs_byte I /\ yc_main I = sx_ok O, D a bound name: `read` what yr_readerSound says of the program P, `taken`
		# that the check of types takes P, `lower` what ycl_lower says of its lowering B, `list` that O is a list of numbers, `image`
		# that O is the ELF of B
		(define (yc-run d)
			(lets ((part (λ (i) (fold (λ (p i) `(Lsyl anr ,p)) '(Lsyl ycc_run anr) (iota 0 1 i)))) (head (λ (i) `(Lsyl anl ,(part i))))
					(tR '(Lsyl rd_textTy (Lsyl anl (Lsyl abs_octSeq anl))))
					(tD `(Lsyl yr_programTy (Lsyl sx_isDatum_elE (sylc sxce_someTy ,tR ,(head 0)))))
					(read (mp* `(!! yr_readerSound ,d) 'anl `(sylc sxce_some ,tR ,(head 0)) `(sylc ycc_is ,tD ,(head 1))))
					(tL `(Lsyl yc_lowerTy (Lsyl anl ,read))) (lower (mp* 'ycl_lower `(Lsyl anl ,read) `(sylc sxce_some ,tL ,(head 3))))
					(tA `(Lsyl ab_imageTy (Lsyl anl ,lower))) (eO `(Lsyl sx_ok_inj1 ,(part 5))))
				(λ (what)
					(case what
						((read) read)
						((taken) `(sylc ycc_taken (Lsyl yk_programTy (Lsyl anl ,read)) ,(head 2)))
						((lower) lower)
						((list) `(mpbid (Lsyl sx_indCong ,eO) (Lsyl sx_isList_elE (sylc sxce_someTy ,tA ,(head 4)))))
						((image) (tr `(sylc sxce_some ,tA ,(head 4)) `(Lsyl sx_Some_eq ,eO)))))))
		(theorem F pub yc_correct ((I O class) (bound d p set))
			(s "sx_isList abs_byte I -> yc_main I = sx_ok O -> E. p " (body "p"))
			(lets ((run (yc-run 'd)) (set (λ (t) `(Lsyl sx_indSet ,t))) (typed `(Lsyl anl ,(run 'lower))))
				`(exp ,(mp* '(!! sxce_exI p (!! ycc_bodyCg d)) (set `(Lsyl anl ,(run 'read)))
					`(iand (iand (Lsyl anr ,(run 'read)) ,(run 'taken))
						,(mp* 'refines_trans (mp* '(!! sxce_sound b o) (set (run 'list)) (set typed) `(iand ,typed ,(run 'image))) `(Lsyl anr ,(run 'lower))))))))))
