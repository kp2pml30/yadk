# From the end of the linked program to that of its ELF. The compiler runs here, by the evaluator
(define-library (example link elf)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (mm0 env) env-names)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend amd64-bootstrap proof layout) elf-code-end)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (bootstrap sx eval eval) sx-eval-start sx-eval sx-eval-tree sx-eval-goals)
		(only (model yair link tac) at num)
		(prefix (only (example link source) F prog) example/link/source:)
		(prefix (only (example link finish) F) example/link/finish:)
		(prefix (only (backend object proof halts) F) backend/object/proof/halts:)
		(prefix (only (backend amd64-baseline proof correct) F) backend/amd64-baseline/proof/correct:)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:))
	(export F)
	(begin
		(define F (unit "example/link/elf"))
		(import-unit F example/link/source:F)
		(import-unit F example/link/finish:F)
		(import-unit F backend/object/proof/halts:F)
		(import-unit F backend/amd64-baseline/proof/correct:F)
		(import-unit F bootstrap/sx/eval/lemmas:F)

		(define (ends? s p)
			(let ((n (string-length s)) (m (string-length p))) (and (>= n m) (equal? (substring s (- n m) n) p))))
		(define (starts? s p)
			(let ((n (string-length s)) (m (string-length p))) (and (>= n m) (equal? (substring s 0 m) p))))
		# the lemmas that the exports made for each constructor and each recursive function
		(define (options env)
			(let* ((names (map symbol->string (caddr (env-names env)))) (pick (λ (p) (map string->symbol (filter (λ (s) (ends? s p)) names)))))
				(list
					(cons 'intros
						(append '(sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el ws_prSet)
							(filter (λ (n) (starts? (symbol->string n) "sx_")) (pick "_set")) (pick "__rc_set") (pick "__rc_stepSet")))
					(cons 'rules (append '(ws_fstPr ws_sndPr) (pick "__rc_app")))
					(cons 'congs (append '(sx_indCong rec_appEqA) (pick "__rcEq")))
					'(ctors ws_pr))))
		# maLow: ol_program SOURCE = sx_Some B, maImage: bl_image B = sx_Some O, B and O written out
		(generate F
			(λ (env mutation)
				(lets ((o (options env)) (run (λ (t) (lets ((v p st (sx-eval (sx-eval-start env 'mae o) t))) (sx-eval-tree st v))))
						(low (run (list 'ol_program example/link/source:prog))) (image (run (list 'bl_image (cadr low)))))
					(map (λ (d) (cons 'local (cdr d)))
						(sx-eval-goals env 'mae
							`((maLowered (ol_program ,example/link/source:prog) ,low) (maLoweredSet (fact (ws_isSet ,(cadr low))))
								(maImage (bl_image ,(cadr low)) ,image) (maImageSet (fact (ws_isSet ,(cadr image)))))
							o)))))

		# -- The end of runs, down the 2 passes

		(define all "{l | T.}")
		(define (str . xs) (foldr string-append "" xs))
		(define (process o) (str "yl_halts (elf_start (sxd_bytes " o ")) (elf_regStep (x_len (sxd_bytes " o "))) " all))
		(theorem F maNil ((bound l y set)) #"mz e. {l | T.}"
			`(ax_mp tru (!! opsUse y (La1i ,(num 0)) (Lsyl (bi2i (!! df_clel y)) (Lsyl (!! iex y) (iand anr (La1i (!! fiAll l))))))))
		(theorem F maSourceHalts ((bound l set)) #"yl_halts (yo_start (yod_prog ma_source)) (yo_step (yod_prog ma_source)) {l | T.}"
			'(ax_mp (!! ma_linkedHalts l) (bi2i (ax_mp (iani (ax_mp ma_sourceIs ylc_yo_start) (iani (ax_mp ma_sourceIs ylc_yo_step) mEqId)) ylc_yl_halts))))
		(theorem F maProcessHalts ((B O class) (bound l k y set) (low #"ol_program ma_source = sx_Some B") (image #"bl_image B = sx_Some O")) (process "O")
			`(ax_mp
				(iani (iani (iani (ax_mp (ax_mp low (ax_mp ma_sourceTy obl_lower)) anl) image) (iani ,(bkM-nat elf-code-end) (ax_mp ,(bkM-nat elf-code-end) ordIrrefl)))
					(ax_mp (ax_mp (iani (iani ma_sourceTy low) (!! maSourceHalts l)) (!! obl_halts k (!! maNil l y))) (!! alimi k (imim1i anl))))
				(!! abl_halts k (!! maNil l y))))
		# apart, as mm0-c takes 55 variables in a theorem at most
		(define F (congr-lemmas F '((elf_regStep 1 #f))))
		(theorem F maProcessCg ((A O H class)) #"A = O -> (yl_halts (elf_start (sxd_bytes A)) (elf_regStep (x_len (sxd_bytes A))) H <-> yl_halts (elf_start (sxd_bytes O)) (elf_regStep (x_len (sxd_bytes O))) H)"
			'(:steps (by congr)))
		(define claim (str "E. b E. o ((ol_program ma_source = sx_Some b /\\ bl_image b = sx_Some o) /\\ " (process "o") ")"))
		(theorem F maElf ((B O class) (bound b o l k y set) (low #"ol_program ma_source = sx_Some B") (image #"bl_image B = sx_Some O")
				(setB #"xSet B") (setO #"xSet O")) claim
			(let ((some (λ (p) `(Lsyl sx_Some_eq (Lsyl Teqcom ,p)))))
				`(ax_mp tru (!! xPut b setB (!! xPut o setO (iand
					(iand (mEqTrd (La1i low) ,(some (at 2 1))) (mEqTrd (Lsyl bl_imageEq ,(at 2 1)) (mEqTrd (La1i image) ,(some (at 2 2)))))
					(mpbird (Lsyl maProcessCg ,(at 2 2)) (La1i (!! maProcessHalts l k y low image)))))))))
		(theorem F pub ma_elfHalts ((bound b o l set)) claim '(!! maElf b o l k y maLowered maImage maLoweredSet maImageSet))
))
