# The lowering with a collector keeps the end of all runs, down to the ELF
(define-library (backend collector proof halts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend amd64-bootstrap proof layout) elf-code-end)
		(only (bootstrap sx-compiler decode bridge) sxb-natv)
		(backend object proof tac)
		(only (backend object proof simtac) mps)
		(prefix (only (backend collector proof elf) F) backend/collector/proof/elf:)
		(prefix (only (backend collector proof halting) F) backend/collector/proof/halting:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/halts"))
		(import-unit F backend/collector/proof/elf:F)
		(import-unit F backend/collector/proof/halting:F)
		(define str string-append)
		(define ends "yl_halts (yo_start (yod_prog P)) (yo_step (yod_prog P)) H")
		(define (low c) (str "(yb_layout (sxd_prog B) l /\\ yb_low " c " l)"))
		(define (all-end c) (str "A. l (" (low c) " -> yl_halts (yb_start (sxd_prog B)) (yb_step (sxd_prog B) l) H)"))

		# the premises are those of `cgm_layoutRuns`
		(theorem F cgsv_layoutHalts ((X Y Z R N D H class) (bound a b c d e m t w set) (nil "mz e. H"))
			(str #"(((cgm_roomed R /\ (cgm_compiled X Y Z R N /\ cgm_typed X Y)) /\ obl_hasFirst (yod_prog X)) /\ (yb_layout Z D /\ yb_low (natv (sx_arg1 R)) D)) /\ "
				"yl_halts (yo_start (yod_prog X)) (yo_step (yod_prog X)) H -> yl_halts (yb_start Z) (yb_step Z D) H")
			(let* ((of (λ (d . path) (apply pth (cons (up d) (cons 'anl path)))))
					(text (λ (d) `(iand ,(of d 'anl 'anl 'anl) ,(of d 'anl 'anl 'anr 'anl)))) (low (λ (d) (of d 'anr))))
				`(!! cgm_joinedHalts a b c d e m t w nil
					(Lsyl (!! cgm_starts a b) (iand ,(of 0 'anl 'anl 'anr 'anl) ,(of 0 'anl 'anr)))
					,(mps '(!! cgm_launched w) (text 0) (low 0))
					(La1i cgm_relEnd)
					(exp (casesda
						,(mps 'cgm_new `(iand (iand ,(text 2) ,(of 2 'anl 'anl 'anr 'anr)) ,(low 2)) '(iand anlr anr))
						,(mps 'cgm_step `(iand ,(text 2) ,(low 2)) '(iand anlr anr))))
					anr)))
		(theorem F cgsv_programHalts ((R P B H class) (bound l set) (nil "mz e. H"))
			(str #"((sx_isRoom R /\ sx_isList sxt_OBlock P) /\ cg_program R P = sx_Some B) /\ " ends " -> " (all-end "(natv (sx_arg1 R))"))
			(named `(imp (Lsyl
				(imp (Lcom12 (!! eex y (!! eex n (Lcom12 (exp (exp (!! iald l (exp (Lsyl (!! cgsv_layoutHalts a b c d e m t w nil)
					(iand (iand (iand (iand ,(pth (up 3) 'anr 'anl) ,(at 3 1)) ,(pth (up 3) 'anr 'anr)) anr) ,(at 3 2))))))))))))
				(imp (!! cgm_program k y n))))))
		(theorem F cgsv_allCg ((B M N H class) (bound l set)) (str "M = N -> (" (all-end "M") " <-> " (all-end "N") ")") '(:steps (by congr)))
		(theorem F pub cgc_lowerHalts ((C S G K P B H class) (bound l set) (nil "mz e. H"))
			(str #"((sx_isRoom (sx_room C S G K) /\ sx_isList sxt_OBlock P) /\ cg_program (sx_room C S G K) P = sx_Some B) /\ " ends " -> " (all-end "(natv C)"))
			'(mpbid (La1i (ax_mp (ax_mp sx_arg1Node natvEq) (!! cgsv_allCg l))) (!! cgsv_programHalts l nil)))
		(theorem F pub cgc_elfHalts ((P B O H class) (nil "mz e. H"))
			(str #"((sx_isList sxt_OBlock P /\ cg_program cgc_amd64 P = sx_Some B) /\ bl_image B = sx_Some O) /\ " ends
				" -> yl_halts (elf_start (sxd_bytes O)) (elf_regStep (x_len (sxd_bytes O))) H")
			(named `(Lsyl (!! abl_halts l nil) (iand
				(iand (iand ,(pth `(sylc (!! cgc_lower k) (iand (La1i cgc_amd64Room) ,(pth 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anr)) 'anl 'anl) anlr)
					(mpbird (Lsyl cgm_boundCg ,(sxb-natv elf-code-end)) (La1i (iani ,(bkM-nat elf-code-end) (ax_mp ,(bkM-nat elf-code-end) ordIrrefl)))))
				(Lsyl (!! cgc_lowerHalts l nil) (iand (iand (iand (La1i cgc_amd64Room) ,(pth 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anr)) anr))))))
		))
