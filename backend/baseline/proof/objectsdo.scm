# What the blocks with objects tell of each program that has them, for the program that they are
(define-library (backend baseline proof objectsdo)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr)
		(only (frontend sx source tac) tset)
		(backend object proof tac)
		(prefix (only (backend baseline proof means) F) backend/baseline/proof/means:)
		(prefix (only (backend baseline proof has) F) backend/baseline/proof/has:)
		(prefix (only (backend baseline proof hosted) F) backend/baseline/proof/hosted:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/objectsdo"))
		(import-unit F backend/baseline/proof/means:F)
		(import-unit F backend/baseline/proof/has:F)
		(import-unit F backend/baseline/proof/hosted:F)
		(define str string-append)
		(define S 'xSetS)
		(define (sym p) `(opsSym ,p))

		(define (coded b q) (str "(pr " b " " q " e. N -> E. e skv_is P " q " (pr lz_sig e))"))
		(define there #"(lz_hasRuntime P /\ lz_hasLinux P) /\ A. b A. q ")
		(def F blz_there ((N P class) (dummy b q e set)) wff (str there (coded "b" "q")))
		(define world-of "lz_linuxBuffer (lz_callStart (ll_start W)) (lz_callStep lz_linuxCalls (ll_step lp_table lp_operations W))")
		(define (shape-of p) (str "(blz_has " p " Q -> blz_there N " p ")"))
		(define (world p) (str "blz_world " world-of " lp_table lp_operations W Y (blz_codes W N) L " p))
		(define (steps-of p)
			(let ((parts (str " " world-of " W N " p " Y (blz_codes W N) L")))
				(str "((" (world p) #" /\ blz_has " p " Q) -> blz_bodiesIn" parts #" /\ blz_startsIn" parts " V)")))
		(define told (str "A. p " (shape-of "p") #" /\ A. p " (steps-of "p")))
		(def F blz_told ((W N Y L V Q class) (dummy p set)) wff told)

		# --A block for each code
		(theorem F blz_thereE ((N P class) (bound b q e set)) (str "blz_there N P -> " there (coded "b" "q")) 'Lid)
		(theorem F blz_codedC2 ((N P B D Q R class) (bound e set)) (str #"B = D /\ Q = R -> (" (coded "B" "Q") " <-> " (coded "D" "R") ")") (proof (by congr)))
		(theorem F blz_thereAt ((N P class) (b1 q1 set) (bound b q e set)) (str "blz_there N P -> " (coded "b1" "q1"))
			`(sylc (!! skqSpec q (Lsyl (!! blz_codedC2 e) (iand ,same Lid))) (La1i ,S)
				(sylc (!! skqSpec b (!! aleqd q (Lsyl (!! blz_codedC2 e) (iand Lid ,same)))) (La1i ,S) ,(snd '(!! blz_thereE b q e)))))
		(theorem F blz_pairAlone ((A B class) (bound x y set)) "~ xSet B -> pr A B = pr A A"
			'(Lsyl (bi2i (!! df_cleq x)) (!! iald x (bitr4d (La1i (!! xMemC y)) (bitrd (La1i (!! xMemC y))
				(oreq2d (!! aleqd y (bieq2d (bitr4d (La1i oridm) (Lsyl bior2 (!! abpD_notA y)))))))))))
		(theorem F blz_pairedC ((P R A B D class)) "B = D -> (skv_is P R (pr A B) <-> skv_is P R (pr A D))" (proof (by congr)))
		# also where the body is not known to be a set
		(theorem F blz_typedAt ((P R A B class) (bound e set) (hA "xSet A")) "skv_is P R (pr A B) -> E. e skv_is P R (pr A e)"
			(named `(cases (exp (!! skqPut e anl (mpbird (Lsyl blz_pairedC anr) (Lsyl anr anl))))
				(exp (!! skqPut e (La1i hA) (Lmpd (Lsyl anr anl) (Lsyl skv_isEq (iand (iand ,same ,same)
					,(tr '(Lsyl (!! blz_pairAlone x y) (Lsyl anl anl)) `(sylc xPairEq ,same ,(sym 'anr)))))))))))
		(define any-set (tset '(2 . 0)))
		(define (cons-set v m) `(ax_mp ,m (ax_mp ,v sxd_consSet)))
		(theorem F blz_sigSet () "xSet lz_sig" `(ax_mp ,(cons-set any-set (cons-set any-set (cons-set any-set (tset 0)))) sxd_from1Set))
		(theorem F blz_codesThere ((W N P class) (bound m r e set)) "blz_there N P -> A. m A. r (pr m r e. blz_codes W N -> E. e skv_is P r (pr lz_sig e))"
			(let* ((times (λ (n x) (map (λ (i) x) (iota 0 1 n))))
					# block N of the runtime, UP hypotheses above that on the codes
					(runtime (λ (n up) `(Lsyl (!! blz_typedAt e blz_sigSet) (Lmpd ,(apply pth (append (times up 'anl) '(anl) (list (fst '(!! blz_thereE b q e))) '(anl) (times n 'anr) '(anl)))
						(Lsyl skv_isEq (iand (iand ,same ,(sym '(Lsyl anr anr))) ,same)))))))
				(named `(!! iald m (!! iald r (exp (Lmpd (Lsyl (bi1i blz_codesAt) anr) (eord
					(exp (Lmpd anr (eord (exp ,(runtime 5 2)) (exp (Lmpd anr (eord (exp ,(runtime 31 3)) (exp ,(runtime 35 3))))))))
					(Lcom12 (!! eex b1 (Lcom12 (exp (Lmpd ,(fst 'anr) (Lsyl (!! blz_thereAt b q e) ,(pth 'anl 'anl)))))))))))))))

		# --The program of the blocks
		(theorem F blz_toldE ((W N Y L V Q class) (bound p set)) (str "blz_told W N Y L V Q -> " told) 'Lid)
		(theorem F blz_shapeC ((N Q P D class)) (str "P = D -> (" (shape-of "P") " <-> " (shape-of "D") ")") (proof (by congr)))
		(theorem F blz_stepsC ((W N Y L V Q P D class)) (str "P = D -> (" (steps-of "P") " <-> " (steps-of "D") ")") (proof (by congr)))
		(theorem F blz_toldShape ((W N Y L V Q P class) (bound p set)) (str #"xSet P /\ blz_told W N Y L V Q -> " (shape-of "P"))
			`(sylc (!! skqSpec p blz_shapeC) anl (Lsyl ,(fst '(!! blz_toldE p)) anr)))
		(theorem F blz_toldSteps ((W N Y L V Q P class) (bound p set)) (str #"xSet P /\ blz_told W N Y L V Q -> " (steps-of "P"))
			`(sylc (!! skqSpec p blz_stepsC) anl (Lsyl ,(snd '(!! blz_toldE p)) anr)))
		(theorem F blz_worldI ((U I T A O W Y C L P class) (bound b r e set))
			(str #"((lz_follows I T (ll_step A O W) /\ lz_stopsAll U I T P Y C L (ll_step A O W)) /\ lz_hasRuntime P) /\ "
				"A. b A. r (pr b r e. C -> E. e skv_is P r (pr lz_sig e)) -> blz_world U I T A O W Y C L P") 'Lid)
		(theorem F blz_worldHere ((W N P Y L class)) (str #"blz_there N P /\ lcc_wellMade W -> " (world "P"))
			(named `(Lsyl (!! blz_worldI b r e) (iand (iand
				(iand (Lsyl lz_callsFollow ,(pth 'anr 'anl 'anr)) (Lsyl lz_hostStops (Lsyl lz_hostEnds (Lsyl lz_linuxHosts ,(pth 'anl 'anl 'anr)))))
				,(pth 'anl 'anl 'anl)) (Lsyl (!! blz_codesThere b r e) anl)))))
		(theorem F pub blz_objectsDo ((W N Y L K V Q class) (hV "xSet V"))
			(str #"((lz_namesOf Y /\ lz_slotsOf L) /\ ((lcc_wellMade W /\ blv_validLisp W) /\ (blv_numbers W N K /\ yb_bits u40 V))) /\ (blt_fitsObjects Q /\ blz_told W N Y L V Q) -> "
				"refines (yo_traces (blt_objects Q)) (lm_linux (ll_traces lp_table lp_operations W))")
			(let* ((fits (pth 'anr 'anl)) (has `(Lsyl blz_objectsHas ,fits)) (told `(iand (Lsyl blz_objectsSet ,fits) ,(pth 'anr 'anr)))
					(there `(Lmpd ,has (Lsyl (!! blz_toldShape p) ,told))) (here `(Lsyl blz_worldHere (iand ,there ,(pth 'anl 'anr 'anl 'anl)))))
				(named `(Lsyl (blz_hosted hV) (iand (iand (iand ,(fst there) ,(pth 'anl 'anl)) ,(pth 'anl 'anr))
					(Lmpd (iand ,here ,has) (Lsyl (!! blz_toldSteps p) ,told)))))))
	))
