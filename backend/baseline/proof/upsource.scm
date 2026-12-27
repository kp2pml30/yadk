# The records of rank 1 in the memory are items to come, and those of the runtime's blocks show all of them, with their types
(define-library (backend baseline proof upsource)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr)
		(only (frontend sx text terms) eqs)
		(only (frontend lisp lower proof blocks) platform-blocks shared-blocks)
		(only (frontend lisp lower proof code) runtime-code)
		(backend object proof tac)
		(only (backend baseline proof made) from same sym with)
		(prefix (only (backend baseline proof uprun) F) backend/baseline/proof/uprun:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/upsource"))
		(import-unit F backend/baseline/proof/uprun:F)
		(define str string-append)
		(define V 'xSetS)
		(define (opened names first body) (with (car names) first (foldr (λ (x b) (with x 'anr b)) body (cdr names))))

		# --The pairs of a place in the records with the items from there on
		(define (coming p r) (str "(pNat " p #" /\ blt_comes M T U B (pAdd I N) Dp B (pAdd I " p ") " r ")"))
		(theorem F blp_comesC ((M T U B Z Dp Q X R Y class)) #"Q = X /\ R = Y -> (blt_comes M T U B Z Dp B Q R <-> blt_comes M T U B Z Dp B X Y)" (proof (by congr)))
		(def F blp_comings ((M T U B I N Dp class) (dummy p r set)) class (str "relationClass p r " (coming "p" "r")))
		(theorem F blp_comingC ((M T U B I N Dp class) (p r q s set)) (str #"p = q /\ r = s -> (" (coming "p" "r") " <-> " (coming "q" "s") ")") (proof (by congr)))
		(theorem F blp_comingsAt ((M T U B I N Dp class) (p r set)) (str "iterEdge p r (blp_comings M T U B I N Dp) <-> " (coming "p" "r"))
			(named `(!! relationAt i1 y1 @ exp @ Lsyl blp_comingC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F pub blp_comingsIs ((M T U B I N Dp class) (p r set)) (str "pr p r e. blp_comings M T U B I N Dp <-> " (coming "p" "r")) '(ax_mp blp_comingsAt (ax_mp xEdge bitr3)))
		(theorem F blp_comingsHas ((M T U B I N Dp X class) (p set) (hX "xSet X")) (str (coming "p" "X") " -> pr p X e. blp_comings M T U B I N Dp")
			(named `(!! opsUse r (La1i hX) (mpbid (Lsyl ble_hasInC anr) (Lsyl (bi2i blp_comingsIs) (iand ,(from 0 'anl 'anl) (mpbird (Lsyl blp_comesC (iand ,same anr)) ,(from 0 'anl 'anr))))))))

		# --A record before items to come
		(theorem F blp_nextSum ((I p e q class)) #"((pNat I /\ pNat p) /\ pNat e) /\ q = pAdd (pAdd p u40) (pMul u8 e) -> pAdd I q = pAdd (pAdd (pAdd I p) u40) (pMul u8 e)" (proof (by lia :cert ((0 1)))))
		(theorem F blp_recordSame ((M U Q class) (f e x s set)) "x = s -> (blt_record M U Q f e x <-> blt_record M U Q f e s)" (proof (by congr)))
		(def F blp_allows ((D Dp B class) (dummy f set)) wff #"A. f (blp_item f /\ ble_says D f -> pr B f e. Dp)")
		(theorem F pub blp_gathered ((M T U B I N O P Dp class) (hB "xSet B")) #"ble_input M U I N O /\ blp_allows P Dp mz -> blp_gathers O P (blp_comings M T U B I N Dp)"
			(let* ((rec (λ (d) (from d 'anr 'anl 'anl 'anl))) (nat-p (λ (d) (from d 'anr 'anl 'anl 'anr))) (full (from 0 'anr 'anl 'anr 'anl)) (up-item (λ (d) (from d 'anr 'anl 'anr 'anr)))
					(input (λ (d) (from d 'anl 'anl))) (nat-i (λ (d) (pth (input d) 'anl 'anl)))
					(place (λ (d) `(iand (iand ,(input d) ,(nat-p d)) ,same)))
					(head (λ (d) `(Lsyl ble_head (iand ,(place d) ,(rec d))))) (nat-e (λ (d) `(Lsyl anr (Lsyl anl ,(head d)))))
					# 1 is the list of the record
					(comes `(mpbid (Lsyl blp_comesC (iand (Lsyl blp_nextSum (iand (iand (iand ,(nat-i 1) ,(nat-p 1)) ,(nat-e 1)) (Lsyl anl (xInjD ,V ,V blm_addSet blm_addSet (Lsyl anr ,(head 1)))))) ,same))
						(Lsyl anr (Lsyl (bi1i blp_comingsIs) ,(from 1 'anr 'anr 'anr))))))
				(named (foldr (λ (x p) `(!! iald ,x ,p))
					`(!! ialda r ,(with 's `(Lsyl (!! ble_record s) (iand ,(place 0) (iand ,(rec 0) ,full)))
						`(Lsyl (blp_comingsHas (xSetP (xSetP ,V (xSetP ,V ,V)) ,V)) (iand ,(nat-p 1)
							(Lsyl (blt_comesNext hB blm_addSet ,V ,V ,V ,V) (iand ,comes (iand (Lmpd ,(up-item 1) (Lsyl (!! eal f) ,(from 1 'anl 'anr)))
								(mpbird (Lsyl blp_recordSame ,(tr (from 1 'anr 'anr 'anl) (sym (from 0 'anr 'anl)))) ,(from 0 'anr 'anr)))))))))
					'(p t f e q m x)))))

		# --All blocks of a program that has its blocks below N
		(define (told g) (str "(pr o (pr k t) e. " g #" /\ pr (sxd_from1 (yod_ty k)) (yod_term t) = x)"))
		(def F blp_carries ((P G class) (dummy o x k t set)) wff (str "A. o A. x (pr o x e. P -> E. k E. t " (told "G") ")"))
		(theorem F blp_carriesAt ((P G class) (bound o x k t set)) (str #"blp_carries P G /\ pr o x e. P -> E. k E. t " (told "G")) '(Lmpd anr (Lsyl (!! eal x) (Lsyl (!! eal o) anl))))
		(theorem F pub blp_carriesIs ((P G Q class) (bound o x set)) #"(blp_carries P G /\ blz_has Q G) /\ pr o x e. P -> skv_is Q o x"
			(named (opened '(k t) '(Lsyl (!! blp_carriesAt o x k t) (iand (Lsyl anl anl) anr))
				`(Lmpd (Lmpd (Lsyl anl anr) (Lsyl (blz_hasMember ,V ,V ,V) ,(from 2 'anl 'anr))) (Lsyl skv_isEq (iand (iand ,same ,same) (Lsyl anr anr)))))))
		(def F local blp_firsts ((D N class) (dummy o set)) wff "A. o (pr o mz e. D <-> paLT o N)")
		(theorem F blp_firstsAt ((D N class) (bound o set)) "blp_firsts D N -> (pr o mz e. D <-> paLT o N)" '(!! eal o))
		(define below-n #"(blp_firsts D N /\ (blv_row P mz N /\ pNat N))")
		# the records may be read with a program S that has more blocks than those that are there
		(def F blp_within ((P S class) (dummy o x set)) wff "A. o A. x (pr o x e. P -> pr o x e. S)")
		(theorem F blp_withinAt ((P S class) (bound o x set)) #"blp_within P S /\ pr o x e. P -> pr o x e. S" '(Lmpd anr (Lsyl (!! eal x) (Lsyl (!! eal o) anl))))
		(theorem F blp_tellsAll ((P S D N G class)) (str "(" below-n #" /\ blp_within P S) /\ blp_tells S D G -> blp_carries P G")
			(named `(!! iald o (!! ialda x (Lsyl (!! blp_tellsAt o x k t) (iand ,(from 0 'anl 'anr) (iand
				(mpbird (Lsyl (!! blp_firstsAt o) ,(from 0 'anl 'anl 'anl 'anl)) (Lsyl (!! blp_rowLess o x j) (iand ,(from 0 'anl 'anl 'anl 'anr) anr)))
				(Lsyl (!! blp_withinAt o x) (iand ,(from 0 'anl 'anl 'anr) anr)))))))))

		(define shown #"E. q E. m ((V = blv_at q m /\ (pNat q /\ pNat m)) /\ A. y (pr q y e. Fs -> E. r E. g ((pr Q r e. Fs /\ A. h blz_shows Rr En (blz_is u1 h r g y)) /\ blp_carries P g)))")
		(def F blp_shown ((Rr En Fs P V Q class) (dummy q m y r g h set)) wff shown)
		(theorem F blp_shownIs ((Rr En Fs P V Q class) (bound q m y r g h set)) (str shown " -> blp_shown Rr En Fs P V Q") 'Lid)
		(theorem F blp_rowsHold ((Rr En Fs P S D N V Q class)) (str "blp_rows Rr En Fs S D V Q /\\ (" below-n #" /\ blp_within P S) -> blp_shown Rr En Fs P V Q")
			(named (opened '(q m) '(Lsyl (!! blp_rowsOpen q m x2) anl)
				`(Lsyl (!! blp_shownIs q m y r g h) (Lsyl (!! iex q) (Lsyl (!! iex m) (iand (Lsyl anl anr) (!! ialda y
					(Lmpd (Lsyl (!! blp_seenIs r g h) (Lsyl (!! blp_rowAt x2) (iand ,(from 1 'anr 'anr) anr)))
						(!! eximd r (!! eximd g (exp (iand (Lsyl anl anr) (Lsyl blp_tellsAll (iand ,(from 4 'anr) (Lsyl anr anr))))))))))))))))
		(theorem F blp_blocksOpen ((O P N U V class) (bound d set)) #"blv_blocks O P blv_up N U V -> E. d (blp_firsts d N /\ sx_ind (blv_blocksRule O P blv_up) (pr (pr U d) V))" (named 'anr))
		(define given #"((blp_gathers O S Fs /\ blp_enters En S) /\ blp_program S C)")
		(define (blocks q t) (str "(blv_blocks O S blv_up N (blv_at " q " " t #") V /\ (pNat " q #" /\ pNat " t "))"))
		(define row #"((blv_row P mz N /\ pNat N) /\ blp_within P S)")
		(theorem F blp_natSame ((A B class)) "A = B -> (pNat A <-> pNat B)" (proof (by congr)))
		(theorem F blp_shownFromC ((Rr En Fs P V Q p class)) "p = Q -> (blp_shown Rr En Fs P V p <-> blp_shown Rr En Fs P V Q)" (proof (by congr)))
		(theorem F blp_shownFrom ((O P S Rr En Fs C N U V class) (bound p t set) (hU "xSet U") (hV "xSet V"))
			(str given #" /\ (" row #" /\ (blv_blocks O S blv_up N U V /\ (U = blv_at p t /\ (pNat p /\ pNat t)))) -> blp_shown Rr En Fs P V p")
			(named (with 'd '(Lsyl (!! blp_blocksOpen d) (Lsyl anl (Lsyl anr anr)))
				`(Lsyl blp_rowsHold (iand
					(Lsyl (!! blp_placedAt p t) (iand (Lsyl (blp_allPlaced hU ,V hV) (iand ,(from 1 'anl) (Lsyl anr anr))) ,(from 1 'anr 'anr 'anr)))
					(iand (iand (Lsyl anl anr) ,(from 1 'anr 'anl 'anl)) ,(from 1 'anr 'anl 'anr)))))))
		(theorem F pub blp_blocksShown ((O P S Rr En Fs C N Q T V class) (hQ "xSet Q") (hT "xSet T") (hV "xSet V")) (str given #" /\ (" row #" /\ " (blocks "Q" "T") ") -> blp_shown Rr En Fs P V Q")
			(named `(!! opsUse p (La1i hQ) (!! opsUse t (La1i hT) (mpbid (Lsyl blp_shownFromC ,(at 2 1)) (Lsyl (!! blp_shownFrom p t (xSetP hQ hT) hV) (iand ,(from 2 'anl) (iand ,(from 2 'anr 'anl)
				(iand ,(from 2 'anr 'anr 'anl) (iand ,(sym `(sylc xPairEq ,(at 2 1) ,(at 2 2)))
					(iand (mpbird (Lsyl blp_natSame ,(at 2 1)) ,(from 2 'anr 'anr 'anr 'anl)) (mpbird (Lsyl blp_natSame ,(at 2 2)) ,(from 2 'anr 'anr 'anr 'anr)))))))))))))
		(theorem F blp_notStart ((K N class)) #"(pNat N /\ K = N) -> ~ paLT K N" (proof (by lia :cert ((0 -1)))))
		(theorem F blp_startedHas ((P class)) "blv_runtime P -> blp_within P (blv_started P)"
			(named `(!! iald o (!! ialda x (Lsyl (bi2i (smSetAt ,V ,V)) (orrd (iand
				(casesd (exp (sylc absurd (Lsyl blp_notStart (iand (La1i ,(bkM-nat 69)) anr))
					(Lsyl (Lsyl (!! blp_rowLess o x j) (iand (iand (Lsyl anr anl) (La1i ,(bkM-nat 69))) anr)) anl))) (exp anr))
				anr)))))))
		(theorem F pub blp_runtimeShown ((O P Rr En Fs V class) (hV "xSet V"))
			#"((blp_gathers O (blv_started P) Fs /\ blp_enters En (blv_started P)) /\ blv_runtime P) /\ blv_blocks O (blv_started P) blv_up lz_runtimeBlocks (blv_at u40 mz) V -> blp_shown Rr En Fs P V u40"
			`(Lsyl (blp_blocksShown ,(num 64) ,(num 0) hV) (iand (iand ,(pth 'anl 'anl) (Lsyl blp_startedProgram ,(pth 'anl 'anr)))
				(iand (iand (iand (Lsyl anr ,(pth 'anl 'anr)) (La1i ,(bkM-nat 69))) (Lsyl blp_startedHas ,(pth 'anl 'anr))) (iand anr (La1i (iani ,(bkM-nat 64) pZeroNat)))))))

		# --So a program with these blocks has the runtime
		(theorem F blp_carriesThe ((P G Q O X class)) #"(blp_carries P G /\ blz_has Q G) /\ skv_is P O X -> skv_is Q O X"
			(named `(!! opsUse o ,(pth 'anr 'anl 'anl) (!! opsUse x ,(from 1 'anr 'anl 'anr)
				(Lmpd (Lsyl blp_carriesIs (iand ,(from 2 'anl) (sylc xElL (Lsyl xEq1 ,(sym (at 2 1))) (mpbird (Lsyl (!! eal x) ,(from 2 'anr 'anr)) ,(at 2 2)))))
					(Lsyl skv_isEq (iand (iand ,same ,(at 2 1)) ,(at 2 2))))))))
		(define (kept ns)
			(let* ((n (car ns)) (one `(Lsyl blp_carriesThe (iand anl (Lsyl ,(string->symbol (str "lzHas_" (number->string n))) ,(pth 'anr 'anl (if (memq n platform-blocks) 'anr 'anl)))))))
				(if (null? (cdr ns)) one `(iand ,one ,(kept (cdr ns))))))
		(theorem F pub blp_runtimeCarried ((P G Q class)) #"(blp_carries P G /\ blz_has Q G) /\ blv_runtime P -> lz_hasRuntime Q /\ lz_hasLinux Q"
			`(iand ,(kept (shared-blocks (length runtime-code))) ,(kept platform-blocks)))
	))
