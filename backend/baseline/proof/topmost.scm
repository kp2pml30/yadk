# `Lo` of rank 2 lets no record open a body while one is to end, if the places of its records are so
(define-library (backend baseline proof topmost)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) el-ex leaf)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof terms) str)
		(prefix (only (backend baseline proof loopshapes) F) backend/baseline/proof/loopshapes:)
		(prefix (only (backend baseline proof course) F) backend/baseline/proof/course:)
		(prefix (only (backend baseline proof ontop) F) backend/baseline/proof/ontop:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/topmost"))
		(import-unit F backend/baseline/proof/loopshapes:F)
		(import-unit F backend/baseline/proof/course:F)
		(import-unit F backend/baseline/proof/ontop:F)
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define S 'xSetS)
		(define (behind-all names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))
		(define (opened names p body) `(sylc ,(el-ex names (leaf body)) ,p Lid))

		# --All lists of items from a place of G, in a memory that is O outside of the W octets at A
		(define (comes m p q r) (str "blt_comes " m " (blr_aparts A S) (blr_outside A S) (pAdd A blf_stack) Zs Dp " p " " q " " r))
		(define (row i r) (str "((blm_same (blm_span A (pAdd A W)) O m /\\ pr q " i " e. G) /\\ " (comes "m" "(pAdd A blf_stack)" "q" r) " -> blt_onTop blt_weights " r ")"))
		(def F pub blt_topPlaces ((A S Zs Dp G O W class) (dummy m q i r set)) wff (str "A. m A. q A. i A. r " (row "i" "r")))
		(theorem F blt_topPlaceC ((A S Zs Dp G O W I R J T class) (m q set)) (str #"I = J /\ R = T -> (" (row "I" "R") " <-> " (row "J" "T") ")") (proof (by congr)))
		(theorem F blt_topPlaceAt ((A S Zs Dp G O W I R class) (bound m q set) (hI "xSet I") (hR "xSet R")) (str "blt_topPlaces A S Zs Dp G O W -> " (row "I" "R"))
			(named `(!! opsUse i (La1i hI) (!! opsUse r (La1i hR) (mpbid (Lsyl blt_topPlaceC (iand ,(at 2 1) ,(at 2 2))) ,(behind-all '(m q i r) (up 2)))))))

		# --The same for 1 place: with it for each place of G it's so for G, and it's handed on behind a record
		(define at-place #"blm_same (blm_span A (pAdd A W)) O m /\ ")
		(def F pub blt_topPlace ((A S Zs Dp O W Q class) (dummy m r set)) wff (str "A. m A. r (" at-place (comes "m" "(pAdd A blf_stack)" "Q" "r") " -> blt_onTop blt_weights r)"))
		(theorem F blt_topListC ((A S Zs Dp O W Q R T class) (m set)) (str "R = T -> ((" at-place (comes "m" "(pAdd A blf_stack)" "Q" "R") " -> blt_onTop blt_weights R) <-> (" at-place (comes "m" "(pAdd A blf_stack)" "Q" "T") " -> blt_onTop blt_weights T))") (proof (by congr)))
		(theorem F blt_topList ((A S Zs Dp O W Q R class) (bound m set) (hR "xSet R")) (str "blt_topPlace A S Zs Dp O W Q -> (" at-place (comes "m" "(pAdd A blf_stack)" "Q" "R") " -> blt_onTop blt_weights R)")
			(named `(!! opsUse r (La1i hR) (mpbid (Lsyl blt_topListC anr) ,(behind-all '(m r) 'anl)))))
		(theorem F pub blt_topPlacesOf ((A S Zs Dp G O W class) (bound q i set)) #"A. q A. i (pr q i e. G -> blt_topPlace A S Zs Dp O W q) -> blt_topPlaces A S Zs Dp G O W"
			(named `(!! iald m (ax_mp tru (!! alimd q (!! alimd i (exp (!! iald r (exp
				(Lmpd (iand ,(on 'anr 'anl 'anl) ,(on 'anr 'anr)) (Lsyl (!! blt_topList m xSetS) (Lmpd ,(on 'anr 'anl 'anr) ,(on 'anl 'anr)))))))))))))
		(theorem F pub blt_topNext ((A S Zs Dp O W T Q F E X class) (hQ "xSet Q") (hF "xSet F") (hE "xSet E") (hX "xSet X"))
			#"(blt_topPlace A S Zs Dp O W Q /\ blt_record O T Q F E X) /\ ((blm_far (blm_span A (pAdd A W)) T /\ blm_less T (blr_outside A S)) /\ pr mz F e. Dp) -> blt_topPlace A S Zs Dp O W (pAdd (pAdd Q blc_size_record) (pMul u8 E))"
			(let ((set `(xSetP hF (xSetP hE hX))))
				(named `(!! iald m (!! iald r (exp (Lsyl (blt_onTopRest ,set ,S) (Lmpd
					(iand ,(on 'anr 'anl) (Lsyl (blt_comesNext blm_addSet hQ hF hE hX ,S) (iand ,(on 'anr 'anr) (iand ,(on 'anl 'anr 'anr)
						(Lmpd ,(on 'anl 'anl 'anr) (Lsyl blt_record_move (iand (iand ,(on 'anr 'anl) ,(on 'anl 'anr 'anl 'anl)) ,(on 'anl 'anr 'anl 'anr))))))))
					(Lsyl (!! blt_topList m (xSetP ,set ,S)) ,(on 'anl 'anl 'anl))))))))))

		# --The place is the one that the memory has, and with an empty stack the items from there on are those to come
		(theorem F blt_fromPlaceC ((M A S Zs Dp P Q U V R class)) (str #"P = U /\ Q = V -> (" (comes "M" "P" "Q" "R") " <-> " (comes "M" "U" "V" "R") ")") (proof (by congr)))
		(theorem F blt_comingOut ((M A S Zs Dp Is class) (bound p q set)) (str #"blr_coming M A S Zs Dp Is -> E. p E. q (((mem_raw_loadRel M (pAdd A blf_top) u8 p /\ mem_raw_loadRel M (pAdd A blf_next) u8 q) /\ "
			#"mem_raw_loadRel M (pAdd A blf_stop) u8 Zs) /\ blr_stack M A S Zs Dp Is p q)") (named 'Lid))
		(theorem F blt_comingOnTop ((A S Zs Dp G O W R class) (bound m set) (hR "xSet R"))
			#"((blt_topPlaces A S Zs Dp G O W /\ blp_reads A G O W m) /\ blr_coming m A S Zs Dp R) /\ mem_raw_loadRel m (pAdd A blf_top) u8 (pAdd A blf_stack) -> blt_onTop blt_weights R"
			(named (opened '(q i n) (from 0 'anl 'anl 'anr 'anr)
				(opened '(p0 q0) `(Lsyl (!! blt_comingOut p0 q0) ,(from 1 'anl 'anr))
					`(Lmpd (iand (iand ,(from 2 'anl 'anl 'anr 'anl 'anl) ,(from 1 'anr 'anr))
							(mpbid (Lsyl blt_fromPlaceC (iand
									(sylc abp_loadUniq ,(from 0 'anr 'anl 'anl 'anl) ,(from 2 'anr))
									(sylc abp_loadUniq ,(from 0 'anr 'anl 'anl 'anr) ,(from 1 'anr 'anl 'anl))))
								,(from 0 'anr 'anr 'anr)))
						(Lsyl (!! blt_topPlaceAt m q (xSetP ,S ,S) hR) ,(from 2 'anl 'anl 'anl)))))))
		(theorem F pub blr_topmostOf ((A S Zs Dp N K E G O W class)) "blt_topPlaces A S Zs Dp G O W -> blr_topmost A S Zs Dp (blp_lo A N K E G O W) blt_weights"
			(let ((given (λ (d . steps) (apply from (cons d (append '(anr anl) steps))))))
				(named `(!! iald m (!! iald u (!! iald f (!! iald r (!! iald n (exp (Lsyl (blt_onTopFirst ,S ,S ,S) (iand (iand
					,(opened '(s) `(Lsyl (!! blp_loNext s t) ,(given 0 'anl 'anl))
						`(Lsyl (!! blt_comingOnTop m (xSetP ,S ,S)) (iand (iand (iand ,(from 1 'anl) ,(from 0 'anr 'anl 'anr 'anr)) ,(given 1 'anl 'anr)) ,(given 1 'anr 'anl))))
					,(given 0 'anr 'anr 'anr)) ,(from 0 'anr 'anr))))))))))))
	))
