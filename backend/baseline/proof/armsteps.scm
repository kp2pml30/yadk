# What the ways of a 2nd arm need, and what they give: the areas, the words that `undo` leaves, and where all of it writes
#
# In E the 1st arm has ended, W is behind `undo`, and R behind `sink-arm` and `restore`
(define-library (backend baseline proof armsteps)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof relate) writes)
		(only (backend baseline proof rewound) armed)
		(only (backend baseline proof armways) arm-fused)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof armways) F) backend/baseline/proof/armways:)
		(prefix (only (backend baseline proof filled) F) backend/baseline/proof/filled:)
		(prefix (only (backend baseline proof saved) F) backend/baseline/proof/saved:))
	(export F arm-row)
	(begin
		(define F (unit "backend/baseline/proof/armsteps"))
		(import-unit F backend/baseline/proof/armways:F)
		(import-unit F backend/baseline/proof/filled:F)
		(import-unit F backend/baseline/proof/saved:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define arena (offset "blc_size_arena"))
		(define arm-row (+ (field "rows") (* 8 (offset "blc_op-arm"))))
		(define in-order "bls_order A B C O S")

		# --Where `sink-arm` and `restore` write: 5 spans of the struct, the frames where a comparison was fused, and the hole
		(define spans (map cdr (filter (λ (s) (eq? (car s) 'A)) (cdr (list-ref arm-fused 5)))))
		(define hole "(blm_span (pAdd (pAdd O E) mz) (pAdd (pAdd O E) u8))")
		(def F blr_wrote ((A O E class)) class
			(foldr (λ (s r) (str "(blm_and " (region-text (list s)) " " r ")")) hole spans))
		(define with-hole (str #"(" in-order #" /\ (pNat E /\ ~ paLT (pAdd A S) (pAdd (pAdd O E) u8)))"))
		(define struct (filter (λ (s) (string? (car s))) armed))
		(define (all-of ps last) (foldr (λ (p r) `(Lsyl blm_lessAnd (iand ,p ,r))) last ps))
		(theorem F blr_fromO ((O E class)) #"pNat O /\ pNat E -> ~ paLT (pAdd (pAdd O E) mz) O" (proof (by lia)))
		(theorem F blr_toEnd ((O E T class)) #"((pNat O /\ pNat E) /\ pNat T) /\ ~ paLT T (pAdd (pAdd O E) u8) -> ~ paLT T (pAdd (pAdd O E) u8)" 'anr)
		(define nat-o '(Lsyl bls_natO anl))
		(define nat-e (on 'anr 'anl))
		(define at-hole (λ (k) `(sylc pAddNat (sylc pAddNat ,nat-o ,nat-e) ,(n k))))
		(define hole-ends `(iand ,(at-hole 0) ,(at-hole 8)))
		(define from-o `(Lsyl blr_fromO (iand ,nat-o ,nat-e)))
		(theorem F blr_wroteFar ((A B C O S E class)) (str with-hole " -> blm_far (blr_wrote A O E) " (region-text '(("places" O))))
			(foldr (λ (s r) `(Lsyl blm_farAnd (iand ,(region-far 'anl (list s) '(("places" O))) ,r)))
				`(Lsyl blm_farSpan (iand (iand ,hole-ends (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA anl) ,(n (field "places")))) ,nat-o)) (orrd ,from-o))) spans))
		(define (in-end p) `(Lsyl blm_lessSpan ,(p `(Lsyl blm_underEnds (iand (iand ,hole-ends (iand ,nat-o (Lsyl bls_natEnd anl))) (iand ,from-o ,(on 'anr 'anr)))))))
		(define (to-right k) (λ (p) (fold (λ (p _) `(Lsyl blm_underRight ,p)) p (iota 0 1 k))))
		(theorem F blr_wroteArmed ((A B C O S E class)) (str with-hole " -> blm_less (blr_wrote A O E) (blr_armed A O S)")
			(all-of (map (λ (s) (region-less 'anl (list s) armed)) spans) (in-end (to-right (- (length armed) 1)))))
		(theorem F blr_wroteHollow ((A B C O S E class)) (str with-hole " -> blm_less (blr_wrote A O E) (blr_hollow A O E)")
			(all-of (map (λ (s) `(Lsyl blm_lessRight ,(region-less 'anl (list s) struct))) spans)
				`(Lsyl blm_lessLeft (Lsyl blm_lessSpan (Lsyl blm_underEnds (iand (iand ,hole-ends ,hole-ends) (iand (Lsyl ordIrrefl ,(at-hole 0)) (Lsyl ordIrrefl ,(at-hole 8)))))))))
		(define table '(("places" "arena")))
		(theorem F blr_tableArmed ((A B C O S class)) (str in-order " -> blm_less (blk_table A) (blr_armed A O S)") (region-less 'Lid table armed))
		(theorem F blr_tableHollow ((A B C O S E class)) (str in-order " -> blm_less (blk_table A) (blr_hollow A O E)") `(Lsyl blm_lessRight ,(region-less 'Lid table struct)))
		(define arming '(("body" "last-block") ("gen" "opens") ("open" "opens-end") ("places" "arena")))
		(theorem F blr_armedArming ((A B C O S class)) (str in-order " -> blm_less (blr_armed A O S) (blr_arming A B C S)")
			(foldr (λ (p r) (if r `(Lsyl blm_lessAnd (iand ,p ,r)) p)) #false
				(map (λ (s) (if (member s arming) `(Lsyl blm_lessRight ,(region-less 'Lid (list s) arming)) `(Lsyl blm_lessLeft (Lsyl blm_lessLeft ,(region-less 'Lid (list s) writes))))) armed)))
		# from E by way of W to R
		(define changed "(blm_same (blk_table A) E W /\\ blm_same (blr_wrote A O Eh) W R)")
		(define (both text table wrote) (list (str "((" in-order #" /\ (pNat Eh /\ ~ paLT (pAdd A S) (pAdd (pAdd O Eh) u8))) /\ " changed ") -> blm_same " text " E R")
			`(Lsyl blm_sameThen (iand (Lsyl blm_sameLess (iand (Lsyl ,table ,(on 'anl 'anl)) ,(on 'anr 'anl))) (Lsyl blm_sameLess (iand (Lsyl ,wrote anl) ,(on 'anr 'anr)))))))
		(define F (fold (λ (F l) (add-theorem F (car l) '((E W R A B C O S Eh class)) (cadr l) (caddr l))) F
			(list (cons 'blr_armedSame (both "(blr_armed A O S)" 'blr_tableArmed 'blr_wroteArmed)) (cons 'blr_hollowSame (both "(blr_hollow A O Eh)" 'blr_tableHollow 'blr_wroteHollow)))))

		# --The words that `undo` leaves
		(define undone (str in-order #" /\ blk_undone E W A K J"))
		(theorem F blr_undoneTable ((E W A K J class)) "blk_undone E W A K J -> blm_same (blk_table A) E W" (named 'anl))
		(define (struct-word name c)
			(λ (F) (add-theorem F name '((E W A B C O S K J V class) (hV "xSet V")) (str "(" undone ") -> mem_raw_loadRel E (pAdd A " (number-text c) ") u8 V -> mem_raw_loadRel W (pAdd A " (number-text c) ") u8 V")
				`(Lsyl (blm_sameLoad blm_addSet hV) (iand (Lsyl blr_undoneTable anr) (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA anl) ,(n c)))
					,(region-far-word 'anl c (region-far 'anl table (list (list c (+ c 8)))) (list (list c (+ c 8))))))))))
		(define F ((struct-word 'blr_undoneRow arm-row) ((struct-word 'blr_undonePos (field "pos")) F)))
		(theorem F blr_undoneWord ((E W A B C O S K J Q V class) (hQ "xSet Q") (hV "xSet V"))
			(str "((" undone #") /\ (pNat Q /\ ~ paLT Q (pAdd A blc_size_arena))) -> mem_raw_loadRel E Q u8 V -> mem_raw_loadRel W Q u8 V")
			`(Lsyl (blm_sameLoad hQ hV) (iand (Lsyl blr_undoneTable ,(on 'anl 'anr)) (iand ,(on 'anr 'anl) (Lsyl blk_clear (orld ,(on 'anr 'anr)))))))

		# --Numbers: the branch, the hole and the struct are apart, and all lie in the S octets
		(define spots (str #"(((pNat A /\ pNat B) /\ (pNat C /\ (pNat O /\ pNat S))) /\ ((~ paLT B (pAdd A blc_size_arena) /\ ~ paLT C B) /\ (~ paLT O C /\ (~ paLT (pAdd A S) O /\ ~ paLT u800000000000 (pAdd A S))))) /\ "
			#"((pNat Z /\ (~ paLT Z B /\ ~ paLT C Z)) /\ (pNat (pAdd Z blc_size_branch) /\ (~ paLT (pAdd Z blc_size_branch) B /\ ~ paLT C (pAdd Z blc_size_branch))))"))
		(define ends (str #"((pNat I /\ pNat Q) /\ ~ paLT (pAdd A S) (pAdd (pAdd (pAdd O I) Q) u10)) /\ ((pNat E /\ pAdd E u4 = N) /\ (pNat D /\ pAdd N D = I))"))
		(define (spot F name binders text cert) (add-theorem F name (list binders) text (list ':steps (list 'by 'lia ':cert cert))))
		(define F (spot F 'blr_branchFrom '(A B C O S Z class) (str spots " -> ~ paLT Z (pAdd A blc_size_arena)") '((0 1) (5 1))))
		(define F (spot F 'blr_branchTo '(A B C O S Z class) (str spots #" -> ~ paLT Z A /\ ~ paLT (pAdd A S) (pAdd Z blc_size_branch)") '(((0 1) (5 1)) ((2 1) (3 1) (8 1)))))
		(define F (spot F 'blr_holeFrom '(A B C O S E class) (str #"(((pNat A /\ pNat B) /\ (pNat C /\ (pNat O /\ pNat S))) /\ ((~ paLT B (pAdd A blc_size_arena) /\ ~ paLT C B) /\ (~ paLT O C /\ (~ paLT (pAdd A S) O /\ ~ paLT u800000000000 (pAdd A S))))) /\ pNat E"
			#" -> ~ paLT (pAdd O E) (pAdd A blc_size_arena) /\ ~ paLT (pAdd O E) A") '(((0 1) (1 1) (2 1)) ((0 1) (1 1) (2 1)))))
		(define F (spot F 'blr_holeTo '(A O S I Q E N D class) (str #"((pNat A /\ (pNat O /\ pNat S)) /\ (" ends #")) -> ~ paLT (pAdd A S) (pAdd (pAdd O E) u8)") '((0 1) (1 1) (2 1))))
		(define F (spot F 'blr_holeBehind '(A B C O S Z E class) (str "(" spots #") /\ pNat E -> ~ paLT (pAdd (pAdd O E) mz) (pAdd Z blc_size_branch)") '((2 1) (8 1))))
		(define F (spot F 'blr_distance '(O E N D I class) #"(pNat O /\ ((pNat E /\ pAdd E u4 = N) /\ (pNat D /\ pAdd N D = I))) -> pAdd D (pAdd (pAdd O E) u4) = pAdd O I" '((0 1) (1 1))))
		(define F (spot F 'blr_apartFrom '(A Q class) #"(pNat A /\ pNat Q) /\ ~ paLT Q (pAdd A blc_size_arena) -> ~ paLT (pAdd Q mz) (pAdd A blc_size_arena)" '((0 1))))
		(theorem F blr_areaPart ((M A S Q K class)) #"(blm_area M A S /\ (pNat Q /\ pNat K)) /\ (~ paLT Q A /\ ~ paLT (pAdd A S) (pAdd Q K)) -> blm_area M Q K"
			`(Lsyl blk_part (iand ,(on 'anl 'anl) (iand ,(on 'anl 'anr) anr))))

		# --Values: 4 octets are a word, and so is what the hole holds behind them; a value that is saved and copied is seen
		(theorem F blr_fourLess ((A B C D class))
			#"(((pNat A /\ pNat B) /\ (pNat C /\ pNat D)) /\ ((paLT A u100 /\ paLT B u100) /\ (paLT C u100 /\ paLT D u100))) -> pNat (blo_four A B C D) /\ paLT (blo_four A B C D) u100000000"
			(proof (by lia :cert (#false ((0 1) (1 256) (2 65536) (3 16777216))))))
		(theorem F blr_seenAs ((M E R P Q T X class)) #"((bls_sees M E P Q /\ mem_raw_loadRel E Q u8 X) /\ mem_raw_loadRel R T u8 X) -> bls_sees M R P T"
			(named `(!! iald x (syld (Lsyl (!! eal x) ,(on 'anl 'anl)) (exp (mpbid ,(congr 'congr_mem_raw_loadRel '(La1i mEqId) '(La1i mEqId) '(La1i mEqId) `(sylc abp_mvLdU ,(on 'anl 'anl 'anr) anr)) ,(on 'anl 'anr)))))))
))
