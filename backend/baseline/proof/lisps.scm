# What rank 2 knows of its names, what of that a body has to leave, and where its items may be: the sets `Ev`, `Eh` and `Dp` of its rows
(define-library (backend baseline proof lisps)
	(import (owl toplevel)
		(core file)
		(only (core form) def-text)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof objects) add-public)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof firsts) F) backend/baseline/proof/firsts:)
		(prefix (only (backend baseline proof known) F) backend/baseline/proof/known:))
	(export F related)
	(begin
		(define F (unit "backend/baseline/proof/lisps"))
		(import-unit F backend/baseline/proof/firsts:F)
		(import-unit F backend/baseline/proof/known:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (deep k . steps) (apply on (append (map (λ (_) 'anl) (iota 0 1 k)) steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define same '(La1i mEqId))

		# the relation NAME of PARAMS has the pairs that BODY, a wff of these and 2 more, says; NAME_is for all sets
		(define (joined xs) (foldr (λ (x r) (if r (str x " " r) x)) "" xs))
		(define (related F name params body)
			(define (called s) (string->symbol (str (symbol->string name) s)))
			(define ps (foldr (λ (p r) (str " " (symbol->string p) r)) "" params))
			(define (says x y) (str (symbol->string body) ps " " x " " y))
			(define (is x y) (str "(pr " x " " y " e. (" (symbol->string name) ps ") <-> " (says x y) ")"))
			(let* ((F (put F 'decls (cons (list 'def name 'pub (def-text name (list (append params '(class)) '(dummy j w set)) 'class (str "relationClass j w (" (says "j" "w") ")")) #false) (get F 'decls '()))))
					(F (add-theorem F (called "C") (list (append params '(class)) '(x y v w set)) (str #"x = v /\ y = w -> (" (says "x" "y") " <-> " (says "v" "w") ")") '(:steps (by congr))))
					(F (add-theorem F (called "Each") (list (append params '(class)) '(x y set)) (is "x" "y")
						(named `(bitr3 xEdge (!! relationAt x1 y1 @ exp @ Lsyl ,(called "C") (iand ,(eqs 'anl) ,(eqs 'anr)))))))
					(F (add-theorem F (called "D") (list (append params '(I J class)) '(x y set)) (str #"x = I /\ y = J -> (" (is "x" "y") " <-> " (is "I" "J") ")") '(:steps (by congr)))))
				(add-theorem F (called "Is") (list (append params '(I J class))) (str #"xSet I /\ xSet J -> " (is "I" "J"))
					(named `(!! opsUse x anl (!! opsUse y (Lsyl anr anl) (mpbid (Lsyl ,(called "D") (iand anlr anr)) (La1i ,(called "Each")))))))))
		(define (goes name x y p) `(mpbid (Lsyl ,name (iand ,x ,y)) ,p))
		(define (comes name x y p) `(mpbird (Lsyl ,name (iand ,x ,y)) ,p))
		(define V '(La1i xSetS))

		# --Lists of the arena, each word and S
		(def F pub blr_namesFromAt ((E S J W class)) wff #"(pNat J /\ paLT J E) /\ W = pAdd J S")
		(define F (related F 'blr_namesFrom '(E S) 'blr_namesFromAt))
		(def F pub blr_lispTypedAt ((X K T J W class)) wff #"pr J W e. X \/ (J = K /\ W = T)")
		(define F (related F 'blr_lispTyped '(X K T) 'blr_lispTypedAt))
		(theorem F blr_addNone ((X class)) "pNat X -> pAdd X mz = X" (proof (by lia)))
		(theorem F blr_belowThen ((J K E class)) #"(pNat J /\ (pNat K /\ pNat E)) /\ (paLT J E /\ ~ paLT K E) -> paLT J K" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_someSet ((A class) (bound w set)) "xSet A -> E. w w = A" 'Lid)
		# the numbers at L are those of all names: from them the names from S on
		(theorem F blr_namesFromWords ((M T U Q R L K E S class) (bound j w c h z set))
			#"(blt_words M T Q mz L mz K (blr_namesFrom K mz) /\ blm_less T U) /\ (((pNat K /\ pNat E) /\ ~ paLT K E) /\ pNat S) -> blt_words M U R mz L S E (blr_namesFrom E S)"
			(let* ((words (λ (k) (deep k 'anl 'anl))) (less (λ (k) (deep k 'anl 'anr))) (nat-k (λ (k) (deep k 'anr 'anl 'anl 'anl))) (nat-e (λ (k) (deep k 'anr 'anl 'anl 'anr))) (up-to (λ (k) (deep k 'anr 'anl 'anr)))
					(mine (λ (k) (goes 'blr_namesFromIs V V (deep k 'anr)))))
				(named `(iand
					(!! iald j (exp (Lmpd (Lsyl (!! blr_someSet w) (La1i blm_addSet)) (!! eximd w (exp ,(comes 'blr_namesFromIs V V '(iand anlr anr)))))))
					(!! iald j (!! iald w (exp (iand ,(fst (mine 0))
						(!! opsUse c (La1i xSetS) (Lmpd
							(Lmpd ,(comes 'blr_namesFromIs V V `(iand (iand ,(fst (fst (mine 1))) (Lsyl blr_belowThen (iand (iand ,(fst (fst (mine 1))) (iand ,(nat-k 2) ,(nat-e 2))) (iand ,(snd (fst (mine 1))) ,(up-to 2)))))
									(mEqTrd anr (opsSym (Lsyl blr_addNone ,(fst (fst (mine 1))))))))
								(Lsyl (!! blr_wordOf j c) ,(words 2)))
							(exp (Lmpd (Lsyl (!! blr_wordOut h z) (Lsyl anr anr)) (eord
								(exp (sylc absurd (Lsyl blr_notBelow ,(fst (fst (mine 3)))) anrl))
								(!! opsElim h (!! opsElim z (exp (Lsyl (!! blr_wordBack h z) (iand ,(on 'anr 'anl)
									(iand (iand (Lsyl blr_atLess (iand ,(on 'anr 'anr 'anl 'anl) ,(less 4))) ,(on 'anr 'anr 'anl 'anr))
										(mEqTrd ,(snd (mine 3))
											(Lsyl Taddeq1 (mEqTrd (opsSym ,(deep 2 'anr)) (mEqTrd ,(on 'anr 'anr 'anr) (Lsyl blr_addNone (Lsyl blr_atNat ,(on 'anr 'anr 'anl 'anl))))))))))))))))))))))))))

		# --All of the types are pairs of numbers, so they are a set
		(theorem F blr_typedPairs ((M T Q G L E X K V class) (bound t a c i v k w set)) "blt_words M T Q G L mz E (blr_lispTyped X K V) -> blr_allPairs (blr_lispTyped X K V)"
			(let* ((was '(Lmpd (Lsyl (bi2i blr_lispTypedEach) anrr) (Lsyl (!! blr_wordOf a c) anll))) (word `(Lsyl (!! blr_wordNat k w) (iand ,(snd was) ,(n 0)))))
				(named `(!! iald t (exp (Lmpd (Lsyl (bi1i (!! relationBit a c)) anr) (!! opsElim a (!! opsElim c (exp
					(!! opsUseNat i ,(pth was 'anl 'anl) (!! opsUseNat v (Lsyl ,word anl) (Lsyl (!! blr_pairOf i v)
						(iand (iand ,(deep 1 'anr 'anl) anrl) (mEqTrd (Lsyl (bi1i xOp) ,(deep 2 'anr 'anl)) (sylc xPairEq (opsSym ,(deep 1 'anr 'anr)) (opsSym anrr))))))))))))))))

		# --The names in a memory: their number N, with the 2 behind it the types X, and all numbers at `numbers`
		(define (words-of m field-name to count x) (str "blt_words " m " (blm_span (pAdd A blf_" field-name ") " to ") mz mz (pAdd A blf_" field-name ") mz " count " " x))
		(define types-end "(pAdd (pAdd A blf_types) (pMul u8 (ms (ms N))))")
		(def F pub blr_lispBook ((M A N X class)) wff
			(str "mem_raw_loadRel M (pAdd A blf_wide) u8 N /\\ (" (words-of "M" "numbers" "(pAdd A blf_types)" "blc_names" "(blr_namesFrom blc_names mz)") " /\\ " (words-of "M" "types" types-end "(ms (ms N))" "X") ")"))
		(define book #"y = pr n x /\ blr_lispBook M A n x")
		(def F pub blr_lispAt ((A M Y class) (dummy n x set)) wff #"E. n E. x (Y = pr n x /\ blr_lispBook M A n x)")
		(define F (related F 'blr_lispNames '(A) 'blr_lispAt))
		(theorem F blr_lispAtOut ((A M Y class) (bound n x set)) #"blr_lispAt A M Y -> E. n E. x (Y = pr n x /\ blr_lispBook M A n x)" 'Lid)
		(define (held-by n x) (str #"(Y = pr " n " " x #" /\ blr_lispBook M A " n " " x ") -> blr_lispAt A M Y"))
		(theorem F blr_lispAtOf ((A M Y class) (bound n x set)) (held-by "n" "x") (named (ex '(n x) 'Lid)))
		(theorem F blr_lispAtC ((A M Y N X class) (n x set)) (str #"n = N /\ x = X -> ((" (held-by "n" "x") ") <-> (" (held-by "N" "X") "))") (proof (by congr)))
		(theorem F blr_lispAtIn ((A M Y N X class) (bound n x set)) (str #"xSet N /\ xSet X -> (" (held-by "N" "X") ")")
			'(!! opsUse n anl (!! opsUse x (Lsyl anr anl) (mpbid (Lsyl blr_lispAtC (iand anlr anr)) (La1i (!! blr_lispAtOf n x))))))
		(theorem F blr_lispBookC ((M A N X N1 X1 class)) #"N = N1 /\ X = X1 -> (blr_lispBook M A N X <-> blr_lispBook M A N1 X1)" (proof (by congr)))
		(theorem F blr_lispKnows ((A M N X class) (bound n x set) (hM "xSet M") (hN "xSet N") (hX "xSet X")) "pr M (pr N X) e. (blr_lispNames A) -> blr_lispBook M A N X"
			(named `(Lmpd (Lsyl (!! blr_lispAtOut n x) (mpbid (Lsyl blr_lispNamesIs (La1i (iani hM (xSetP hN hX)))) Lid)) (!! opsElim n (!! opsElim x (exp
				(mpbird (Lsyl blr_lispBookC (xInjD hN hX xSetS xSetS anrl)) anrr)))))))
		(theorem F blr_lispSays ((A M N X class) (bound n x set)) #"xSet M /\ ((xSet N /\ xSet X) /\ xSet (pr N X)) -> blr_lispBook M A N X -> pr M (pr N X) e. (blr_lispNames A)"
			(named `(exp (mpbird (Lsyl blr_lispNamesIs (iand anll ,(on 'anl 'anr 'anr))) (Lmpd (iand ,same anr) (Lsyl (!! blr_lispAtIn n x) ,(on 'anl 'anr 'anl)))))))

		# --What a body leaves of them: the number doesn't get smaller, and the types of the first ones stay. So do all numbers
		(define all-numbers (λ (m) (words-of m "numbers" "(pAdd A blf_types)" "blc_names" "(blr_namesFrom blc_names mz)")))
		(def F pub blr_typesStay ((M N A class) (dummy i k w set)) wff
			(str #"A. i A. k A. w ((mem_raw_loadRel M (pAdd A blf_wide) u8 i /\ (pNat k /\ paLT k (ms (ms i)))) -> mem_raw_loadRel M (pAdd (pAdd A blf_types) (pMul u8 k)) u8 w -> mem_raw_loadRel N (pAdd (pAdd A blf_types) (pMul u8 k)) u8 w) /\ ("
				(all-numbers "M") " -> " (all-numbers "N") ")"))
		(def F pub blr_widens ((M N A class) (dummy i j set)) wff
			#"E. i E. j ((mem_raw_loadRel M (pAdd A blf_wide) u8 i /\ mem_raw_loadRel N (pAdd A blf_wide) u8 j) /\ ((pNat i /\ pNat j) /\ ~ paLT j i))")
		# and a row writes nothing that rank 1 knows, but may count a block
		(define firm-text
			(str #"blr_restored M N A /\ (A. s (mem_raw_loadRel M (pAdd A blf_last_block) u8 s -> mem_raw_loadRel N (pAdd A blf_last_block) u8 s) /\ "
				#"A. s (mem_raw_loadRel M (pAdd A blf_block_count) u8 s -> E. i (mem_raw_loadRel N (pAdd A blf_block_count) u8 i /\ ~ paLT i s)))"))
		(def F pub blr_firm ((M N A class) (dummy s i set)) wff firm-text)
		(theorem F blr_firmOut ((M N A class) (bound s i set)) (str "blr_firm M N A -> " firm-text) (named 'Lid))
		(theorem F blr_firmOf ((M N A class) (bound s i set)) (str firm-text " -> blr_firm M N A") (named 'Lid))
		(def F pub blr_lispLaterAt ((A Y Z class) (dummy m n set)) wff #"E. m E. n (Z = pr m n /\ (blr_firm m n A /\ (blr_widens m n A /\ blr_typesStay m n A)))")
		(define F (related F 'blr_lispLater '(A) 'blr_lispLaterAt))
		(def F pub blr_lispFreshAt ((A Y Z class) (dummy m n set)) wff #"E. m E. n (Z = pr m n /\ blr_firm m n A)")
		(define F (related F 'blr_lispFresh '(A) 'blr_lispFreshAt))

		# --What gives this: no such word is written, but the count of the blocks
		(define firm-reads '(("last-block" "gen") ("scope" "wide") ("known" "arena")))
		(define at-x (str "(pAdd (pAdd A " (number-text (field "places")) ") (pMul u10 (pAdd " (number-text (offset "blc_names")) " X)))"))
		(define arena (offset "blc_size_arena"))
		(define firm-far (str #"(bls_order A B C O S /\ (blm_far Sx " (region-text firm-reads) #" /\ blm_same Sx M N))"))
		(theorem F blr_firmWords ((A B C O S Sx M N X W V class) (hW "xSet W") (hV "xSet V"))
			(str firm-far #" /\ blr_isKnown X -> bla_words M (blr_knownName A X) W V -> bla_words N (blr_knownName A X) W V")
			(let* ((a `(Lsyl bls_natA ,(on 'anl 'anl))) (q `(Lsyl blr_knownNat (iand ,a anrl))) (q8 `(sylc pAddNat ,q ,(n 8)))
					(from `(Lsyl blr_knownFrom (iand ,a anrl))) (to `(Lsyl blr_knownTo (iand ,a anr))) (end (λ (k) `(Lsyl blr_fieldNat (iand ,a ,(n k)))))
					(clear (λ (at ps) `(Lsyl blm_farClear (iand ,(on 'anl 'anr 'anl) (iand ,at (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underEnds
						(iand (iand (iand ,at (sylc pAddNat ,at ,(n 8))) (iand ,(end (field "known")) ,(end arena))) ,ps))))))))))
				`(Lsyl (blk_sameWords blm_addSet hW hV) (iand ,(on 'anl 'anr 'anr) (iand ,q (iand ,(clear q `(iand ,(fst from) ,(fst to))) ,(clear q8 `(iand ,(snd from) ,(snd to)))))))))
		(define (counts i j) (str #"(mem_raw_loadRel M (pAdd A blf_block_count) u8 " i #" /\ mem_raw_loadRel N (pAdd A blf_block_count) u8 " j #")"))
		(define (at-least i) (str "(mem_raw_loadRel N (pAdd A blf_block_count) u8 " i #" /\ ~ paLT " i " I)"))
		(def F local blr_countsFrom ((N A I class) (dummy i set)) wff (str "E. i " (at-least "i")))
		(theorem F blr_countsOut ((N A I class) (bound i set)) (str "blr_countsFrom N A I -> E. i " (at-least "i")) 'Lid)
		(theorem F blr_countsSet ((N A I class) (bound i set)) (str (at-least "i") " -> blr_countsFrom N A I") (named (ex '(i) 'Lid)))
		(theorem F blr_countsC ((N A I J class) (i set)) (str "i = J -> ((" (at-least "i") " -> blr_countsFrom N A I) <-> (" (at-least "J") " -> blr_countsFrom N A I))") (proof (by congr)))
		(theorem F blr_countsOf ((N A I J class) (bound i set) (hJ "xSet J")) (str (at-least "J") " -> blr_countsFrom N A I")
			(named `(ax_mp tru ,(wits '((i hJ)) `(mpbid (Lsyl blr_countsC ,(at 1 1)) (La1i (!! blr_countsSet i)))))))
		(theorem F blr_restoredOf ((M N A class) (bound s set))
			#"blr_knownStays M N A /\ A. s (mem_raw_loadRel M (pAdd A blf_scope) u8 s -> mem_raw_loadRel N (pAdd A blf_scope) u8 s) -> blr_restored M N A" (named 'Lid))
		(theorem F blr_firmFar ((A B C O S Sx M N I J class) (bound x w v s i set) (hJ "xSet J"))
			(str firm-far #" /\ (" (counts "I" "J") #" /\ ~ paLT J I) -> blr_firm M N A")
			(let ((stays (λ (name) `(!! iald s (Lsyl (blm_sameLoad blm_addSet xSetS) (iand ,(on 'anl 'anr 'anr) (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,(on 'anl 'anl)) ,(n (field name))))
						,(region-far-word (on 'anl 'anl) name (on 'anl 'anr 'anl) firm-reads))))))))
				(named `(Lsyl (!! blr_firmOf s i) (iand
					(Lsyl (!! blr_restoredOf s) (iand (!! iald x (!! iald w (!! iald v (exp (Lsyl (blr_firmWords xSetS xSetS) (iand ,(on 'anl 'anl) anr)))))) ,(stays "scope")))
					(iand ,(stays "last-block")
						(!! iald s (exp (Lsyl (!! blr_countsOut i) (Lsyl (!! blr_countsOf i hJ) (iand ,(on 'anl 'anr 'anl 'anr)
							(Lsyl blr_sameWord (iand (iand anr ,(on 'anl 'anr 'anl 'anl)) ,(on 'anl 'anr 'anr))))))))))))))
		# so has a row of a record, wherever it writes
		(define all-spans '(("stage" "body") ("top" "stack") ("stack" "blocks") ("block-count" "blocks-seen") ("wide" "opens") ("args" "numbers") ("types" "places")))
		(define F (add-public F 'blr_recordFirm '((A B C O S M N I J class) (hJ "xSet J"))
			(str #"(bls_order A B C O S /\ blm_same (blr_recording A) M N) /\ (" (counts "I" "J") #" /\ ~ paLT J I) -> blr_firm M N A")
			(named `(Lsyl (blr_firmFar hJ) (iand (iand ,(on 'anl 'anl) (iand ,(region-far '(Lsyl anl anl) all-spans firm-reads) ,(on 'anl 'anr))) anr)))))

		# --Where an item may be: that of a record of rank 2 never on the stack
		(def F pub blr_isRecord ((F class) (dummy i r set)) wff #"E. i E. r (F = pr i r /\ (~ paLT i blc_op_program /\ paLT i blc_op_fill))")
		# the row of a part of these pushes items above its own place, and there it is again with 1 word less
		(def F pub blr_isPart ((F class) (dummy i r set)) wff #"E. i E. r (F = pr i r /\ ~ paLT i blc_op_fill)")
		(def F pub blr_partRoom () class (number-text (* (+ (offset "blc_most-pushes") 3) (offset "blc_size_work"))))
		(define near #"blt_isLow F \/ ~ paLT (pAdd A blf_blocks) (pAdd P blr_deepest)")
		(def F pub blr_lispPlace ((A P F class)) wff
			(str "((" near #") /\ (blr_isRecord F -> P = mz)) /\ (blr_isPart F -> ~ paLT (pAdd A blf_blocks) (pAdd P blr_partRoom))"))
		(define F (related F 'blr_lispPlaces '(A) 'blr_lispPlace))
		(theorem F blr_highRecord ((I R class) (bound i r set) (hI "xSet I") (hR "xSet R") (h "~ paLT I blc_up")) "~ blt_isLow (pr I R)"
			(named `(ax_mp tru (inotda (Lmpd (Lsyl (!! blr_lowOut i r) anr) (!! opsElim i (!! opsElim r (exp
				(sylc absurd (La1i h) (mpbid ,(congr 'congr_paLT '(Lsyl anl (xInjD xSetS xSetS hI hR (opsSym anrl))) same) ,(on 'anr 'anr)))))))))))
		(theorem F blr_recordFirst ((A I R class) (hI "xSet I") (hR "xSet R") (h "~ paLT I blc_up")) "blr_isRecord (pr I R) -> blr_onlyFirst (blr_lispPlaces A) (pr I R)"
			(named `(iand (!! iald p (exp (Lmpd anl (Lsyl (Lsyl anr anl) ,(goes 'blr_lispPlacesIs V '(La1i (xSetP hI hR)) 'anr))))) (La1i (blr_highRecord hI hR h)))))
		(theorem F blr_recordC ((F I R class) (f i r set)) #"f = F /\ (i = I /\ r = R) -> ((f = pr i r /\ (~ paLT i blc_op_program /\ paLT i blc_op_fill) -> blr_isRecord f) <-> (F = pr I R /\ (~ paLT I blc_op_program /\ paLT I blc_op_fill) -> blr_isRecord F))" (proof (by congr)))
		(theorem F blr_recordSet ((f set) (bound i r set)) #"f = pr i r /\ (~ paLT i blc_op_program /\ paLT i blc_op_fill) -> blr_isRecord f" (named (ex '(i r) 'Lid)))
		(theorem F blr_recordOf ((I R class) (bound f i r set) (hI "xSet I") (hR "xSet R")) #"~ paLT I blc_op_program /\ paLT I blc_op_fill -> blr_isRecord (pr I R)"
			(named `(Lmpd (iand ,same Lid) (La1i (ax_mp tru ,(wits '((f (xSetP hI hR)) (i hI) (r hR)) `(mpbid (Lsyl blr_recordC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (La1i (!! blr_recordSet i r)))))))))
		(theorem F blr_recordOut ((F class) (bound i r set)) #"blr_isRecord F -> E. i E. r (F = pr i r /\ (~ paLT i blc_op_program /\ paLT i blc_op_fill))" 'Lid)
		(theorem F blr_noRecord ((I R class) (bound i r set) (hI "xSet I") (hR "xSet R")) "paLT I blc_op_program -> ~ blr_isRecord (pr I R)"
			(named `(inotda (Lmpd (Lsyl (!! blr_recordOut i r) anr) (!! opsElim i (!! opsElim r (exp
				(sylc absurd ,(on 'anr 'anr 'anl) (mpbid ,(congr 'congr_paLT '(Lsyl anl (xInjD hI hR xSetS xSetS anrl)) same) anll)))))))))
		(theorem F blr_partOut ((F class) (bound i r set)) #"blr_isPart F -> E. i E. r (F = pr i r /\ ~ paLT i blc_op_fill)" 'Lid)
		(theorem F blr_noPart ((I R class) (bound i r set) (hI "xSet I") (hR "xSet R")) "paLT I blc_op_fill -> ~ blr_isPart (pr I R)"
			(named `(inotda (Lmpd (Lsyl (!! blr_partOut i r) anr) (!! opsElim i (!! opsElim r (exp
				(sylc absurd ,(on 'anr 'anr) (mpbid ,(congr 'congr_paLT '(Lsyl anl (xInjD hI hR xSetS xSetS anrl)) same) anll)))))))))
		(theorem F blr_highPlace ((A P I R class) (hP "xSet P") (hI "xSet I") (hR "xSet R"))
			#"(paLT I blc_op_program /\ paLT I blc_op_fill) /\ ~ paLT (pAdd A blf_blocks) (pAdd P blr_deepest) -> pr P (pr I R) e. (blr_lispPlaces A)"
			(named (comes 'blr_lispPlacesIs '(La1i hP) '(La1i (xSetP hI hR)) '(iand (iand (orrd anr) (exp (sylc absurd (Lsyl (blr_noRecord hI hR) (Lsyl anl anll)) anr)))
				(exp (sylc absurd (Lsyl (blr_noPart hI hR) (Lsyl anr anll)) anr))))))
	))
