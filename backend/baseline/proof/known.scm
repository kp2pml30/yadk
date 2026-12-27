# What rank 1 knows of its names, and what of that a body has to leave: the sets `Ev`, `Eh` and `Dp` of the rows of rank 1
(define-library (backend baseline proof known)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof items) wits)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof pushes) F) backend/baseline/proof/pushes:))
	(export F reads)
	(begin
		(define F (unit "backend/baseline/proof/known"))
		(import-unit F backend/baseline/proof/pushes:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (in k . steps) (apply pth (cons (up k) steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define arena (offset "blc_size_arena"))
		(define (word m f x) (str "mem_raw_loadRel " m " (pAdd A blf_" f ") u8 " x))

		# --The words of the known names
		(def F blr_isKnown ((X class)) wff #"pNat X /\ paLT X blc_names")
		(def F blr_knownName ((A X class)) class "blk_name A (pAdd blc_names X)")
		(define F (congr-lemmas F '((blr_isKnown 1 #t) (blr_knownName 2 #f))))
		(define reads '(("last-block" "gen") ("scope" "wide") ("block-count" "blocks-seen") ("known" "arena")))
		(def F blr_reads ((A class)) class (region-text reads))
		(def F blr_knownStays ((M N A class) (dummy x w v set)) wff
			"A. x A. w A. v (blr_isKnown x -> bla_words M (blr_knownName A x) w v -> bla_words N (blr_knownName A x) w v)")
		(theorem F blr_staysAt ((M N A X W V class) (hX "xSet X") (hW "xSet W") (hV "xSet V"))
			#"blr_knownStays M N A /\ blr_isKnown X -> bla_words M (blr_knownName A X) W V -> bla_words N (blr_knownName A X) W V"
			(of-names '((x hX) (w hW) (v hV)) '(imp (and (blr_knownStays M N A) (blr_isKnown x)) (imp (bla_words M (blr_knownName A x) w v) (bla_words N (blr_knownName A x) w v)))
				'(imp (Lsyl (!! eal v) (Lsyl (!! eal w) (!! eal x))))))
		(define at-x (str "(pAdd (pAdd A " (number-text (field "places")) ") (pMul u10 (pAdd " (number-text (offset "blc_names")) " X)))"))
		(theorem F blr_knownNat ((A X class)) (str #"pNat A /\ pNat X -> pNat " at-x) (proof (by lia)))
		(theorem F blr_knownFrom ((A X class)) (str #"pNat A /\ pNat X -> ~ paLT " at-x " (pAdd A " (number-text (field "known")) #") /\ ~ paLT (pAdd " at-x " u8) (pAdd A " (number-text (field "known")) ")") (proof (by lia)))
		(theorem F blr_knownTo ((A X class)) (str #"pNat A /\ (pNat X /\ paLT X " (number-text (offset "blc_names")) ") -> ~ paLT (pAdd A " (number-text arena) ") (pAdd " at-x #" u8) /\ ~ paLT (pAdd A "
			(number-text arena) ") (pAdd (pAdd " at-x " u8) u8)") (proof (by lia :cert (((0 16)) ((0 16))))))
		(define far (str #"(bls_order A B C O S /\ (blm_far Sx (blr_reads A) /\ blm_same Sx M N))"))
		(theorem F blr_knownWords ((A B C O S Sx M N X W V class) (hW "xSet W") (hV "xSet V"))
			(str far #" /\ blr_isKnown X -> bla_words M (blr_knownName A X) W V -> bla_words N (blr_knownName A X) W V")
			(let* ((order (on 'anl 'anl)) (a `(Lsyl bls_natA ,order)) (q `(Lsyl blr_knownNat (iand ,a anrl))) (q8 `(sylc pAddNat ,q ,(n 8)))
					(from `(Lsyl blr_knownFrom (iand ,a anrl))) (to `(Lsyl blr_knownTo (iand ,a anr))) (end (λ (k) `(Lsyl blr_fieldNat (iand ,a ,(n k)))))
					(clear (λ (at ps) `(Lsyl blm_farClear (iand ,(on 'anl 'anr 'anl) (iand ,at (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underEnds
						(iand (iand (iand ,at (sylc pAddNat ,at ,(n 8))) (iand ,(end (field "known")) ,(end arena))) ,ps)))))))))))
				`(Lsyl (blk_sameWords blm_addSet hW hV) (iand ,(on 'anl 'anr 'anr) (iand ,q (iand ,(clear q `(iand ,(fst from) ,(fst to))) ,(clear q8 `(iand ,(snd from) ,(snd to)))))))))
		(theorem F blr_knownKeep ((A B C O S Sx M N class)) (str far " -> blr_knownStays M N A")
			(named '(!! iald x (!! iald w (!! iald v (exp (blr_knownWords xSetS xSetS)))))))

		# --What is known: Y has for each name a pair of its kind and its number, or 2 times 0 where the words are of another block
		(define half "(pAdd r (pMul u10000 g))")
		(def F blr_knownAt ((M A S L X Z class) (dummy r g v set)) wff
			(str "E. r E. g E. v ((bla_words M (blr_knownName A X) " half #" v /\ ((pNat r /\ paLT r u10000) /\ (pNat g /\ ~ paLT L g))) /\ "
				#"((g = S /\ Z = pr r v) \/ (~ g = S /\ Z = pr mz mz)))"))
		(def F blr_isBlock ((L class)) wff #"pNat L /\ paLT L u10000000000")
		(def F blr_counted ((M A S L class)) wff (str "(" (word "M" "scope" "S") #" /\ " (word "M" "last_block" "L") #") /\ ((pNat S /\ ~ paLT L S) /\ blr_isBlock L)"))
		(def F blr_knows ((M A S L Y class) (dummy x z set)) wff #"A. x (blr_isKnown x -> E. z (blr_knownAt M A S L x z /\ pr x z e. Y))")
		(def F blr_book ((M A Y S L class)) wff #"blr_counted M A S L /\ (blr_single Y /\ blr_knows M A S L Y)")
		# and behind the names, how many blocks there are in the end
		(define count-nat "A. c (pr blc_names c e. Y -> pNat c)")
		(def F local blr_countNat ((Y class) (dummy c set)) wff count-nat)
		(theorem F blr_countNatAll ((Y class) (bound c set)) (str "blr_countNat Y -> " count-nat) 'Lid)
		(def F blr_room ((M A Y class) (dummy t c set)) wff (str "E. t (" (word "M" "block_count" "t") #" /\ " count-nat ")"))
		(theorem F blr_roomOut ((M A Y class) (bound t set)) (str "blr_room M A Y -> E. t (" (word "M" "block_count" "t") #" /\ blr_countNat Y)") 'Lid)
		(theorem F blr_roomOf ((M A Y class) (bound t set)) (str (word "M" "block_count" "t") #" /\ blr_countNat Y -> blr_room M A Y") (named (ex '(t) 'Lid)))
		(define there (str "E. t (" (word "M" "block_count" "t") #" /\ paLT X t)"))
		(def F blr_there ((M A X class) (dummy t set)) wff (str #"pNat X /\ " there))
		(theorem F blr_thereOut ((M A X class) (bound t set)) (str "blr_there M A X -> " there) '(Lsyl anr Lid))
		(define (some m y) (str "((E. s E. l blr_book " m " A " y #" s l) /\ blr_room " m " A " y ")"))
		(def F blr_ranked ((A class) (dummy m y s l set)) class (str "relationClass m y " (some "m" "y")))

		(define moves #"(blr_knownStays M N A /\ ((pNat L /\ pNat K) /\ ~ paLT K L))")
		(theorem F blr_atMove ((M N A S L K class) (x z set)) (str moves #" /\ blr_isKnown x -> blr_knownAt M A S L x z -> blr_knownAt N A S K x z")
			(named `(!! eximd r (!! eximd g (!! eximd v (anim1d (animd
				(Lsyl (blr_staysAt xSetS blm_addSet xSetS) (iand ,(on 'anl 'anl) anr))
				(anim2d (exp (iand anrl (Lsyl blk_less1 (iand (iand (iand (iand ,(on 'anl 'anl 'anr 'anl 'anr) ,(on 'anl 'anl 'anr 'anl 'anl)) anrl) anrr) ,(on 'anl 'anl 'anr 'anr)))))))))))))
		(theorem F blr_knowsMove ((M N A S L K Y class)) (str moves " -> blr_knows M A S L Y -> blr_knows N A S K Y")
			(named `(exp (!! iald x (exp (Lmpd (Lmpd anr (Lsyl (!! eal x) anlr)) (!! eximd z (anim1d (Lsyl blr_atMove (iand anll anr))))))))))
		(define moved (str "(" (word "N" "scope" "S") #" /\ " (word "N" "last_block" "K") #") /\ (~ paLT K L /\ blr_isBlock K)"))
		(theorem F blr_bookMove ((M N A Y S L K class)) (str #"(blr_book M A Y S L /\ blr_knownStays M N A) /\ (" moved ") -> blr_book N A Y S K")
			(let* ((count (on 'anl 'anl 'anl)) (s (pth count 'anr 'anl 'anl)) (l (pth count 'anr 'anr 'anl)) (k (on 'anr 'anr 'anr 'anl)) (up-to (on 'anr 'anr 'anl)))
				`(iand
					(iand ,(on 'anr 'anl) (iand (iand ,s (Lsyl blk_less1 (iand (iand (iand (iand ,k ,l) ,s) ,(pth count 'anr 'anl 'anr)) ,up-to))) ,(on 'anr 'anr 'anr)))
					(iand ,(on 'anl 'anl 'anr 'anl) (Lmpd ,(on 'anl 'anl 'anr 'anr) (Lsyl blr_knowsMove (iand ,(on 'anl 'anr) (iand (iand ,l ,k) ,up-to))))))))

		# --The set of it
		(define F (congr-lemmas F '((blr_book 5 #t) (blr_room 3 #t))))
		(theorem F blr_rankedC ((A class) (x y v w set) (bound s l set)) (str #"x = v /\ y = w -> (" (some "x" "y") " <-> " (some "v" "w") ")") (proof (by congr)))
		(theorem F blr_rankedAt ((A class) (x y set) (bound s l set)) (str "pr x y e. blr_ranked A <-> " (some "x" "y"))
			(named `(bitr3 xEdge (!! relationAt x1 y1 @ exp @ Lsyl (!! blr_rankedC s l) (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(define (ranked m y) (str "(pr " m " " y " e. blr_ranked A <-> " (some m y) ")"))
		(theorem F blr_rankedD ((A M Y class) (x y set) (bound s l set)) (str #"x = M /\ y = Y -> (" (ranked "x" "y") " <-> " (ranked "M" "Y") ")") (proof (by congr)))
		(theorem F blr_rankedIs ((A M Y class) (bound s l x y set) (hM "xSet M") (hY "xSet Y")) (ranked "M" "Y")
			`(ax_mp tru ,(wits '((x hM) (y hY)) `(mpbid (Lsyl (!! blr_rankedD s l) (iand ,(at 2 1) ,(at 2 2))) (La1i (!! blr_rankedAt s l))))))
		(theorem F blr_bookC ((M A Y S L class) (s l set)) #"s = S /\ l = L -> (blr_book M A Y s l <-> blr_book M A Y S L)" (proof (by congr)))
		(theorem F blr_bookIn ((M A Y S L class) (hM "xSet M") (hY "xSet Y")) #"blr_book M A Y S L /\ blr_room M A Y -> pr M Y e. blr_ranked A"
			(named `(!! opsUseNat s ,(on 'anl 'anl 'anr 'anl 'anl) (!! opsUseNat l (Lsyl ,(on 'anl 'anl 'anr 'anr 'anl) anl)
				(Lsyl (bi2i (!! blr_rankedIs s l x y hM hY)) (iand (Lsyl (!! iex s) (Lsyl (!! iex l) (mpbird (Lsyl blr_bookC (iand ,(snd (at 2 1)) ,(snd (at 2 2)))) (Lsyl anl ,(up 2))))) (Lsyl anr ,(up 2))))))))

		# what a program of a higher rank knows has this in it
		(def F blr_above ((Ev A class) (dummy m y set)) wff "A. m A. y (pr m y e. Ev -> pr m y e. blr_ranked A)")
		(theorem F blr_aboveAll ((Ev A class) (bound m y set)) "blr_above Ev A -> A. m A. y (pr m y e. Ev -> pr m y e. blr_ranked A)" 'Lid)
		(define (above-at m y) (str "(pr " m " " y " e. Ev -> pr " m " " y " e. blr_ranked A)"))
		(theorem F blr_aboveC ((Ev A M Y class) (m y set)) (str #"m = M /\ y = Y -> (" (above-at "m" "y") " <-> " (above-at "M" "Y") ")") (proof (by congr)))
		(theorem F pub blr_aboveAt ((Ev A M Y class) (hM "xSet M") (hY "xSet Y")) #"blr_above Ev A /\ pr M Y e. Ev -> pr M Y e. blr_ranked A"
			(named `(Lmpd anr ,(wits '((m hM) (y hY)) `(mpbid (Lsyl blr_aboveC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! eal y) (Lsyl (!! eal m) (Lsyl (!! blr_aboveAll m y) (Lsyl anl ,(up 2))))))))))

		# --What a row finds for a name
		(define F (congr-lemmas F '((blr_knownAt 6 #t))))
		(theorem F blr_singleAll ((Y class) (bound x z w set)) #"blr_single Y -> A. x A. z A. w (pr x z e. Y /\ pr x w e. Y -> z = w)" 'Lid)
		(theorem F blr_knowsAll ((M A S L Y class) (bound x z set)) #"blr_knows M A S L Y -> A. x (blr_isKnown x -> E. z (blr_knownAt M A S L x z /\ pr x z e. Y))" 'Lid)
		(define (finds x w) (str #"((blr_single Y /\ blr_knows M A S L Y) /\ (blr_isKnown " x #" /\ pr " x " " w " e. Y) -> blr_knownAt M A S L " x " " w ")"))
		(theorem F blr_findsSet ((M A S L Y class) (bound x w z set)) (finds "x" "w")
			(named `(Lmpd (Lmpd ,(on 'anr 'anl) (Lsyl (!! eal x) (Lsyl (!! blr_knowsAll x z) ,(on 'anl 'anr)))) (!! opsElim z (exp (mpbid
				,(congr 'congr_blr_knownAt same same same same same `(Lmpd (iand anrr ,(on 'anl 'anr 'anr)) (Lsyl (!! eal w) (Lsyl (!! eal z) (Lsyl (!! eal x) (Lsyl (!! blr_singleAll x z w) ,(on 'anl 'anl 'anl)))))))
				anrl))))))
		(theorem F blr_findsC ((M A S L Y X Z class) (x w set)) (str #"x = X /\ w = Z -> (" (finds "x" "w") " <-> " (finds "X" "Z") ")") (proof (by congr)))
		(theorem F blr_finds ((M A S L Y X Z class) (bound x w set) (hX "xSet X") (hZ "xSet Z")) (finds "X" "Z")
			(named `(ax_mp tru ,(wits '((x hX) (w hZ)) `(mpbid (Lsyl blr_findsC (iand ,(at 2 1) ,(at 2 2))) (La1i (!! blr_findsSet x w z)))))))
		(def F blr_found ((M A X Z class) (dummy s l set)) wff #"E. s E. l (blr_counted M A s l /\ blr_knownAt M A s l X Z)")
		(theorem F blr_foundOf ((M A X Z class) (bound s l set)) #"blr_counted M A s l /\ blr_knownAt M A s l X Z -> blr_found M A X Z" (named (ex '(s l) 'Lid)))
		(theorem F pub blr_knownFind ((M A Y X Z class) (hM "xSet M") (hY "xSet Y") (hX "xSet X") (hZ "xSet Z"))
			#"pr M Y e. blr_ranked A /\ (blr_isKnown X /\ pr X Z e. Y) -> blr_found M A X Z"
			(named `(Lmpd ,(fst '(Lsyl (bi1i (!! blr_rankedIs s l x y hM hY)) anl)) (!! opsElim s (!! opsElim l (exp (Lsyl (!! blr_foundOf s l) (iand anrl
				(Lsyl (!! blr_finds x w hX hZ) (iand anrr anlr))))))))))
		# its place
		(theorem F blr_knownIn ((A X class)) (str #"pNat A /\ (pNat X /\ paLT X " (number-text (offset "blc_names")) ") -> ~ paLT " at-x #" A /\ ~ paLT (pAdd A "
			(number-text arena) ") (pAdd " at-x " " (number-text 16) ")") (proof (by lia :cert (#false ((0 16))))))
		(theorem F blr_knownSum ((A X class)) (str #"pNat A /\ pNat X -> pAdd (pAdd A " (number-text (field "known")) ") (pAdd mz (pMul u10 X)) = " at-x) (proof (by lia)))
		(theorem F pub blr_knownPlace ((M A X class)) #"blm_area M A blc_size_arena /\ blr_isKnown X -> blm_area M (blr_knownName A X) blc_size_place /\ cgr_sum (pAdd A blf_known) (pAdd mz (pMul u10 X)) (blr_knownName A X)"
			(let* ((a (on 'anl 'anl 'anl 'anl)) (within `(Lsyl blr_knownIn (iand ,a anr)))
					(area `(Lsyl blk_part (iand anl (iand (iand (Lsyl blr_knownNat (iand ,a anrl)) ,(n 16)) ,within)))))
				`(iand ,area (iand (Lsyl blr_knownSum (iand ,a anrl)) (Lsyl blm_baseBits ,area)))))

		# --What a body leaves: the last number of a block and how many blocks there are only grow
		(def F blr_numbered ((M N A class) (dummy k l set)) wff
			(str "E. k E. l ((" (word "M" "last_block" "k") #" /\ " (word "N" "last_block" "l") #") /\ ((pNat k /\ ~ paLT l k) /\ blr_isBlock l))"))
		(def F blr_wider ((M N A class) (dummy i j set)) wff (str "E. i E. j ((" (word "M" "block_count" "i") #" /\ " (word "N" "block_count" "j") #") /\ (pNat i /\ ~ paLT j i))"))
		(def F blr_grown ((M N A class)) wff #"blr_numbered M N A /\ blr_wider M N A")
		(def F blr_later ((A class) (dummy y z m n set)) class #"relationClass y z (E. m E. n (z = pr m n /\ blr_grown m n A))")
		(define pairs #"E. m E. n (z = pr m n /\ blr_grown m n A)")
		(theorem F blr_laterC ((A class) (y z v w set) (bound m n set)) (str #"y = v /\ z = w -> (" pairs #" <-> E. m E. n (w = pr m n /\ blr_grown m n A))") (proof (by congr)))
		(theorem F blr_laterAt ((A class) (y z set) (bound m n set)) (str "pr y z e. blr_later A <-> " pairs)
			(named `(bitr3 xEdge (!! relationAt x1 y1 @ exp @ Lsyl (!! blr_laterC m n) (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(define (later y z) (str "(pr " y " " z #" e. blr_later A <-> E. m E. n (" z #" = pr m n /\ blr_grown m n A))"))
		(theorem F blr_laterD ((A Y Z class) (y z set) (bound m n set)) (str #"y = Y /\ z = Z -> (" (later "y" "z") " <-> " (later "Y" "Z") ")") (proof (by congr)))
		(theorem F blr_laterOf ((A Y Z class) (bound m n y z set) (hY "xSet Y") (hZ "xSet Z")) (later "Y" "Z")
			`(ax_mp tru ,(wits '((y hY) (z hZ)) `(mpbid (Lsyl (!! blr_laterD m n) (iand ,(at 2 1) ,(at 2 2))) (La1i (!! blr_laterAt m n))))))
		(define F (congr-lemmas F '((blr_grown 3 #t))))
		(def F local blr_laterRow ((Z A class) (dummy m n set)) wff #"E. m E. n (Z = pr m n /\ blr_grown m n A)")
		(theorem F blr_laterRowSet ((Z A class) (bound m n set)) #"Z = pr m n /\ blr_grown m n A -> blr_laterRow Z A" (named (ex '(m n) 'Lid)))
		(theorem F blr_laterRowC ((M N A class) (m n set))
			#"m = M /\ n = N -> ((pr M N = pr m n /\ blr_grown m n A -> blr_laterRow (pr M N) A) <-> (pr M N = pr M N /\ blr_grown M N A -> blr_laterRow (pr M N) A))" (proof (by congr)))
		(theorem F blr_laterRowOf ((M N A class) (bound m n set) (hM "xSet M") (hN "xSet N")) #"pr M N = pr M N /\ blr_grown M N A -> blr_laterRow (pr M N) A"
			`(ax_mp tru ,(wits '((m hM) (n hN)) `(mpbid (Lsyl blr_laterRowC (iand ,(at 2 1) ,(at 2 2))) (La1i (!! blr_laterRowSet m n))))))
		(theorem F blr_laterOut ((M N A class) (bound m n set) (hM "xSet M") (hN "xSet N")) #"E. m E. n (pr M N = pr m n /\ blr_grown m n A) -> blr_grown M N A"
			`(!! eex m (!! eex n (Lmpd (xInjD hM hN xSetS xSetS anl) (exp (mpbird ,(congr 'congr_blr_grown 'anrl 'anrr same) anlr))))))
		(theorem F blr_laterIn ((M N A class) (bound m n set) (hM "xSet M") (hN "xSet N")) #"blr_grown M N A -> E. m E. n (pr M N = pr m n /\ blr_grown m n A)"
			(named `(Lsyl Lid (Lsyl (!! blr_laterRowOf k l hM hN) (iand ,same Lid)))))
		(theorem F pub blr_laterIs ((A M N Y class) (hM "xSet M") (hN "xSet N") (hY "xSet Y")) "pr Y (pr M N) e. blr_later A <-> blr_grown M N A"
			(named `(ax_mp tru (bitrd (La1i (!! blr_laterOf m n y z hY (xSetP hM hN))) (ibid (La1i (!! blr_laterOut m n hM hN)) (La1i (!! blr_laterIn m n hM hN)))))))
		(theorem F blr_numberedSet ((M N A class) (bound k l set)) (str "(" (word "M" "last_block" "k") #" /\ " (word "N" "last_block" "l") #") /\ ((pNat k /\ ~ paLT l k) /\ blr_isBlock l) -> blr_numbered M N A")
			(named (ex '(k l) 'Lid)))
		(theorem F blr_numberedC ((M N A K L class) (k l set))
			(str #"k = K /\ l = L -> (((" (word "M" "last_block" "k") #" /\ " (word "N" "last_block" "l") #") /\ ((pNat k /\ ~ paLT l k) /\ blr_isBlock l) -> blr_numbered M N A) <-> (("
				(word "M" "last_block" "K") #" /\ " (word "N" "last_block" "L") #") /\ ((pNat K /\ ~ paLT L K) /\ blr_isBlock L) -> blr_numbered M N A))") (proof (by congr)))
		(theorem F blr_numberedIn ((M N A K L class)) (str "(" (word "M" "last_block" "K") #" /\ " (word "N" "last_block" "L") #") /\ ((pNat K /\ ~ paLT L K) /\ blr_isBlock L) -> blr_numbered M N A")
			(named `(!! opsUseNat k ,(on 'anr 'anl 'anl) (!! opsUseNat l (Lsyl ,(on 'anr 'anr 'anl) anl) (Lmpd ,(up 2) (mpbid (Lsyl blr_numberedC (iand ,(snd (at 2 1)) ,(snd (at 2 2)))) (La1i (!! blr_numberedSet k l))))))))
		(define (counts i j) (str "(" (word "M" "block_count" i) #" /\ " (word "N" "block_count" j) #") /\ (pNat " i #" /\ ~ paLT " j " " i ")"))
		(define (loaded p) `(Lsyl blm_loadBits ,p))
		(define (load-nat p) (fst (snd (loaded p))))
		(theorem F blr_widerSet ((M N A class) (bound i j set)) (str (counts "i" "j") " -> blr_wider M N A") (named (ex '(i j) 'Lid)))
		(theorem F blr_widerC ((M N A I J class) (i j set)) (str #"i = I /\ j = J -> ((" (counts "i" "j") " -> blr_wider M N A) <-> (" (counts "I" "J") " -> blr_wider M N A))") (proof (by congr)))
		(theorem F blr_widerIn ((M N A I J class)) (str (counts "I" "J") " -> blr_wider M N A")
			(named `(!! opsUseNat i ,(on 'anr 'anl) (!! opsUseNat j (Lsyl ,(load-nat (on 'anl 'anr)) anl) (Lmpd ,(up 2) (mpbid (Lsyl blr_widerC (iand ,(snd (at 2 1)) ,(snd (at 2 2)))) (La1i (!! blr_widerSet i j))))))))
		(theorem F blr_sameWord ((M Q X Y Z class)) #"(mem_raw_loadRel M Q u8 X /\ mem_raw_loadRel M Q u8 Y) /\ ~ paLT Z Y -> ~ paLT Z X"
			`(mpbird (noteqd ,(congr 'congr_paLT same '(sylc abp_loadUniq anll anlr))) anr))
		(theorem F blr_widerThen ((M N O A class)) #"blr_wider M N A /\ blr_wider N O A -> blr_wider M O A"
			(named `(Lmpd anr (Lmpd anl (!! opsElim i (!! opsElim j (exp (!! opsElim h (!! opsElim k (exp
				(Lsyl blr_widerIn (iand (iand ,(on 'anl 'anr 'anl 'anl) ,(on 'anr 'anl 'anr)) (iand ,(on 'anl 'anr 'anr 'anl)
					(Lsyl blk_less1 (iand (iand (iand (iand ,(load-nat (on 'anr 'anl 'anr)) ,(load-nat (on 'anl 'anr 'anl 'anr))) ,(on 'anl 'anr 'anr 'anl)) ,(on 'anl 'anr 'anr 'anr))
						(Lsyl blr_sameWord (iand (iand ,(on 'anl 'anr 'anl 'anr) ,(on 'anr 'anl 'anl)) ,(on 'anr 'anr 'anr))))))))))))))))))
		(theorem F blr_roomMove ((M N A Y class)) #"blr_room M A Y /\ blr_wider M N A -> blr_room N A Y"
			(named `(Lmpd anr (Lmpd (Lsyl (!! blr_roomOut t) anl) (!! opsElim t (exp (!! opsElim i (!! opsElim j (exp (Lsyl (!! blr_roomOf j) (iand ,(on 'anr 'anl 'anr) ,(on 'anl 'anr 'anr))))))))))))
		# a block that is there, by its number, which is 1 more than its name in rank 1
		(theorem F blr_loadLess ((M Q X class)) (str "mem_raw_loadRel M Q u8 X -> paLT X " (number-text (expt 2 64))) '(mpbid (La1i (ordLtCongR blm_pow64)) (Lsyl (Lsyl anr anr) blm_loadBits)))
		(theorem F blr_underNext ((B T class)) #"(pNat B /\ pNat T) /\ paLT (pAdd u1 B) T -> paLT B T" (proof (by lia :cert ((0 1)))))
		(theorem F blr_underTop ((B T class))
			(str #"(pNat B /\ pNat T) /\ (paLT (pAdd u1 B) T /\ paLT T " (number-text (expt 2 64)) ") -> paLT B " (number-text (- (expt 2 64) 1)))
			(proof (by lia :cert ((0 1) (1 1)))))
		(define named-there #"pNat B /\ blr_there M A (pAdd u1 B)")
		(theorem F blr_thereSeen ((M A B class) (bound t set)) (str named-there " -> E. t (" (word "M" "block_count" "t") #" /\ paLT B t)")
			(named `(Lmpd (Lsyl (!! blr_thereOut t) anr) (!! eximd t (exp (iand anrl (Lsyl blr_underNext (iand (iand anll ,(load-nat 'anrl)) anrr))))))))
		(theorem F blr_thereSmall ((M A B class) (bound t set)) (str named-there #" -> pNat B /\ paLT B " (number-text (- (expt 2 64) 1)))
			(named `(iand anl (Lmpd (Lsyl (!! blr_thereOut t) anr) (!! opsElim t (exp (Lsyl blr_underTop
				(iand (iand anll ,(load-nat 'anrl)) (iand anrr (Lsyl blr_loadLess anrl))))))))))
		(theorem F blr_numberedThen ((M N O A class)) #"blr_numbered M N A /\ blr_numbered N O A -> blr_numbered M O A"
			(named `(Lmpd anr (Lmpd anl (!! opsElim k (!! opsElim l (exp (!! opsElim i (!! opsElim j (exp
				(Lsyl blr_numberedIn (iand (iand ,(on 'anl 'anr 'anl 'anl) ,(on 'anr 'anl 'anr)) (iand (iand ,(on 'anl 'anr 'anr 'anl 'anl)
					(Lsyl blk_less1 (iand (iand (iand (iand ,(on 'anr 'anr 'anr 'anl) ,(on 'anl 'anr 'anr 'anr 'anl)) ,(on 'anl 'anr 'anr 'anl 'anl)) ,(on 'anl 'anr 'anr 'anl 'anr))
						(Lsyl blr_sameWord (iand (iand ,(on 'anl 'anr 'anl 'anr) ,(on 'anr 'anl 'anl)) ,(on 'anr 'anr 'anl 'anr))))))
					,(on 'anr 'anr 'anr))))))))))))))
		(theorem F pub blr_grownThen ((M N O A class)) #"blr_grown M N A /\ blr_grown N O A -> blr_grown M O A"
			'(iand (Lsyl blr_numberedThen (iand anll anrl)) (Lsyl blr_widerThen (iand anlr anrr))))

		# --What keeps it
		# as at the start of a 1st arm, but for what only grows
		(define back-text (str #"(blr_knownStays M N A /\ A. s (" (word "M" "scope" "s") " -> " (word "N" "scope" "s") "))"))
		(def F blr_restored ((M N A class) (dummy s set)) wff back-text)
		(theorem F blr_restoredAll ((M N A class) (bound s set)) (str "blr_restored M N A -> " back-text) 'Lid)
		(def F local blr_hasBook ((M A Y class) (dummy s l set)) wff "E. s E. l blr_book M A Y s l")
		(theorem F blr_hasBookOf ((M A Y class) (bound s l set)) "blr_book M A Y s l -> blr_hasBook M A Y" (named (ex '(s l) 'Lid)))
		(theorem F blr_hasBookOut ((M A Y class) (bound s l set)) "blr_hasBook M A Y -> E. s E. l blr_book M A Y s l" 'Lid)
		(theorem F blr_bookAgain ((M N A Y class) (bound s l k h set)) #"(blr_book M A Y s l /\ blr_restored M N A) /\ blr_numbered M N A -> blr_hasBook N A Y"
			(let ((back `(Lsyl (!! blr_restoredAll s) ,(in 1 'anl 'anr))))
				(named `(Lmpd anr (!! opsElim k (!! opsElim h (exp (Lsyl (!! blr_hasBookOf s h)(Lsyl blr_bookMove (iand (iand ,(in 1 'anl 'anl) ,(fst back))
					(iand (iand (Lmpd ,(in 1 'anl 'anl 'anl 'anl 'anl) (Lsyl (!! eal s) ,(snd back))) ,(on 'anr 'anl 'anr)) (iand
						(Lsyl blr_sameWord (iand (iand ,(in 1 'anl 'anl 'anl 'anl 'anr) ,(on 'anr 'anl 'anl)) ,(on 'anr 'anr 'anl 'anr))) ,(on 'anr 'anr 'anr)))))))))))))
		(theorem F pub blr_rankedAgain ((M N A Y class) (hM "xSet M") (hN "xSet N") (hY "xSet Y")) #"(pr M Y e. blr_ranked A /\ blr_restored M N A) /\ blr_grown M N A -> pr N Y e. blr_ranked A"
			(let ((was `(Lsyl (bi1i (!! blr_rankedIs s l x y hM hY)) anll)))
				(named `(Lsyl (bi2i (!! blr_rankedIs s h x y hN hY)) (iand
					(Lsyl (!! blr_hasBookOut s h) (Lmpd ,(fst was) (!! opsElim s (!! opsElim l (exp (Lsyl (!! blr_bookAgain s l k h) (iand (iand anr ,(in 1 'anl 'anr)) ,(in 1 'anr 'anl))))))))
					(Lsyl blr_roomMove (iand ,(snd was) anrr)))))))
		(define kept #"(pr N Y e. blr_ranked A /\ pr Y (pr M N) e. blr_later A)")
		(theorem F blr_countKeep ((A B C O S Sx M N Y class)) (str far #" /\ blr_room M A Y -> blr_wider M N A")
			(let ((stays (λ (p) `(Lmpd ,p (Lsyl (blm_sameLoad blm_addSet xSetS) (iand ,(in 1 'anl 'anr 'anr) (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,(in 1 'anl 'anl)) ,(n (field "block-count"))))
					,(region-far-word (in 1 'anl 'anl) "block-count" (in 1 'anl 'anr 'anl) reads))))))))
				(named `(Lmpd anr (!! opsElim t (exp (Lsyl blr_widerIn (iand (iand anrl ,(stays 'anrl)) (iand ,(load-nat 'anrl) (Lsyl ordIrrefl ,(load-nat 'anrl)))))))))))
		(theorem F blr_bookKeep ((A B C O S Sx M N Y class) (s l set) (hM "xSet M") (hN "xSet N") (hY "xSet Y")) (str "(" far #" /\ blr_room M A Y) /\ blr_book M A Y s l -> " kept)
			(let* ((order (on 'anl 'anl 'anl)) (wide '(Lsyl blr_countKeep anl)) (count (on 'anr 'anl)) (l (pth count 'anr 'anr)) (up-to `(Lsyl ordIrrefl ,(fst l)))
					(stays (λ (name p) `(Lmpd ,p (Lsyl (blm_sameLoad blm_addSet xSetS) (iand ,(on 'anl 'anl 'anr 'anr) (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,order) ,(n (field name)))) ,(region-far-word order name (on 'anl 'anl 'anr 'anl) reads)))))))
					(last (stays "last-block" (pth count 'anl 'anr))))
				`(iand
					(Lsyl (blr_bookIn hN hY) (iand (Lsyl blr_bookMove (iand (iand anr (Lsyl blr_knownKeep anll)) (iand (iand ,(stays "scope" (pth count 'anl 'anl)) ,last) (iand ,up-to ,l))))
						(Lsyl blr_roomMove (iand anlr ,wide))))
					(Lsyl (bi2i (blr_laterIs hM hN hY)) (iand (Lsyl blr_numberedIn (iand (iand ,(pth count 'anl 'anr) ,last) (iand (iand ,(fst l) ,up-to) ,l))) ,wide)))))
		(theorem F pub blr_rankedKeep ((A B C O S Sx M N Y class) (hM "xSet M") (hN "xSet N") (hY "xSet Y")) (str far " -> pr M Y e. blr_ranked A -> " kept)
			(let ((was `(Lsyl (bi1i (!! blr_rankedIs s l x y hM hY)) anr)))
				(named `(exp (Lmpd ,(fst was) (Lsyl (!! opsElim s (!! opsElim l (exp (blr_bookKeep hM hN hY)))) (iand anl ,(snd was))))))))

		# --The loop, the pushes and the rows of rank 0 keep it, where that is said of the blocks that were read
		(define lo #"blm_same (blr_walks A B C S) m n /\ blr_blocks m n A Nb -> pr m y e. Lo -> pr n y e. Lo")
		(def F blr_loStays ((A B C S Nb Lo class) (dummy m n y set)) wff (str "A. m A. n A. y (" lo ")"))
		(theorem F blr_loAll ((A B C S Nb Lo class) (bound m n y set)) (str "blr_loStays A B C S Nb Lo -> A. m A. n A. y (" lo ")") 'Lid)
		(define sink-writes '(("pos" "out-end") ("head-frame" "args") ("change" "changes-end") ("held" "order") ("head" "rows") ("places" "known") (C End)))
		(define others '(("item" "rank") ("top" "blocks") ("body" "last-block") ("open" "opens-end")))
		(theorem F blr_branchesFar ((A B C O S class)) "bls_order A B C O S -> blm_far (blm_span B C) (blr_reads A)"
			(let* ((end (λ (k) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA Lid) ,(n k))))) (b '(Lsyl bls_natB Lid))
					(one (λ (s) (let ((from (at-end (car s))) (to (at-end (cadr s))))
						`(Lsyl blm_farSpan (iand (iand (iand ,b (Lsyl bls_natC Lid)) (iand ,(end from) ,(end to)))
							(orrd (Lsyl blk_less1 (iand (iand (iand (iand ,b ,(end arena)) ,(end to))
								(Lsyl blm_addLe (iand (iand (iand (Lsyl bls_natA Lid) ,(n to)) ,(n arena)) (La1i ,(le to arena))))) ,(on 'anr 'anl 'anl))))))))))
				(foldr (λ (s r) (if r `(Lsyl blm_farBoth (iand ,(one s) ,r)) (one s))) #false reads)))
		(theorem F blr_walksFar ((A B C O S class)) "bls_order A B C O S -> blm_far (blr_walks A B C S) (blr_reads A)"
			(let ((both (λ (p q) `(Lsyl blm_farAnd (iand ,p ,q)))) (far (λ (s) (region-far 'Lid s reads))))
				(both (both (far sink-writes) (far '(("arena" B)))) (foldr (λ (s r) (both (far (list s)) r)) 'blr_branchesFar others))))
		(theorem F pub blr_rankedQuiet ((A B C O S Nb Lo class)) #"bls_order A B C O S /\ blr_loStays A B C S Nb Lo -> blr_quiet A B C S Nb (blr_ranked A) (blr_later A) Lo"
			(let ((order (on 'anl 'anl)))
				(named `(!! iald m (!! iald n (!! iald y (exp (iand
					(Lsyl (blr_rankedKeep xSetS xSetS xSetS) (iand ,order (iand (Lsyl blr_walksFar ,order) anrl)))
					(Lmpd anr (Lsyl (!! eal y) (Lsyl (!! eal n) (Lsyl (!! eal m) (Lsyl (!! blr_loAll m n y) ,(on 'anl 'anr))))))))))))))

		# --Where an item may be: one of rank 0 at each place, one of a higher rank only where there is room for all that its row pushes
		(define (placed p f) (str "(blt_isLow " f #" \/ ~ paLT (pAdd A blf_blocks) (pAdd " p " blr_deepest))"))
		(define (places p f) (str "(pr " p " " f " e. blr_places A <-> " (placed p f) ")"))
		(def F blr_places ((A class) (dummy p f set)) class (str "relationClass p f " (placed "p" "f")))
		(theorem F blr_placesC ((A class) (x y v w set)) (str #"x = v /\ y = w -> (" (placed "x" "y") " <-> " (placed "v" "w") ")") (proof (by congr)))
		(theorem F blr_placesAt ((A class) (x y set)) (places "x" "y")
			(named `(bitr3 xEdge (!! relationAt x1 y1 @ exp @ Lsyl blr_placesC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(theorem F blr_placesD ((A P Q class) (x y set)) (str #"x = P /\ y = Q -> (" (places "x" "y") " <-> " (places "P" "Q") ")") (proof (by congr)))
		(theorem F pub blr_placesIs ((A P F class) (hP "xSet P") (hF "xSet F")) (places "P" "F")
			(named `(ax_mp tru ,(wits '((x hP) (y hF)) `(mpbid (Lsyl blr_placesD (iand ,(at 2 1) ,(at 2 2))) (La1i blr_placesAt))))))
		# no op of rank 0 has a list
		(define F (let ((up-by (offset "blc_up")) (code (λ (name) (offset (str "blc_" name)))))
			(add-theorem F 'blr_highOp '((j set)) #"(j = blc_any_block \/ (j = blc_any_jump \/ (j = pAdd blc_up blc_op_jump_indirect \/ j = blc_op_new))) -> ~ paLT j blc_up"
				(let ((case-of (λ (k is) `(mpbird (noteqd ,(congr 'congr_paLT is same)) (La1i ,(le up-by k))))))
					`(eori ,(case-of (code "any-block") 'Lid) (eori ,(case-of (code "any-jump") 'Lid)
						(eori ,(case-of (+ up-by (code "op-jump-indirect")) `(mEqTrd Lid (La1i ,(bkM-add up-by (code "op-jump-indirect"))))) ,(case-of (code "op-new") 'Lid))))))))
		(theorem F blr_lowOut ((F class) (bound i r set)) #"blt_isLow F -> E. i E. r (F = pr i r /\ paLT i blc_up)" 'Lid)
		(theorem F blr_listsOut ((F class) (bound j k set))
			#"blt_lists F -> E. j E. k (F = pr j k /\ (j = blc_any_block \/ (j = blc_any_jump \/ (j = pAdd blc_up blc_op_jump_indirect \/ j = blc_op_new))))" 'Lid)
		(theorem F pub blr_lowBare ((F class)) "blt_isLow F -> ~ blt_lists F"
			(let ((same-op '(Lsyl anl (xInjD xSetS xSetS xSetS xSetS (mEqTrd (opsSym (Lsyl anl anlr)) (Lsyl anl anr))))))
				(named `(inotda (Lmpd (Lsyl (!! blr_lowOut i r) anl) (!! opsElim i (!! opsElim r (exp (Lmpd (Lsyl (!! blr_listsOut j k) anlr) (!! opsElim j (!! opsElim k (exp
					(sylc absurd (Lsyl blr_highOp (Lsyl anr anr)) (mpbid ,(congr 'congr_paLT same-op same) (Lsyl anr anlr)))))))))))))))
		(theorem F pub blr_placesLow ((A F class) (hF "xSet F")) "blt_isLow F -> blr_mayPush A (blr_places A) F"
			(named '(iand blr_lowBare (!! iald p (exp (Lsyl (bi2i (blr_placesIs xSetS hF)) (orld anl)))))))
	))
