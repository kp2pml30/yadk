# What a change S of the memory leaves as it is, by which octets it is far from: `lrc_ready` by the struct's fixed fields, the constants by their state
(define-library (frontend lisp reader proof kept)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul bkM-add)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof walk) le)
		(only (frontend sx text terms) open sym cases*)
		(only (frontend lisp reader proof arena) by-parts part-at)
		(prefix (only (backend collector proof clear) F) backend/collector/proof/clear:)
		(prefix (only (backend baseline proof samerecords) F) backend/baseline/proof/samerecords:)
		(prefix (only (frontend lisp reader proof holds) F) frontend/lisp/reader/proof/holds:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/kept"))
		(import-unit F backend/collector/proof/clear:F)
		(import-unit F backend/baseline/proof/samerecords:F)
		(import-unit F frontend/lisp/reader/proof/holds:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))

		(define F (congr-lemmas F '((blm_far 2 #t))))

		# -- Octets that are far from a change
		(define apart #"((pNat x /\ pNat y) /\ (pNat X /\ pNat Y)) /\ (~ paLT X y \/ ~ paLT x Y)")
		(theorem F lrcFarIn ((S T X Y class) (bound x y v w set) (hX "xSet X") (hY "xSet Y")) (str #"blm_far S T /\ (pr x y e. S /\ pr X Y e. T) -> " apart)
			(of-names '((v hX) (w hY)) '(imp (and (blm_far S T) (and (wcel (pr x y) S) (wcel (pr v w) T))) (and (and (and (pNat x) (pNat y)) (and (pNat v) (pNat w))) (or (not (paLT v y)) (not (paLT x w)))))
				'(!! blm_farAt1 x y v w)))
		(theorem F lrcFarAt ((S X Y class) (bound x y v w set) (hX "xSet X") (hY "xSet Y")) (str #"blm_far S (blm_span X Y) /\ pr x y e. S -> " apart)
			'(Lsyl (!! lrcFarIn x y v w hX hY) (iand anl (iand anr (La1i (blm_spanHas hX hY))))))
		(theorem F lrcFreeLia1 ((B X V class)) #"((pNat B /\ pNat V) /\ pNat X) /\ (~ paLT X V /\ ~ paLT B X) -> ~ paLT B V" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrcFreeLia2 ((B U Y class)) #"((pNat B /\ pNat U) /\ pNat Y) /\ (~ paLT U Y /\ paLT B Y) -> ~ paLT U (pAdd B u1)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lrcFarFree ((S X Y B class) (hX "xSet X") (hY "xSet Y")) #"blm_far S (blm_span X Y) /\ (pNat B /\ (~ paLT B X /\ paLT B Y)) -> blm_free B S"
			(let* ((at '(Lsyl (!! lrcFarAt x y v w hX hY) (iand (Lsyl anl anl) anr))) (b (on 'anl 'anl 'anr 'anl)) (more (λ (p) `(Lsyl ,p anl))))
				(named `(!! iald x (!! iald y (exp (Lmpd ,(snd at) (eord
					(exp (orld (Lsyl lrcFreeLia1 (iand (iand (iand ,b ,(more (pth at 'anl 'anl 'anr))) ,(more (pth at 'anl 'anr 'anl))) (iand anr ,(on 'anl 'anl 'anr 'anr 'anl))))))
					(exp (orrd (Lsyl lrcFreeLia2 (iand (iand (iand ,b ,(more (pth at 'anl 'anl 'anl))) ,(more (pth at 'anl 'anr 'anr))) (iand anr ,(on 'anl 'anl 'anr 'anr 'anr))))))))))))))

		# -- A window that is far from the change is the same, as it can be read
		(def F local lrcAtLess ((X Y class) (dummy i b set)) wff "A. i A. b (bytes_at X i b -> bytes_at Y i b)")
		(theorem F lrcAllAt ((X Y class) (c set) (bound i b set)) "lrcAtLess X Y -> (bytes_at X i c -> bytes_at Y i c)"
			(let ((is '(Lsyl edgeR (Lsyl (bi1i mSetEq) anr))))
				`(!! opsUse b (La1i (! xSetS c)) (mpbid (imeqd ,is ,is) (Lsyl (!! eal b) (Lsyl (!! eal i) anl))))))
		(theorem F lrcSliceLess ((X Y K class) (bound i b c set)) #"(bytes_seq X K /\ bytes_seq Y K) /\ lrcAtLess X Y -> X = Y"
			(mps '(!! bytes_ext i b) '(Lsyl anl anl) '(Lsyl anr anl)
				`(!! iald i (!! iald b (ibid (Lsyl (!! eal b) (Lsyl (!! eal i) anr)) (exp
					(Lmpd (Lmpd (Lsyl anl ,(mps '(!! bytes_bound i b) (on 'anl 'anl 'anr) 'anr)) (Lsyl (!! bytes_total i c) ,(on 'anl 'anl 'anl))) (!! opsElim c (exp
						(mpbid (Lsyl edgeR ,(mps '(!! bytes_unique i c b) (on 'anl 'anl 'anl 'anr) `(Lmpd anr (Lsyl (!! lrcAllAt i b) ,(on 'anl 'anl 'anr))) (on 'anl 'anr))) anr))))))))))
		(theorem F lrcInWindow ((P K i j class)) #"((pNat P /\ pNat K) /\ (pNat i /\ paLT i K)) /\ pAdd P i = j -> pNat j /\ (~ paLT j P /\ paLT j (pAdd P K))" (proof (by lia :cert (#false (((0 1)) ((0 -1) (1 1)))))))
		(theorem F lrcWordBelow ((K class) (i set)) "word_below K i -> pNat i /\\ paLT i K" '(iand (Lsyl indNatCv anl) anr))
		(theorem F lrc_sliceStays ((S M N P K class) (bound i b c j set) (hP "xSet P"))
			#"(blm_same S M N /\ blm_area M P K) /\ blm_far S (blm_span P (pAdd P K)) -> bytes_slice M P K = bytes_slice N P K"
			(let* ((same (on 'anl 'anl)) (area (on 'anl 'anr)) (nats (pth area 'anl 'anl)) (in '(Lsyl (bi1i (!! bytes_sliceAt j)) anr)) (up2 (λ (p) `(Lsyl ,p (Lsyl anl anl)))))
				`(Lsyl (!! lrcSliceLess i b c) (iand (iand ,(pth area 'anr) (Lsyl anr (Lsyl (blk_sameArea hP) anl)))
					(!! iald i (!! iald b (exp (Lsyl (bi2i (!! bytes_sliceAt j)) (iand ,(fst in) (Lmpd ,(snd in) (!! eximd j (exp (iand anrl
						,(mps '(!! blm_sameOctet j b) `(iand ,(up2 same) (Lmpd (Lsyl lrcInWindow (iand (iand ,(up2 nats) (Lsyl lrcWordBelow (Lsyl anl (Lsyl (bi1i (!! bytes_sliceAt j)) (Lsyl anr anl))))) anrl))
							(exp (iand anrl (Lsyl (lrcFarFree hP blm_addSet) (iand (Lsyl ,(on 'anr) (Lsyl anl (Lsyl anl anl))) anr)))))) 'anrr))))))))))))))
		(theorem F lrcFarPart ((S X Y V class) (hX "xSet X") (hY "xSet Y")) #"(blm_far S (blm_span X Y) /\ pNat V) /\ ~ paLT Y V -> blm_far S (blm_span X V)"
			(let* ((at `(Lsyl (!! lrcFarAt x y a b hX hY) (iand ,(on 'anl 'anl 'anl) anrl))) (ends '(Lsyl blk_spanIs anrr)) (nat-v (on 'anl 'anl 'anr)) (more (λ (p) `(Lsyl ,p anl))))
				(named `(!! iald x (!! iald y (!! iald v (!! iald w (exp (mpbird
					(aneqd (aneqd (La1i Lbiid) (aneqd (Lsyl bNatCong ,(fst ends)) (Lsyl bNatCong ,(snd ends)))) (oreqd (noteqd ,(congr 'congr_paLT (fst ends) same)) (noteqd ,(congr 'congr_paLT same (snd ends)))))
					(iand (iand ,(pth at 'anl 'anl) (iand ,(pth at 'anl 'anr 'anl) ,nat-v)) (Lmpd ,(snd at) (eord (exp (orld anr))
						(exp (orrd (Lsyl lrcFreeLia1 (iand (iand (iand ,(more (pth at 'anl 'anl 'anl)) ,(more nat-v)) ,(more (pth at 'anl 'anr 'anr))) (iand ,(on 'anl 'anl 'anr) anr)))))))))))))))))
		(define (part-of side) (named `(!! iald x (!! iald y (!! iald v (!! iald w (exp (Lsyl (!! blm_farAt1 x y v w) (iand anl (iand anrl (Lsyl ,side anrr)))))))))))
		(theorem F lrcFarLeft ((S T U class)) "blm_far S (blm_and T U) -> blm_far S T" (part-of 'blm_inLeft))
		(theorem F lrcFarRight ((S T U class)) "blm_far S (blm_and T U) -> blm_far S U" (part-of 'blm_inRight))

		# -- The fixed fields: those that `lrc_ready`, `lrc_fields`, `lrc_prims` and the text's place are about
		(define fixed-spans '(("text" "at") ("symbols" "symbol-count") ("todos" "const") ("consts" "low") ("out-end" "level") ("primitives" "classes") ("rows" "words")))
		(define (span-text s) (str "(blm_span (pAdd A blf_reader_" (mm0-name (car s)) ") (pAdd A blf_reader_" (mm0-name (cadr s)) "))"))
		(define (nested xs) (if (null? (cdr xs)) (car xs) (str "(blm_and " (car xs) " " (nested (cdr xs)) ")")))
		(def F lrc_fixed ((A class)) class (nested (map span-text fixed-spans)))
		# all but the constants: how the memory changed, for a set S of octets
		(define still #"((pNat A /\ blm_far S (lrc_fixed A)) /\ blm_same S M N)")
		(define nat-a (on 'anl 'anl 'anl)) (define far (on 'anl 'anl 'anr)) (define same-mem (on 'anl 'anr))
		# G -> load M -> load N of the field at C, where DOWN lifts these
		(define (keep-field down c set)
			`(Lsyl (blm_sameLoad blm_addSet ,set) (iand ,(down same-mem) (iand (Lsyl blr_fieldNat (iand ,(down nat-a) ,(n (part-at c))))
				,((by-parts 'far-word) `(iand ,(down nat-a) (La1i ,(bkM-nat 0))) c (down far) fixed-spans)))))
		(define (keeps old down c set) `(Lmpd ,old ,(keep-field down c set)))
		(define (now p) p)
		(define (under-1 p) `(Lsyl ,p anl))
		(theorem F lrc_endsStays ((S M N A Q Z class) (hZ "xSet Z")) (str still #" /\ lrc_ends M A Q Z -> lrc_ends N A Q Z") `(iand ,(keeps '(Lsyl anl anr) now "out-end" 'hZ) (Lsyl anr anr)))
		(theorem F lrc_fieldsStays ((S M N A Q class)) (str still #" /\ lrc_fields M A Q -> lrc_fields N A Q")
			(let ((f (λ (c . steps) (keeps (apply on (cons 'anr steps)) now c 'blm_addSet))))
				`(iand ,(f "symbols" 'anl) (iand (iand ,(f "todos" 'anr 'anl 'anl) ,(f "todo-end" 'anr 'anl 'anr)) (iand ,(f "consts" 'anr 'anr 'anl) ,(f "const-end" 'anr 'anr 'anr))))))

		# -- The Ith word of a table from V to W
		(theorem F lrcCellLia ((A I V W C class))
			#"((pNat A /\ pNat I) /\ ((pNat V /\ pNat W) /\ pNat C)) /\ (paLT I C /\ pAdd V (pMul u8 C) = W) -> ((pNat (pAdd (pAdd A V) (pMul u8 I)) /\ pNat (pAdd (pAdd (pAdd A V) (pMul u8 I)) u8)) /\ (pNat (pAdd A V) /\ pNat (pAdd A W))) /\ (~ paLT (pAdd (pAdd A V) (pMul u8 I)) (pAdd A V) /\ ~ paLT (pAdd A W) (pAdd (pAdd (pAdd A V) (pMul u8 I)) u8))"
			(proof (by lia :cert (#false (#false ((0 1) (1 8)))))))
		(define (index-of s xs) (if (equal? s (car xs)) 0 (+ 1 (index-of s (cdr xs)))))
		(define (pick s xs p) (let loop ((i (index-of s xs)) (l (length xs))) (if (= i 0) (if (= l 1) p `(Lsyl blm_underLeft ,p)) `(Lsyl blm_underRight ,(loop (- i 1) (- l 1))))))
		(define (keep-cell down table count nat-i below set)
			(let* ((v (part-at (car table))) (w (part-at (cadr table)))
					(lia `(Lsyl lrcCellLia (iand (iand (iand ,(down nat-a) ,nat-i) (La1i (iani (iani ,(bkM-nat v) ,(bkM-nat w)) ,(bkM-nat count))))
						(iand ,below (La1i (Teqtr (Taddeq2 ,(bkM-mul 8 count)) ,(bkM-add v (* 8 count)))))))))
				`(Lsyl (blm_sameLoad blm_addSet ,set) (iand ,(down same-mem) (iand ,(pth lia 'anl 'anl 'anl)
					(Lsyl blm_farClear (iand ,(down far) (iand ,(pth lia 'anl 'anl 'anl) ,(pick table fixed-spans `(Lsyl blm_underEnds ,lia))))))))))
		(theorem F lrc_primsStays ((S M N A G class)) (str still #" /\ lrc_prims M A G -> lrc_prims N A G")
			(named `(!! iald i (exp (Lmpd (Lmpd anr (Lsyl (!! eal i) (Lsyl anr anl))) (!! eximd x (exp (iand
				(Lmpd (Lsyl anl anr) ,(keep-cell (λ (p) (under-1 (under-1 p))) '("primitives" "classes") 26 (on 'anl 'anr 'anl) (on 'anl 'anr 'anr) V)) (Lsyl anr anr)))))))))
		(theorem F lrc_rowsStays ((S M N L A class)) (str still #" /\ lrc_rows M L A -> lrc_rows N L A")
			(let loop ((i 0) (p 'anr))
				(let ((one (λ (p) `(Lmpd ,p ,(keep-cell now '("rows" "words") 15 (n i) `(La1i ,(bkM-lt i 15)) 'blm_wordSet)))))
					(if (= i 14) (one p) `(iand ,(one (fst p)) ,(loop (+ i 1) (snd p)))))))
		(theorem F lrc_roomStays ((S M N A Z class) (hA "xSet A")) #"blm_same S M N /\ lrc_room M A Z -> lrc_room N A Z"
			(named '(Lmpd anr (!! eximd k (exp (iand anrl (Lsyl (blk_sameArea hA) (iand (Lsyl anl anl) anrr))))))))
		(theorem F lrcReadyStays ((S P L M N A Q K class) (hA "xSet A")) (str still #" /\ lrc_ready P L M A Q K -> lrc_ready P L N A Q K")
			(named `(iand (iand ,(on 'anr 'anl 'anl) (Lsyl lrc_rowsStays (iand anl ,(on 'anr 'anl 'anr)))) (Lmpd ,(on 'anr 'anr) (!! eximd z (exp
				(iand (Lsyl (lrc_endsStays xSetS) (iand ,(on 'anl 'anl) anrl)) (Lsyl (lrc_roomStays hA) (iand ,(under-1 same-mem) anrr)))))))))

		# -- The octets of the symbols
		(theorem F lrc_inSymbolsOf ((A Q K E class) (x y set) (bound w set))
			#"pr x y e. lrc_inSymbols A Q K E -> E. w (lrc_isSymbol A Q w /\ (x = pAdd (lrc_symbol A Q w) K /\ y = pAdd (lrc_symbol A Q w) E))"
			(named '(Lsyl (!! eex a (!! eex b (imp (!! eximd w (exp (iand anrl (iand (mEqTrd (opsSym (Lsyl anl anl)) (Lsyl anl (Lsyl anr anr)))
				(mEqTrd (opsSym (Lsyl anr anl)) (Lsyl anr (Lsyl anr anr)))))))))) (!! xRelE a b xSetS xSetS))))
		(theorem F lrc_inSymbolsAt ((A Q K E class) (bound w set)) "lrc_isSymbol A Q w -> pr (pAdd (lrc_symbol A Q w) K) (pAdd (lrc_symbol A Q w) E) e. lrc_inSymbols A Q K E"
			(named '(Lsyl (!! xRelI a b blm_addSet blm_addSet) (!! xPut a blm_addSet (!! xPut b blm_addSet (iand (iand anlr anr) (Lsyl (!! iex w) (iand (Lsyl anl anl) (iand anlr anr)))))))))
		(theorem F lrcSlotLia ((B W class)) #"pNat B /\ pNat W -> ((pNat (pAdd (pAdd B (pMul u20 W)) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) /\ pNat (pAdd (pAdd (pAdd B (pMul u20 W)) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u8)) /\ (pNat (pAdd (pAdd B (pMul u20 W)) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) /\ pNat (pAdd (pAdd B (pMul u20 W)) u20))) /\ (~ paLT (pAdd (pAdd B (pMul u20 W)) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) (pAdd (pAdd B (pMul u20 W)) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) /\ ~ paLT (pAdd (pAdd B (pMul u20 W)) u20) (pAdd (pAdd (pAdd B (pMul u20 W)) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u8))"
			(proof (by lia)))
		(theorem F lrc_slotUnder ((A Q class) (bound w set))
			#"(pNat A /\ pNat Q) /\ lrc_isSymbol A Q w -> pNat (pAdd (lrc_symbol A Q w) blf_symbol_slot) /\ blm_under (pAdd (lrc_symbol A Q w) blf_symbol_slot) (pAdd (pAdd (lrc_symbol A Q w) blf_symbol_slot) u8) (lrc_inSymbols A Q blf_symbol_slot blc_size_symbol)"
			(let ((lia '(Lsyl lrcSlotLia (iand (Lsyl lrc_nat_symbols anl) anrl)))) `(iand ,(pth lia 'anl 'anl 'anl) (Lsyl blm_underAt (iand (Lsyl (!! lrc_inSymbolsAt w) anr) ,lia)))))
		(theorem F lrc_knownStays ((S M N A Q Y G class))
			#"(((pNat A /\ pNat Q) /\ blm_far S (lrc_inSymbols A Q blf_symbol_slot blc_size_symbol)) /\ blm_same S M N) /\ lrc_known M A Q Y G -> lrc_known N A Q Y G"
			(let ((under `(Lsyl (!! lrc_slotUnder w) (iand ,(on 'anl 'anl 'anl 'anl 'anl) anr))) (old '(Lmpd anr (Lsyl (!! eal w) (Lsyl (!! eal v) (Lsyl anr anl))))))
				(named `(!! iald v (!! iald w (exp (iand ,(fst old) (Lsyl (imp (!! eximd x (exp (iand
					(Lmpd (Lsyl anl anr) (Lsyl (Lsyl (blm_sameLoad blm_addSet ,V) (iand ,(on 'anl 'anl 'anl 'anr) (iand ,(fst under) (Lsyl blm_farClear (iand ,(on 'anl 'anl 'anl 'anl 'anr) ,under))))) anl))
					(Lsyl anr anr))))) (iand (iand Lid ,(fst old)) ,(snd old))))))))))

		# -- The text, which lies apart from the arena, in which the change is
		(def F lrc_inside ((S M A Q class) (dummy z set)) wff "A. z (lrc_ends M A Q z -> blm_less S (blm_span A z))")
		(define text-nats #"(((pNat A /\ pNat Q) /\ (pNat x /\ pNat z)) /\ ((pNat i /\ paLT i Q) /\ b = pAdd x i))")
		(theorem F lrcTextNat ((A Q x z b i class)) (str text-nats " -> pNat b") (proof (by lia)))
		(theorem F lrcTextBelow ((A Q x z b i class)) (str text-nats #" /\ ~ paLT A (pAdd x Q) -> ~ paLT A (pAdd b u1)") (proof (by lia :cert ((0 1) (2 1) (1 1)))))
		(theorem F lrcTextAbove ((A Q x z b i class)) (str text-nats #" /\ ~ paLT x z -> ~ paLT b z") (proof (by lia :cert ((2 1) (0 -1)))))
		(theorem F lrcTextLia ((A Q x z b i class)) (str text-nats #" /\ (~ paLT A (pAdd x Q) \/ ~ paLT x z) -> pNat b /\ (~ paLT b z \/ ~ paLT A (pAdd b u1))")
			'(iand (Lsyl lrcTextNat anl) (imp (eord (exp (orrd lrcTextBelow)) (exp (orld lrcTextAbove))))))
		(theorem F lrc_textStays ((S M N A Q T class) (hA "xSet A")) (str "((" still #" /\ pNat Q) /\ lrc_inside S M A Q) /\ lrc_text M A Q T -> lrc_text N A Q T")
			(let* ((base '(Lsyl anl (Lsyl anl anl))) (ends (on 'anr 'anl 'anr)) (less `(Lmpd ,ends (Lsyl (!! eal z) (Lsyl anr (Lsyl anl anl)))))
					(old '(Lmpd anr (Lsyl (!! eal c) (Lsyl (!! eal b) (Lsyl (!! eal i) (Lsyl anr (Lsyl anr (Lsyl anr anl)))))))))
				(named `(Lmpd anr (!! eximd x (!! eximd z (exp (iand
					(iand (iand ,(keeps (on 'anr 'anl 'anl 'anl) (λ (p) `(Lsyl ,p ,base)) "text" V) (Lsyl (blk_sameArea ,V) (iand (Lsyl (Lsyl anr anl) ,base) ,(on 'anr 'anl 'anl 'anr)))) (Lsyl (lrc_endsStays xSetS) (iand (Lsyl anl ,base) ,ends)))
					(iand ,(on 'anr 'anr 'anl) (!! iald i (!! iald b (!! iald c (exp (iand ,(fst old) (Lmpd ,(snd old) ,(let ((lia `(Lsyl lrcTextLia (iand
							(iand (iand (iand (Lsyl ,(on 'anl 'anl 'anl 'anl 'anl 'anl) anl) (Lsyl (Lsyl anr ,base) anl)) (iand (Lsyl ,(on 'anr 'anl 'anl 'anr 'anl 'anl 'anl) anl) (Lsyl ,(pth ends 'anr 'anl) anl))) (iand ,(fst old) anrr)) (Lsyl ,(on 'anr 'anr 'anl) anl)))))
						`(Lsyl (!! blm_sameOctet b c) (iand (Lsyl (Lsyl (Lsyl anr anl) ,base) anl) (iand ,(fst lia) (Lsyl blm_freeLess (iand (iand ,(fst lia) (Lsyl blk_free ,(snd lia))) (Lsyl ,less anl))))))))))))))))))))))

		# -- The records of the constants, as they can be read
		(theorem F lrcPlaceSame ((p i class)) #"pNat p /\ i = mz -> p = pAdd p i" (proof (by lia :cert ((0 -1)))))
		(define run-same (λ (n p t s a r i)
			(str "((pNat " p #" /\ pNat d) /\ ((" i " = mz /\\ " a " = pAdd " p " d) /\\ bytes_slice M " p " d = bytes_slice N " p #" d)) /\ lrc_run M Y G " n " (blv_at " p " " t ") " s " (blv_at " a " " r ") -> lrc_run N Y G "
				n " (blv_at " p " " t ") " s " (blv_at " a " " r ")")))
		(theorem F lrcRunSame ((M N Y G class) (d n p t s a r i set)) (run-same "n" "p" "t" "s" "a" "r" "i")
			(let* ((p (on 'anl 'anl 'anl)) (d (on 'anl 'anl 'anr)) (i (on 'anl 'anr 'anl 'anl)) (a (on 'anl 'anr 'anl 'anr)) (place `(Lsyl lrcPlaceSame (iand ,p ,i))))
				`(Lsyl lrc_runTo (iand (iand (iand (iand (iand ,p (iand ,p ,d)) ,(on 'anl 'anr 'anr)) (iand (mpbird (Lsyl bNatCong ,i) ,(n 0)) (iand ,place ,place)))
					(iand (iand ,d (iand ,a ,a)) (Lsyl ordIrrefl ,d))) anr))))
		(define F (congr-lemmas F '((lrc_run 7 #t))))
		(theorem F lrcRunStays ((M N Y G S J U P class) (d set) (bound n p a r t s i set) (hS "xSet S") (hJ "xSet J") (hU "xSet U") (hP "xSet P")) (run-same "S" "P" "mz" "mz" "U" "J" "mz")
			(of-names `((n hS) (p hP) (a hU) (r hJ) (t ,(num 0)) (s ,(num 0)) (i ,(num 0)))
				'(imp (and (and (and (pNat p) (pNat d)) (and (and (= i (mz)) (= a (pAdd p d))) (= (bytes_slice M p d) (bytes_slice N p d)))) (lrc_run M Y G n (blv_at p t) s (blv_at a r)))
					(lrc_run N Y G n (blv_at p t) s (blv_at a r))) 'lrcRunSame))
		(theorem F lrcAreaLia ((A k z O U C d class))
			#"(((pNat A /\ pNat k) /\ (pNat C /\ pNat d)) /\ (pNat z /\ (pNat O /\ pNat U))) /\ (((pAdd A k = z /\ pAdd C d = U) /\ (~ paLT z O /\ ~ paLT O U)) /\ ~ paLT C (pAdd A mz)) -> ~ paLT C A /\ ~ paLT (pAdd A k) (pAdd C d)"
			(proof (by lia :cert (((4 1)) ((1 1) (3 1) (2 1) (0 -1))))))
		(def F local lrcHasEnd ((M A Q class) (dummy z set)) wff #"E. z (lrc_ends M A Q z /\ lrc_room M A z)")
		(define room-text "lrcHasEnd M A Q")
		(theorem F lrc_constsArea ((M A Q U class) (d set))
			(str #"((pNat A /\ pNat Q) /\ " room-text #") /\ (((pNat d /\ pNat U) /\ pAdd (lrc_consts_at A Q) d = U) /\ ~ paLT (lrc_out A Q) U) -> blm_area M (lrc_consts_at A Q) d")
			(let* ((g (λ (p) `(Lsyl ,p (Lsyl anl anl)))) (base (g (on 'anl 'anl))) (d (g (on 'anr 'anl 'anl 'anl))) (area '(Lsyl anr anr)) (ends (on 'anl 'anr 'anl)) (start `(Lsyl lrc_nat_consts_at ,base)))
				(named (open (on 'anl 'anr) (list '(z) (open (on 'anr 'anr) (list '(k)
					`(Lsyl blk_part (iand ,area (iand (iand ,start ,d) (Lsyl lrcAreaLia (iand
						(iand (iand ,(pth area 'anl 'anl) (iand ,start ,d)) (iand ,(pth ends 'anr 'anl) (iand (Lsyl lrc_nat_out ,base) ,(g (on 'anr 'anl 'anl 'anr)))))
						(iand (iand (iand (Lsyl anl anr) ,(g (on 'anr 'anl 'anr))) (iand ,(pth ends 'anr 'anr) ,(g (on 'anr 'anr)))) ,((by-parts 'order) base 0 'consts_at))))))))))))))

		# -- The state of the constants
		(def F lrc_state ((A Q class)) class
			(str "blm_and (lrc_fixed A) (blm_and (blm_span (pAdd A blf_reader_const) (pAdd A blf_reader_consts)) (blm_and (blm_span (pAdd A blf_reader_slots) (pAdd A blf_reader_blocks)) "
				"(blm_and (blm_span (lrc_consts_at A Q) (lrc_out A Q)) (lrc_inSymbols A Q blf_symbol_slot blc_size_symbol))))"))
		(def F lrc_still ((W M N A Q class)) wff #"blm_same W M N /\ (blm_far W (lrc_state A Q) /\ lrc_inside W M A Q)")
		(define given (str #"(((pNat A /\ pNat Q) /\ " room-text #") /\ lrc_still W M N A Q)"))
		# the same without the slots of the symbols
		(def F lrc_held ((A Q class)) class
			(str "blm_and (lrc_fixed A) (blm_and (blm_span (pAdd A blf_reader_const) (pAdd A blf_reader_consts)) (blm_and (blm_span (pAdd A blf_reader_slots) (pAdd A blf_reader_blocks)) "
				"(blm_span (lrc_consts_at A Q) (lrc_out A Q))))"))
		(define given-held (str #"(((pNat A /\ pNat Q) /\ " room-text #") /\ (blm_same W M N /\ (blm_far W (lrc_held A Q) /\ lrc_inside W M A Q)))"))
		(theorem F lrc_runStays ((W M N A Q Y G S J U class) (bound d set) (hS "xSet S") (hJ "xSet J") (hU "xSet U"))
			(str #"(((pNat A /\ pNat Q) /\ " room-text #") /\ (blm_same W M N /\ blm_far W (blm_span (lrc_consts_at A Q) U))) /\ lrc_filled M A Q Y G S J U -> lrc_run N (lrc_names Y) G S (blv_at (lrc_consts_at A Q) mz) mz (blv_at U J)")
			(let* ((base (on 'anl 'anl 'anl)) (u (on 'anr 'anl 'anr 'anl 'anl)) (from (on 'anr 'anl 'anr 'anl 'anr)) (to (on 'anr 'anl 'anr 'anr))
					(d '(Lsyl indNatCv anrl)) (sum `(Lsyl (iand (iand (iand ,d (Lsyl ,u anl)) anrr) (Lsyl ,to anl)) Lid)) (start `(Lsyl lrc_nat_consts_at (Lsyl ,base anl))))
				(named `(Lmpd ,(mps '(!! cgc_left d) `(iand (Lsyl lrc_nat_consts_at ,base) ,u) from) (!! opsElim d (exp
					(Lsyl (!! lrcRunStays n p a r t s i hS hJ hU blm_addSet) (iand (iand (iand ,start ,d) (iand (iand (La1i mEqId) (opsSym anrr))
						(Lsyl (!! lrc_sliceStays i1 b1 c1 j1 blm_addSet) (iand (iand (Lsyl ,(on 'anl 'anr 'anl) anl) (Lsyl lrc_constsArea (iand (Lsyl ,(on 'anl 'anl) anl) ,sum)))
							(mpbird ,(congr 'congr_blm_far same (congr 'congr_blm_span same 'anrr)) (Lsyl ,(on 'anl 'anr 'anr) anl))))))
						(Lsyl ,(on 'anr 'anr 'anr 'anr) anl)))))))))
		(theorem F lrc_filledStays ((W M N A Q Y G S J U class) (bound d set) (hS "xSet S") (hJ "xSet J") (hU "xSet U")) (str given-held #" /\ lrc_filled M A Q Y G S J U -> lrc_filled N A Q Y G S J U")
			(let* ((base (on 'anl 'anl 'anl)) (nat-a (on 'anl 'anl 'anl 'anl)) (same-mem (on 'anl 'anr 'anl)) (far (on 'anl 'anr 'anr 'anl)) (rest `(Lsyl lrcFarRight ,far)) (rest2 `(Lsyl lrcFarRight ,rest))
					(window `(Lsyl lrcFarRight ,rest2)) (u (on 'anr 'anl 'anr 'anl 'anl)) (to (on 'anr 'anl 'anr 'anr))
					(field (λ (old c end far set) `(Lmpd ,old (Lsyl (blm_sameLoad blm_addSet ,set) (iand ,same-mem (iand (Lsyl blr_fieldNat (iand ,nat-a ,(n (part-at c)))) ,((by-parts 'far-word) base c far (list (list c end))))))))))
				(named `(iand (iand (iand ,(field (on 'anr 'anl 'anl 'anl) "const" "consts" `(Lsyl lrcFarLeft ,rest) 'hU) ,(field (on 'anr 'anl 'anl 'anr) "slots" "blocks" `(Lsyl lrcFarLeft ,rest2) 'hS)) ,(on 'anr 'anl 'anr))
					(iand ,(on 'anr 'anr 'anl) (iand ,(on 'anr 'anr 'anr 'anl)
						(Lsyl (!! lrc_runStays d hS hJ hU) (iand (iand ,(on 'anl 'anl) (iand ,same-mem (Lsyl (lrcFarPart blm_addSet blm_addSet) (iand (iand ,window ,u) ,to)))) anr))))))))

		(define still-of `(iand (iand (Lsyl anl ,(on 'anl 'anl 'anl)) (Lsyl lrcFarLeft ,(on 'anl 'anr 'anr 'anl))) ,(on 'anl 'anr 'anl)))
		(theorem F lrcHasHeld ((W M N A Q Y T G S J class) (hA "xSet A") (hS "xSet S") (hJ "xSet J"))
			(str given-held #" /\ (lrc_has M A Q Y T G S J /\ lrc_known N A Q Y G) -> lrc_has N A Q Y T G S J")
			(let ((has (λ steps (apply on (cons 'anr (cons 'anl steps))))))
				(named `(iand
					(iand (iand (Lsyl lrc_fieldsStays (iand ,still-of ,(has 'anl 'anl 'anl)))
						(Lsyl (lrc_textStays hA) (iand (iand (iand ,still-of ,(on 'anl 'anl 'anl 'anr)) ,(on 'anl 'anr 'anr 'anr)) ,(has 'anl 'anl 'anr)))) ,(has 'anl 'anr))
					(iand (iand ,(on 'anr 'anr) (Lsyl lrc_primsStays (iand ,still-of ,(has 'anr 'anl 'anr))))
						(Lsyl (imp (!! eximd u (exp (Lsyl (!! lrc_filledStays d hS hJ xSetS) Lid)))) (iand anl ,(has 'anr 'anr))))))))
		(theorem F lrcHasStays ((W M N A Q Y T G S J class) (hA "xSet A") (hS "xSet S") (hJ "xSet J")) (str given #" /\ lrc_has M A Q Y T G S J -> lrc_has N A Q Y T G S J")
			(let* ((far (on 'anl 'anr 'anr 'anl)) (rest (λ (i) (let loop ((i i)) (if (= i 0) far `(Lsyl lrcFarRight ,(loop (- i 1))))))) (part (λ (i) `(Lsyl lrcFarLeft ,(rest i)))))
				(named `(Lsyl (lrcHasHeld hA hS hJ) (iand
					(iand ,(on 'anl 'anl) (iand ,(on 'anl 'anr 'anl) (iand (Lsyl blm_farBoth (iand ,(part 0) (Lsyl blm_farBoth (iand ,(part 1) (Lsyl blm_farBoth (iand ,(part 2) ,(part 3))))))) ,(on 'anl 'anr 'anr 'anr))))
					(iand anr (Lsyl lrc_knownStays (iand (iand (iand ,(on 'anl 'anl 'anl) ,(rest 4)) ,(on 'anl 'anr 'anl)) ,(on 'anr 'anr 'anl 'anl)))))))))

		# -- As others use it
		(theorem F lrc_readyNats ((P L M A Q K class)) "lrc_ready P L M A Q K -> pNat A /\\ pNat Q"
			(named `(iand ,(open (on 'anr) (list '(z) (open (on 'anr 'anr) (list '(k) '(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anr anr)))))))) ,(on 'anl 'anl 'anr 'anl))))
		(theorem F lrc_readyShort ((P L M A Q K class)) "lrc_ready P L M A Q K -> paLT Q blc_most_text" (named (on 'anl 'anl 'anr 'anr)))
		(theorem F pub lrc_readyStays ((W P L M N A Q K class) (hA "xSet A")) #"lrc_ready P L M A Q K /\ (blm_same W M N /\ blm_far W (lrc_fixed A)) -> lrc_ready P L N A Q K"
			'(Lsyl (lrcReadyStays hA) (iand (iand (iand (Lsyl anl (Lsyl lrc_readyNats anl)) anrr) anrl) anl)))
		(theorem F pub lrc_hasStays ((W P L M N A Q K Y T G S J class) (hA "xSet A") (hS "xSet S") (hJ "xSet J"))
			#"(lrc_ready P L M A Q K /\ lrc_still W M N A Q) /\ lrc_has M A Q Y T G S J -> lrc_has N A Q Y T G S J"
			`(Lsyl (lrcHasStays hA hS hJ) (iand (iand (iand (Lsyl lrc_readyNats ,(on 'anl 'anl)) ,(on 'anl 'anl 'anr)) ,(on 'anl 'anr)) anr)))
		(theorem F lrc_hasHeld ((W P L M N A Q K Y T G S J class) (hA "xSet A") (hS "xSet S") (hJ "xSet J"))
			#"(lrc_ready P L M A Q K /\ (blm_same W M N /\ (blm_far W (lrc_held A Q) /\ lrc_inside W M A Q))) /\ (lrc_has M A Q Y T G S J /\ lrc_known N A Q Y G) -> lrc_has N A Q Y T G S J"
			`(Lsyl (lrcHasHeld hA hS hJ) (iand (iand (iand (Lsyl lrc_readyNats ,(on 'anl 'anl)) ,(on 'anl 'anl 'anr)) ,(on 'anl 'anr)) anr)))
		(theorem F pub lrc_constsStays ((W P L M N A Q K Y T G S J class) (hA "xSet A") (hS "xSet S") (hJ "xSet J"))
			#"(lrc_ready P L M A Q K /\ lrc_still W M N A Q) /\ lrc_consts M A Q Y T G S J -> lrc_consts N A Q Y T G S J"
			`(iand (Lsyl (lrc_hasStays hA hS hJ) (iand anl anrl)) anrr))
))
