# The blocks of a valid program of the Lisp's dialect, in the order of the records, get the entries of all that they split off
(define-library (backend baseline proof blockbooks)
	(import (owl toplevel)
		(core file)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs open)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof common) offset)
		(prefix (only (backend baseline proof codebooks) F) backend/baseline/proof/codebooks:)
		(prefix (only (backend baseline proof typekinds) F) backend/baseline/proof/typekinds:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/blockbooks"))
		(import-unit F backend/baseline/proof/codebooks:F)
		(import-unit F backend/baseline/proof/typekinds:F)
		(define (str . parts) (flat (apply string-append parts)))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define V 'xSetS)
		(define (eals xs p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p xs))
		(define (ialds xs p) (foldr (λ (x p) `(!! iald ,x ,p)) p xs))
		(define (keeps-to d p) `(Lmpd ,p (Lsyl (!! eal f) ,d)))

		# --Each block of W has its entry
		(define (words n) (str "(blp_anyWords (ms (ms " n ")))"))
		(define lambda-first (str "A. k (pr b (pr blv_lambdaTypes k) e. W -> blp_entry E a u2 " (words "u2") ")"))
		(define frame-first (str #"A. m A. k ((pNat m /\ ~ paLT m (Tb1 u1)) /\ pr b (pr (blv_frameTypes m) k) e. W -> blp_entry E a m " (words "m") ")"))
		(define first-text (str "A. b A. a (pr b a e. C -> " lambda-first #" /\ " frame-first ")"))
		(def F pub blp_firstBooks ((W C E class) (dummy b a k m set)) wff first-text)
		(theorem F blp_firstOf ((W C E class) (bound b a k m set)) (str #"blp_firstBooks W C E /\ pr b a e. C -> " lambda-first #" /\ " frame-first)
			(named `(Lmpd anr ,(eals '(b a) 'anl))))
		(theorem F blp_firstLambda ((W C E class) (bound b a k m set)) (str #"(blp_firstBooks W C E /\ pr b a e. C) /\ pr b (pr blv_lambdaTypes k) e. W -> blp_entry E a u2 " (words "u2"))
			(named `(Lmpd anr ,(eals '(k) `(Lsyl anl (Lsyl (!! blp_firstOf b a k m) anl))))))
		(theorem F blp_firstFrame ((W C E class) (bound b a k m set)) (str #"(blp_firstBooks W C E /\ pr b a e. C) /\ ((pNat m /\ ~ paLT m (Tb1 u1)) /\ pr b (pr (blv_frameTypes m) k) e. W) -> blp_entry E a m " (words "m"))
			(named `(Lmpd anr ,(eals '(m k) `(Lsyl anr (Lsyl (!! blp_firstOf b a k m) anl))))))
		(theorem F blp_keepsAny ((E G N class) (a set)) (str #"(blp_keeps E G /\ xSet N) /\ blp_entry E a N " (words "N") " -> blp_entry G a N " (words "N"))
			`(Lsyl blp_keepsEntry (iand (iand anll (iand (La1i ,V) (iand anlr (La1i blp_anyWordsSet)))) anr)))
		(theorem F pub blp_firstKeeps ((W C E G class)) #"blp_firstBooks W C E /\ blp_keeps E G -> blp_firstBooks W C G"
			(named (ialds '(b a) `(exp (iand
				(!! iald k (exp (Lsyl blp_keepsAny (iand (iand ,(from 2 'anr) (La1i ,(num 2))) (Lsyl (!! blp_firstLambda b a k m) (iand (iand ,(from 2 'anl) ,(from 1 'anr)) anr))))))
				,(ialds '(m k) `(exp (Lsyl blp_keepsAny (iand (iand ,(from 2 'anr) (La1i ,V)) (Lsyl (!! blp_firstFrame b a k m) (iand (iand ,(from 2 'anl) ,(from 1 'anr)) anr)))))))))))

		# --The body of a block with N names
		(define (booked h c text) (str #"((pNat " c #" /\ blp_entries " h " " c #") /\ blp_keeps e " h #") /\ A. f (blp_keeps " h " f -> " text ")"))
		(theorem F blp_wordsRowC ((E A B C D class)) #"A = C /\ B = D -> (blp_anyWordAt E A B <-> blp_anyWordAt E C D)" (proof (by congr)))
		(theorem F blp_wordsIn ((E class) (j w set)) "pr j w e. blp_anyWords E <-> blp_anyWordAt E j w"
			(named `(bitr3 xEdge (!! relationAt i1 y1 (exp (Lsyl blp_wordsRowC (iand ,(eqs 'anl) ,(eqs 'anr))))))))
		(theorem F blp_wordsHave ((N J class) (bound j w set)) #"pNat J /\ paLT J N -> pr J blc_any_type e. blp_anyWords N"
			(named `(!! opsUse j (Lsyl abl_natSet anl) (!! opsUse w (La1i ,(num (offset "blc_any-type"))) (mpbid (Lsyl blp_typePairC (iand (iand anlr anr) ,same))
				(Lsyl (bi2i blp_wordsIn) (iand (iand (mpbird (Lsyl bNatCong anlr) ,(from 2 'anl)) (mpbird (Lsyl word_ltCongL anlr) ,(from 2 'anr))) anr)))))))
		(theorem F blp_twoBelow ((N class)) #"pNat N -> paLT mz (ms (ms N)) /\ paLT u1 (ms (ms N))" (proof (by lia)))
		(theorem F pub blp_hasAnyWords ((N class)) (str "pNat N -> blp_hasAny " (words "N"))
			(named `(iand (Lsyl (!! blp_wordsHave j w) (iand (La1i pZeroNat) (Lsyl anl blp_twoBelow))) (Lsyl (!! blp_wordsHave j w) (iand (La1i ,(bkM-nat 1)) (Lsyl anr blp_twoBelow))))))
		(theorem F blp_blockBody ((O C L W N class) (w k v set) (bound a e h c f g x set))
			(str #"((E. g blv_fine W N g k /\ (pNat N /\ ~ paLT blv_mostNames N)) /\ (pNat a /\ blp_entries e a)) /\ blv_code O C L w N k v -> "
				"E. h E. c (" (booked "h" "c" (str "blp_bodySplits O C L f w N k v " (words "N") " a c")) ")")
			(named `(Lmpd ,(on 'anl 'anl 'anl) (!! opsElim g (exp (!! opsUse x (La1i blp_anyWordsSet)
				(Lmpd (Lsyl (!! blp_codeBooks g x a e h c f) (iand ,(from 2 'anr) (iand (iand ,(from 2 'anl 'anr) (iand anlr ,(from 2 'anl 'anl 'anr)))
						(mpbird (Lsyl blp_anyIn anr) (Lsyl blp_hasAnyWords ,(from 2 'anl 'anl 'anr 'anl))))))
					(!! eximd h (!! eximd c (anim2d (!! alimd f (imim2d (exp (mpbid (Lsyl blp_bodyTypesC anlr) anr))))))))))))))

		# --A lambda or a frame
		(define lambda-row #"(pr b (pr blv_lambdaTypes k) e. W /\ blv_record O u (blv_put (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u2))))) mz mz n mz mz mz) mz w)")
		(define (frame-row m) (str "(pr b (pr (blv_frameTypes " m #") k) e. W /\ (blv_record O u (blv_put (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 u2))))) mz mz n mz mz mz) i w /\ blv_zeros O u mz i))"))
		(define with-three "(pAdd i (Tb1 u1))")
		(define (parts m) (str "(blp_entry E n " m " " (words m) #" /\ blp_bodySplits O C L E w " m " k v " (words m) " a c)"))
		(theorem F blp_splitsLambda ((O W C L E class) (u b v a c set) (bound n k w i set)) (str #"pr b n e. C /\ (" lambda-row #" /\ " (parts "u2") ") -> blp_blockSplits O W C L E u b v a c")
			(named (ex '(n k w) '(anim2 orl))))
		(theorem F blp_splitsFrame ((O W C L E class) (u b v a c set) (bound n k w i set)) (str #"pr b n e. C /\ (" (frame-row with-three) #" /\ " (parts with-three) ") -> blp_blockSplits O W C L E u b v a c")
			(named (ex '(n k w) '(anim2 (syl orr (!! iex i))))))
		(define given #"(blv_validLisp W /\ ((pNat a /\ blp_entries e a) /\ blp_firstBooks W C e))")
		(define block-claim (str "E. h E. c (" (booked "h" "c" "blp_blockSplits O W C L f u b v a c") ")"))
		(theorem F blp_twoFew () "~ paLT (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))))) u2" (proof (by lia)))
		(theorem F blp_blockLambda ((O W C L class) (bound u b v a e n k w h c f g x m i set))
			(str given #" /\ (pr b n e. C /\ (" lambda-row #" /\ blv_code O C L w u2 k v)) -> " block-claim)
			(let ((row (λ (d) (from d 'anr 'anr 'anl))))
				(named `(Lmpd (Lsyl (!! blp_blockBody a e h c f g x) (iand (iand (iand (Lsyl (!! blp_fineLambda b k g) (iand ,(on 'anl 'anl) ,(fst (row 0)))) (La1i (iani ,(bkM-nat 2) blp_twoFew))) ,(on 'anl 'anr 'anl)) ,(on 'anr 'anr 'anr)))
					(!! eximd h (!! eximd c (exp (iand ,(from 0 'anr 'anl) (!! iald f (exp (Lsyl (!! blp_splitsLambda n k w i) (iand ,(from 2 'anr 'anl) (iand ,(row 2) (iand
						(Lsyl blp_keepsAny (iand (iand (Lsyl blp_keepsTwo (iand ,(from 1 'anr 'anl 'anr) anr)) (La1i ,(num 2))) (Lsyl (!! blp_firstLambda b n k m) (iand (iand ,(from 2 'anl 'anr 'anr) ,(from 2 'anr 'anl)) ,(fst (row 2))))))
						,(keeps-to (from 1 'anr 'anr) 'anr)))))))))))))))
		(theorem F blp_threeMore ((I class)) (str #"pNat I -> pNat (pAdd I (Tb1 u1)) /\ ~ paLT (pAdd I (Tb1 u1)) (Tb1 u1)") (proof (by lia)))
		(theorem F blp_fewNames ((N class)) #"pNat N /\ ~ paLT (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))))) N -> ~ paLT (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))))))) N" (proof (by lia :cert ((0 1)))))
		(theorem F blp_entryManyC ((E B N M class)) (str "N = M -> (blp_entry E B N " (words "N") " <-> blp_entry E B M " (words "M") ")") (proof (by congr)))
		(theorem F blp_nowNamesC ((N M class)) #"N = M -> (pNat N /\ ~ paLT N (Tb1 u1) <-> pNat M /\ ~ paLT M (Tb1 u1))" (proof (by congr)))
		(theorem F blp_blockFrame ((O W C L class) (bound u b v a e n k w i h c f g x m set))
			(str given #" /\ (pr b n e. C /\ (" (frame-row with-three) #" /\ blv_code O C L w " with-three " k v)) -> " block-claim)
			(let* ((row (λ (d) (from d 'anr 'anr 'anl))) (sized '(Lsyl blp_threeMore (Lsyl anr (Lsyl ble_recordFields (Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anr anr)))))))) (fine `(Lsyl (!! blp_fineFrame b k g) (iand (iand ,(on 'anl 'anl) ,(fst (row 0))) ,sized))))
				(named `(Lmpd (Lsyl (!! blp_blockBody a e h c f g x) (iand (iand (iand ,(snd fine) (iand ,(fst sized) (Lsyl blp_fewNames ,(fst fine)))) ,(on 'anl 'anr 'anl)) ,(on 'anr 'anr 'anr)))
					(!! eximd h (!! eximd c (exp (iand ,(from 0 'anr 'anl) (!! iald f (exp (Lsyl (!! blp_splitsFrame n k w i) (iand ,(from 2 'anr 'anl) (iand ,(row 2) (iand
						(Lsyl blp_keepsAny (iand (iand (Lsyl blp_keepsTwo (iand ,(from 1 'anr 'anl 'anr) anr)) (Lsyl abl_natSet (Lsyl ,(fst sized) ,(up 2)))) (!! opsUse m (Lsyl abl_natSet (Lsyl ,(fst sized) ,(up 2)))
							(mpbid (Lsyl blp_entryManyC anr) (Lsyl (!! blp_firstFrame b n k m) (iand (iand ,(from 3 'anl 'anr 'anr) ,(from 3 'anr 'anl))
								(iand (mpbird (Lsyl blp_nowNamesC anr) (Lsyl ,sized ,(up 3))) (mpbird (Lsyl blp_inTypesC (Lsyl blp_framesC anr)) ,(fst (row 3))))))))))
						,(keeps-to (from 1 'anr 'anr) 'anr)))))))))))))))
		(theorem F blp_blockBooks ((O W C L class) (bound u b v a e h c f g x m n k w i set)) (str given #" /\ blv_codeBlock O W C L u b v -> " block-claim)
			(named `(Lmpd anr ,(el-ex '(n k w) `(exp (Lmpd ,(from 0 'anr 'anr) (eord
				(exp (Lsyl (!! blp_blockLambda u b v a e n k w h c f g x m i) (iand ,(from 1 'anl 'anl) (iand ,(from 1 'anr 'anl) anr))))
				(!! opsElim i (exp (Lsyl (!! blp_blockFrame u b v a e n k w i h c f g x m) (iand ,(from 1 'anl 'anl) (iand ,(from 1 'anr 'anl) anr))))))))))))

		# --All blocks
		(define (blocks e u d v a c) (str "sx_ind (blp_blocksRule O W C L " e ") (pr (pr (pr " u " " d ") " v ") (pr " a " " c "))"))
		(define none-row #"pNat a /\ Y = pr (pr (pr u mz) u) (pr a a)")
		(define more-row #"((~ pr b mz e. d /\ blp_blockSplits O W C L E u b w a c) /\ pr (pr (pr w d) v) (pr c z) e. I) /\ Y = pr (pr (pr u (yb_set d b mz)) v) (pr a z)")
		(def F local blp_blocksSplit ((O W C L E I Y class) (dummy u v w b d a c z set)) wff (str "E. u E. a (" none-row #") \/ E. u E. b E. d E. v E. w E. a E. c E. z (" more-row ")"))
		(theorem F blp_blocksSplitC ((O W C L E I J X Y class)) #"I = J /\ X = Y -> (blp_blocksSplit O W C L E I X <-> blp_blocksSplit O W C L E J Y)" (proof (by congr)))
		(theorem F blp_blocksEdge ((O W C L E class) (i y set)) "iterEdge i y (blp_blocksRule O W C L E) <-> blp_blocksSplit O W C L E i y"
			(named `(!! relationAt i1 y9 (exp (Lsyl blp_blocksSplitC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F blp_blocksNoneRow ((O W C L E I Y class) (bound u a set)) (str none-row " -> blp_blocksSplit O W C L E I Y") (named `(orld ,(ex '(u a) 'Lid))))
		(theorem F blp_blocksMoreRow ((O W C L E I Y class) (bound u b d v w a c z set)) (str more-row " -> blp_blocksSplit O W C L E I Y") (named `(orrd ,(ex '(u b d v w a c z) 'Lid))))
		(theorem F blp_blocksNone ((O W C L E class) (bound u a set)) (str "pNat a -> " (blocks "E" "u" "mz" "u" "a" "a"))
			(named `(Lmpd (La1i (xSetP (xSetP (xSetP ,V ,(num 0)) ,V) (xSetP ,V ,V))) (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i blp_blocksEdge) (!! blp_blocksNoneRow u a))))))))
		(define set-set `(yl_setSet ,V (xSetP ,V ,(num 0))))
		(theorem F blp_blocksMore ((O W C L E class) (bound u b d v w a c z set))
			(str #"(~ pr b mz e. d /\ blp_blockSplits O W C L E u b w a c) /\ " (blocks "E" "w" "d" "v" "c" "z") " -> " (blocks "E" "u" "(yb_set d b mz)" "v" "a" "z"))
			(named `(Lmpd (La1i (xSetP (xSetP (xSetP ,V ,set-set) ,V) (xSetP ,V ,V))) (Lmpd anr (!! sx_indI1c x y (exp (exp (!! iald i (exp (Lsyl (bi2i blp_blocksEdge) (Lsyl (!! blp_blocksMoreRow u b d v w a c z)
				(iand (iand ,(from 3 'anl) (Lsyl blt_mem (iand ,(from 2 'anr) anr))) ,(from 1 'anr)))))))))))))

		(define blocks-claim (str "E. h E. c (" (booked "h" "c" (blocks "f" "U" "D" "V" "a" "c")) ")"))
		(define all-blocks (str "A. a A. e (" given " -> " blocks-claim ")"))
		(def F local blp_blocksBooked ((O W C L U D V class) (dummy a e h c f set)) wff all-blocks)
		(theorem F blp_blocksBookedMade ((O W C L U D V class) (bound a e h c f set)) (str all-blocks " -> blp_blocksBooked O W C L U D V") 'Lid)
		(theorem F blp_blocksBookedAt ((O W C L U D V class) (bound a e h c f set)) (str "blp_blocksBooked O W C L U D V -> " given " -> " blocks-claim) (eals '(a e) 'Lid))
		(theorem F blp_blocksToC ((O W C L U D V class) (e a h c g b set) (bound f set)) (str #"h = g /\ c = b -> ((" (booked "h" "c" (blocks "f" "U" "D" "V" "a" "c")) ") <-> (" (booked "g" "b" (blocks "f" "U" "D" "V" "a" "b")) "))") (proof (by congr)))
		(theorem F blp_blocksTo ((O W C L U D V class) (e a g b set) (bound h c f set)) (str (booked "g" "b" (blocks "f" "U" "D" "V" "a" "b")) " -> " blocks-claim)
			(named `(!! xPut h ,V (!! xPut c ,V (mpbird (Lsyl (!! blp_blocksToC f) (iand anlr anr)) ,(up 2))))))
		(theorem F blp_blocksBookedNone ((O W C L class) (u set) (bound a e h c f set)) "T. -> blp_blocksBooked O W C L u mz u"
			(named `(Lsyl (!! blp_blocksBookedMade a e h c f) ,(ialds '(a e) `(exp (Lsyl (!! blp_blocksTo h c f) (iand (iand ,(from 0 'anr 'anr 'anl) (La1i blp_keepsSelf))
				(!! iald f (exp (Lsyl (!! blp_blocksNone u a) ,(from 1 'anr 'anr 'anl 'anl)))))))))))
		(theorem F blp_blocksBookedMore ((O W C L class) (bound u b d v w set) (bound a e h c f c1 h1 g x m n k i w1 set))
			#"(~ pr b mz e. d /\ blv_codeBlock O W C L u b w) /\ blp_blocksBooked O W C L w d v -> blp_blocksBooked O W C L u (yb_set d b mz) v"
			(named `(Lsyl (!! blp_blocksBookedMade a e h c f) ,(ialds '(a e) `(exp
				(Lmpd (Lsyl (!! blp_blockBooks u b w a e h1 c1 f g x m n k w1 i) (iand anr ,(from 1 'anl 'anr))) (!! opsElim h1 (!! opsElim c1 (exp
					(Lmpd (Lmpd (iand ,(from 1 'anr 'anl) (iand ,(from 0 'anr 'anl 'anl) (Lsyl blp_firstKeeps (iand ,(from 1 'anr 'anr 'anr) ,(from 0 'anr 'anl 'anr))))) (Lsyl (!! blp_blocksBookedAt c1 h1 h c f) ,(from 2 'anr)))
						(!! eximd h (!! eximd c (exp (iand
							(iand ,(from 0 'anr 'anl 'anl) (Lsyl blp_keepsTwo (iand ,(from 1 'anr 'anl 'anr) ,(from 0 'anr 'anl 'anr))))
							(!! iald f (exp (Lsyl (!! blp_blocksMore u b d v w a c1 c) (iand (iand ,(from 4 'anl 'anl)
								,(keeps-to (from 2 'anr 'anr) `(Lsyl blp_keepsTwo (iand ,(from 1 'anr 'anl 'anr) anr)))) ,(keeps-to (from 1 'anr 'anr) 'anr)))))))))))))))))))

		# --By induction over the records
		(define (fine-row y) (str "A. u A. d A. v (" y " = pr (pr u d) v -> blp_blocksBooked O W C L u d v)"))
		(def F local blp_blocksFine ((O W C L class) (dummy y u d v set)) class (str "{y | " (fine-row "y") "}"))
		(theorem F blp_blocksFineC ((O W C L X class) (y set) (bound u d v set)) (str "y = X -> ((" (fine-row "y") ") <-> (" (fine-row "X") "))") (proof (by congr)))
		(theorem F blp_threeC ((U D X u d x class)) #"(u = U /\ d = D) /\ x = X -> pr (pr U D) X = pr (pr u d) x" (proof (by congr)))
		(theorem F blp_blocksBookedC ((O W C L U D X u d x class)) #"(u = U /\ d = D) /\ x = X -> (blp_blocksBooked O W C L u d x <-> blp_blocksBooked O W C L U D X)" (proof (by congr)))
		(theorem F blp_blocksFineIn ((O W C L X class) (bound u d v set)) (str "X e. blp_blocksFine O W C L -> " (fine-row "X")) (named '(!! sx_abE y z (!! blp_blocksFineC u d v))))
		(theorem F blp_blocksFineE ((O W C L D class) (u1 v1 set) (bound u d v set)) #"xSet D /\ pr (pr u1 D) v1 e. blp_blocksFine O W C L -> blp_blocksBooked O W C L u1 D v1"
			(let ((alike `(iand (iand ,(from 1 'anr) ,(from 2 'anr)) anr)))
				(named `(!! opsUse d anl (!! opsUse u (La1i ,V) (!! opsUse v (La1i ,V)
					(mpbid (Lsyl blp_blocksBookedC ,alike) (Lmpd (Lsyl blp_threeC ,alike) ,(eals '(u d v) `(Lsyl (!! blp_blocksFineIn u d v) ,(from 3 'anr)))))))))))
		(theorem F blp_blocksFineMade ((O W C L D class) (y u1 v1 set) (bound u d v set) (hD "xSet D")) #"blp_blocksBooked O W C L u1 D v1 /\ y = pr (pr u1 D) v1 -> y ec. blp_blocksFine O W C L"
			(let ((halves `(xInjD (xSetP ,V hD) ,V (xSetP ,V ,V) ,V anr)))
				(named `(sylc sx_elEq anr (sylc (!! sx_abI y1 z1 (!! blp_blocksFineC u d v)) (La1i (xSetP (xSetP ,V hD) ,V))
					(exp ,(ialds '(u d v) `(exp (mpbid (Lsyl blp_blocksBookedC (iand (xInjD ,V hD ,V ,V (Lsyl anl ,halves)) (Lsyl anr ,halves))) ,(from 2 'anl))))))))))
		(define records-none "E. u y = pr (pr u mz) u")
		(define records-more #"E. u E. b E. d E. v E. w (((~ pr b mz e. d /\ blv_codeBlock O W C L u b w) /\ pr (pr w d) v e. i) /\ y = pr (pr u (yb_set d b mz)) v)")
		(def F local blp_recordsRow ((O W C L class) (i y set) (dummy u v w b d set)) wff (str records-none #" \/ " records-more))
		(theorem F blp_recordsRowC ((O W C L class) (i y j x set)) #"i = j /\ y = x -> (blp_recordsRow O W C L i y <-> blp_recordsRow O W C L j x)" (proof (by congr)))
		(theorem F blp_recordsRowAt ((O W C L class) (i y set)) "iterEdge i y (blv_codeBlocksRule O W C L) <-> blp_recordsRow O W C L i y"
			(named `(!! relationAt i1 y1 (exp (Lsyl blp_recordsRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(define many '(a e h c f c1 h1 g x m n k i2 w1))
		(theorem F blp_blocksFineRow ((O W C L class) (i y set) (bound o1 set)) "blp_recordsRow O W C L i y -> A. o1 (o1 es. i -> o1 ec. blp_blocksFine O W C L) -> y ec. blp_blocksFine O W C L"
			(named `(eori
				,(el-ex '(u) `(exp (Lsyl (!! blp_blocksFineMade u3 d3 v3 ,(num 0)) (iand (La1i (ax_mp tru (!! blp_blocksBookedNone a e h c f))) anl))))
				,(el-ex '(u b d v w) `(exp (Lsyl (!! blp_blocksFineMade u3 d3 v3 ,set-set) (iand
					(Lsyl (!! blp_blocksBookedMore ,@many) (iand ,(from 1 'anl 'anl) (Lsyl (!! blp_blocksFineE u2 d2 v2) (iand (La1i ,V) (Lsyl (!! blp_inFine o1) (iand anr ,(from 1 'anl 'anr)))))))
					,(from 0 'anl 'anr))))))))
		(theorem F blp_blocksFineAll ((O W C L X class)) "sx_ind (blv_codeBlocksRule O W C L) X -> X e. blp_blocksFine O W C L"
			(named '(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! blp_blocksFineRow o1) (bi1i blp_recordsRowAt))))))
		(theorem F pub blp_blockSplitsAll ((O W C L D class) (u v set) (bound a e h c f set))
			(str #"(xSet D /\ blv_codeBlocks O W C L D u v) /\ " given " -> E. h E. c (" (booked "h" "c" (blocks "f" "u" "D" "v" "a" "c")) ")")
			(named `(Lmpd anr (Lsyl (!! blp_blocksBookedAt a e h c f) (Lsyl (!! blp_blocksFineE u2 d2 v2) (iand anll (Lsyl blp_blocksFineAll anlr)))))))
	))
