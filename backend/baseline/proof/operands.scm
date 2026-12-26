# The 2 words of the place of an operand, by the kind of the place: what each procedure that reads an operand starts from
(define-library (backend baseline proof operands)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-mul)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field)
		(prefix (only (backend baseline proof calls) F) backend/baseline/proof/calls:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/operands"))
		(import-unit F backend/baseline/proof/calls:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define max48 (number-text (expt 2 48)))

		# the word K + 2^16 H with the value V; and one of the kind T, J bits wide
		(def F blr_known ((M A Y K H V class)) wff
			(str #"bla_words M (blk_name A (natv Y)) (pAdd K (pMul u10000 H)) V /\ ((pNat K /\ paLT K u10000) /\ (pNat H /\ paLT H " max48 "))"))
		(def F blr_typed ((M A Y T J G D V class)) wff #"blr_known M A Y (pAdd T (pMul u100 J)) G V /\ ((pNat J /\ paLT J u100) /\ pr (natv Y) J e. D)")
		# a name of the sink that is in 1 of the 16 registers if in one; and an operand, whose place is no label
		(def F blr_homed ((U Y class) (dummy a set)) wff "A. a (bl_place U Y = sx_pReg a -> abl_num a)")
		(def F blr_named ((U Y class)) wff #"(sx_isNat Y /\ bls_isName (natv Y)) /\ blr_homed U Y")
		(def F blr_noLabel ((U Y class) (dummy a set)) wff "A. a ~ bl_place U Y = sx_pLab a")
		(def F blr_operand ((U Y class)) wff #"blr_named U Y /\ blr_noLabel U Y")
		(def F blr_inReg ((M A G D U Y class) (dummy j a set)) wff #"E. j E. a (blr_typed M A Y u1 j G D (natv a) /\ (abl_num a /\ bl_place U Y = sx_pReg a))")
		(def F blr_inCell ((M A G D U Y class) (dummy j v set)) wff #"E. j E. v (blr_typed M A Y mz j G D v /\ bl_place U Y = sx_pCell)")
		(def F blr_isConst ((M A G D U Y class) (dummy j a set)) wff #"E. j E. a (blr_typed M A Y u2 j G D (natv a) /\ (sx_isNat a /\ bl_place U Y = sx_pConst a))")
		(def F blr_isLabel ((M A G D U Y class) (dummy j a set)) wff #"E. j E. a (blr_typed M A Y (Tb1 u1) j G D (natv a) /\ (sx_isNat a /\ bl_place U Y = sx_pLab a))")
		(def F blr_inOther ((M A G D U Y class) (dummy k g v set)) wff #"E. k E. g E. v ((blr_known M A Y k g v /\ ~ g = G) /\ (bl_place U Y = sx_pCell /\ pr (natv Y) mz e. D))")
		(def F blr_placed ((M A G D U Y class)) wff #"(blr_inReg M A G D U Y \/ blr_inCell M A G D U Y) \/ (blr_isConst M A G D U Y \/ blr_inOther M A G D U Y)")
		(def F blr_any ((M A G D U Y class)) wff #"blr_placed M A G D U Y \/ blr_isLabel M A G D U Y")
		(define F (congr-lemmas F '((blr_known 6 #t) (blr_typed 8 #t) (blr_homed 2 #t) (blr_named 2 #t) (blr_noLabel 2 #t) (blr_operand 2 #t)
			(blr_inReg 6 #t) (blr_inCell 6 #t) (blr_isConst 6 #t) (blr_isLabel 6 #t) (blr_inOther 6 #t) (blr_placed 6 #t) (blr_any 6 #t))))

		(theorem F blr_genBound ((K H X class)) (str #"((pNat K /\ pNat H) /\ X = pAdd K (pMul u10000 H)) /\ paLT X u10000000000000000 -> paLT H " max48)
			(mp* 'abs_ltDiv (on 'anl 'anl 'anl) (on 'anl 'anl 'anr) (n (expt 2 48)) (n 65536)
				`(mpbird (Lsyl ordLtCongR (La1i ,(bkM-mul 65536 (expt 2 48)))) (mpbid (Lsyl word_ltCongL ,(on 'anl 'anr)) anr))))
		(theorem F blr_widthBound ((T J R class)) #"((pNat T /\ pNat J) /\ R = pAdd T (pMul u100 J)) /\ paLT R u10000 -> paLT J u100"
			(mp* 'abs_ltDiv (on 'anl 'anl 'anl) (on 'anl 'anl 'anr) (n 256) (n 256)
				`(mpbird (Lsyl ordLtCongR (La1i ,(bkM-mul 256 256))) (mpbid (Lsyl word_ltCongL ,(on 'anl 'anr)) anr))))
		(theorem F blr_wordLess ((M Q X class)) "mem_raw_loadRel M Q u8 X -> paLT X u10000000000000000" '(mpbid (La1i (ordLtCongR blm_pow64)) (Lsyl (Lsyl anr anr) blm_loadBits)))
		(theorem F blr_knownOf ((M A Y X V K H class))
			#"bla_words M (blk_name A (natv Y)) X V /\ (((pNat H /\ pNat K) /\ paLT K u10000) /\ X = pAdd K (pMul u10000 H)) -> blr_known M A Y K H V"
			`(iand (mpbid ,(congr 'congr_bla_words same same (on 'anr 'anr) same) anl) (iand (iand ,(on 'anr 'anl 'anl 'anr) ,(on 'anr 'anl 'anr)) (iand ,(on 'anr 'anl 'anl 'anl)
				(Lsyl blr_genBound (iand (iand (iand ,(on 'anr 'anl 'anl 'anr) ,(on 'anr 'anl 'anl 'anl)) ,(on 'anr 'anr)) (Lsyl blr_wordLess (Lsyl anl anl))))))))
		(theorem F blr_typedOf ((M A Y K H V T J G D S class))
			#"((blr_known M A Y K H V /\ H = G) /\ (((((pNat T /\ pNat J) /\ paLT T u100) /\ K = pAdd T (pMul u100 J)) /\ T = S))) /\ pr (natv Y) J e. D -> blr_typed M A Y S J G D V"
			(let ((on (λ xs (apply on (cons 'anl xs)))))
				`(iand (mpbid ,(congr 'congr_blr_known same same same `(mEqTrd ,(on 'anr 'anl 'anr) (sylc pAddEq ,(on 'anr 'anr) ,same)) (on 'anl 'anr) same) ,(on 'anl 'anl))
					(iand (iand ,(on 'anr 'anl 'anl 'anl 'anr) (Lsyl blr_widthBound (iand (iand ,(on 'anr 'anl 'anl 'anl) ,(on 'anr 'anl 'anr)) ,(on 'anl 'anl 'anr 'anl 'anr)))) anr))))

		# --By the kind
		(define (parts-of r w) (str #"((pNat t /\ pNat " w #") /\ paLT t u100) /\ " r " = pAdd t (pMul u100 " w ")"))
		(define (cases-of y v)
			(let ((place (str "bl_place U " y)))
				(str #"((t = blc_cell /\ " place #" = sx_pCell) \/ E. n ((sx_isNat n /\ natv n = " v #") /\ "
					#"(t = blc_register /\ " place #" = sx_pReg n \/ (t = blc_constant /\ " place #" = sx_pConst n \/ t = blc_label /\ " place " = sx_pLab n))))")))
		(define (some . names) (λ (p) (foldr (λ (x p) `(Lsyl (!! iex ,x) ,p)) p names)))
		(define (either i p) (case i ((0) `(orld (orld (orld ,p)))) ((1) `(orld (orld (orrd ,p)))) ((2) `(orld (orrd (orld ,p)))) ((3) `(orld (orrd (orrd ,p)))) (else `(orrd ,p))))
		# the kinds of this block
		(theorem F blr_byKind ((M A G D H U class) (r t y set) (bound n v w set))
			(str #"((blr_known M A y r H v /\ H = G) /\ (blr_named U y /\ pr (natv y) w e. D)) /\ (" (parts-of "r" "w") ") -> " (cases-of "y" "v") " -> blr_any M A G D U y")
			(let* ((known (on 'anl 'anl))
					(typed (λ (eq) `(Lsyl blr_typedOf (iand (iand (Lsyl ,known ,(car eq)) (iand (Lsyl anr ,(car eq)) ,(cdr eq))) (Lsyl ,(on 'anl 'anr 'anr) ,(car eq))))))
					(at-v (λ (p is) `(mpbird ,(congr 'congr_blr_typed same same same same same same same is) ,p)))
					(number (λ (i) `(exp ,(either i ((some 'w 'n) `(iand ,(at-v (typed (cons '(Lsyl anr anll) (on 'anr 'anl))) (on 'anl 'anl 'anl 'anl 'anr))
						(iand ,(on 'anl 'anl 'anl 'anl 'anl) ,(on 'anr 'anr)))))))))
				`(eord
					(exp ,(either 1 ((some 'w 'v) `(iand ,(typed (cons 'anl (on 'anr 'anl))) ,(on 'anr 'anr)))))
					(Lcom12 (!! eex n (exp
						(Lmpd ,(on 'anl 'anr) (eord
							(exp ,(either 0 ((some 'w 'n) `(iand ,(at-v (typed (cons '(Lsyl anr anl) (on 'anr 'anl))) (on 'anl 'anl 'anl 'anr))
								(iand (Lmpd ,(on 'anr 'anr) (Lsyl (!! eal n) ,(on 'anl 'anr 'anl 'anr 'anl 'anr))) ,(on 'anr 'anr))))))
							(exp (Lmpd anr (eord ,(number 2) ,(number 4))))))))))))
		(theorem F blr_kindIs ((U V W R Y class) (bound t n set)) (str "bls_kind R V (bl_place U Y) W -> E. t ((" (parts-of "R" "W") #") /\ " (cases-of "Y" "V") ")") 'Lid)
		(theorem F blr_widthSame ((N V W D class)) "W = V -> (pr N W e. D <-> pr N V e. D)" '(:steps (by congr)))
		(theorem F blr_lessNot ((H G class)) #"pNat H /\ paLT H G -> ~ H = G" '(mtd (Lsyl ordIrrefl anl) (exp (mpbird (Lsyl ordLtCongR anr) anlr))))
		(theorem F blr_anyAt ((M A G U D class) (bound y x v w g r t n set)) #"bls_places M A G U D /\ blr_named U y -> blr_any M A G D U y"
			(let ((known `(Lsyl blr_knownOf (iand ,(on 'anr 'anl 'anl) ,(on 'anl 'anl)))))
				`(Lmpd (Lmpd ,(on 'anr 'anl) (Lsyl (!! eal y) anl)) (Lcom12 (!! eex x (!! eex v (!! eex w (exp
					(Lmpd ,(on 'anl 'anr 'anl) (Lcom12 (!! eex g (!! eex r (exp
						(Lmpd ,(on 'anl 'anr) (eord
							(exp (Lmpd (Lsyl (!! blr_kindIs t n) ,(on 'anr 'anr)) (Lcom12 (!! eex t (exp
								(Lmpd anlr (Lsyl (!! blr_byKind n)
									(iand (iand (iand (Lsyl ,known ,(on 'anr 'anl)) ,(on 'anr 'anr 'anl)) (iand ,(on 'anr 'anl 'anr 'anr 'anr) ,(on 'anr 'anl 'anr 'anl 'anr 'anr))) anll))))))))
							(exp ,(either 3 ((some 'r 'g 'v) `(iand (iand (Lsyl ,known anl) (Lsyl blr_lessNot (iand ,(on 'anl 'anl 'anl 'anl 'anl 'anl) ,(on 'anr 'anl))))
								(iand ,(on 'anr 'anr 'anl) (mpbid (Lsyl blr_widthSame ,(on 'anr 'anr 'anr)) ,(on 'anl 'anr 'anl 'anr 'anr))))))))))))))))))))))
		(theorem F pub blr_kindsAny ((M A G U D Y class) (bound y x v w g r t n set)) #"bls_places M A G U D /\ blr_named U Y -> blr_any M A G D U Y"
			`(!! opsUse y (Lsyl sx_indSet ,(on 'anr 'anl 'anl)) (mpbid ,(congr 'congr_blr_any same same same same same 'anr)
				(Lsyl (!! blr_anyAt y x v w g r t n) (iand anll (mpbird ,(congr 'congr_blr_named same 'anr) anlr))))))
		(theorem F blr_labelNot ((M A G D U Y class) (bound j a set)) #"blr_isLabel M A G D U Y -> blr_noLabel U Y -> blr_placed M A G D U Y"
			(named `(!! eex j (!! eex a (exp (sylc absurd (Lsyl (!! eal a) anr) ,(on 'anl 'anr 'anr)))))))
		(theorem F pub blr_kinds ((M A G U D Y class) (bound y x v w g r t n set)) #"bls_places M A G U D /\ blr_operand U Y -> blr_placed M A G D U Y"
			`(Lmpd (Lsyl (!! blr_kindsAny y x v w g r t n) (iand anl anrl)) (eord (exp anr) (exp (sylc (!! blr_labelNot v w) anr ,(on 'anl 'anr 'anr))))))

		# --The words of a name as walks have them
		(theorem F blr_aboveA ((A Q K class)) #"((pNat A /\ pNat Q) /\ pNat K) /\ ~ paLT Q (pAdd A K) -> ~ paLT Q A" (proof (by lia :cert ((0 1)))))
		(theorem F blr_nameArea ((M A N class)) #"blm_area M A blc_size_arena /\ bls_isName N -> blm_area M (blk_name A N) u10"
			(let* ((a (on 'anl 'anl 'anl 'anl)) (own '(Lsyl bls_isOwn anr)) (q `(Lsyl blk_nameNat (iand ,a (Lsyl anl ,own)))) (in `(Lsyl blk_inTable (iand ,a ,own))))
				`(Lsyl blk_part (iand anl (iand (iand ,q ,(n 16)) (iand (Lsyl blr_aboveA (iand (iand (iand ,a ,q) ,(n (field "places"))) ,(fst in))) ,(snd in)))))))
		(theorem F blr_times16 ((N class)) "pNat N -> pAdd mz (pMul u10 N) = pMul u10 N" (proof (by lia)))
		(theorem F blr_nameSum((M A N class)) #"blm_area M A blc_size_arena /\ bls_isName N -> cgr_sum (pAdd A blf_places) (pAdd mz (pMul u10 N)) (blk_name A N)"
			`(iand (sylc pAddEq ,same (Lsyl blr_times16 ,(on 'anr 'anl))) (Lsyl blm_baseBits blr_nameArea)))
		(define h48 "(pMul u10000 G)")
		(theorem F blr_typedNats ((M A Y T J G D V class)) #"blr_typed M A Y T J G D V -> pNat J /\ pNat G" `(iand ,(on 'anr 'anl 'anl),(on 'anl 'anr 'anr 'anl)))
		(define F (fold (λ (F t)
			(define (name s) (string->symbol (str s (number->string t))))
			(define kind (if (= t 0) "mz" (number-text t)))
			(define word (if (= t 0) (str "(pAdd (pMul u100 J) " h48 ")") (str "(pAdd " kind " (pAdd (pMul u100 J) " h48 "))")))
			(add-theorem (add-theorem F (name "blr_sum") '((J G class)) (str #"pNat J /\ pNat G -> pAdd (pAdd " kind " (pMul u100 J)) " h48 " = " word) '(:steps (by lia)))
				(name "blr_word") '((M A Y J G D V class)) (str "blr_typed M A Y " kind " J G D V -> mem_raw_loadRel M (blk_name A (natv Y)) u8 " word)
				`(mpbid ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl ,(name "blr_sum") blr_typedNats)) ,(on 'anl 'anl 'anl))))
			F '(0 1 2 3)))
		(theorem F blr_value ((M A Y K H V class)) "blr_known M A Y K H V -> mem_raw_loadRel M (pAdd (blk_name A (natv Y)) u8) u8 V" (on 'anl 'anr))

		# --What the code that reads an operand is, by its place
		(define head-is (tr '(Lsyl sx_headEq Lid) '(La1i sx_headNode)))
		(define arg-is (tr '(Lsyl sxx_arg1Eq Lid) '(La1i sx_arg1Node)))
		# the branch of the place C in a function that asks for pReg, pCell and pConst in this order, as far as LAST
		(define (chosen c last)
			(let loop ((os '(pReg pCell pConst)) (acc #false))
				(define (then p) (if acc (tr acc p) p))
				(if (eq? (car os) c) (then `(Lsyl ws_ifT ,head-is))
					(let ((p (then `(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,head-is) (La1i ,(sx-sym-ne c (car os)))))))) (if (eq? (car os) last) p (loop (cdr os) p))))))
		(define mov8B "(sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))")
		(define (when-place p) (str "bl_place U Y = " p " -> "))
		(theorem F blr_movReg ((U R Y X C class)) (str (when-place "sx_pReg C") "bl_mov U R Y X = bl_rr " mov8B " R C X") (tr (chosen 'pReg 'pReg) (mp* 'bl_rrEq same same arg-is same)))
		(theorem F blr_movCell ((U R Y X class)) (str (when-place "sx_pCell") "bl_mov U R Y X = bl_rc " mov8B " R Y X") (chosen 'pCell 'pCell))
		(theorem F blr_movConst ((U R Y X C class)) (str (when-place "sx_pConst C") "bl_mov U R Y X = bl_const R C X") (tr (chosen 'pConst 'pConst) (mp* 'bl_constEq same arg-is same)))
		(theorem F blr_movLabel ((U R Y X C class)) (str (when-place "sx_pLab C") "bl_mov U R Y X = bl_low R (sx_iLab C) X")
			(tr (chosen 'pLab 'pConst) (mp* 'bl_lowEq same `(Lsyl sx_iLab_eq ,arg-is) same)))
		(theorem F blr_loadReg ((U R Y X C class)) (str (when-place "sx_pReg C") "bl_load U Y R X = X") (chosen 'pReg 'pReg))
		(theorem F blr_loadCell ((U R Y X class)) (str (when-place "sx_pCell") "bl_load U Y R X = bl_rc " mov8B " R Y X") (tr (chosen 'pCell 'pReg) 'blr_movCell))
		(theorem F blr_loadConst ((U R Y X C class)) (str (when-place "sx_pConst C") "bl_load U Y R X = bl_const R C X") (tr (chosen 'pConst 'pReg) 'blr_movConst))
		(theorem F blr_loadLabel ((U R Y X C class)) (str (when-place "sx_pLab C") "bl_load U Y R X = bl_low R (sx_iLab C) X") (tr (chosen 'pLab 'pReg) 'blr_movLabel))
		(theorem F blr_regReg ((U R Y C class)) (str (when-place "sx_pReg C") "bl_reg U Y R = C") (tr (chosen 'pReg 'pReg) arg-is))
		(theorem F blr_regCell ((U R Y class)) (str (when-place "sx_pCell") "bl_reg U Y R = R") (chosen 'pCell 'pReg))
		(theorem F blr_regConst ((U R Y C class)) (str (when-place "sx_pConst C") "bl_reg U Y R = R") (chosen 'pConst 'pReg))
		(theorem F blr_regLabel ((U R Y C class)) (str (when-place "sx_pLab C") "bl_reg U Y R = R") (chosen 'pLab 'pReg))

		# --A place that isn't a label
		(define (not-label c) `(mtd (mtbird (Lsyl Teqeq1 ,head-is) (La1i ,(sx-sym-ne c 'pLab))) (exp (Lsyl ,head-is anr))))
		(theorem F blr_regNot ((U Y C B class)) (str (when-place "sx_pReg C") "~ bl_place U Y = sx_pLab B") (not-label 'pReg))
		(theorem F blr_cellNot ((U Y B class)) (str (when-place "sx_pCell") "~ bl_place U Y = sx_pLab B") (not-label 'pCell))
		(theorem F blr_constNot ((U Y C B class)) (str (when-place "sx_pConst C") "~ bl_place U Y = sx_pLab B") (not-label 'pConst))
		(theorem F blr_placedNot ((M A G D U Y class) (bound a j v g set)) "blr_placed M A G D U Y -> blr_noLabel U Y"
			(named `(!! iald a (eori
				(eori (!! eex j (!! eex v (Lsyl blr_regNot ,(on 'anr 'anr)))) (!! eex j (!! eex v (Lsyl blr_cellNot anr))))
				(eori (!! eex j (!! eex v (Lsyl blr_constNot ,(on 'anr 'anr)))) (!! eex j (!! eex g (!! eex v (Lsyl blr_cellNot ,(on 'anr 'anl))))))))))
))
