# Labels for code: each block of a set gets its address, whatever the labels of the others are
(define-library (backend baseline proof laid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr mp*)
		(backend object proof tac)
		(prefix (only (backend baseline proof ends) F) backend/baseline/proof/ends:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/laid"))
		(import-unit F backend/baseline/proof/ends:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (sym p) `(opsSym ,p))
		(define (with x e body) `(Lmpd ,e (Lcom12 (!! eex ,x (Lcom12 (exp ,body))))))

		# --Sets of blocks, and labels that are the same on them or off them
		(def F bly_has ((D B class) (dummy w set)) wff "E. w pr B w e. D")
		(def F bly_apart ((D E class) (dummy b set)) wff #"A. b (bly_has D b -> ~ bly_has E b)")
		(def F bly_only ((D O class) (dummy b set)) wff #"bly_has D O /\ A. b (bly_has D b -> b = O)")
		(def F bly_labels ((L class)) wff #"sx_isLabels L /\ abs_lb L")
		(def F bly_on ((D L M class) (dummy m set)) wff #"A. m (sx_isNat m /\ bly_has D (natv m) -> ab_quad_at L m = ab_quad_at M m)")
		(def F bly_off ((D L M class) (dummy m set)) wff #"A. m (sx_isNat m /\ ~ bly_has D (natv m) -> ab_quad_at L m = ab_quad_at M m)")
		(theorem F bly_hasLeft ((D E B class)) "bly_has D B -> bly_has (blm_and D E) B" (named '(!! eximi w blm_inLeft)))
		(theorem F bly_hasRight ((D E B class)) "bly_has E B -> bly_has (blm_and D E) B" (named '(!! eximi w blm_inRight)))
		(theorem F bly_hasBoth ((D E B class)) #"bly_has (blm_and D E) B -> bly_has D B \/ bly_has E B"
			(named '(!! eex w (Lsyl (eori (Lsyl orl (!! iex w)) (Lsyl orr (!! iex w))) blh_inBoth))))
		(theorem F bly_hasC ((D A B class)) "A = B -> (bly_has D A <-> bly_has D B)" (proof (by congr)))
		(theorem F bly_apartC ((D E A B class)) #"A = B -> ((bly_has D A -> ~ bly_has E A) <-> (bly_has D B -> ~ bly_has E B))" (proof (by congr)))
		(theorem F bly_apartAt ((D E B class) (hB "xSet B")) #"bly_apart D E /\ bly_has D B -> ~ bly_has E B"
			(named '(!! opsUse b (La1i hB) (Lmpd (Lsyl anr anl) (mpbid (Lsyl bly_apartC anr) (Lsyl (!! eal b) (Lsyl anl anl)))))))
		(theorem F bly_onAt ((D L M class) (bound m set)) #"bly_on D L M -> sx_isNat m /\ bly_has D (natv m) -> ab_quad_at L m = ab_quad_at M m" '(!! eal m))
		(theorem F bly_offAt ((D L M class) (bound m set)) #"bly_off D L M -> sx_isNat m /\ ~ bly_has D (natv m) -> ab_quad_at L m = ab_quad_at M m" '(!! eal m))
		(theorem F bly_onAtC ((D L M A B class)) (str #"A = B -> ((sx_isNat A /\ bly_has D (natv A) -> ab_quad_at L A = ab_quad_at M A) <-> "
				#"(sx_isNat B /\ bly_has D (natv B) -> ab_quad_at L B = ab_quad_at M B))") (proof (by congr)))
		(theorem F bly_onHas ((D L M B class)) #"bly_on D L M /\ (sx_isNat B /\ bly_has D (natv B)) -> ab_quad_at L B = ab_quad_at M B"
			(named '(!! opsUse m (Lsyl sx_indSet (Lsyl anl anr)) (Lmpd (Lsyl anr anl) (mpbid (Lsyl bly_onAtC anr) (Lsyl (!! bly_onAt m) (Lsyl anl anl)))))))
		(theorem F bly_onSame((D L class) (G wff)) "G -> bly_on D L L" (named `(!! ialda m ,same)))
		(theorem F bly_offBoth ((D E L M N class)) #"bly_off D L M /\ bly_off E M N -> bly_off (blm_and D E) L N"
			(let ((step (λ (side out) `(Lmpd (iand ,(on 'anr 'anl) (Lsyl (ax_mp ,out con3) ,(on 'anr 'anr))) (Lsyl (!! bly_offAt m) ,(on 'anl side))))))
				(named `(!! ialda m ,(tr (step 'anl 'bly_hasLeft) (step 'anr 'bly_hasRight))))))
		(theorem F bly_onSecond ((D E L M class)) "bly_on (blm_and D E) L M -> bly_on E L M"
			(named `(!! ialda m (Lmpd (iand ,(on 'anr 'anl) (Lsyl bly_hasRight ,(on 'anr 'anr))) (Lsyl (!! bly_onAt m) anl)))))
		(theorem F bly_onFirst ((D E M N K class)) #"(bly_apart D E /\ bly_off E M N) /\ bly_on (blm_and D E) N K -> bly_on D M K"
			(named `(!! ialda m ,(tr
				`(Lmpd (iand ,(on 'anr 'anl) (Lsyl (bly_apartAt sxd_natvSet) (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anr)))) (Lsyl (!! bly_offAt m) ,(on 'anl 'anl 'anr)))
				`(Lmpd (iand ,(on 'anr 'anl) (Lsyl bly_hasLeft ,(on 'anr 'anr))) (Lsyl (!! bly_onAt m) ,(on 'anl 'anr)))))))

		# --Any labels can be changed on the blocks D so that all labels that are the same there have P
		(def F bly_lays ((D L M class) (bound n set) (P (wff n))) wff #"(bly_labels M /\ bly_off D L M) /\ A. n (bly_labels n /\ bly_on D M n -> P)")
		(def F bly_laid ((D class) (bound n set) (P (wff n)) (dummy l m set)) wff "A. l (bly_labels l -> E. m bly_lays D l m n P)")
		(theorem F bly_laysC ((D L M K class) (bound n set) (P (wff n))) "M = K -> (bly_lays D L M n P <-> bly_lays D L K n P)" (proof (by congr)))
		(theorem F bly_laidC ((D L K class) (bound n m set) (P (wff n))) "L = K -> ((bly_labels L -> E. m bly_lays D L m n P) <-> (bly_labels K -> E. m bly_lays D K m n P))" (proof (by congr)))
		(theorem F bly_laidAt ((D L class) (bound n m set) (P (wff n)) (hL "xSet L")) "bly_laid D n P -> bly_labels L -> E. m bly_lays D L m n P"
			(named '(!! opsUse l (La1i hL) (mpbid (Lsyl (!! bly_laidC n m) anr) (Lsyl (!! eal l) anl)))))
		(theorem F pub bly_laidOn ((D class) (G wff) (bound n set) (P Q (wff n)) (h #"G /\ (bly_labels n /\ P) -> Q")) "G -> bly_laid D n P -> bly_laid D n Q"
			(named `(!! alimd l (imim2d (!! eximd m (anim2d (!! alimd n (exp (exp (Lsyl h (iand ,(on 'anl 'anl) (iand ,(on 'anr 'anl) (Lmpd anr ,(on 'anl 'anr))))))))))))))
		(theorem F bly_bothStep ((D E M N K class) (bound n set) (P Q (wff n)))
			(str #"((bly_apart D E /\ bly_off E M N) /\ N = K) -> A. n (bly_labels n /\ bly_on D M n -> P) -> A. n (bly_labels n /\ bly_on E N n -> Q) -> "
				#"A. n (bly_labels n /\ bly_on (blm_and D E) N n -> P /\ Q)")
			`(exp (Lsyl (!! alim n) (imp (!! alimd n (exp (exp (exp (iand
				(Lmpd (iand ,(on 'anr 'anl) (Lsyl bly_onFirst (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anr 'anr)))) ,(on 'anl 'anl 'anr))
				(Lmpd (iand ,(on 'anr 'anl) (Lsyl bly_onSecond ,(on 'anr 'anr))) ,(on 'anl 'anr)))))))))))
		(theorem F bly_laysBoth ((D E L M N class) (bound n set) (P Q (wff n)))
			#"bly_apart D E /\ (bly_lays D L M n P /\ bly_lays E M N n Q) -> bly_lays (blm_and D E) L N n (P /\ Q)"
			`(iand (iand ,(on 'anr 'anr 'anl 'anl) (Lsyl bly_offBoth (iand ,(on 'anr 'anl 'anl 'anr) ,(on 'anr 'anr 'anl 'anr))))
				(Lmpd ,(on 'anr 'anr 'anr) (Lmpd ,(on 'anr 'anl 'anr) (Lsyl (!! bly_bothStep n) (iand (iand anl ,(on 'anr 'anr 'anl 'anr)) ,same))))))
		(theorem F pub bly_laidAnd ((D E class) (bound n set) (P Q (wff n))) #"bly_apart D E /\ (bly_laid D n P /\ bly_laid E n Q) -> bly_laid (blm_and D E) n (P /\ Q)"
			(named `(!! ialda l
				,(with 'm1 `(Lmpd anr (Lsyl (!! bly_laidAt n m1 xSetS) ,(on 'anl 'anr 'anl)))
					(with 'm2 `(Lmpd ,(on 'anr 'anl 'anl) (Lsyl (!! bly_laidAt n m2 xSetS) ,(on 'anl 'anl 'anr 'anr)))
						`(!! xPut m xSetS (mpbird (Lsyl (!! bly_laysC n) anr)
							(Lsyl (!! bly_laysBoth n) (iand ,(on 'anl 'anl 'anl 'anl 'anl) (iand ,(on 'anl 'anl 'anr) ,(on 'anl 'anr)))))))))))

		# --No block, and 1 at its address
		(theorem F bly_hasNone ((B class)) "~ bly_has mz B" (named '(!! nexi w obl_noPair)))
		(theorem F pub bly_laidNone ((G wff) (D class) (bound n set) (P (wff n)) (h #"G /\ bly_labels n -> P")) "G -> bly_laid D n P"
			(named `(!! ialda l (!! xPut m xSetS (mpbird (Lsyl (!! bly_laysC n) anr)
				(iand (iand ,(on 'anl 'anr) (!! ialda k ,same)) (Lsyl (!! ialda n (Lsyl h (iand anl ,(on 'anr 'anl)))) ,(on 'anl 'anl))))))))
		(theorem F bly_onlyC ((D O A B class)) #"A = B -> ((bly_has D A -> A = O) <-> (bly_has D B -> B = O))" (proof (by congr)))
		(theorem F bly_onlyAt ((D O B class) (hB "xSet B")) #"bly_only D O /\ bly_has D B -> B = O"
			(named '(!! opsUse b (La1i hB) (Lmpd (Lsyl anr anl) (mpbid (Lsyl bly_onlyC anr) (Lsyl (!! eal b) (Lsyl anr (Lsyl anl anl))))))))
		(theorem F bly_onlyHas ((D O class)) "bly_only D O -> bly_has D O" (named 'anl))
		(define (ty lemma . ps) (apply mp* (cons lemma ps)))
		(theorem F bly_labelTy ((L B P class)) #"bly_labels L /\ (sx_isNat B /\ sx_isNat P) -> bly_labels (ab_label L B (ab_quad P))"
			`(iand ,(ty 'ab_labelTy (on 'anl 'anl) (on 'anr 'anl) `(Lsyl ab_quadTy ,(on 'anr 'anr)))
				,(ty 'abs_lbLabel (on 'anl 'anl) (on 'anl 'anr) (on 'anr 'anl) `(Lsyl abs_quadQb ,(on 'anr 'anr)))))
		(theorem F bly_quadC ((L A B class)) "A = B -> ab_quad_at L A = ab_quad_at L B" (proof (by congr)))
		(define one #"(bly_only D (natv b) /\ (sx_isNat b /\ sx_isNat p))")
		(theorem F bly_labelOff ((D L class) (b p set)) (str one #" /\ bly_labels L -> bly_off D L (ab_label L b (ab_quad p))")
			(named `(!! ialda m (opsSym ,(ty 'abs_atLabelNe (on 'anl 'anr 'anl) (on 'anl 'anl 'anr 'anl) (on 'anr 'anl) `(Lsyl ab_quadTy ,(on 'anl 'anl 'anr 'anr))
				`(mtand ,(on 'anr 'anr) (mpbird (Lsyl bly_hasC (Lsyl natvEq anr)) ,(on 'anl 'anl 'anl 'anl 'anl))))))))
		(theorem F bly_labelAt ((D L N class) (b p set))
			(str "(" one #" /\ bly_labels L) /\ bly_on D (ab_label L b (ab_quad p)) N -> ab_quad_at N b = ab_quad p")
			`(mEqTrd (opsSym (Lsyl bly_onHas (iand anr (iand ,(on 'anl 'anl 'anr 'anl) (Lsyl bly_onlyHas ,(on 'anl 'anl 'anl))))))
				,(ty 'abs_atLabel (on 'anl 'anr 'anl) (on 'anl 'anl 'anr 'anl) `(Lsyl ab_quadTy ,(on 'anl 'anl 'anr 'anr)))))
		(define (address-of b p) (str "(((sx_isNat " b #" /\ natv " b #" = Y) /\ ((sx_isNat " p #" /\ natv " p #" = X) /\ paLT X u100000000)) /\ ab_quad_at N " b " = ab_quad " p ")"))
		(theorem F bly_addressOf ((N X Y class) (bound b p set)) (str (address-of "b" "p") " -> blt_address N Y X") '(Lsyl (!! iex b) (!! iex p)))
		(theorem F bly_addressC ((N X Y A B P Q class)) (str #"A = B /\ P = Q -> (" (address-of "A" "P") " <-> " (address-of "B" "Q") ")") (proof (by congr)))
		(theorem F bly_addressI ((N X Y B P class)) (str (address-of "B" "P") " -> blt_address N Y X")
			(named `(!! opsUse b (Lsyl sx_indSet ,(on 'anl 'anl 'anl)) (!! opsUse p (Lsyl sx_indSet ,(on 'anl 'anl 'anr 'anl 'anl))
				(Lsyl (!! bly_addressOf b p) (mpbird (Lsyl bly_addressC (iand ,(on 'anl 'anr) anr)) ,(on 'anl 'anl)))))))
		(theorem F pub bly_laidLabel ((D X class) (b p set) (bound n set)) (str one #" /\ (natv p = X /\ paLT X u100000000) -> bly_laid D n (blt_address n (natv b) X)")
			(named `(!! ialda l (!! xPut m (ax_mp (ax_mp xSetS ab_quadSet) (ax_mp xSetS (ax_mp xSetS ab_labelSet))) (mpbird (Lsyl (!! bly_laysC n) anr)
				(iand (iand (Lsyl bly_labelTy (iand ,(on 'anl 'anr) ,(on 'anl 'anl 'anl 'anr))) (Lsyl bly_labelOff (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anr))))
					(Lsyl (!! ialda n (Lsyl bly_addressI (iand (iand (iand ,(on 'anl 'anl 'anl 'anr 'anl) ,same) (iand (iand ,(on 'anl 'anl 'anl 'anr 'anr) ,(on 'anl 'anl 'anr 'anl)) ,(on 'anl 'anl 'anr 'anr))) (Lsyl bly_labelAt (iand (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anr)) ,(on 'anr 'anr))))))
						anl)))))))

		# --Labels for the whole
		(theorem F bly_labelsNone () "bly_labels sx_noLabel" '(iani sx_isLabels_noLabel abs_lbNo))
		(theorem F bly_onC ((D M N K class)) "N = K -> (bly_on D M N <-> bly_on D M K)" (proof (by congr)))
		(theorem F bly_labelsC ((N K class)) "N = K -> (bly_labels N <-> bly_labels K)" (proof (by congr)))
		(theorem F bly_laysUse ((D M class) (bound n set) (P (wff n))) #"bly_labels M -> A. n (bly_labels n /\ bly_on D M n -> P) -> A. n (n = M -> bly_labels n /\ P)"
			(let ((labels `(mpbird (Lsyl bly_labelsC anr) ,(on 'anl 'anl))))
				`(!! alimd n (exp (exp (iand ,labels (Lmpd (iand ,labels (mpbird (Lsyl bly_onC anr) bly_onSame)) ,(on 'anl 'anr))))))))
		(theorem F bly_laysEnd ((D L M class) (bound n set) (P (wff n)) (hM "xSet M")) #"bly_lays D L M n P -> E. n (bly_labels n /\ P)"
			`(Lmpd (La1i hM) (Lsyl (!! exim n) (Lmpd anr (Lsyl (!! bly_laysUse n) ,(on 'anl 'anl))))))
		(theorem F pub bly_laidEnd ((D class) (bound n set) (P (wff n))) #"bly_laid D n P -> E. n (bly_labels n /\ P)"
			(named '(Lmpd (Lmpd (La1i bly_labelsNone) (!! bly_laidAt n m sx_noLabel_set)) (La1i (!! eex m (!! bly_laysEnd n xSetS))))))
	))
