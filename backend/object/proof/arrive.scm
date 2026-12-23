# ref_new from the size of its object on
(define-library (backend object proof arrive)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof room) F) backend/object/proof/room:)
		(prefix (only (backend object proof targets) F) backend/object/proof/targets:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/arrive"))
		(import-unit F backend/object/proof/room:F)
		(import-unit F backend/object/proof/targets:F)
		(define F (congr-lemmas F '((obl_more 2 #t))))
		(define V 'xSetS)
		(define Z (num 0))
		(define name 'obl_ms2Set)
		(define word (pS Z (num 64)))
		(define bit (pS Z (num 1)))
		(define any-ty (pS (num 2) Z))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define (front-set x y b) `(ax_mp ,(cons-set x (cons-set y b)) sxd_from1Set))
		(define (args-set front) `(obl_argsSetC ,V ,front))
		(define from1 `(ax_mp ,V sxd_from1Set))
		(define fail-state (list 'xSetP V (list 'xSetP 'hM (list 'xSetP (args-set from1) 'hI2))))
		(define (made-state o) (list 'xSetP V (list 'xSetP 'hM (list 'xSetP
			`(abp_setSet ,(args-set `(ax_mp ,from1 sxd_from1Set)) (xSetP ,(num 1) (xSetP ,any-ty (xSetP ,(num 1) ,o)))) 'hI))))

		(def F obl_newTo ((M H X Y G N I N2 I2 T class) (dummy o h set)) wff
			#"E. o E. h (yo_makes H X Y o h /\ T = yo_state h M (yo_newArgs G (sxd_from1 (sxd_from1 N)) o) I) \/ ~ (X = mz /\ Y = mz) /\ T = yo_state H M (yb_args G (sxd_from1 N2)) I2")
		(theorem F obl_newToMade ((M H X Y G N I N2 I2 T class) (bound o h set))
			#"yo_makes H X Y o h /\ T = yo_state h M (yo_newArgs G (sxd_from1 (sxd_from1 N)) o) I -> obl_newTo M H X Y G N I N2 I2 T"
			(named '(orld (Lsyl (!! iex o) (!! iex h)))))
		(theorem F obl_newToObj ((M H X Y G N I N2 I2 T O class) (h set) (hO #"xSet O"))
			#"yo_makes H X Y O h /\ T = yo_state h M (yo_newArgs G (sxd_from1 (sxd_from1 N)) O) I -> obl_newTo M H X Y G N I N2 I2 T"
			`(!! opsUse o1 (La1i hO) (!! opsUse h1 (La1i ,V) (Lsyl (!! obl_newToMade o1 h1) (iand
				(mpbird ,(congr 'congr_yo_makes same same same 'anlr 'anr) (Lsyl anl anll))
				(mEqTrd (Lsyl anr anll) (opsSym ,(congr 'congr_yo_state 'anr same (congr 'congr_yo_newArgs same same 'anlr) same))))))))
		(theorem F obl_newToFail ((M H X Y G N I N2 I2 T class))
			#"~ (X = mz /\ Y = mz) /\ T = yo_state H M (yb_args G (sxd_from1 N2)) I2 -> obl_newTo M H X Y G N I N2 I2 T"
			(named '(orrd Lid)))
		(theorem F obl_noRoom ((E W Q class)) #"W = Q -> ~ paLT E Q -> ~ paLT E W" `(bi2d (noteqd (Lsyl congr_paLT (iand ,same Lid)))))

		(theorem F obl_onC ((S R L A G P Q K Z Y J class) (m b b2 set)) #"b = b2 -> obl_on S R L A G P Q K Z Y J m b -> obl_on S R L A G P Q K Z Y J m b2"
			(named '(exp (!! iald g (exp (sylc xElL (Lsyl xEq2 anll) (Lmpd anr (Lsyl (!! eal g) anlr))))))))
		(theorem F obl_onAll ((S R L A G P Q K Z Y J Z2 Y2 J2 class) (m b set) (bound i set))
			#"A. i (obl_on S R L A G P Q K Z Y J m i -> obl_on S R L A G P Q K Z2 Y2 J2 m i) -> obl_on S R L A G P Q K Z Y J m b -> obl_on S R L A G P Q K Z2 Y2 J2 m b"
			`(Lsyl (!! eex i Lid) (Lmpd (La1i ,V) (Lsyl exim (!! alimi i (exp (exp (sylc obl_onC anlr (Lmpd (sylc obl_onC (opsSym anlr) anr) anll)))))))))

		(define (branch-set c i j) (pS (num 7) c i j))
		(define (jump-set k b) (pS (num 8) k b))
		(define fail-set (jump-set 'hF2 (front-set (num 1) (num 2) 'hB2)))
		(define made-set (jump-set 'hF (front-set Z (num 2) (cons-set name 'hB))))
		(theorem F pub obl_onArena ((P D R M L E U B S F J I B2 S2 F2 J2 I2 T Y class) (m c a g k p x y v j w h n n2 set) (bound u i set)
				(hM #"xSet M") (hE #"xSet E") (hB #"xSet B") (hF #"xSet F") (hJ #"xSet J") (hI #"xSet I") (hB2 #"xSet B2") (hF2 #"xSet F2") (hJ2 #"xSet J2") (hI2 #"xSet I2") (hT #"xSet T") (hY #"xSet Y"))
			#"((yb_layout P D /\ obl_store m M c L a p E) /\ ~ k = mz) /\ (obl_to1 P D R M c x y L g E k n B S F J I /\ obl_to2 P D R M c L a g p E k n2 B2 S2 F2 J2 I2) -> (obl_region v x y p U /\ ~ paLT j U) /\ ((pNat j /\ ~ (x = mz /\ y = mz)) /\ (pAdd p h = v /\ (pAdd p j = w /\ yb_bits u40 w))) -> A. i (obl_on (yb_step P D) R L a (obl_but g k) p E k (pr (yb_bv u40) w) (pr (yb_bv u40) h) (yb_let (ms (ms k)) (yb_add u1 (ms (ms k))) (yb_jump F (obl_front mz u2 (sxd_cons (ms (ms k)) B)))) m i -> obl_on (yb_step P D) R L a (obl_but g k) p E k (pr (yb_bv u40) w) (pr (yb_bv u1) mz) T m i) -> E. u (obl_newTo M c x y g n I n2 I2 u /\ obl_on (yb_step P D) R L a (obl_but g k) p E k (pr (yb_bv u40) j) Y (yb_let mz (yb_add u1 mz) (yb_let (ms (ms k)) (yb_ltu u2 mz) (yb_branch (ms (ms k)) (yb_jump F2 (obl_front u1 u2 B2)) T))) m u)"
			(let* ((given (λ (d . path) (apply pth (append (list (up (+ d 2)) 'anl) path)))) (aim (λ (d . path) (apply pth (append (list (up (+ d 2)) 'anr) path))))
					(size (λ (d . path) (apply pth (cons (at (+ d 2) 1) path)))) (some (λ (d) (size d 'anr 'anl 'anr)))
					(lay (λ (d) (given d 'anl 'anl))) (base (λ (d) `(iand ,(lay d) (iand (La1i obl_butOwn) ,(given d 'anr)))))
					(top-bit `(Lsyl (obl_regsTop ,bit) anr))
					# the test of the end, in D conjuncts after the premises
					(room (λ (d w which rest) (mps `(obl_newRoom hE ,(branch-set name fail-set 'hT) hY ,w) (base d) `(iand ,(size d 'anr 'anr 'anr) (,which (iand ,(at (+ d 2) 3) ,same))) rest))))
				`(exp (exp (casesd
					(exp (!! xPut u ,fail-state (iand
						(Lsyl obl_newToFail (iand ,(some 2) anr))
						,(room 2 (num 1) 'orld (mps `(!! obl_onThen o ,name ,fail-set hT ,top-bit) 'Lid (lay 2)
							(mps '(obl_onFail hE hB2 hF2 hJ2) (given 2 'anl) (aim 2 'anr) 'anr))))))
					(exp (Lmpd ,(mps '(!! obl_storeNew h1) (given 1 'anl 'anr)
							`(iand ,(size 1 'anl) (iand ,(size 1 'anr 'anl 'anl) (sylc obl_noRoom ,(size 1 'anr 'anr 'anr 'anl) anr))) (some 1))
						(!! opsElim h1 (exp (!! opsUse f1 (La1i (abp_setSet ,V ,(pS V V))) (!! xPut u ,(made-state V)
							,(let ((new (λ path (apply pth (cons '(Lsyl anr anll) path)))) (f-eq 'anlr))
								`(iand
									(Lsyl (obl_newToObj ,V) (iand ,(new 'anl 'anl) anr))
									,(room 4 Z 'orrd (mps `(!! obl_onElse o ,name ,fail-set hT ,top-bit) 'Lid (lay 4) `(sylc (!! obl_onAll i) ,(at 6 2)
										,(mps `(obl_newPlace hE ,made-set ,(pS word V)) (base 4) `(iand ,(size 4 'anr 'anr 'anl) ,(new 'anr 'anr 'anl))
											(mps '(obl_onPlaced hE hB hF hJ)
												`(iand
													(iand ,(lay 4) (mpbird ,(congr 'congr_obl_store same same same same f-eq `(opsSym ,(size 4 'anr 'anr 'anr 'anl)) same) ,(new 'anl 'anr)))
													(iand
														(mpbird ,(congr 'congr_obl_more same f-eq) ,(new 'anr 'anl))
														(mpbird ,(congr 'congr_obl_entry f-eq same same) ,(new 'anr 'anr))))
												(aim 4 'anl) `(iand ,(new 'anl 'anl) anr)))))))))))))))))))
		))
