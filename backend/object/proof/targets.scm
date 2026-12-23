# The jumps of the output of ref_new
(define-library (backend object proof targets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof regs) F) backend/object/proof/regs:)
		(prefix (only (backend object proof made) F) backend/object/proof/made:)
		(prefix (only (backend object proof newstore) F) backend/object/proof/newstore:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/targets"))
		(import-unit F backend/object/proof/regs:F)
		(import-unit F backend/object/proof/made:F)
		(import-unit F backend/object/proof/newstore:F)
		(define F (congr-lemmas F '((obl_avoid 2 #t))))
		(define V 'xSetS)
		(define Z (num 0))
		(define name 'obl_ms2Set)
		(define word (pS Z (num 64)))
		(define any-ty (pS (num 2) Z))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define (front-set x y b) `(ax_mp ,(cons-set x (cons-set y b)) sxd_from1Set))

		(def F obl_leads ((P G S K J class)) wff
			#"(sx_isList__OTy S /\ yb_types G = sxd_from1 (yod_ty S)) /\ pr K (pr (sxd_from1 (sxd_ty (obl_sig S))) J) e. P")
		(def F obl_to1 ((P D R M H X Y L G E K N B S F J I class) (dummy o h f n u set)) wff
			#"((obl_avoid N K /\ obl_up N B) /\ (yb_argsOk G (sxd_from1 (sxd_from1 N)) /\ obl_leads P (yo_newArgs G (sxd_from1 (sxd_from1 N)) mz) S F J)) /\ A. o A. h A. f A. n A. u (yo_makes H X Y o h /\ u = yo_state h M (yo_newArgs G (sxd_from1 (sxd_from1 N)) o) I -> obl_good (yb_step P D) R M h L f (yo_newArgs G (sxd_from1 (sxd_from1 N)) o) n E J u)")
		(def F obl_to2 ((P D R M H L A G Q E K N B S F J I class) (dummy u set)) wff
			#"((obl_avoid N K /\ obl_up N B) /\ (yb_argsOk G (sxd_from1 N) /\ obl_leads P (yb_args G (sxd_from1 N)) S F J)) /\ A. u (u = yo_state H M (yb_args G (sxd_from1 N)) I -> obl_good (yb_step P D) R M H L A (yb_args G (sxd_from1 N)) Q E J u)")

		# --Where the run goes on, for all that a target is for
		(theorem F obl_goodC ((S R M H L A G P H2 A2 G2 P2 Q J class) (b b2 set))
			#"((H = H2 /\ A = A2) /\ (G = G2 /\ P = P2)) /\ b = b2 -> obl_good S R M H L A G P Q J b -> obl_good S R M H2 L A2 G2 P2 Q J b2"
			(let ((eq (λ path (apply pth (cons 'anll path)))))
				(named `(exp (!! iald n (!! iald g (exp (sylc xElL (Lsyl xEq2 ,(eq 'anr)) (Lmpd
					(iand
						(mpbird ,(congr 'congr_obl_store same same (eq 'anl 'anl 'anl) same (eq 'anl 'anl 'anr) (eq 'anl 'anr 'anr) same) anrl)
						(mpbird ,(congr 'congr_obl_env same (eq 'anl 'anl 'anr) (eq 'anl 'anr 'anl) same (eq 'anl 'anr 'anr) same) anrr))
					(Lsyl (!! eal g) (Lsyl (!! eal n) anlr)))))))))))
		(theorem F obl_to1At ((P D R M H X Y L G E K N B S F J I class) (bound o h f n u set))
			#"obl_to1 P D R M H X Y L G E K N B S F J I -> yo_makes H X Y o h /\ u = yo_state h M (yo_newArgs G (sxd_from1 (sxd_from1 N)) o) I -> obl_good (yb_step P D) R M h L f (yo_newArgs G (sxd_from1 (sxd_from1 N)) o) n E J u"
			(named '(Lsyl (!! eal u) (Lsyl (!! eal n) (Lsyl (!! eal f) (Lsyl (!! eal h) (Lsyl (!! eal o) anr)))))))
		(theorem F obl_to1Of ((P D R M H X Y L G E K N B S F J I O class) (h f n u set) (hO #"xSet O"))
			#"obl_to1 P D R M H X Y L G E K N B S F J I -> yo_makes H X Y O h /\ u = yo_state h M (yo_newArgs G (sxd_from1 (sxd_from1 N)) O) I -> obl_good (yb_step P D) R M h L f (yo_newArgs G (sxd_from1 (sxd_from1 N)) O) n E J u"
			(let ((args (λ (eq) (congr 'congr_yo_newArgs same same eq))) (eq (λ (i) (at 6 i))))
				`(!! opsUse o1 (La1i hO) (!! opsUse h1 (La1i ,V) (!! opsUse f1 (La1i ,V) (!! opsUse n1 (La1i ,V) (!! opsUse w1 (La1i ,V) (exp
					(sylc obl_goodC (iand (iand (iand ,(eq 2) ,(eq 3)) (iand ,(args (eq 1)) ,(eq 4))) ,(eq 5))
						,(mps '(!! obl_to1At o1 h1 f1 n1 w1) (up 6) `(iand
							(mpbird ,(congr 'congr_yo_makes same same same (eq 1) (eq 2)) anrl)
							(mEqTrd ,(eq 5) (mEqTrd anrr (opsSym ,(congr 'congr_yo_state (eq 2) same (args (eq 1)) same)))))))))))))))
		(theorem F obl_to2At ((P D R M H L A G Q E K N B S F J I class) (bound u set))
			#"obl_to2 P D R M H L A G Q E K N B S F J I -> u = yo_state H M (yb_args G (sxd_from1 N)) I -> obl_good (yb_step P D) R M H L A (yb_args G (sxd_from1 N)) Q E J u"
			(named '(Lsyl (!! eal u) anr)))
		(theorem F obl_to2Of ((P D R M H L A G Q E K N B S F J I class) (u set))
			#"obl_to2 P D R M H L A G Q E K N B S F J I -> u = yo_state H M (yb_args G (sxd_from1 N)) I -> obl_good (yb_step P D) R M H L A (yb_args G (sxd_from1 N)) Q E J u"
			`(!! opsUse w1 (La1i ,V) (exp (sylc obl_goodC (iand (iand (iand ,same ,same) (iand ,same ,same)) anlr) ,(mps '(!! obl_to2At w1) 'anll '(mEqTrd anlr anr))))))

		# in ((the 1st premise /\ the target) /\ what goes on), and after them the names of the output
		(define (given d . path) (apply pth (cons (up d) path)))
		(define (target d . path) (apply pth (cons (at d 1) path)))
		(define env '(Lsyl anl anr))
		(define (enters-by f sets a leads) (mps `(,f ,@sets) a leads))
		(theorem F pub obl_onFail ((P D R M H L A E B S F J I Z Y class) (m g k q n u set) (hE #"xSet E") (hB #"xSet B") (hF #"xSet F") (hJ #"xSet J"))
			#"yb_layout P D /\ obl_store m M H L A q E -> obl_to2 P D R M H L A g q E k n B S F J I -> u = yo_state H M (yb_args g (sxd_from1 n)) I -> obl_on (yb_step P D) R L A (obl_but g k) q E k Z Y (yb_jump F (obl_front u1 u2 B)) m u"
			(named `(exp (exp ,(mps `(!! obl_onJump o hF hJ ,(front-set (num 1) (num 2) 'hB)
					,(enters-by 'obl_entersFail (list 'hB V 'hE) `(iand (iand ,env ,(target 3 'anl 'anl)) ,(target 3 'anl 'anr 'anl)) (target 3 'anl 'anr 'anr)))
				'Lid (given 2 'anl) (mps 'obl_goodNext (mps 'obl_to2Of (at 2 1) 'anr) (given 2 'anr)))))))
		(define any-set (list 'xSetP any-ty (pS (num 1) V)))
		(define any0 (list 'xSetP any-ty (pS (num 1) Z)))
		(define (to-args d) `(iand ,(target d 'anl 'anl) ,(target d 'anl 'anr 'anl)))
		(theorem F pub obl_onPlaced ((P D R M H X Y L A E B S F J I class) (m g k q n u o h f p set) (hE #"xSet E") (hB #"xSet B") (hF #"xSet F") (hJ #"xSet J"))
			#"(yb_layout P D /\ obl_store m M h L f p E) /\ (obl_more A f /\ obl_entry f o o) -> obl_to1 P D R M H X Y L g E k n B S F J I -> yo_makes H X Y o h /\ u = yo_state h M (yo_newArgs g (sxd_from1 (sxd_from1 n)) o) I -> obl_on (yb_step P D) R L A (obl_but g k) q E k (pr (yb_bv u40) p) (pr (yb_bv u40) o) (yb_jump F (obl_front mz u2 (sxd_cons (ms (ms k)) B))) m u"
			(let ((leads (λ path (apply target (append '(3 anl anr anr) path)))))
				(named `(exp (exp ,(mps `(!! obl_onJump e hF hJ ,(front-set Z (num 2) (cons-set name 'hB))
						,(enters-by 'obl_entersMade (list 'hB V 'hE Z any-set (list 'xSetP word V))
							`(iand
								(iand (iand (sylc obl_namesMore ,(given 3 'anr 'anl) ,(pth env 'anl 'anr)) ,(pth env 'anl 'anl))
									(iand (iand (Lsyl (obl_regsLow ,word) anr) ,(pth env 'anr 'anr))
										(iand (Lsyl (obl_valObjI ,V ,V) ,(given 3 'anr 'anr)) (Lsyl (obl_regsTop ,word) anr))))
								,(to-args 3))
							`(iand (iand ,(leads 'anl 'anl) (mEqTrd (La1i (obl_newTypes ,any-ty ,(pS (num 1) V) ,(pS (num 1) Z))) ,(leads 'anl 'anr))) ,(leads 'anr))))
					'Lid (given 2 'anl 'anl)
					(mps 'obl_goodNext (mps `(obl_to1Of ,V) (at 2 1) 'anr) (given 2 'anl 'anr))))))))

		(theorem F obl_avoidUp ((M N class) (k set)) #"obl_avoid M k /\ obl_up M N -> obl_avoid N (ms (ms k))"
			(named `(!! iald i (!! iald y (exp (Lmpd (mpbid (Lsyl (!! eal y) (Lsyl (!! eal i) anlr)) anr) (!! opsElim x (exp
				(mtd (sylc (!! obl_avoidAt i x) (Lsyl anl anll) anrl) (exp (Lsyl obl_ms2 (mEqTrd (opsSym (Lsyl anr anlr)) anr))))))))))))
		(theorem F obl_entersSwapC ((R L A E P Q K J X Y O M W G N class) (hO #"xSet O") (hW #"xSet W") (hX #"xSet X") (hY #"xSet Y") (hN #"xSet N"))
			#"(abp_ybMap G /\ pr O W e. G) /\ (obl_avoid M N /\ (~ X = N /\ ~ Y = N)) -> obl_enters R L A E P Q K J (yb_set G N W) (obl_front X Y (sxd_cons N M)) -> obl_enters R L A E P Q K J G (obl_front X Y (sxd_cons O M))"
			(of-names '((n hN))
				'(imp (and (and (abp_ybMap G) (wcel (pr O W) G)) (and (obl_avoid M n) (and (not (= X n)) (not (= Y n)))))
					(imp (obl_enters R L A E P Q K J (yb_set G n W) (obl_front X Y (sxd_cons n M))) (obl_enters R L A E P Q K J G (obl_front X Y (sxd_cons O M)))))
				'(obl_entersSwap hO hW hX hY)))
		# with the word of the object 0 at the name of the output too
		(theorem F obl_entersNone ((P Y L A G N E B S F J class) (g k q set) (hE #"xSet E") (hB #"xSet B"))
			#"(obl_regs L A (obl_but G k) q E k g (pr (yb_bv u40) mz) Y /\ (obl_entry A mz mz /\ ~ k = mz)) /\ ((obl_avoid N k /\ obl_up N B) /\ yb_argsOk G (sxd_from1 (sxd_from1 N))) -> obl_leads P (yo_newArgs G (sxd_from1 (sxd_from1 N)) mz) S F J -> obl_enters P L A (yo_newArgs G (sxd_from1 (sxd_from1 N)) mz) q E F J g (obl_front u1 u2 (sxd_cons mz B))"
			(let* ((low-val (pS word Z)) (regs (up 2)) (regs2 '(Lsyl anl anr)))
				`(exp (Lmpd
					(!! opsUse o (La1i (abp_setSet ,V (xSetP ,name ,low-val)))
						(mpbid ,(congr 'congr_obl_enters same same same same same same same same 'anr same) (Lmpd
							,(mps `(obl_setTop ,word ,Z ,V hE ,low-val) '(iand (iand (Lsyl anl (Lsyl anl anll)) (La1i pZeroNat)) (iand (La1i obl_butOwn) (Lsyl (Lsyl anr (Lsyl anr anl)) anll))) 'anr)
							(exp ,(enters-by 'obl_entersMade (list 'hB V 'hE (num 1) any0 low-val)
								`(iand
									(iand (iand ,(pth regs2 'anl 'anr) ,(pth regs2 'anl 'anl))
										(iand ,(pth regs2 'anr) (iand (Lsyl (obl_valObjI ,Z ,Z) ,(pth regs 'anl 'anl 'anr 'anl)) (Lsyl (obl_regsTop ,word) anr))))
									,(pth regs 'anl 'anr))
								(pth regs 'anr))))))
					(Lsyl (obl_entersSwapC ,Z ,low-val ,(num 1) ,(num 2) ,name)
						(iand (iand ,(pth 'anl 'anl 'anl 'anl 'anl 'anl 'anl) (Lsyl (obl_regsLow ,word) (Lsyl anl anll)))
							(iand (Lsyl obl_avoidUp ,(pth 'anl 'anr 'anl)) (iand (La1i obl_ne1) (Lsyl obl_ne2 ,(pth 'anl 'anl 'anr 'anr))))))))))
		(theorem F pub obl_onNone ((P D R M X Y L E B S F J I V class) (m g k q n u c a set) (hE #"xSet E") (hB #"xSet B") (hF #"xSet F") (hJ #"xSet J"))
			#"(yb_layout P D /\ obl_store m M c L a q E) /\ ~ k = mz -> obl_to1 P D R M c X Y L g E k n B S F J I -> (X = mz /\ Y = mz) /\ u = yo_state c M (yo_newArgs g (sxd_from1 (sxd_from1 n)) mz) I -> obl_on (yb_step P D) R L a (obl_but g k) q E k (pr (yb_bv u40) mz) V (yb_jump F (obl_front u1 u2 (sxd_cons mz B))) m u"
			(named `(exp (exp ,(mps `(!! obl_onJump e hF hJ ,(front-set (num 1) (num 2) (cons-set Z 'hB))
					,(mps '(obl_entersNone hE hB) `(iand (iand anr (iand (Lsyl obl_storeNull ,(given 3 'anl 'anr)) ,(given 3 'anr))) ,(to-args 3)) (target 3 'anl 'anr 'anr)))
				'Lid (given 2 'anl 'anl)
				(mps 'obl_goodNext (mps `(obl_to1Of ,Z) (at 2 1) '(iand (Lsyl obl_makesNone anrl) anrr)) (given 2 'anl 'anr)))))))
		))
