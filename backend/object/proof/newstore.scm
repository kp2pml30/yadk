# The memory of the output with the object of ref_new
(define-library (backend object proof newstore)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof heapnew) F) backend/object/proof/heapnew:)
		(prefix (only (backend object proof slots) F) backend/object/proof/slots:)
		(prefix (only (backend object proof counts) F) backend/object/proof/counts:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/newstore"))
		(import-unit F backend/object/proof/heapnew:F)
		(import-unit F backend/object/proof/slots:F)
		(import-unit F backend/object/proof/counts:F)
		(define F (congr-lemmas F '((seq_rep 2 #f))))
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (ands . ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (elim names p)(foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))

		(theorem F obl_repSet ((X N class) (bound s set) (hX #"xSet X")) #"pNat N -> E. s s = seq_rep X N"
			`(!! opsUse x (La1i hX) (Lmpd (Lsyl (!! seq_materialize a) (sylc seq_repSeq anl (La1i seq_univAt)))
				(!! opsElim a (exp (!! xPut s ,V (mEqTrd anr (mEqTrd anlr (Lsyl congr_seq_rep (iand (Lsyl anr anll) ,same))))))))))

		# --What is free after the first J octets
		(theorem F obl_fits ((P K Q J class)) #"((pNat P /\ pNat K) /\ pNat J) /\ (pAdd P K = Q /\ ~ paLT Q (pAdd P J)) -> paLT J (ms K)" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F obl_restEq ((J K I class)) #"(pNat J /\ pNat K) /\ pNat I -> pAdd (ms J) I = ms K -> pAdd J I = K" (proof (by lia :cert ((0 1)))))
		(theorem F obl_restOf ((P K Q J class) (bound i set))
			#"((pNat P /\ pNat K) /\ pNat J) /\ (pAdd P K = Q /\ ~ paLT Q (pAdd P J)) -> E. i (finiteNat i /\ pAdd J i = K)"
			(named `(Lmpd obl_fits (!! eximd i (exp (iand anrl ,(mps 'obl_restEq '(iand (iand (Lsyl (Lsyl anr anl) anl) (Lsyl (Lsyl (Lsyl anr anl) anl) anl)) (Lsyl indNatCv anrl)) 'anrr)))))))
		(theorem F obl_newBelow ((V X Y P U J Q class))
			#"(obl_region V X Y P U /\ ~ paLT J U) /\ (pNat J /\ (pNat Q /\ (~ paLT Q (pAdd P J) /\ ~ paLT u800000000000 Q))) -> pNat V /\ paLT V u1000000000000"
			(proof (by lia :cert (#false ((1 -1) (2 1) (3 1) (4 1))))))
		(theorem F obl_natEnd ((P K Q class)) #"(pNat P /\ pNat K) /\ pAdd P K = Q -> (pNat P /\ pNat Q) /\ ~ paLT Q P" (proof (by lia :cert (#false ((0 1))))))
		(theorem F pub obl_storeEnd ((N M H L A P Q class)) #"obl_store N M H L A P Q -> (pNat P /\ pNat Q) /\ (~ paLT Q P /\ ~ paLT u800000000000 Q)"
			(named `(Lmpd Lid ,(elim '(w k) `(Lmpd (Lsyl obl_natEnd (iand ,(pth 'anr 'anr 'anl 'anl 'anl 'anl) ,(pth 'anr 'anr 'anr 'anl)))
				(exp (iand anrl (iand anrr ,(pth 'anl 'anr 'anr 'anr 'anr)))))))))

		(theorem F pub obl_makesNone ((H X Y class)) #"X = mz /\ Y = mz -> yo_makes H X Y mz H"
			(named `(orld (iand Lid ,(ands same same)))))
		(theorem F pub obl_storeNull ((N M H L A P Q class)) #"obl_store N M H L A P Q -> obl_entry A mz mz"
			(named `(Lmpd Lid ,(elim '(w k) `(iand (La1i (obl_bits48 (iani ,(bkM-nat 0) ,(bkM-lt 0 (expt 2 48))))) (Lsyl obl_addrNull ,(pth 'anr 'anr 'anl 'anr 'anr)))))))
		(theorem F obl_newMap ((H X Y S D class) (v h k set) (bound e set))
			#"(~ (X = mz /\ Y = mz) /\ (pNat v /\ ~ E. e pr v e e. H)) /\ (k = yo_refKind /\ (S = seq_rep (yo_ofObj mz) X /\ D = seq_rep mz Y)) -> yo_makes H X Y v (yb_set H v (yo_object k X Y S D))"
			(named `(orrd (iand anll (iand anlr
				(Lsyl congr_yb_set (iand ,same (iand ,same (Lsyl congr_yo_object (iand (Lsyl anl anr) (iand ,same (iand ,same (Lsyl anr anr)))))))))))))
		(theorem F obl_restEnd ((P J I K Q class)) #"((pNat P /\ pNat J) /\ pNat I) /\ (pAdd J I = K /\ pAdd P K = Q) -> pAdd (pAdd P J) I = Q" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F pub obl_storeNew ((N M L A P Q U class) (c x y v j set) (bound h set))
			#"obl_store N M c L A P Q -> (obl_region v x y P U /\ ~ paLT j U) /\ (pNat j /\ ~ paLT Q (pAdd P j)) -> ~ (x = mz /\ y = mz) -> E. h ((yo_makes c x y v h /\ obl_store N M h L (yb_set A v v) (pAdd P j) Q) /\ (obl_more A (yb_set A v v) /\ obl_entry (yb_set A v v) v v))"
			(let* ((geo (λ (d . path) (apply pth (append (list (up d) 'anl 'anr) path)))) (mem (λ (d . path) (apply pth (cons (at d 1) path))))
					(nats (λ (d) (mem d 'anr 'anl 'anl 'anl 'anl))) (region (λ (d . path) (apply geo (append (list d 'anl 'anl) path))))
					(nat-i `(Lsyl indNatCv ,(pth (at 5 2) 'anl))) (empty `(iand ,(at 5 3) ,(at 5 4)))
					(bump `(iand ,(region 5) (iand (iand ,(geo 5 'anr 'anl) ,nat-i) (iand ,(geo 5 'anl 'anr) ,(pth (at 5 2) 'anr)))))
					(new-name (mps '(!! obl_newName e u) (mem 5 'anr 'anl) bump)))
				`(exp (exp (Lmpd (Lsyl anl anl) ,(elim '(w k) `(Lmpd
					(Lsyl (!! obl_restOf i) (iand (iand ,(nats 1) ,(geo 1 'anr 'anl)) (iand ,(mem 1 'anr 'anr 'anl) ,(geo 1 'anr 'anr)))) ,(elim '(i) `(Lmpd
					(Lsyl (!! obl_repSet s ,(pS (num 1) (num 0))) ,(region 2 'anl 'anl 'anr)) ,(elim '(s) `(Lmpd
					(Lsyl (!! obl_repSet d ,(num 0)) ,(region 3 'anl 'anr 'anl)) ,(elim '(d) `(!! opsUse f (La1i ,(num 1)) ,(put-names '() `((h (abp_setSet ,V ,(pS V V V V V V)))) (λ (lf eq)
						(lf '(and (and (yo_makes c x y v h) (obl_store N M h L (yb_set A v v) (pAdd P j) Q)) (and (obl_more A (yb_set A v v)) (obl_entry (yb_set A v v) v v)))
							`(iand
								(iand
									(Lsyl (!! obl_newMap e) (iand (iand ,(pth (up 5) 'anr) (iand ,(region 5 'anl 'anl 'anl) ,(fst new-name))) (iand anr ,empty)))
									(Lsyl (obl_storeI ,V ,V) (iand ,(mem 5 'anl) (iand ,(mps 'obl_heapNew (mem 5 'anr 'anl) bump empty)
										(iand (Lsyl obl_restEnd (iand (iand (iand ,(fst (nats 5)) ,(geo 5 'anr 'anl)) ,nat-i) (iand ,(pth (at 5 2) 'anr) ,(mem 5 'anr 'anr 'anl))))
											,(mem 5 'anr 'anr 'anr))))))
								(iand (Lsyl (!! obl_moreSet u) ,(snd new-name))
									(iand
										(Lsyl obl_bits48 (Lsyl obl_newBelow (iand ,(geo 5 'anl) (iand ,(geo 5 'anr 'anl)
											(iand (Lsyl (Lsyl anr (Lsyl anl obl_storeEnd)) ,(pth (up 5) 'anl 'anl)) (iand ,(geo 5 'anr 'anr) ,(mem 5 'anr 'anr 'anr)))))))
										(mpbird (La1i (obl_setAt ,V ,V)) (orld (iand ,same ,same))))))))))))))))))))))
		))
