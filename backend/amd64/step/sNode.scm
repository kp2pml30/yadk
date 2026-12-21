(define-library (backend amd64 step sNode)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step auto) F) backend/amd64/step/auto:)
		(prefix (only (backend amd64 block sSrc) F) backend/amd64/block/sSrc:)
		(prefix (only (backend amd64 block sNode) F) backend/amd64/block/sNode:)
		(only (backend amd64 block sNode) bkA bkE bkS_nApp bkS_nZZ bkS_nW1 bkS_nO1 bkS_nR1 bkS_nW2 bkS_nO2 bkS_nR2 bkS_nEE bkS_nS0 bkS_nRPl bkS_nTv bkS_nHeS bkS_nHpS bkS_nHeK bkS_nHpK bkS_nTree bkS_nD1 bkS_nD2)
		(only (backend amd64 step auto) tags-ne))
	(export F clash bkS_nTLeaf bkS_nTRow bkS_nTCol)
	(begin
		(define F (unit "backend/amd64/step/sNode"))
		(import-unit F backend/amd64/step/auto:F)
		(import-unit F backend/amd64/block/sSrc:F)
		(import-unit F backend/amd64/block/sNode:F)
		(theorem F p4cS_nexCong ((X X2 Y class)) #"X = X2 -> (p4c_extraTy X Y <-> p4c_extraTy X2 Y)"
			(with-dummies (aux1) '(!! exeqd f @ !! exeqd a @ !! exeqd k @ aneq1d Teqeq1)))
		(theorem F p4cS_nresCong ((X X2 Y class)) #"X = X2 -> (p4c_resTy X Y <-> p4c_resTy X2 Y)"
			'(oreqd bkS_nresCong p4cS_nexCong))
		(theorem F p4cS_nresOp ((X Y class)) #"p4c_resTy X Y -> bk_isOp X"
			(with-dummies (aux1) '(eori bkS_nresOp (!! eex f @ !! eex a @ !! eex k @ Lsyl bkS_isOpI anl))))
		# The byte operations by head tag, as `bkS_nTree` has the others, and their result types
		(define more-tree
			'((and (or (atom 6 ir_czIsSet) (atom 12 ir_czIsSet)))
				(and (or (or (or (atom 5 ir_czIsSet) (atom 13 ir_czIsSet)) (atom 14 ir_czIsSet)) (atom 15 ir_czIsSet)))
				(ex h2 (and (atom 9 ir_setIsSet)))))
		(def F local p4cS_nK6 ((F T class) (dummy h set)) wff
			#"((F = ir_fLoad8 \/ F = ir_fTrunc8) /\ T = ir_tWord ir_w8) \/ (((F = ir_fZext8 \/ F = ir_fShr32 \/ F = ir_fShl32 \/ F = ir_fLoad64) /\ T = ir_tWord ir_w64) \/ E. h (F = ir_fMem h /\ T = ir_tMem ir_w64))")
		(define (clash t1 t2)
			(bkS_nD1 t1
				(lambda (n1 s1)
					(bkS_nD2 t2
						(lambda (n2 s2)
							(list 'bkS_nCl (tags-ne n1 s1 n2 s2)))))))
		(define (rows3 f) `(eord ,(f (car more-tree)) (eord ,(f (cadr more-tree)) ,(f (caddr more-tree)))))
		(define (clash6 p) (rows3 (lambda (t) (clash (bkS_nTree p "") t))))
		(theorem F p4cS_nC16 ((F1 F2 U class) (P wff)) #"bkS_nK1 F1 -> p4cS_nK6 F2 U -> F1 = F2 -> P" (clash6 1))
		(theorem F p4cS_nC26 ((F1 F2 U class) (P wff)) #"bkS_nK2 F1 -> p4cS_nK6 F2 U -> F1 = F2 -> P" (clash6 2))
		(theorem F p4cS_nC36 ((F1 F2 T U class) (P wff)) #"bkS_nK3 F1 T -> p4cS_nK6 F2 U -> F1 = F2 -> P" (clash6 3))
		(theorem F p4cS_nC46 ((F1 F2 T U class) (P wff)) #"bkS_nK4 F1 T -> p4cS_nK6 F2 U -> F1 = F2 -> P" (clash6 4))
		(theorem F p4cS_nC56 ((F1 F2 T U class) (P wff)) #"bkS_nK5 F1 T -> p4cS_nK6 F2 U -> F1 = F2 -> P" (clash6 5))
		(theorem F p4cS_nMix ((F1 F2 T U class) (P wff))
			#"((((bkS_nK1 F1 /\ T = ir_tWord ir_w1) \/ (bkS_nK2 F1 /\ T = ir_tWord ir_w64)) \/ bkS_nK3 F1 T) \/ bkS_nK4 F1 T) \/ bkS_nK5 F1 T -> p4cS_nK6 F2 U -> F1 = F2 -> P"
			'(eori (eori (eori (eori (Lsyl p4cS_nC16 anl) (Lsyl p4cS_nC26 anl)) p4cS_nC36) p4cS_nC46) p4cS_nC56))
		(theorem F p4cS_nSame ((F1 F2 T U class))
			#"p4cS_nK6 F1 T -> p4cS_nK6 F2 U -> F1 = F2 -> T = U"
			(let*
				((ty '(exp (exp (mEqTrd (Lsyl anr anll) (opsSym (Lsyl anr anlr))))))
					(a (car more-tree)) (b (cadr more-tree)) (c2 (caddr more-tree)) (c (list 'ex 'h (caddr c2))))
				`(eori (eord ,ty (eord ,(clash a b) ,(clash a c2)))
					(eori (eord ,(clash b a) (eord ,ty ,(clash b c2)))
						(eord ,(clash c a) (eord ,(clash c b) (!! eex h (Lcom12 (!! eex h2 (Lcom12 ,ty))))))))))
		(theorem F p4cS_nMixTy ((X Y Y2 class) (P wff)) #"bk_resTy X Y -> p4c_extraTy X Y2 -> P"
			(with-dummies (aux11) '(!! eex f @ !! eex a @ !! eex k @ Lcom12 @ !! eex f2 @ !! eex a2 @ !! eex k2 @ Lcom12 @ exp @
				bkS_Tsyl3 p4cS_nMix (Lsyl (!! bkS_nKind aux1 aux2 aux3 aux4 aux5) @ Lsyl anr anl) (Lsyl anr anr)
				(Lsyl (bi2i mSetEq) @ Lsyl eqcom @ Lsyl anl @ Lsyl anl @ Lsyl sem_injO @ sylc ir_eqtr3
					(Lsyl anl anl) (Lsyl anl anr)))))
		(theorem F p4cS_nexFun ((X Y Y2 class)) #"p4c_extraTy X Y -> p4c_extraTy X Y2 -> Y = Y2"
			(with-dummies (aux1 aux2) '(!! eex f @ !! eex a @ !! eex k @ Lcom12 @ !! eex f2 @ !! eex a2 @ !! eex k2 @ Lcom12 @ exp @
				bkS_Tsyl3 p4cS_nSame (Lsyl anr anl) (Lsyl anr anr)
				(Lsyl (bi2i mSetEq) @ Lsyl eqcom @ Lsyl anl @ Lsyl anl @ Lsyl sem_injO @ sylc ir_eqtr3
					(Lsyl anl anl) (Lsyl anl anr)))))
		(theorem F p4cS_resTyFun ((X Y Y2 class)) #"p4c_resTy X Y -> p4c_resTy X Y2 -> Y = Y2"
			'(eori (eord bkS_resTyFun p4cS_nMixTy) (eord (Lcom12 p4cS_nMixTy) p4cS_nexFun)))
		(theorem F p4cS_nFSS ((L J M T N Y Y2 class) (m m2 set))
			#"pNat N -> ((word_below M m /\ bk_isOp (bk_node L J m mz)) /\ (pAdd (pAdd (bk_en L J m mz) N) u1 = bk_en L J M T /\ p4c_resTy (bk_node L J m mz) Y)) -> ((word_below M m2 /\ bk_isOp (bk_node L J m2 mz)) /\ (pAdd (pAdd (bk_en L J m2 mz) N) u1 = bk_en L J M T /\ p4c_resTy (bk_node L J m2 mz) Y2)) -> Y = Y2"
			(mm1-proof
				(let*
					((kk (list 'mEqTrd (list 'opsSym bkS_nZZ) (list 'mEqTrd bkS_nEE bkS_nZZ)))
						(nm1 (list 'word_belowNat bkS_nW1)) (nm2 (list 'word_belowNat bkS_nW2)))
					(let*
						((ss
								(bkS_nApp 'word_cancel (list '(La1i bkS_sumNat) '(La1i bkS_sumNat) '(La1i bkS_nkNat) kk)))
							(pos1
								(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkS_nsopAt nm1)) (list 'Lsyl 'bkS_nop1Pos bkS_nO1)))
							(pos2
								(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkS_nsopAt nm2)) (list 'Lsyl 'bkS_nop1Pos bkS_nO2))))
						(let*
							((mm (list 'Lsyl 'anl (bkS_nApp 'bkS_sumUniq (list (list 'Lsyl 'bkS_nwbNat bkS_nW1) '(La1i bkS_nsopH) nm1 (list 'Lsyl 'anr bkS_nW1) nm2 (list 'Lsyl 'anr bkS_nW2) '(La1i pZeroNat) pos1 '(La1i pZeroNat) pos2 (list 'mEqTrd bkS_nS0 (list 'mEqTrd ss (list 'opsSym bkS_nS0))))))))
							(with-dummies (aux1)
								(bkE 3 `(sylc p4cS_resTyFun ,bkS_nR1 (mpbird (Lsyl p4cS_nresCong (Lsyl bkS_nCongM ,mm)) ,bkS_nR2)))))))))
		(theorem F p4cS_nFGG ((L J M T N Y Y2 class) (t t2 set))
			#"pNat N -> ((word_below T t /\ bk_isOp (bk_node L J M t)) /\ (pAdd (pAdd (bk_en L J M t) N) u1 = bk_en L J M T /\ p4c_resTy (bk_node L J M t) Y)) -> ((word_below T t2 /\ bk_isOp (bk_node L J M t2)) /\ (pAdd (pAdd (bk_en L J M t2) N) u1 = bk_en L J M T /\ p4c_resTy (bk_node L J M t2) Y2)) -> Y = Y2"
			(mm1-proof
				(let* ((nm1 (list 'word_belowNat bkS_nW1)) (nm2 (list 'word_belowNat bkS_nW2)))
					(let*
						((ss
								(bkS_nApp 'word_cancel (list '(La1i bkS_sumNat) '(La1i bkS_sumNat) '(La1i bkS_nk2Nat) bkS_nEE)))
							(pos1
								(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkS_ntopAt nm1)) (list 'Lsyl 'bkS_nop1Pos bkS_nO1)))
							(pos2
								(list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkS_ntopAt nm2)) (list 'Lsyl 'bkS_nop1Pos bkS_nO2))))
						(let*
							((mm (list 'Lsyl 'anl (bkS_nApp 'bkS_sumUniq (list (list 'Lsyl 'bkS_nwbNat bkS_nW1) '(La1i bkS_ntopH) nm1 (list 'Lsyl 'anr bkS_nW1) nm2 (list 'Lsyl 'anr bkS_nW2) '(La1i pZeroNat) pos1 '(La1i pZeroNat) pos2 (list 'mEqTrd bkS_nS0 (list 'mEqTrd ss (list 'opsSym bkS_nS0))))))))
							(with-dummies (aux1)
								(bkE 3 `(sylc p4cS_resTyFun ,bkS_nR1 (mpbird (Lsyl p4cS_nresCong (Lsyl bkS_nCongT ,mm)) ,bkS_nR2)))))))))
		(theorem F p4cS_nFSG ((L J M T N Y Y2 class) (m t set) (P wff))
			#"pNat N -> ((word_below M m /\ bk_isOp (bk_node L J m mz)) /\ (pAdd (pAdd (bk_en L J m mz) N) u1 = bk_en L J M T /\ p4c_resTy (bk_node L J m mz) Y)) -> ((word_below T t /\ bk_isOp (bk_node L J M t)) /\ (pAdd (pAdd (bk_en L J M t) N) u1 = bk_en L J M T /\ p4c_resTy (bk_node L J M t) Y2)) -> P"
			(mm1-proof
				(let* ((nm1 (list 'word_belowNat bkS_nW1)))
					(let*
						((sLt
								(list 'mpbid '(Lsyl word_ltCongL (Dadd02 (La1i bkS_sumNat))) (bkS_nApp 'bkS_sumLt (list (list 'Lsyl 'bkS_nwbNat bkS_nW1) '(La1i bkS_nsopH) nm1 (list 'Lsyl 'anr bkS_nW1) '(La1i pZeroNat) (list 'mpbird (list 'Lsyl 'ordLtCongR (list 'Lsyl 'bkS_nsopAt nm1)) (list 'Lsyl 'bkS_nop1Pos bkS_nO1)))))))
						(let*
							((lt2 `(bkS_Tsyl3 wrW_ltAddR (La1i bkS_nk2Nat) (La1i bkS_sumNat) (bkS_Tsyl3 wrW_ltAddL (La1i bkS_sumNat) (La1i bkS_nkNat) ,sLt))))
							(with-dummies (aux1)
								(bkE 3 `(sylc absurd (Lsyl ordIrrefl (La1i bkS_enNat)) (mpbid (Lsyl word_ltCongL (mEqTrd (opsSym ,bkS_nZZ) ,bkS_nEE)) ,lt2)))))))))
		(define (bkS_nTLeaf a b)
			(let ((%m15 (list a b)))
				(cond
					((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'S) (mm1-pair? (cdr %m15))
							(mm1-equal? (car (cdr %m15)) 'S) (mm1-null? (cdr (cdr %m15))))
						'(bkS_Tsyl3 p4cS_nFSS anll anlr anr))
					((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'S) (mm1-pair? (cdr %m15))
							(mm1-equal? (car (cdr %m15)) 'G) (mm1-null? (cdr (cdr %m15))))
						'(bkS_Tsyl3 p4cS_nFSG anll anlr anr))
					((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'G) (mm1-pair? (cdr %m15))
							(mm1-equal? (car (cdr %m15)) 'S) (mm1-null? (cdr (cdr %m15))))
						'(bkS_Tsyl3 p4cS_nFSG anll anr anlr))
					((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'G) (mm1-pair? (cdr %m15))
							(mm1-equal? (car (cdr %m15)) 'G) (mm1-null? (cdr (cdr %m15))))
						'(bkS_Tsyl3 p4cS_nFGG anll anlr anr))
					((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'P) (mm1-pair? (cdr %m15))
							(mm1-equal? (car (cdr %m15)) 'P) (mm1-null? (cdr (cdr %m15))))
						(list 'sylc 'bkS_nthFun '(Lsyl anr anlr)
							(list 'mpbird
								(list 'Lsyl 'bkS_LnthCongJ (bkS_nApp 'word_cancel (list '(word_belowNat (Lsyl anll anlr)) '(word_belowNat (Lsyl anll anr)) '(La1i bkS_enNat) '(mEqTrd (Lsyl anlr anlr) (opsSym (Lsyl anlr anr))))))
								'(Lsyl anr anr))))
					((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'P) (mm1-pair? (cdr %m15))
							(mm1-null? (cdr (cdr %m15))))
						(bkS_nRPl '(word_belowNat (Lsyl anll anlr)) '(Lsyl anrl anr) '(Lsyl anlr anlr)))
					((and (mm1-pair? %m15) (mm1-pair? (cdr %m15)) (mm1-equal? (car (cdr %m15)) 'P)
							(mm1-null? (cdr (cdr %m15))))
						(bkS_nRPl '(word_belowNat (Lsyl anll anr)) '(Lsyl anrl anlr) '(Lsyl anlr anr)))
					(else (error "match: no arm matches" %m15)))))
		(define-values (bkS_nTRow bkS_nTCol)
			(letrec
				((bkS_nTRow
						(lambda (a)
							(list 'Lcom12
								(list '!! 'eex (bkS_nTv a "") (list 'Lcom12 (list 'exp (list 'eord (list 'eord (bkS_nTCol a 'S) (bkS_nTCol a 'G)) (bkS_nTCol a 'P))))))))
					(bkS_nTCol
						(lambda (a b)
							(list 'Lcom12
								(list '!! 'eex (bkS_nTv b "2") (list 'Lcom12 (list 'exp (bkS_nTLeaf a b))))))))
				(values bkS_nTRow bkS_nTCol)))
		(theorem F p4cS_tyFun ((L J M T N Y Y2 class))
			#"pNat N -> p4c_ty L J M T N Y -> p4c_ty L J M T N Y2 -> Y = Y2"
			(list 'eord (list 'eord (bkS_nTRow 'S) (bkS_nTRow 'G)) (bkS_nTRow 'P)))
		(theorem F p4cS_nSpW
			((G wff) (L J M M2 T T2 N N2 Y class) (bound m set) (hb #"G -> word_below M m -> word_below M2 m")
				(he
					#"G -> pAdd (pAdd (bk_en L J m mz) N) u1 = bk_en L J M T -> pAdd (pAdd (bk_en L J m mz) N2) u1 = bk_en L J M2 T2"))
			#"G -> E. m ((word_below M m /\ bk_isOp (bk_node L J m mz)) /\ (pAdd (pAdd (bk_en L J m mz) N) u1 = bk_en L J M T /\ p4c_resTy (bk_node L J m mz) Y)) -> E. m ((word_below M2 m /\ bk_isOp (bk_node L J m mz)) /\ (pAdd (pAdd (bk_en L J m mz) N2) u1 = bk_en L J M2 T2 /\ p4c_resTy (bk_node L J m mz) Y))"
			'(!! eximd m @ exp @ iand (iand (sylc hb anl (Lsyl anll anr)) (Lsyl anlr anr))
				(iand (sylc he anl (Lsyl anrl anr)) (Lsyl anrr anr))))
		(theorem F p4cS_nGrW
			((G wff) (L J M T T2 N N2 Y class) (bound t set) (hb #"G -> word_below T t -> word_below T2 t")
				(he
					#"G -> pAdd (pAdd (bk_en L J M t) N) u1 = bk_en L J M T -> pAdd (pAdd (bk_en L J M t) N2) u1 = bk_en L J M T2"))
			#"G -> E. t ((word_below T t /\ bk_isOp (bk_node L J M t)) /\ (pAdd (pAdd (bk_en L J M t) N) u1 = bk_en L J M T /\ p4c_resTy (bk_node L J M t) Y)) -> E. t ((word_below T2 t /\ bk_isOp (bk_node L J M t)) /\ (pAdd (pAdd (bk_en L J M t) N2) u1 = bk_en L J M T2 /\ p4c_resTy (bk_node L J M t) Y))"
			'(!! eximd t @ exp @ iand (iand (sylc hb anl (Lsyl anll anr)) (Lsyl anlr anr))
				(iand (sylc he anl (Lsyl anrl anr)) (Lsyl anrr anr))))
		(theorem F p4cS_tyOpS ((L J M N Y class))
			#"pNat M -> bk_isOp (bk_node L J M mz) -> pNat N -> p4c_ty L J M mz N Y -> p4c_ty L J (ms M) mz (ms N) Y"
			(mm1-proof
				(let* ((ee (list 'sylc 'bkS_enOpS (bkA 4 1) (bkA 4 2))) (nN (bkA 4 3)))
					(with-dummies (aux1 aux2 aux3 aux4)
						(bkE 4
							`(Lmpd ,(bkA 4 4)
								(bkS_nOr3 (p4cS_nSpW (bkS_nwbS ,(bkA 4 1)) ,(bkS_nHeS nN ee)) (La1i bkS_nGr0) (bkS_nPaW ,(bkS_nHpS nN ee)))))))))
		(theorem F p4cS_tyOpT ((L J M T N Y class))
			#"pNat M -> pNat T -> bk_isOp (bk_node L J M T) -> pNat N -> p4c_ty L J M T N Y -> p4c_ty L J M (ms T) (ms N) Y"
			(mm1-proof
				(let* ((ee (list 'bkS_Tsyl3 'bkS_enOpT (bkA 5 1) (bkA 5 2) (bkA 5 3))) (nN (bkA 5 4)))
					(with-dummies (aux1 aux2 aux3)
						(bkE 5
							`(Lmpd ,(bkA 5 5)
								(bkS_nOr3 (p4cS_nSpW (La1i Lid) ,(bkS_nHeS nN ee)) (p4cS_nGrW (bkS_nwbS ,(bkA 5 2)) ,(bkS_nHeS nN ee)) (bkS_nPaW ,(bkS_nHpS nN ee)))))))))
		(theorem F p4cS_tyKeepS ((L J M N Y class))
			#"pNat M -> ~ bk_isOp (bk_node L J M mz) -> pNat N -> p4c_ty L J M mz N Y -> p4c_ty L J (ms M) mz N Y"
			(mm1-proof
				(let* ((ee (list 'sylc 'bkS_enKeepS (bkA 4 1) (bkA 4 2))))
					(with-dummies (aux1 aux2 aux3 aux4)
						(bkE 4
							`(Lmpd ,(bkA 4 4)
								(bkS_nOr3 (p4cS_nSpW (bkS_nwbS ,(bkA 4 1)) ,(bkS_nHeK ee)) (La1i bkS_nGr0) (bkS_nPaW ,(bkS_nHpK ee)))))))))
		(theorem F p4cS_tyKeepT ((L J M T N Y class))
			#"pNat M -> pNat T -> ~ bk_isOp (bk_node L J M T) -> pNat N -> p4c_ty L J M T N Y -> p4c_ty L J M (ms T) N Y"
			(mm1-proof
				(let* ((ee (list 'bkS_Tsyl3 'bkS_enKeepT (bkA 5 1) (bkA 5 2) (bkA 5 3))))
					(with-dummies (aux1 aux2 aux3)
						(bkE 5
							`(Lmpd ,(bkA 5 5)
								(bkS_nOr3 (p4cS_nSpW (La1i Lid) ,(bkS_nHeK ee)) (p4cS_nGrW (bkS_nwbS ,(bkA 5 2)) ,(bkS_nHeK ee)) (bkS_nPaW ,(bkS_nHpK ee)))))))))
		(theorem F p4cS_tyResS ((L J M Y class))
			#"pNat M -> p4c_resTy (bk_node L J M mz) Y -> p4c_ty L J (ms M) mz mz Y"
			(mm1-proof
				(let* ((ne '(Lsyl bkS_nCongM anrr)))
					(with-dummies (aux1 aux2)
						`(exp
							(!! opsUseNat m anl
								(Lsyl (Lsyl orl orl) (Lsyl (!! iex m) (iand (iand (iand anrl (mpbird (Lsyl word_ltCongL anrr) (Lsyl ordLtSuccSelf anll))) (mpbird (Lsyl bkS_nisOpCong ,ne) (Lsyl p4cS_nresOp anlr))) (iand (mEqTrd (Lsyl Taddeq1 (mEqTrd (Dadd02 (La1i bkS_enNat)) (bkS_nenCongM anrr))) (mEqTrd (bkS_nadd1 (La1i bkS_enNat)) (opsSym (sylc bkS_enOpS anll (Lsyl p4cS_nresOp anlr))))) (mpbird (Lsyl p4cS_nresCong ,ne) anlr)))))))))))
		(theorem F p4cS_tyResT ((L J M T Y class))
			#"pNat M -> pNat T -> p4c_resTy (bk_node L J M T) Y -> p4c_ty L J M (ms T) mz Y"
			(mm1-proof
				(let* ((ne '(Lsyl bkS_nCongT anrr)) (pM '(Lsyl anl anll)) (pT '(Lsyl anr anll)))
					(with-dummies (aux1 aux2)
						`(exp
							(exp
								(!! opsUseNat t (Lsyl anr anl) (Lsyl (Lsyl orl orr) (Lsyl (!! iex t) (iand (iand (iand anrl (mpbird (Lsyl word_ltCongL anrr) (Lsyl ordLtSuccSelf ,pT))) (mpbird (Lsyl bkS_nisOpCong ,ne) (Lsyl p4cS_nresOp anlr))) (iand (mEqTrd (Lsyl Taddeq1 (mEqTrd (Dadd02 (La1i bkS_enNat)) (bkS_nenCongT anrr))) (mEqTrd (bkS_nadd1 (La1i bkS_enNat)) (opsSym (bkS_Tsyl3 bkS_enOpT ,pM ,pT (Lsyl p4cS_nresOp anlr))))) (mpbird (Lsyl p4cS_nresCong ,ne) anlr))))))))))))
		(theorem F p4cS_tyParam ((L J I Y class))
			#"pNat I -> paLT I (bk_k L J) -> bk_nth (bk_sig L J) I Y -> p4c_ty L J mz mz I Y"
			(mm1-proof
				(let*
					((g1 (list 'Lsyl (bkA 3 1) 'anl)) (g2 (list 'Lsyl (bkA 3 2) 'anl))
						(g3 (list 'Lsyl (bkA 3 3) 'anl)))
					(with-dummies (aux1 aux2)
						(bkE 3
							`(!! opsUseNat i ,(bkA 3 1)
								(Lsyl orr (Lsyl (!! iex i) (iand (iand (iand anrl (mpbird (Lsyl word_ltCongL anrr) ,g2)) (mEqTrd (La1i (Taddeq1 bkS_enStart)) (mEqTrd (Daddcom (La1i bkS_nkNat) (mpbird (Lsyl bNatCong anrr) ,g1)) (Lsyl Taddeq1 anrr)))) (mpbird (Lsyl bkS_LnthCongJ anrr) ,g3))))))))))))
