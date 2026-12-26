# The row `leave`
(define-library (frontend lisp reader proof rowleave)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp reader proof leaving) F) frontend/lisp/reader/proof/leaving:)
		(prefix (only (frontend lisp reader proof leaveway) F) frontend/lisp/reader/proof/leaveway:)
		(only (frontend lisp reader proof leaveway) leave-way)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof ways) needs way-steps way-go)
		(only (frontend sx source tac) tset))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/rowleave"))
		(import-unit F frontend/lisp/reader/proof/leaving:F)
		(import-unit F frontend/lisp/reader/proof/leaveway:F)

		(define (steps-in i p) (if (= i 0) p (steps-in (- i 1) (snd p))))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define a-class 'blm_addSet)
		(define F (apply way-go (cons F leave-way)))

		# -- The list has room for 1 name for each 2 octets of the text and 2 more, and a row has more steps than that
		(theorem F lrlTodosIs ((A Q class)) "lrc_todos A Q = pAdd (lrc_undones A Q) (pAdd (pMul u10 Q) u20)" 'mEqId)
		(theorem F lrlLeaveSteps ((N T X U D Q E W class))
			(str #"(((pNat N /\ pNat X) /\ (pNat D /\ pNat Q)) /\ (pNat E /\ pNat W)) /\ ((~ paLT X N /\ ~ paLT T U) /\ (U = pAdd X D /\ T = pAdd N (pAdd (pMul u10 Q) u20))) -> "
				"~ paLT (pAdd (pMul u100000000 (ms (pAdd Q E))) W) (pAdd " (number-text (apply way-steps leave-way)) " (pAdd (pAdd D u40) W))") (proof (by lia :cert ((0 -1) (3 1) (1 1) (2 1)))))
		(theorem F lrlMostNat2 ((Q class)) "pNat Q -> pNat (lrc_mostSteps Q)" `(Lsyl lrc_stepsNat (iand Lid (sylc pAddNat (sylc pMulNat ,(n 2) Lid) ,(n 2)))))

		# -- The step of the loop without memory
		(theorem F lrlLeaveItemsC ((I J O N S Z B class)) "I = J -> lra_st I O N S Z B = lra_st J O N S Z B" (proof (by congr)))
		(theorem F lrlLeaveBlock ((X I O N S Z B Y class) (bound h t set)) #"X = lra_leave h t /\ Y = lra_st I O h t Z B -> lra_rowBlock X I O N S Z B Y"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8 d9 d10) `(orld (orrd ,(ex '(h t) 'Lid)))))
		(theorem F lrlLeaveStep ((x i y set) (bound r h t o n j z b set)) #"(x = lra_st i o n j z b /\ i = pr (lra_leave h t) r) /\ y = lra_st r o h t z b -> lra_step x y"
			`(!! opsUse w1 (La1i ,(tset '(6 h . t))) ,(ex '(w1 r o n j z b)
				`(iand (mEqTrd ,(fst (down 'anl)) (Lsyl lrlLeaveItemsC (mEqTrd ,(snd (down 'anl)) (sylc xPairEq (opsSym anr) ,refl)))) (orrd (Lsyl (!! lrlLeaveBlock h t) (iand anr ,(down 'anr))))))))

		# -- What `take-back` starts with, and what the loop goes on with
		(define goes #"(lrl_goesOn P L R A Q O Y T F x w K b /\ lrl_refuses P L R A Q K b)")
		(theorem F lrlLeaveMemC ((P L R B M N G S class) (b set)) "M = N -> (blp_ok P L R B M G b S <-> blp_ok P L R B N G b S)" (proof (by congr)))
		(theorem F lrlLeaveLeads ((P L R A Q O Y T F K class) (b x w set) (bound m set) (hA "xSet A") (hK "pNat K"))
			(str #"lrl_taken P L m A Q O Y T F x w (Tb1 u4) /\ " goes " -> blp_leads P L R (blm_word L bln_row_leave) m (sxd_from1 (cgr_w A mz)) b (pAdd (lrl_own Q) (lrl_left Q w K))")
			(open 'anl (list '(u1 n1 g1 k1 f1 x1 y1) (open 'anr (list '(s1 i1 o1 j1 z1 v1 b1)
				(open `(Lsyl (lrlLeaveOffAt xSetS) ,(snd (fst 'anr))) (list '(h2 t2 r2 a2 u2 k2 j2 l2) (open `(Lsyl lrlStayedHere ,(snd (fst 'anr))) (list '(e3) (open (down (snd (snd (snd 'anr)))) (list '(n3)
					(let* ((names (snd (downs 2 'anr))) (undone (fst (fst (fst names)))) (undone-low (snd (fst (fst names)))) (hidden (snd (snd (fst names)))) (scopes (fst (snd names)))
							(from-x `(Lsyl (lrl_scopesFrom ,a-class) ,scopes)) (x-nat (snd (fst from-x))) (from-u `(Lsyl lrl_hiddenFrom (iand ,x-nat ,hidden))) (u-nat (fst from-u)))
						(open `(Lmpd ,(snd from-u) (Lsyl (!! cgc_left d2) (iand ,x-nat ,u-nat))) (list '(d2)
							(let* ((goes (fst (downs 6 'anr))) (at (downs 4 'anr)) (left (downs 3 'anr)) (here (downs 2 'anr)) (number (down 'anr)) (names (snd left)) (d-nat '(Lsyl indNatCv anl)) (d-nat `(Lsyl indNatCv ,(fst 'anr))) (d-is (sym (snd 'anr)))
									(undone (down undone)) (undone-low (down undone-low)) (scopes (down scopes)) (from-x (down from-x)) (x-nat (down x-nat)) (from-u (down from-u))
									(is (fst (fst left))) (stayed (snd (fst left))) (ready (fst (fst here))) (nats `(Lsyl lrc_readyNats ,ready)) (consts `(Lsyl lrc_nat_consts_at ,nats)) (todos `(Lsyl lrc_nat_todos ,nats))
									(row (snd at)) (top (fst (fst (fst row)))) (item-nat (snd (fst (fst row)))) (below (snd (fst row))) (held (fst (snd row))) (stack (snd (snd row))) (low (snd `(Lsyl lrl_stackFrom ,stack)))
									(sizes `(Lsyl lrlLeaveLia (iand ,(fst `(Lsyl lrlStayedSizes ,stayed)) ,(snd is)))) (w-nat (fst (fst (fst sizes)))) (q-w `(iand ,(snd nats) ,w-nat)) (left-nat `(Lsyl (lrlLeftNat hK) ,q-w))
									(x-high `(Lsyl lrcPartsUpTo (iand (iand (iand ,x-nat ,(fst from-u)) ,todos) (iand ,(snd from-u) ,undone-low))))
									(lines `(iand (iand (iand ,x-nat ,(snd from-x)) ,x-high) (iand (iand ,item-nat ,low) (Lsyl lrcWaitLia (iand (iand ,consts ,item-nat) ,below)))))
									(area (snd `(Lsyl lrl_itemRoom (iand ,ready (iand ,item-nat (iand ,low ,below))))))
									(words `(Lsyl (lrl_itemWordsAt ,(num-set 9) xSetS xSetS xSetS xSetS xSetS xSetS) (iand ,item-nat ,held))) (from (fst (steps-in 5 words))) (bits (λ (p) `(Lsyl blm_loadBits ,p)))
									(state `(Lsyl (!! lrlLeaveState x1 n3 l2 k2 u1 s1 r2 h2 t2 o1 v1 b1 hA) (iand (iand (iand (iand ,(down 'anr) ,(downs 2 nats)) (iand ,(downs 2 lines) (iand (iand ,(downs 2 top) ,(downs 2 stack)) (iand ,(downs 2 scopes) ,(downs 2 (snd number)))))) anr) (iand ,(downs 2 (snd is)) ,(downs 2 stayed)))))
									(behind `(!! opsUse y2 (La1i ,(tset '((r2 . o1) (h2 . t2) v1 . b1))) (Lsyl (!! lrl_rowGoes m2 hK) (iand ,(downs 2 goes) (iand
										(iand ,state ,(downs 2 (snd sizes)))
										(orrd (Lsyl (!! lrlLeaveStep r2 h2 t2 o1 j1 z1 v1 b1) (iand (iand ,(downs 2 (fst (fst at))) ,(downs 2 (fst is))) anr))))))))
									(back `(Lsyl (!! lrl_takeBack m2 xSetS hA xSetS xSetS xSetS xSetS) (iand (iand
										(iand (iand (Lsyl lrl_readySteps (iand ,ready ,left-nat)) ,(snd here)) (iand (iand ,(fst number) (iand ,x-nat ,(snd from-x))) (iand ,(snd (fst names)) ,undone-low)))
										(!! iald m2 (exp ,behind))) (iand ,d-nat ,d-is))))
									(keyed `(((base D 64) . ,area) ((word X) . ,(bits from)) ((word U) . ,(bits undone)) ((load A "reader_todo" (at D 0)) . ,top) ((load D 40 X) . ,from) ((load A "reader_undone" U) . ,undone))))
								`(Lmpd (Lmpd (Lsyl (!! lrw_leave_in m2 xSetS) (iand (Lsyl lrc_readyWalk (iand ,ready (sylc pAddNat (sylc pAddNat ,d-nat ,(n 64)) ,left-nat)))
											(iand (!! iald m2 (exp (mpbid (Lsyl lrlLeaveMemC anr) ,(down back)))) ,(needs (list-ref leave-way 2) keyed))))
										(Lsyl (!! blr_upto x9 x8 xSetS) (iand (Lsyl blr_args1 ,(fst nats)) (iand (Lsyl (lrlOwnNat hK) ,q-w)
											(Lsyl lrlLeaveSteps (iand (iand (iand (iand ,(fst (fst from-x)) ,x-nat) (iand ,d-nat ,(snd nats))) (iand (Lsyl lrlMostNat2 ,(snd nats)) ,left-nat))
												(iand (iand ,(snd from-x) ,undone-low) (iand ,d-is (La1i lrlTodosIs)))))))))
									(Lsyl lrw_leave_go (Lsyl lrl_readyLayout ,ready))))))))))))))))))
		(theorem F lrlRowsLeave ((M L A class)) "lrc_rows M L A -> lrc_row M L A (Tb1 u4) bln_row_leave" (fst (steps-in 9 'Lid)))
		(theorem F pub lrl_rowLeave ((P L R A Q O Y T F K class) (b set) (hA "xSet A") (hK "pNat K")) "lrl_row P L R A Q O Y T F K (Tb1 u4) b"
			`(!! lrl_rowTaken m1 x1 w1 ,(num-set 9) hA hK (iani ,(bkM-nat 9) ,(bkM-lt 9 15)) lrlRowsLeave (!! lrlLeaveLeads m1 hA hK)))
))
