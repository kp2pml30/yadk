# The blocks of rank 0 in the records are blocks of instructions that have code and an address: the induction over the blocks to come
(define-library (backend baseline proof placed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) el-ex eqs)
		(only (backend baseline proof made) ands priced use-at with)
		(backend object proof tac)
		(prefix (only (backend baseline proof typed) F) backend/baseline/proof/typed:)
		(prefix (only (backend baseline proof bodied) F) backend/baseline/proof/bodied:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/placed"))
		(import-unit F backend/baseline/proof/typed:F)
		(import-unit F backend/baseline/proof/bodied:F)
		(define str string-append)
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define (sym p) `(opsSym ,p))
		(define per "(Tb1 (Tb1 (Tb1 u10)))")
		(define (upto a m) (str "(pAdd " a " (pMul " per " " m "))"))

		# --Labels for a set go also for another set of the same blocks
		(define same-blocks "A. b (bly_has D b <-> bly_has E b)")
		(theorem F ble_hasBothC ((D E X Y class)) "X = Y -> ((bly_has D X <-> bly_has E X) <-> (bly_has D Y <-> bly_has E Y))" (proof (by congr)))
		(theorem F ble_hasAs ((D E class) (m set) (bound b set)) (str same-blocks " -> (bly_has D (natv m) <-> bly_has E (natv m))")
			(named (use-at 'b 'sxd_natvSet 'Lid '(mpbid (Lsyl ble_hasBothC anr) anl))))
		(theorem F ble_onOver ((D E L M class) (bound b set)) (str same-blocks " -> bly_on E L M -> bly_on D L M")
			(named `(exp (!! ialda m (Lmpd (iand ,(from 0 'anr 'anl) (mpbid (Lsyl (!! ble_hasAs b) ,(from 0 'anl 'anl)) ,(from 0 'anr 'anr))) (Lsyl (!! bly_onAt m) ,(from 0 'anl 'anr)))))))
		(theorem F ble_offOver ((D E L M class) (bound b set)) (str same-blocks " -> bly_off D L M -> bly_off E L M")
			(named `(exp (!! ialda m (Lmpd (iand ,(from 0 'anr 'anl) (mtbird (Lsyl (!! ble_hasAs b) ,(from 0 'anl 'anl)) ,(from 0 'anr 'anr))) (Lsyl (!! bly_offAt m) ,(from 0 'anl 'anr)))))))
		(theorem F ble_laidOver ((D E class) (bound n b set) (P (wff n))) (str same-blocks " -> bly_laid D n P -> bly_laid E n P")
			(named `(!! alimd l (imim2d (!! eximd m (exp (iand (iand ,(from 0 'anr 'anl 'anl) (Lmpd ,(from 0 'anr 'anl 'anr) (Lsyl (!! ble_offOver b) anl)))
				(Lmpd ,(from 0 'anr 'anr) (Lsyl (!! alimd n (exp (exp (Lmpd (iand ,(from 0 'anr 'anl) (Lmpd ,(from 0 'anr 'anr) (Lsyl (!! ble_onOver b) ,(from 1 'anl)))) ,(from 0 'anl 'anr))))) anl)))))))))

		# --The blocks to come are those that `D` has with 0
		(define those-row #"(pr b mz e. D /\ w = mz)")
		(def F ble_those ((D class) (dummy b w set)) class (str "relationClass b w " those-row))
		(theorem F ble_thoseRowC ((D class) (b w a c set)) (str #"b = a /\ w = c -> (" those-row #" <-> (pr a mz e. D /\ c = mz))") (proof (by congr)))
		(theorem F ble_thoseAt ((D class) (b w set)) (str "iterEdge b w (ble_those D) <-> " those-row)
			(named `(!! relationAt i1 y1 @ exp @ Lsyl ble_thoseRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F ble_thoseIs ((D class) (b w set)) (str "pr b w e. ble_those D <-> " those-row) '(ax_mp ble_thoseAt (ax_mp xEdge bitr3)))
		(theorem F ble_thoseHas ((D class) (b set)) "bly_has (ble_those D) b <-> pr b mz e. D"
			(named `(ibii (!! eex w (Lsyl anl (bi1i ble_thoseIs))) (!! xPut w ,(num 0) (Lsyl (bi2i ble_thoseIs) (iand anl anr))))))
		(theorem F ble_loneHas ((b c set)) "bly_has (yb_set mz b mz) c <-> c = b"
			(named `(ibii (!! eex w (Lsyl (eori anl (Lsyl (!! blt_noEl u) anr)) (bi1i (smSetAt xSetS xSetS))))
				(!! xPut w ,(num 0) (Lsyl (bi2i (smSetAt xSetS xSetS)) (orld (iand anl anr)))))))
		(theorem F ble_loneOnly ((B class) (b set)) "b = B -> bly_only (yb_set mz b mz) B"
			(named `(iand (mpbid (Lsyl bly_hasC Lid) (La1i (ax_mp mEqId (bi2i ble_loneHas)))) (!! iald c (exp ,(tr '(Lsyl (bi1i ble_loneHas) anr) 'anl))))))
		(define (one-more dir) `(,dir (smSetAt xSetS ,(num 0))))
		(theorem F ble_moreThose ((d b set) (bound c set)) "A. c (bly_has (blm_and (yb_set mz b mz) (ble_those d)) c <-> bly_has (ble_those (yb_set d b mz)) c)"
			(named `(!! ax_gen c (ibii
				(Lsyl (bi2i ble_thoseHas) (Lsyl ,(one-more 'bi2i) (casesd (exp (orld (iand anr ,same)))
					(exp (orrd (iand anr (Lmpd (Lsyl bly_hasBoth anl) (eord (exp (sylc absurd ,(from 1 'anr) (Lsyl (bi1i ble_loneHas) anr))) (exp (Lsyl (bi1i ble_thoseHas) anr))))))))))
				(Lsyl (eori (Lsyl bly_hasLeft (Lsyl (bi2i ble_loneHas) anl)) (Lsyl bly_hasRight (Lsyl (bi2i ble_thoseHas) anr))) (Lsyl ,(one-more 'bi1i) (bi1i ble_thoseHas)))))))
		(theorem F ble_apartThose ((d b set)) "~ pr b mz e. d -> bly_apart (yb_set mz b mz) (ble_those d)"
			(named '(!! ialda c (mtbird (La1i ble_thoseHas) (mtbird (Lsyl ble_elClass (Lsyl (bi1i ble_loneHas) anr)) anl)))))

		# --With the labels `L` each block that `D` has with 0 has an address
		(define (addressed d) (str "A. b (pr b mz e. " d " -> E. x blt_address L b x)"))
		(def F ble_addressed ((D L class) (dummy b x set)) wff (addressed "D"))
		(theorem F ble_addressedNone ((L class)) "ble_addressed mz L" (named '(!! ax_gen b (!! blt_noEl u))))
		(theorem F ble_someC ((L X class) (c b x set)) #"c = b /\ x = X -> (blt_address L c x <-> blt_address L b X)" (proof (by congr)))
		(theorem F ble_addressedMore ((L X class) (d b set) (hX "xSet X")) #"blt_address L b X /\ ble_addressed d L -> ble_addressed (yb_set d b mz) L"
			(named `(!! iald c (exp (Lmpd (Lsyl ,(one-more 'bi1i) anr) (eord
				(exp (!! xPut x hX (mpbird (Lsyl ble_someC (iand ,(from 1 'anr 'anl) anr)) ,(from 3 'anl))))
				(exp (Lmpd (Lsyl anr anr) (Lsyl (!! eal c) ,(from 2 'anr))))))))))

		# --A row of blocks, wherever it begins below `L`: `D` has the blocks, which are the instructions `T` to `M`
		(define (is q s d h r i x rn j) (str "(blt_is " q " " s " " d " " h " " r " " i " " x " " rn " " j ")"))
		(def F ble_rowing ((Z Rr En D R X Y T M S G H A J class) (dummy l set)) wff
			(str #"(pNat J /\ ~ paLT " (upto "A" "M") " " (upto "J" "T") #") /\ bly_laid (ble_those D) l (bly_code l Z Rr En " (is "u1" "S" "G" "H" "R" "A" "X" "Y" "J") #" A J /\ ble_addressed D l)"))
		(define (row-at d r x y t m j) (str "ble_rowing Z Rr En " d " " r " " x " " y " " t " " m " s g h a " j))
		(define (room a t m) (str "(pNat " a #" /\ ~ paLT " (upto "L" t) " " (upto a m) ")"))
		(def F ble_row ((Z Rr En L D R X Y T M class) (dummy s g h a j set)) wff
			(str "A. s A. g A. h A. a (" (room "a" "T" "M") " -> E. j " (row-at "D" "R" "X" "Y" "T" "M" "j") ")"))
		(theorem F ble_rowUse ((Z Rr En L D R X Y T M class) (bound s g h a j set)) (str #"ble_row Z Rr En L D R X Y T M /\ " (room "a" "T" "M") " -> E. j " (row-at "D" "R" "X" "Y" "T" "M" "j"))
			'(Lmpd anr (Lsyl (!! eal a) (Lsyl (!! eal h) (Lsyl (!! eal g) (Lsyl (!! eal s) anl))))))
		(define (row-for s g h a) (str "(" (room a "T" "M") " -> E. j ble_rowing Z Rr En D R X Y T M " s " " g " " h " " a " j)"))
		(theorem F ble_rowForC ((Z Rr En L D R X Y T M S G H A class) (s g h a set) (bound j set))
			(str #"(s = S /\ g = G) /\ (h = H /\ a = A) -> (" (row-for "s" "g" "h" "a") " <-> " (row-for "S" "G" "H" "A") ")") (proof (by congr)))
		(theorem F ble_rowFor ((Z Rr En L D R X Y T M S G H A class) (bound j set) (hS "xSet S") (hG "xSet G") (hH "xSet H"))
			(str #"ble_row Z Rr En L D R X Y T M /\ " (room "A" "T" "M") " -> E. j ble_rowing Z Rr En D R X Y T M S G H A j")
			(named `(Lmpd anr (!! opsUse s1 (La1i hS) (!! opsUse g1 (La1i hG) (!! opsUse h1 (La1i hH) (!! opsUse a1 (Lsyl ble_natSet ,(from 3 'anr 'anl))
				(mpbid (Lsyl (!! ble_rowForC j) (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4))))
					(Lsyl (!! eal a1) (Lsyl (!! eal h1) (Lsyl (!! eal g1) (Lsyl (!! eal s1) ,(from 4 'anl)))))))))))))
		(theorem F ble_rowAtC ((Z Rr En D R X Y T M J class) (s g h a j set)) (str "j = J -> (" (row-at "D" "R" "X" "Y" "T" "M" "j") " <-> " (row-at "D" "R" "X" "Y" "T" "M" "J") ")") (proof (by congr)))
		(theorem F ble_rowAtIs ((Z Rr En D R X Y T M class) (s g h a set) (bound n j set)) (str (row-at "D" "R" "X" "Y" "T" "M" "n") " -> E. j " (row-at "D" "R" "X" "Y" "T" "M" "j"))
			'(!! xPut j xSetS (mpbird (Lsyl ble_rowAtC anr) anl)))
		(theorem F ble_notSelf ((T class)) "pNat T -> ~ paLT T T" (proof (by lia)))
		(theorem F ble_noneLia ((A T class)) (str #"pNat A /\ pNat T -> ~ paLT " (upto "A" "T") " " (upto "A" "T")) (proof (by lia)))
		(theorem F ble_rowNone ((Z Rr En L T class) (bound y set)) "pNat T -> ble_row Z Rr En L mz y mz y T T"
			(named `(!! iald s (!! iald g (!! iald h (!! ialda a (!! xPut j xSetS (mpbird (Lsyl ble_rowAtC anr)
				(iand (iand ,(from 1 'anr 'anl) (Lsyl ble_noneLia (iand ,(from 1 'anr 'anl) ,(from 1 'anl)))) (!! bly_laidNone l (iand (Lsyl (!! bly_liesNone s g h y a) ,(from 2 'anr 'anl)) (La1i ble_addressedNone))))))))))))

		# --A block before a row: its body has code from `a` to `c`
		(theorem F ble_blockGoes ((Z Rr En T K class) (bound k d h r c y a j set))
			#"ble_coded Z Rr En d r y c T K /\ (sx_isList sxt_BTy k /\ pNat a) -> E. j ble_coding Z Rr En d r y c T K (bl_enter k) h a j"
			'(Lsyl (!! ble_codedAt s1 h a1 j(ax_mp ws_setSet bl_enterSet)) (iand anl (iand (Lsyl abl_enterOk (Lsyl anl anr)) (Lsyl anr anr)))))
		(theorem F ble_codeOrder ((Z Rr En X A B class) (bound l set)) "A. l (bly_labels l -> bly_code l Z Rr En X A B) -> ~ paLT B A"
			(named (use-at 'l 'sx_noLabel_set 'Lid '(Lsyl (Lsyl anr (!! bly_liesOrder v)) (Lmpd (mpbird (Lsyl bly_labelsC anr) (La1i bly_labelsNone)) anl)))))
		(define facts (str #"((((pNat a /\ pNat c) /\ (pNat T /\ pNat S)) /\ ((pNat K /\ pNat M) /\ pNat L)) /\ (((~ paLT S T /\ ~ paLT c a) /\ ~ paLT M K) /\ (~ paLT " (upto "a" "K") " " (upto "c" "S") #" /\ ~ paLT " (upto "L" "T") " " (upto "a" "M") ")))"))
		(theorem F ble_roomLia ((a c T S K M L class)) (str facts " -> ~ paLT " (upto "L" "K") " " (upto "c" "M")) (proof (by lia :cert ((3 1) (4 1) (0 135)))))
		(theorem F ble_startLia ((a c T S K M L class)) (str facts " -> ~ paLT L a") (proof (by lia :cert ((1 1) (3 1) (4 1) (2 135) (0 135)))))
		(define span-facts (str #"((a = mz /\ pNat j) /\ ((pNat T /\ pNat S) /\ (pNat K /\ pNat M))) /\ ((~ paLT S T /\ ~ paLT M K) /\ ~ paLT " (upto "a" "K") " " (upto "j" "S") ")"))
		(theorem F ble_spanFalse ((a j T S K M class)) (str "(" span-facts #") /\ paLT M T -> paLT mz mz") (proof (by lia :cert ((3 1) (1 135) (2 135) (4 135) (0 1)))))
		(theorem F ble_spanLia ((a j T S K M class)) (str span-facts " -> ~ paLT M T") '(mtd (La1i (ordIrrefl pZeroNat)) (exp ble_spanFalse)))
		(theorem F ble_rowLia ((a c j T S K M L class)) (str "(" facts #" /\ (pNat j /\ ~ paLT " (upto "c" "M") " " (upto "j" "K") ")) -> ~ paLT " (upto "a" "M") " " (upto "j" "T")) (proof (by lia :cert ((5 1) (0 135) (3 1)))))
		(theorem F ble_placeLia ((Z L a class)) #"((pNat Z /\ pNat L) /\ paLT (pAdd Z L) u100000000) /\ (pNat a /\ ~ paLT L a) -> paLT (pAdd Z a) u100000000" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F ble_addressC ((N X Y A class)) "X = Y -> (blt_address N X A <-> blt_address N Y A)" (proof (by congr)))
		(theorem F ble_startAtC ((A class) (l f o b set)) #"o = b -> ((blt_starts f o /\ blt_address l o A) <-> (blt_starts f b /\ blt_address l b A))" (proof (by congr)))
		(theorem F ble_startAt ((A class) (l f b set) (bound o set)) #"blt_starts f b /\ blt_address l b A -> E. o (blt_starts f o /\ blt_address l o A)"
			'(!! xPut o xSetS (mpbird (Lsyl ble_startAtC anr) anl)))

		(def F ble_enters ((En class) (dummy h f e x o v set)) wff "A. h A. f A. e A. x A. o (blt_starts f o -> E. v pr (pr h (blt_with f e x)) v e. En)")
		(theorem F ble_entersAt ((En class) (bound h f e x o v set)) #"ble_enters En /\ blt_starts f o -> E. v pr (pr h (blt_with f e x)) v e. En"
			'(Lmpd anr (Lsyl (!! eal o) (Lsyl (!! eal x) (Lsyl (!! eal e) (Lsyl (!! eal f) (Lsyl (!! eal h) anl)))))))
		(define base #"((pNat Z /\ pNat L) /\ paLT (pAdd Z L) u100000000)")
		(define block-numbers #"((pNat b /\ (pNat T /\ pNat S)) /\ ((pNat K /\ pNat M) /\ (~ paLT S T /\ ~ paLT M K)))")
		(define block-body #"((ble_coded Z Rr En d r y c S K /\ blt_params k e x d) /\ (blt_starts f b /\ ble_enters En))")
		(define block-rest #"(~ pr b mz e. w /\ ble_row Z Rr En L w y i z K M)")
		(define made "(blm_and (blt_block f k c) (blm_and mz i))")
		(define block-hyps (str "((" base #" /\ " block-numbers #") /\ (" block-body #" /\ " block-rest "))"))
		(define (block-lies g)
			(str "((" "bly_code l Z Rr En " (is "mz" "(bl_enter k)" "d" "h1" "r" "a" (str "(pr c " g ")") "y" "j") #" a j /\ bly_code l Z Rr En " (is "u1" "s" "g1" "h" "y" "j" "i" "z" "n") #" j n) /\ (((E. o (blt_starts f o /\ blt_address l o (pAdd Z a)) /\ blt_params k e x d) /\ pr (pr h (blt_with f e x)) h1 e. En)) -> bly_code l Z Rr En "
				(is "u1" "s" "g1" "h" "(pr (blt_with f e x) r)" "a" (str "(blm_and (blt_block f k c) (blm_and " g " i))") "z" "n") " a n)"))
		(theorem F ble_blockLiesC ((Z Rr En class) (l k d h1 r a c y j s g1 h i z n f e x u set) (bound o set)) (str "u = mz -> ((" (block-lies "u") ") <-> (" (block-lies "mz") "))") (proof (by congr)))
		(theorem F ble_blockLies ((Z Rr En class) (bound l k d h1 r a c y j s g1 h i z n f e x o set)) (block-lies "mz")
			(named `(ax_mp tru (!! opsUse u (La1i ,(num 0)) (mpbid (Lsyl (!! ble_blockLiesC o) anr) (La1i (!! bly_liesBlock s g1 h f e x r a n c u z j y k d i h1 o)))))))
		(define (hyp . path) (λ (d) (apply from (append (list d 'anl 'anl) path))))
		(define the-base (hyp 'anl 'anl)) (define nat-b (hyp 'anl 'anr 'anl 'anl)) (define nat-ts (hyp 'anl 'anr 'anl 'anr)) (define nat-km (hyp 'anl 'anr 'anr 'anl)) (define orders (hyp 'anl 'anr 'anr 'anr))
		(define coded-body (hyp 'anr 'anl 'anl 'anl)) (define params (hyp 'anr 'anl 'anl 'anr)) (define starts (hyp 'anr 'anl 'anr 'anl)) (define entered (λ (d) (from d 'anl 'anr)))
		(define fresh (hyp 'anr 'anr 'anl)) (define rest-row (hyp 'anr 'anr 'anr))
		(define enter `(Lsyl (!! ble_entersAt h f e x b h1) (iand ,(pth 'anr 'anl 'anr 'anr) ,(pth 'anr 'anl 'anr 'anl))))
		# the context is ((the hypotheses /\ what `En` gives for the block) /\ the place a with its room), then 1 the end j of the body and 2 the end n of the row
		(theorem F ble_rowMore ((Z Rr En L T S K M class) (bound k d r c y e x f b w i z set))
			(str block-hyps " -> ble_row Z Rr En L (yb_set w b mz) (pr (blt_with f e x) r) " made " z T M")
			(let* ((nat-a (λ (d) (from d 'anr 'anl)))
					(facts (λ (d) (let ((j (λ steps (apply from (cons (- d 1) (cons 'anr steps))))))
						`(iand (iand (iand (iand ,(nat-a d) ,(j 'anl 'anl)) ,(nat-ts d)) (iand ,(nat-km d) ,(pth (the-base d) 'anl 'anr)))
							(iand (iand (iand ,(fst (orders d)) (Lsyl (!! ble_codeOrder l) ,(j 'anr))) ,(snd (orders d))) (iand ,(j 'anl 'anr) ,(from d 'anr 'anr)))))))
					(address-at (λ (d)
						`(iand (iand (Lsyl ble_loneOnly ,(sym (from (- d 3) 'anr 'anr))) (iand ,(from (- d 3) 'anr 'anl) ,(from (- d 4) 'anr 'anl)))
							(iand ,(from (- d 4) 'anr 'anr) (Lsyl ble_placeLia (iand ,(the-base d) (iand ,(nat-a d) (Lsyl ble_startLia ,(facts d)))))))))
					(address `(mpbid (Lsyl ble_addressC ,(from 2 'anr 'anr)) ,(from 0 'anr 'anr 'anl))))
				(named `(!! iald s (!! iald g1 (!! iald h ,(with 'h1 enter `(!! ialda a
					,(with 'j `(Lsyl (!! ble_blockGoes k d h1 r c y a j) (iand ,(coded-body 0) (iand ,(pth (params 0) 'anl 'anl 'anl) ,(nat-a 0))))
						(with 'n `(Lsyl (!! ble_rowUse s g1 h j n) (iand ,(rest-row 1) (iand ,(from 0 'anr 'anl 'anl) (Lsyl ble_roomLia ,(facts 1)))))
							(with 'b1 `(Lsyl ble_natvOf ,(nat-b 2))
								(with 'p1 `(Lsyl ble_natvOf (sylc pAddNat ,(pth (the-base 3) 'anl 'anl) ,(nat-a 3)))
									`(Lsyl (!! ble_rowAtIs n j2) (iand (iand ,(from 2 'anr 'anl 'anl) (Lsyl ble_rowLia (iand ,(facts 4) ,(from 2 'anr 'anl))))
										(Lmpd (Lmpd (Lsyl (!! bly_laidAnd l) (iand (Lsyl ble_apartThose ,(fresh 4)) (iand (Lsyl (!! bly_laidLabel l) ,(address-at 4)) ,(from 2 'anr 'anr)))) (La1i (ax_mp (!! ble_moreThose c1) (!! ble_laidOver l c1))))
											(!! bly_laidOn l (iand
												(Lsyl (!! ble_blockLies l k d h1 r a c y j s g1 h i z n f e x o) (iand
													(iand (Lmpd ,(from 0 'anr 'anl) (Lsyl (!! eal l) ,(from 4 'anr 'anr))) ,(from 0 'anr 'anr 'anr 'anl))
													(iand (iand (Lsyl ble_startAt (iand ,(starts 5) ,address)) ,(params 5)) ,(entered 5))))
												(Lsyl (ble_addressedMore blm_addSet) (iand ,address ,(from 0 'anr 'anr 'anr 'anr))))))))))))))))))))
		(theorem F ble_spanOf ((Z Rr En L T S K M class) (bound k d r c y e x f b w i z set)) (str block-hyps " -> ~ paLT M T")
			(named (with 'h1 enter `(!! opsUse a (La1i ,(num 0)) ,(with 'j `(Lsyl (!! ble_blockGoes k d h1 r c y a j) (iand ,(coded-body 0) (iand ,(pth (params 0) 'anl 'anl 'anl) (mpbird (Lsyl blq_natC anr) (La1i pZeroNat)))))
				`(Lsyl ble_spanLia (iand (iand (iand ,(from 1 'anr) ,(from 0 'anr 'anl 'anl)) (iand ,(nat-ts 1) ,(nat-km 1))) (iand ,(orders 1) ,(from 0 'anr 'anl 'anr)))))))))

		# --All that is known of the blocks from the octet `P` to the cursor `V`: for the items y behind them there are those from `P` on, and the blocks x
		(define (known r x y t m) (str "((pr P " r #" e. Fs /\ ~ paLT " m " " t #") /\ ble_row Z Rr En L D " r " " x " " y " " t " " m ")"))
		(define (rows q m) (str "((V = blv_at " q " " m #" /\ (pNat " q #" /\ pNat " m #")) /\ A. y (pr " q " y e. Fs -> E. r E. x " (known "r" "x" "y" "T" m) "))"))
		(def F ble_rows ((Z Rr En Fs L D V P T class) (dummy q m y r x set)) wff (str "E. q E. m " (rows "q" "m")))
		(theorem F ble_rowsC ((Z Rr En Fs L D V P T class) (q m a b set) (bound y r x set)) (str #"a = q /\ b = m -> (" (rows "a" "b") " <-> " (rows "q" "m") ")") (proof (by congr)))
		(theorem F ble_rowsIs ((Z Rr En Fs L D V P T class) (q m set) (bound a b y r x set)) (str (rows "q" "m") " -> ble_rows Z Rr En Fs L D V P T")
			`(!! xPut a xSetS (!! xPut b xSetS (mpbird (Lsyl (!! ble_rowsC y r x) (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(def F ble_placed ((Z Rr En Fs L U D V class) (dummy p t set)) wff #"A. p A. t ((U = blv_at p t /\ (pNat p /\ pNat t)) -> ble_rows Z Rr En Fs L D V p t)")
		(theorem F ble_placedAt ((Z Rr En Fs L U D V class) (bound p t set)) #"ble_placed Z Rr En Fs L U D V /\ (U = blv_at p t /\ (pNat p /\ pNat t)) -> ble_rows Z Rr En Fs L D V p t"
			'(Lmpd anr (Lsyl (!! eal t) (Lsyl (!! eal p) anl))))
		(theorem F ble_knownC ((Z Rr En Fs L D P T R X class) (m y r x set)) (str #"r = R /\ x = X -> (" (known "r" "x" "y" "T" "m") " <-> " (known "R" "X" "y" "T" "m") ")") (proof (by congr)))
		(theorem F ble_knownIs ((Z Rr En Fs L D P T R X class) (m y set) (bound r x set)) (str #"(xSet R /\ xSet X) /\ " (known "R" "X" "y" "T" "m") " -> E. r E. x " (known "r" "x" "y" "T" "m"))
			`(!! ble_putOn r (Lsyl anl anl) (!! ble_putOn x (Lsyl anr ,(from 1 'anl)) (mpbird (Lsyl ble_knownC (iand ,(at 2 1) anr)) ,(from 2 'anr)))))
		(define (row-from y a b) (str "(pr q " y " e. Fs -> E. " a " E. " b " " (known a b y "T" "m") ")"))
		(theorem F ble_rowFromC ((Z Rr En Fs L D P T class) (q m y z set) (bound a b set)) (str "y = z -> (" (row-from "y" "a" "b") " <-> " (row-from "z" "a" "b") ")") (proof (by congr)))
		(theorem F ble_rowFrom ((Z Rr En Fs L D P T class) (q m z set) (bound y a b r x set)) (str "A. y " (row-from "y" "a" "b") #" /\ pr q z e. Fs -> E. r E. x " (known "r" "x" "z" "T" "m"))
			`(Lsyl (!! eex a (!! eex b (Lsyl (!! ble_knownIs r x) (iand (La1i (iani xSetS xSetS)) Lid)))) (Lmpd anr ,(use-at 'y 'xSetS 'anl '(mpbid (Lsyl (!! ble_rowFromC a b) anr) anl)))))
		(theorem F ble_placedNone ((Z Rr En Fs L class) (u set)) "T. -> ble_placed Z Rr En Fs L u mz u"
			(named `(!! iald p (!! ialda t (Lsyl (!! ble_rowsIs a1 b1 y r x) (iand anr (!! ialda y (Lsyl (!! ble_knownIs r x) (iand (La1i (iani xSetS ,(num 0)))
				(iand (iand anr (Lsyl ble_notSelf ,(from 0 'anl 'anr 'anr 'anr))) (Lsyl ble_rowNone ,(from 0 'anl 'anr 'anr 'anr))))))))))))

		# --1 block before others
		(define start-put "(blv_put mz mz mz b mz mz mz)")
		(theorem F ble_startsC ((B class) (n a c d v set)) #"n = mz /\ (a = mz /\ (c = mz /\ (d = mz /\ v = mz))) -> blt_put blc_op_block n a B c d v = blt_put blc_op_block mz mz B mz mz mz" (proof (by congr)))
		(theorem F ble_startsIs ((f b set)) (str "f = " start-put " -> blt_starts f b")
			(named (foldr (λ (x p) `(!! xPut ,x ,(num 0) ,p)) (tr (up 5) (sym `(Lsyl ble_startsC ,(ands (map (λ (k) (at 5 k)) (iota 1 1 6)))))) '(n1 a1 c1 d1 v1))))
		(theorem F ble_startsLow ((f b set)) (str "f = " start-put " -> ble_low f") `(ble_lowPut ,(num 0) ,(num 0) ,(num 0) xSetS ,(num 0) ,(num 0) ,(num 0) ,(priced 0)))
		(theorem F ble_blockHas ((P class) (b s k set) (bound x set)) "A. x (pr b x e. P <-> x = pr s k) -> bly_has P b"
			(use-at 'x '(xSetP xSetS xSetS) 'Lid '(Lsyl (ble_hasIn xSetS) (mpbird anl anr))))
		(theorem F ble_startSet ((b set)) (str "xSet " start-put) (pS (num 0) (num 0) (num 0) 'xSetS (num 0) (num 0) (num 0)))
		(theorem F ble_kindsC ((O U W S E class) (bound j u y set))
			#"U = W -> (A. j A. u (paLT j E /\ pr (ms j) u e. S -> E. y (blv_item O U j y /\ blv_kind mz u y)) <-> A. j A. u (paLT j E /\ pr (ms j) u e. S -> E. y (blv_item O W j y /\ blv_kind mz u y)))" (proof (by congr)))
		(theorem F ble_kindsAt ((O U S E class) (p t set) (bound j u y set))
			#"U = blv_at p t /\ A. j A. u (paLT j E /\ pr (ms j) u e. S -> E. y (blv_item O U j y /\ blv_kind mz u y)) -> ble_kinds O S E p t" '(mpbid (Lsyl (!! ble_kindsC j u y) anl) anr))
		(theorem F ble_nextAt ((O R E V class) (p t set)) "blv_record O (blv_at p t) R E V -> V = blv_at (pAdd (pAdd p u40) (pMul u8 E)) (pAdd t (ms E))" (named '(Lsyl anl ble_recordAt)))
		(theorem F ble_moreLia ((t e m class)) #"(pNat t /\ pNat e) /\ m = pAdd t (ms e) -> ~ paLT m t" (proof (by lia :cert ((0 -1)))))
		(theorem F ble_madeSet ((f b k c i set)) (str "blt_starts f b -> xSet " made)
			`(Lsyl bly_andSets (iand bly_blockSet (La1i (ax_mp (iani ,(num 0) xSetS) bly_andSets)))))
		(define given (str #"((ble_gathers O P Fs /\ ble_enters En) /\ " base ")"))
		(define block-text (λ (s k e w)
			(str "((A. x (pr b x e. P <-> x = pr " s " " k #") /\ (blv_record O u " start-put " " e " " w #" /\ (blv_isFew " e #" /\ blv_row " s " u1 " e #"))) /\ (A. j A. t (paLT j " e #" /\ pr (ms j) t e. " s #" -> E. x (blv_item O u j x /\ blv_kind mz t x)) /\ sx_ind (blv_bodyRule O P mz) (blv_isBody " w " " s " " k " v)))")))
		(theorem F ble_blockIs ((O P class) (u b v set) (bound s k e w x j t set)) (str "blv_block O P mz u b v -> E. s E. k E. e E. w " (block-text "s" "k" "e" "w")) 'Lid)
		(theorem F ble_placedMore ((O P Z Rr En Fs L class) (bound u b d w v set))
			(str "((" given #" /\ pNat b) /\ ((~ pr b mz e. d /\ blv_block O P mz u b w) /\ ble_placed Z Rr En Fs L w d v)) -> ble_placed Z Rr En Fs L u (yb_set d b mz) v")
			(let* ((g (λ (d . path) (apply from (append (list d 'anl) path)))) (place (λ (d) (from d 'anr))) (block (λ (d . path) (apply from (append (list d 'anr) path))))
					# 1 to 5 are s1 k1 e w1 and f, then z1 m1, l1, k d1, z2 m2, q m
					(rec (λ (d) `(mpbird (Lsyl ble_recC (iand ,(from d 'anr) ,same)) ,(block (+ d 1) 'anl 'anr 'anl))))
					(rec-at (λ (d) `(mpbid (Lsyl ble_atC ,(pth (place (+ d 5)) 'anl)) ,(rec d))))
					(nat-e (λ (d) `(Lsyl anr (Lsyl ble_recordFields ,(rec-at d)))))
					(few (λ (d) `(iand (iand ,(block (+ d 1) 'anl 'anr 'anr) (Lsyl (!! ble_kindsAt j1 t1 x) (iand ,(pth (place (+ d 5)) 'anl) ,(block (+ d 1) 'anr 'anl)))) ,(pth (place (+ d 5)) 'anr 'anl)))))
				(named `(!! iald p (!! ialda t
					,(with 's1 `(Lsyl (!! ble_blockIs s1 k1 e w1 x j1 t1) ,(g 0 'anr 'anl 'anr)) (with 'k1 'anr (with 'e 'anr (with 'w1 'anr
						`(!! opsUse f (La1i ble_startSet)
							,(with 'z1 `(Lsyl ble_cursorOf (iand ,(rec 0) ,(place 5))) (with 'm1 'anr
								(with 'l1 `(Lsyl ble_listSet (iand ,(nat-e 2) (Lsyl ble_typedFull ,(few 2))))
									(with 'k `(Lsyl (!! ble_typed k d1) (iand ,(few 3) anr)) (with 'd1 'anr
										(with 'z2 `(Lsyl (!! ble_bodiedAt z1 m1) (iand (Lsyl (ble_bodyMeant xSetS xSetS xSetS xSetS) (iand (iand ,(g 10 'anl 'anl 'anl 'anl) ,(g 10 'anl 'anl 'anr 'anl 'anl)) ,(block 6 'anr 'anr))) ,(from 3 'anr)))
											(with 'm2 'anr
												(with 'q `(Lsyl (!! ble_placedAt z2 m2) (iand ,(g 12 'anr 'anr) ,(from 0 'anr 'anl))) (with 'm 'anr
													`(Lsyl (!! ble_rowsIs a1 b1 z r9 x9) (iand ,(from 0 'anr 'anl) (!! ialda z
														,(with 'y `(Lsyl ble_rowFrom (iand ,(from 1 'anr 'anr) anr)) (with 'i 'anr
															(with 'r `(Lsyl (ble_behindUse xSetS) (iand ,(from 5 'anr 'anr) (iand ,(from 7 'anr 'anr) ,(from 0 'anr 'anl 'anl)))) (with 'c 'anr
																`(Lsyl (!! ble_knownIs r9 x9) (iand
																	(iand (La1i (xSetP (xSetP xSetS (xSetP xSetS xSetS)) xSetS)) (Lsyl ble_madeSet (Lsyl ble_startsIs ,(from 14 'anr))))
																	,(let ((hyps `(iand
																			(iand ,(g 19 'anl 'anl 'anr) (iand (iand ,(g 19 'anl 'anr) (iand ,(pth (place 19) 'anr 'anr) ,(from 12 'anr 'anr 'anr)))
																				(iand (iand ,(from 7 'anr 'anl 'anr 'anr) ,(from 5 'anr 'anl 'anr 'anr)) (iand (Lsyl ble_moreLia (iand (iand ,(pth (place 19) 'anr 'anr) ,(nat-e 14))
																						(Lsyl ble_cursorInj (iand (iand ,(from 12 'anr 'anl) (Lsyl ble_nextAt ,(rec-at 14))) (Lsyl ble_cursorNat (iand ,(pth (place 19) 'anr) ,(nat-e 14)))))))
																					,(from 2 'anr 'anl 'anr)))))
																			(iand (iand (iand (Lsyl anl ,(from 0 'anr 'anr)) ,(from 9 'anr 'anl)) (iand (Lsyl ble_startsIs ,(from 14 'anr)) ,(g 19 'anl 'anl 'anl 'anr))) (iand ,(g 19 'anr 'anl 'anl) ,(from 2 'anr 'anr))))))
																		`(iand (iand (Lmpd (iand (iand (iand (mpbid (Lsyl ble_toC ,(from 12 'anr 'anl)) ,(rec-at 14)) ,(pth (place 19) 'anr 'anl)) (iand (Lsyl ble_typedFull ,(few 14)) (iand (Lsyl ble_startsLow ,(from 14 'anr))
																						(Lsyl (ble_startSays xSetS) (iand ,(from 14 'anr) (Lsyl (!! ble_blockHas x) ,(block 15 'anl 'anl))))))) (iand ,(from 11 'anr) ,(from 0 'anr 'anl 'anl)))
																					(Lsyl (!! ble_gather p t f e z1 m1 l1 r) ,(g 19 'anl 'anl 'anl 'anl)))
																				(Lsyl (!! ble_spanOf k d1 r c y e l1 f b d i z) ,hyps))
																			(Lsyl (!! ble_rowMore k d1 r c y e l1 f b d i z) ,hyps)))))))))))))))))))))))))))))))

		# --All blocks: a member of the relation is ready if what it needs is
		(define (numbered d) (str "A. b (pr b mz e. " d " -> pNat b)"))
		(define (told u d v) (str "(" (numbered d) " -> ble_placed Z Rr En Fs L " u " " d " " v ")"))
		(define (ready-row y) (str given " -> A. u A. d A. v (" y " = pr (pr u d) v -> " (told "u" "d" "v") ")"))
		(def F local ble_ready ((O P Z Rr En Fs L class) (dummy y u d v b set)) class (str "{y | " (ready-row "y") "}"))
		(theorem F ble_readyC ((O P Z Rr En Fs L X class) (y set) (bound u d v b set)) (str "y = X -> ((" (ready-row "y") ") <-> (" (ready-row "X") "))") (proof (by congr)))
		(theorem F ble_readyIn ((O P Z Rr En Fs L X class) (bound u d v b set)) (str "X e. ble_ready O P Z Rr En Fs L -> " (ready-row "X")) (named '(!! sx_abE y z (!! ble_readyC u d v b))))
		(theorem F ble_tripleC ((U D V u d v class)) #"(u = U /\ d = D) /\ v = V -> pr (pr U D) V = pr (pr u d) v" (proof (by congr)))
		(theorem F ble_toldC ((Z Rr En Fs L U D V u d v class) (bound b set)) (str #"(u = U /\ d = D) /\ v = V -> (" (told "u" "d" "v") " <-> " (told "U" "D" "V") ")") (proof (by congr)))
		(theorem F ble_readyE ((O P Z Rr En Fs L U D V class) (bound b set) (hU "xSet U") (hD "xSet D") (hV "xSet V"))
			(str "pr (pr U D) V e. ble_ready O P Z Rr En Fs L -> " given " -> " (told "U" "D" "V"))
			(let ((eqs3 `(iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))))
				(named `(exp (!! opsUse u (La1i hU) (!! opsUse d (La1i hD) (!! opsUse v (La1i hV) (mpbid (Lsyl (!! ble_toldC b) ,eqs3)
					(Lmpd (Lsyl ble_tripleC ,eqs3) (Lsyl (!! eal v) (Lsyl (!! eal d) (Lsyl (!! eal u) (Lmpd ,(from 3 'anr) (Lsyl (!! ble_readyIn u d v b) ,(from 3 'anl)))))))))))))))
		(theorem F ble_readyMade ((O P Z Rr En Fs L U D V class) (y set) (bound b set) (hU "xSet U") (hD "xSet D") (hV "xSet V"))
			(str "(" given " -> " (told "U" "D" "V") #") /\ y = pr (pr U D) V -> y ec. ble_ready O P Z Rr En Fs L")
			(let ((halves '(xInjD (xSetP hU hD) hV (xSetP xSetS xSetS) xSetS anr)))
				(named `(sylc sx_elEq anr (sylc (!! sx_abI y1 z1 (!! ble_readyC u d v b)) (La1i (xSetP (xSetP hU hD) hV))
					(exp (!! iald u (!! iald d (!! iald v (exp (mpbid (Lsyl (!! ble_toldC b) (iand (xInjD hU hD xSetS xSetS (Lsyl anl ,halves)) (Lsyl anr ,halves)))
						(Lmpd ,(from 1 'anr) ,(from 2 'anl)))))))))))))
		(theorem F ble_numberedLess ((d b set) (bound c set)) "A. c (pr c mz e. yb_set d b mz -> pNat c) -> A. c (pr c mz e. d -> pNat c)"
			(named `(!! alimi c (exp (Lmpd (Lsyl ,(one-more 'bi2i) (casesd (exp (orld (iand anr ,same))) (exp (orrd (iand anr ,(from 1 'anr)))))) anl)))))
		(theorem F ble_numberedHere ((d b set) (bound c set)) "A. c (pr c mz e. yb_set d b mz -> pNat c) -> pNat b"
			(named (use-at 'c 'xSetS 'Lid `(mpbid (Lsyl blq_natC anr) (Lmpd (Lsyl ,(one-more 'bi2i) (orld (iand anr ,same))) anl)))))
		(def F local ble_blocksRow ((O P class) (i y set) (dummy u v w b d set)) wff
			(flat #"E. u y = pr (pr u mz) u \/
				E. u E. b E. d E. v E. w (((~ pr b mz e. d /\ blv_block O P mz u b w) /\ pr (pr w d) v e. i) /\ y = pr (pr u (yb_set d b mz)) v)"))
		(theorem F ble_blocksRowC ((O P class) (i y j x set)) #"i = j /\ y = x -> (ble_blocksRow O P i y <-> ble_blocksRow O P j x)" (proof (by congr)))
		(theorem F ble_blocksRowAt ((O P class) (i y set)) "iterEdge i y (blv_blocksRule O P mz) <-> ble_blocksRow O P i y"
			(named `(!! relationAt i1 y1 (exp (Lsyl ble_blocksRowC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F ble_readyRow ((O P Z Rr En Fs L class) (i y set) (bound o1 set)) "ble_blocksRow O P i y -> A. o1 (o1 es. i -> o1 ec. ble_ready O P Z Rr En Fs L) -> y ec. ble_ready O P Z Rr En Fs L"
			(let ((s 'xSetS))
				(named `(eori
					,(el-ex '(u) `(exp (Lsyl (!! ble_readyMade b1 ,s ,(num 0) ,s) (iand (exp (exp (La1i (ax_mp tru ble_placedNone)))) anl))))
					,(el-ex '(u b d v w) `(exp (Lsyl (!! ble_readyMade b1 ,s (abp_setSet ,s (xSetP ,s ,(num 0))) ,s) (iand
						(exp (exp (Lsyl (!! ble_placedMore u b d w v) (iand (iand ,(from 1 'anr) (Lsyl (!! ble_numberedHere b1) anr))
							(iand ,(from 2 'anl 'anl 'anl)
								(Lmpd (Lsyl (!! ble_numberedLess b1) anr) (Lmpd ,(from 1 'anr) (Lsyl (!! ble_readyE b1 ,s ,s ,s) (Lsyl (!! ble_inFine o1) (iand ,(from 2 'anr) ,(from 2 'anl 'anl 'anr)))))))))))
						,(from 0 'anl 'anr)))))))))
		(theorem F ble_readyAll ((O P Z Rr En Fs L X class)) "sx_ind (blv_blocksRule O P mz) X -> X e. ble_ready O P Z Rr En Fs L"
			(named '(!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! ble_readyRow o1) (bi1i ble_blocksRowAt))))))
		(theorem F pub ble_allPlaced ((O P Z Rr En Fs L U D V class) (bound b set) (hU "xSet U") (hD "xSet D") (hV "xSet V"))
			(str "(" given #" /\ " (numbered "D") #") /\ sx_ind (blv_blocksRule O P mz) (pr (pr U D) V) -> ble_placed Z Rr En Fs L U D V")
			'(Lmpd (Lsyl anr anl) (Lmpd (Lsyl anl anl) (Lsyl (!! ble_readyE b hU hD hV) (Lsyl ble_readyAll anr)))))
	))
