# 2 states from which the same items go through count the same blocks, and have the same names of rank 2 unless the items need none
(define-library (backend baseline proof armnames)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx lib context) tr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) open ex)
		(backend object proof tac)
		(only (backend baseline proof made) on from same sym cases)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof quiets) put)
		(prefix (only (logic nat peano ops addend) F) logic/nat/peano/ops/addend:)
		(prefix (only (backend baseline proof numbering) F) backend/baseline/proof/numbering:)
		(prefix (only (backend baseline proof pushcourse) F) backend/baseline/proof/pushcourse:)
		(prefix (only (backend baseline proof stepouts) F) backend/baseline/proof/stepouts:))
	(export F st state-parts ialds)
	(begin
		(define F (unit "backend/baseline/proof/armnames"))
		(import-unit F logic/nat/peano/ops/addend:F)
		(import-unit F backend/baseline/proof/numbering:F)
		(import-unit F backend/baseline/proof/pushcourse:F)
		(import-unit F backend/baseline/proof/stepouts:F)
		(define (str . parts) (flat (foldr string-append "" parts)))
		(define (op name) (offset (string-append "blc_" name)))
		(define V 'xSetS)
		(define pair `(xSetP ,V ,V))
		(define (st g p j w m) (str "(blp_state " g " " p " " j " " w " " m ")"))
		(define (sets n) (map (λ (_) V) (iota 0 1 n)))
		(define (ialds names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (not-below a b) (if (= a b) `(ordIrrefl ,(bkM-nat a)) `(sxrLtAsym ,(bkM-nat b) ,(bkM-lt b a))))
		# from EQ, that 2 states of sets are the same, the equality of each part
		(define (state-parts eq)
			(let* ((whole `(xInjD ,pair (xSetP ,V ,pair) ,pair (xSetP ,V ,pair) ,eq)) (front `(xInjD ,V ,V ,V ,V ,(fst whole))) (back `(xInjD ,V ,pair ,V ,pair ,(snd whole))) (last `(xInjD ,V ,V ,V ,V ,(snd back))))
				(list (fst front) (snd front) (fst back) (fst last) (snd last))))
		(theorem F bpn_stateIs ((G P J W M H Q K X N class)) (str #"(G = H /\ P = Q) /\ (J = K /\ (W = X /\ M = N)) -> " (st "G" "P" "J" "W" "M") " = " (st "H" "Q" "K" "X" "N")) (proof (by congr)))
		# from P and Q, that the op is A and B, which are 2 ops
		(define (other a b p q) `(sylc absurd (La1i ,(ne (op a) (op b))) ,(tr (sym p) q)))

		# --The op and the block that an item names are those of the item
		(def F local bpn_startWith ((F I E X class) (dummy o set)) wff "E. o F = blt_with (pr I o) E X")
		(def F local bpn_opOf ((F I B class) (dummy n a c d v e x set)) wff
			#"E. n E. a E. c E. d E. v E. e E. x (F = blt_with (blt_put I n a B c d v) e x \/ (I = blc_op_start /\ bpn_startWith F I e x))")
		(define six `(xSetP ,V (xSetP ,V (xSetP ,V (xSetP ,V ,pair)))))
		# from P, that 2 items of sets are the same, whose words behind the op have the sets A and B: that for these words
		(define (words-of a b p) `(xInjD ,V ,a ,V ,b ,(fst `(xInjD (xSetP ,V ,a) ,pair (xSetP ,V ,b) ,pair ,p))))
		(define (block-of p)
			(let* ((rest (λ (k) (foldr (λ (_ r) `(xSetP ,V ,r)) V (iota 0 1 k)))) (past (λ (k p) (snd `(xInjD ,V ,(rest k) ,V ,(rest k) ,p)))))
				(fst `(xInjD ,V ,(rest 2) ,V ,(rest 2) ,(past 3 (past 4 (snd (words-of six six p))))))))
		(theorem F bpn_opOne ((f i b j d set)) #"bpn_opOf f i b /\ bpn_opOf f j d -> i = j /\ (b = d \/ i = blc_op_start)"
			(let ((is (λ (p q) (tr (sym p) q))))
				(named (open 'anl (list '(n1 a1 c1 d1 v1 e1 x1) (open (from 1 'anr) (list '(n2 a2 c2 d2 v2 e2 x2)
					(cases (on 'anl 'anr) (list
						(cases (on 'anl 'anr) (list
							(let ((eq (is (on 'anl 'anr) 'anr))) `(iand ,(fst (words-of six six eq)) (orld ,(block-of eq))))
							(open (on 'anr 'anr) (list '(o2) (let ((same-op (fst (words-of six V (is (on 'anl 'anl 'anr) 'anr))))) `(iand ,same-op (orrd ,(tr same-op (on 'anl 'anr 'anl)))))))))
						(open (on 'anr 'anr) (list '(o1) `(iand
							,(cases (on 'anl 'anl 'anr) (list (fst (words-of V six (is (on 'anl 'anr) 'anr)))
								(open (on 'anr 'anr) (list '(o2) (fst (words-of V V (is (on 'anl 'anl 'anr) 'anr)))))))
							(orrd ,(on 'anl 'anr 'anl))))))))))))))

		# --The number of blocks: it grows with the ops that split one off
		(define grows #"(blp_splits I \/ I = blc_op_program)")
		(theorem F bpn_notGrows ((I class)) (str #"(I = blc_op_block \/ I = blc_op_start) \/ (I = blc_any_block \/ (I = blc_op_body \/ I = blc_op_rest)) -> ~ " grows)
			(let ((only `(Lsyl blp_splitOnly ,(from 1 'anr))) (no (λ (name p d) (other name "op-program" p (from d 'anr)))))
				(named `(mtd (La1i (ordIrrefl ,(bkM-nat 0))) (exp ,(cases 'anr (list
					(cases (on 'anl 'anl) (list `(sylc absurd ,(fst only) anr) `(sylc absurd ,(fst (snd only)) anr)))
					(cases (on 'anl 'anl) (list
						(cases 'anr (list (no "op-block" 'anr 2) (no "op-start" 'anr 2)))
						(cases 'anr (list (no "any-block" 'anr 2) (cases 'anr (list (no "op-body" 'anr 3) (no "op-rest" 'anr 3))))))))))))))
		(define (count-row c a d e) (str "((G = pr " c " " a " /\\ H = pr " d " " e ") /\\ (pNat " c " /\\ ((" grows " /\\ " d " = pAdd u1 " c ") \\/ (~ " grows " /\\ " d " = " c "))))"))
		(def F local bpn_count ((I G H class) (dummy c a d e set)) wff (str "E. c E. a E. d E. e " (count-row "c" "a" "d" "e")))
		(theorem F bpn_countC ((I G H C A D E J K L M class)) (str #"C = J /\ (A = K /\ (D = L /\ E = M)) -> (" (count-row "C" "A" "D" "E") " <-> " (count-row "J" "K" "L" "M") ")") (proof (by congr)))
		(theorem F bpn_countPut ((I G H C A D E class) (hC "xSet C") (hA "xSet A") (hD "xSet D") (hE "xSet E")) (str (count-row "C" "A" "D" "E") " -> bpn_count I G H")
			(named (put '(c a d e) '(hC hA hD hE) 'bpn_countC 'Lid)))
		(define sums '(xSetP blm_addSet blm_addSet))
		(theorem F bpn_counted ((I G H class)) "blp_counts I G H -> bpn_count I G H"
			(let* ((right '(Lsyl anr anr)) (is '(Lsyl anl anr))
					(row (λ (d d-set e-set h alt) `(Lsyl (bpn_countPut ,V ,pair ,d-set ,e-set) (iand (iand ,(from d 'anr 'anl 'anl) ,h) (iand ,(from d 'anr 'anl 'anr 'anl) ,alt)))))
					(stays (λ (p) `(orrd (iand ,p ,same)))) (more (λ (p) `(orld (iand ,p ,same)))))
				(named (open 'Lid (list '(c s l) (cases (on 'anr 'anr) (list
					(row 1 V sums right (stays `(Lsyl bpn_notGrows (orld ,is))))
					(cases 'anr (list (row 2 V sums right (stays `(Lsyl bpn_notGrows (orrd ,is))))
						(cases 'anr (list (row 3 'blm_addSet sums right (more `(orld ,is)))
							(cases 'anr (list (row 4 'blm_addSet sums right (more `(orrd ,is)))
								(row 4 V pair (tr right (from 4 'anr 'anl 'anl)) (stays `(mtd ,is (exp (orrd (orrd anr)))))))))))))))))))
		(define (share-row c a b) (str "(G = pr " c " " a " /\\ H = pr " c " " b ")"))
		(def F local bpn_share ((G H class) (dummy c a b set)) wff (str "E. c E. a E. b " (share-row "c" "a" "b")))
		(theorem F bpn_shareC ((G H C A B J K L class)) (str #"C = J /\ (A = K /\ B = L) -> (" (share-row "C" "A" "B") " <-> " (share-row "J" "K" "L") ")") (proof (by congr)))
		(theorem F bpn_sharePut ((G H C A B class) (hC "xSet C") (hA "xSet A") (hB "xSet B")) (str (share-row "C" "A" "B") " -> bpn_share G H") (named (put '(c a b) '(hC hA hB) 'bpn_shareC 'Lid)))
		(theorem F bpn_prevLia ((C D class)) #"(pNat C /\ pNat D) /\ pAdd u1 C = pAdd u1 D -> C = D" (proof (by lia :cert ((0 1)))))
		(define (first-of p) (fst `(xInjD ,V ,V ,V ,V ,p)))
		(theorem F bpn_shareBack ((I G H J K class)) #"(bpn_count I G H /\ bpn_count I J K) /\ bpn_share H K -> bpn_share G J"
			(let* ((one (λ (d . steps) (apply from (cons (+ d 2) (cons 'anr steps))))) (two (λ (d . steps) (apply from (cons (+ d 1) (cons 'anr steps))))) (both (λ (d . steps) (apply from (cons d (cons 'anr steps)))))
					(tops (λ (d) (tr (first-of (tr (sym (one d 'anl 'anr)) (both d 'anl))) (sym (first-of (tr (sym (two d 'anl 'anr)) (both d 'anr)))))))
					(c-is (cases (one 0 'anr 'anr) (list
						(cases (two 1 'anr 'anr) (list
							`(Lsyl bpn_prevLia (iand (iand ,(one 2 'anr 'anl) ,(two 2 'anr 'anl)) ,(tr (sym '(Lsyl (Lsyl anr anr) anl)) (tops 2) '(Lsyl anr anr))))
							`(sylc absurd (Lsyl anl anr) (Lsyl (Lsyl anl anr) anl))))
						(cases (two 1 'anr 'anr) (list
							`(sylc absurd (Lsyl (Lsyl anl anr) anl) (Lsyl anl anr))
							(tr (sym '(Lsyl (Lsyl anr anr) anl)) (tops 2) '(Lsyl anr anr))))))))
				(named (open (on 'anl 'anl) (list '(c1 a1 d1 e1) (open (on 'anl 'anl 'anr) (list '(c2 a2 d2 e2) (open (from 2 'anr) (list '(c3 a3 b3)
					`(Lsyl (bpn_sharePut ,V ,V ,V) (iand ,(one 0 'anl 'anl) ,(tr (two 0 'anl 'anl) `(sylc xPairEq ,(sym c-is) ,same)))))))))))))

		# --The names that an item needs are those of an entry
		(def F local bpn_entry ((E B U class) (dummy s x set)) wff #"E. s E. x (pr B (pr s x) e. E /\ U = pr u1 x)")
		(theorem F bpn_entryC ((E B C U class)) "B = C -> (bpn_entry E B U <-> bpn_entry E C U)" (proof (by congr)))
		(theorem F bpn_entryMade ((E B U class) (bound s x set)) #"pr B (pr s x) e. E /\ U = pr u1 x -> bpn_entry E B U" (named (ex '(s x) 'Lid)))
		(define (one-pair x z w) (str "(pr " x " " z " e. E /\\ pr " x " " w " e. E -> " z " = " w ")"))
		(theorem F bpn_singleAll ((E class) (bound x z w set)) (str "blr_single E -> A. x A. z A. w " (one-pair "x" "z" "w")) 'Lid)
		(theorem F bpn_singleC ((E X Z W J K L class)) (str #"X = J /\ (Z = K /\ W = L) -> (" (one-pair "X" "Z" "W") " <-> " (one-pair "J" "K" "L") ")") (proof (by congr)))
		(theorem F bpn_singleAt ((E X Z W class) (bound x z w set) (hX "xSet X") (hZ "xSet Z") (hW "xSet W")) (str "blr_single E -> " (one-pair "X" "Z" "W"))
			`(!! opsUse x (La1i hX) (!! opsUse z (La1i hZ) (!! opsUse w (La1i hW)
				(mpbid (Lsyl bpn_singleC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl (!! eal w) (Lsyl (!! eal z) (Lsyl (!! eal x) (Lsyl (!! bpn_singleAll x z w) ,(up 3))))))))))
		(theorem F bpn_oneEntry ((E U W class) (b set) (bound x z w set)) #"blr_single E /\ (bpn_entry E b U /\ bpn_entry E b W) -> U = W"
			(named (open (on 'anr 'anl) (list '(s1 x1) (open (from 1 'anr 'anr) (list '(s2 x2)
				(tr (on 'anl 'anr 'anr) `(sylc xPairEq ,same ,(snd `(xInjD ,V ,V ,V ,V (Lmpd (iand ,(on 'anl 'anr 'anl) ,(on 'anr 'anl)) (Lsyl (!! bpn_singleAt x z w ,V ,pair ,pair) ,(from 2 'anl)))))) (sym (on 'anr 'anr)))))))))
		(theorem F bpn_prev ((R C D class)) #"~ R = mz /\ (R = pAdd u1 C /\ R = pAdd u1 D) -> C = D"
			(let ((nat (λ (p) `(Lsyl pAddNatR (mtd anl (exp ,(tr `(Lsyl ,p anl) 'anr)))))))
				`(Lsyl bpn_prevLia (iand (iand ,(nat (on 'anr 'anl)) ,(nat (on 'anr 'anr))) ,(tr (sym (on 'anr 'anl)) (on 'anr 'anr))))))
		(def F local bpn_before ((E R U class) (dummy c set)) wff #"E. c (R = pAdd u1 c /\ bpn_entry E c U)")
		(theorem F bpn_beforeC ((E R S U class)) "R = S -> (bpn_before E R U <-> bpn_before E S U)" (proof (by congr)))
		(theorem F bpn_beforeMade ((E R U class) (bound c set)) #"R = pAdd u1 c /\ bpn_entry E c U -> bpn_before E R U" (named (ex '(c) 'Lid)))
		(theorem F bpn_oneBefore ((E R U W class) (bound x z w set)) #"(blr_single E /\ ~ R = mz) /\ (bpn_before E R U /\ bpn_before E R W) -> U = W"
			(named (open (on 'anr 'anl) (list '(c1) (open (from 1 'anr 'anr) (list '(c2)
				`(Lsyl (!! bpn_oneEntry x z w) (iand ,(from 2 'anl 'anl) (iand
					(mpbid (Lsyl bpn_entryC (Lsyl bpn_prev (iand ,(from 2 'anl 'anr) (iand ,(on 'anl 'anr 'anl) ,(on 'anr 'anl))))) ,(on 'anl 'anr 'anr)) ,(on 'anr 'anr))))))))))

		# --What the books say of the names in front of an item
		(theorem F bpn_booksC ((E I J B C G U W class)) #"I = J /\ B = C -> (blp_books E I B G U W <-> blp_books E J C G U W)" (proof (by congr)))
		(theorem F bpn_anyNames ((E I B G U W class)) #"blp_books E I B G U W /\ I = blc_any_block -> bpn_entry E B U" (named `(Lmpd anr ,(on 'anl 'anl 'anl 'anl))))
		(theorem F bpn_firstBefore ((E B U class) (bound c s x set)) #"E. c E. s E. x ((B = pAdd u1 c /\ pr c (pr s x) e. E) /\ U = pr u1 x) -> bpn_before E B U"
			(named `(!! eex c (!! eex s (!! eex x (Lsyl (!! bpn_beforeMade c) (iand ,(on 'anl 'anl) (Lsyl (!! bpn_entryMade s x) (iand ,(on 'anl 'anr) anr)))))))))
		(theorem F bpn_blockNames ((E I B G U W class)) #"blp_books E I B G U W /\ (I = blc_op_block /\ ~ B = mz) -> bpn_before E B U"
			(named (cases `(Lmpd ,(on 'anr 'anl) ,(on 'anl 'anl 'anl 'anr)) (list `(sylc absurd ,(on 'anl 'anr 'anr) anr) '(Lsyl (!! bpn_firstBefore c s x) anr)))))
		(define floor #"E. c E. d E. r E. s (G = pr r s /\ blp_callsBelow I B c d r)")
		(def F local bpn_floor ((I B G class) (dummy c d r s set)) wff floor)
		(theorem F bpn_floorAll ((I B G class) (bound c d r s set)) (str "bpn_floor I B G -> " floor) (named 'Lid))
		(define runtime "(Tb1 (Tb1 (Tb0 (Tb1 u1))))")
		(theorem F bpn_overNone ((L class)) (str "paLT " runtime " L -> ~ L = mz") `(mtd (La1i ,(not-below 27 0)) (exp (mpbid (Lsyl blp_isAbove anr) anl))))
		(define slot-only '(Lsyl blp_splitOnly blp_slotSplits))
		(theorem F bpn_slotLisp ((I class)) "blp_slots I -> blp_isLisp I" (snd (snd (snd slot-only))))
		(theorem F bpn_slotNotStart ((I class)) "blp_slots I -> ~ I = blc_op_start" `(mtd ,(fst slot-only) (exp (orrd anr))))
		(theorem F bpn_slotNames ((E I B G U W R A class) (hR "xSet R") (hA "xSet A")) #"(blp_books E I B G U W /\ blp_slots I) /\ G = pr R A -> bpn_before E R U"
			(named (open (fst `(Lmpd ,(on 'anl 'anr) ,(on 'anl 'anl 'anl 'anr))) (list '(c s x l)
				`(Lsyl (!! bpn_beforeMade c) (iand ,(fst `(xInjD hR hA blm_addSet ,V ,(tr (sym (on 'anl 'anr)) (on 'anr 'anl 'anl))))
					(Lsyl (!! bpn_entryMade s x) (iand ,(on 'anr 'anl 'anr) ,(on 'anr 'anr)))))))))
		(theorem F bpn_overNoneC ((R S class)) "R = S -> (~ R = mz <-> ~ S = mz)" (proof (by congr)))
		(theorem F bpn_slotFloor ((I B G R A class) (hR "xSet R") (hA "xSet A")) #"(blp_slots I /\ bpn_floor I B G) /\ G = pr R A -> ~ R = mz"
			(named (open `(Lsyl (!! bpn_floorAll c1 d1 r1 s1) ,(on 'anl 'anr)) (list '(c1 d1 r1 s1)
				`(mpbird (Lsyl bpn_overNoneC ,(fst `(xInjD hR hA ,V ,V ,(tr (sym (on 'anl 'anr)) (on 'anr 'anl)))))
					(Lsyl bpn_overNone (Lsyl blp_callsLisp (iand (Lsyl bpn_slotLisp ,(on 'anl 'anl 'anl)) ,(on 'anr 'anr)))))))))

		# --The names in front of the same item with the same number of blocks are the same, or the item needs none
		(define needless #"((~ I = blc_any_block /\ (~ I = blc_op_block \/ B = mz)) /\ ~ blp_slots I)")
		(define given-both #"((blr_single E /\ bpn_share G H) /\ ((~ I = blc_op_start -> B = D) /\ (~ I = blc_op_start -> bpn_floor I B G))) /\ (blp_books E I B G U W /\ blp_books E I D H X Y)")
		(theorem F bpn_forced ((E I D G H U W X Y class) (B set)) (str given-both #" -> U = X \/ " needless)
			(let* ((single (λ (d) (from d 'anl 'anl 'anl))) (shared (λ (d) (from d 'anl 'anl 'anr))) (one (λ (d) (from d 'anr 'anl)))
					(not-start (λ (name p) `(mtd (La1i ,(ne (op name) (op "op-start"))) (exp ,(tr (sym `(Lsyl ,p anl)) 'anr)))))
					(two (λ (d not) `(mpbird (Lsyl bpn_booksC (iand ,same (Lmpd ,not ,(from d 'anl 'anr 'anl)))) ,(from d 'anr 'anr)))))
				(named `(casesd
					(exp (orld (Lsyl (!! bpn_oneEntry x1 z1 w1) (iand ,(single 1) (iand
						(Lsyl bpn_anyNames (iand ,(one 1) anr)) (Lsyl bpn_anyNames (iand ,(two 1 (not-start "any-block" 'anr)) anr)))))))
					(exp (casesd
						(exp ,(open (shared 2) (list '(c5 a5 b5) `(orld (Lsyl (!! bpn_oneBefore x1 z1 w1) (iand
								(iand ,(single 3) (Lsyl (bpn_slotFloor ,V ,V) (iand (iand ,(on 'anl 'anr) (Lmpd (Lsyl bpn_slotNotStart ,(on 'anl 'anr)) ,(from 3 'anl 'anr 'anr))) ,(on 'anr 'anl))))
								(iand (Lsyl (bpn_slotNames ,V ,V) (iand (iand ,(one 3) ,(on 'anl 'anr)) ,(on 'anr 'anl)))
									(Lsyl (bpn_slotNames ,V ,V) (iand (iand ,(from 3 'anr 'anr) ,(on 'anl 'anr)) ,(on 'anr 'anr))))))))))
						(exp (casesd
							(exp (casesd (exp (orrd (iand (iand ,(on 'anl 'anl 'anl 'anr) (orrd anr)) ,(on 'anl 'anl 'anr))))
								(exp (orld (Lsyl (!! bpn_oneBefore x1 z1 w1) (iand (iand ,(single 4) anr) (iand
									(Lsyl bpn_blockNames (iand ,(one 4) (iand ,(on 'anl 'anr) anr)))
									(Lsyl bpn_blockNames (iand ,(two 4 (not-start "op-block" (on 'anl 'anr))) (iand ,(on 'anl 'anr) anr))))))))))
							(exp (orrd (iand (iand ,(on 'anl 'anl 'anr) (orld anr)) ,(on 'anl 'anr))))))))))))
		(theorem F bpn_dropAll ((E I B G class)) (str needless " -> blp_books E I B G mz mz")
			(named `(iand (iand (iand (exp (sylc absurd ,(on 'anl 'anl 'anl) anr)) (exp ,(cases (on 'anl 'anl 'anr) (list `(sylc absurd anr ,(on 'anl 'anr)) '(orld anr))))) (exp (sylc absurd ,(on 'anl 'anr) anr)))
				(iand (exp (orrd (orld ,same))) (orld ,same)))))
		(theorem F bpn_dropFront ((E I B G U W class)) (str "(" needless #" /\ I = blc_op_program) /\ blp_books E I B G U W -> blp_books E I B G mz W")
			(named `(iand (iand (iand (exp (sylc absurd ,(on 'anl 'anl 'anl 'anl 'anl) anr)) (exp ,(cases (on 'anl 'anl 'anl 'anl 'anr) (list `(sylc absurd anr ,(on 'anl 'anr)) '(orld anr))))) (exp (sylc absurd ,(on 'anl 'anl 'anl 'anr) anr)))
				(iand ,(on 'anr 'anr 'anl) (orrd (orrd ,(on 'anl 'anr)))))))
		(define dropped #"(U = X \/ ((blp_books E I B G mz mz /\ (W = mz \/ ~ W = Y)) \/ blp_books E I B G mz W))")
		(theorem F bpn_dropped ((E I B D G H U W X Y class)) (str needless #" /\ (blp_books E I B G U W /\ blp_books E I D H X Y) -> " dropped)
			(let* ((none (λ (d p) `(orrd (orld (iand (Lsyl bpn_dropAll ,(from d 'anl)) ,p)))))
					(end (λ (d which) (from d 'anr which 'anr 'anr)))
					(no-program (λ (d) `(sylc absurd ,(from d 'anr) anr))))
				(named `(casesd
					(exp (orrd (orrd (Lsyl bpn_dropFront (iand (iand ,(from 1 'anl) anr) ,(from 1 'anr 'anl))))))
					(exp ,(cases (end 1 'anl) (list
						`(casesd
							(exp ,(cases (end 3 'anr) (list
								`(orld ,(tr (sym (on 'anl 'anl 'anr)) (on 'anl 'anr) 'anr))
								(cases 'anr (list (none 5 `(orld ,(tr (on 'anl 'anl 'anr) 'anr))) (no-program 4))))))
							(exp ,(none 3 '(orrd anr))))
						(cases 'anr (list (none 3 '(orld anr)) (no-program 2))))))))))

		# --1 item: what a turn says of it, and a turn for each other pair of names that its books allow
		(def F local bpn_does ((E F G U H W I B class)) wff #"(bpn_opOf F I B /\ (blp_counts I G H /\ blp_books E I B G U W)) /\ (~ I = blc_op_start -> bpn_floor I B G)")
		(define (turn-of s t u w)
			(str "((((f = blt_with (blt_put i n a b c d v) e x \\/ (i = blc_op_start /\\ E. o f = blt_with (pr i o) e x)) /\\ (" s " = " (st "g" "p" "j" u "m") " /\\ " t " = " (st "h" "q" "k" w "z")
				")) /\\ ((blp_counts i g h /\\ blp_stages i b c v p q) /\\ (blp_lambdas i d v j k /\\ (blp_books E i b g " u " " w " /\\ blp_leaves i b e g m z)))) /\\ E. r E. l (g = pr r l /\\ A. y (blp_calls f y -> paLT y r)))"))
		(define turn-names '(i n a b c d v e x g h p q j k u w m z))
		(define (es names) (foldr (λ (x r) (string-append "E. " (symbol->string x) " " r)) "" names))
		(theorem F bpn_turnAll ((E class) (f s t set) (bound i n a b c d v e x g h p q j k u w m z o r l y set)) (str "blp_turn E f s t -> " (es turn-names) (turn-of "s" "t" "u" "w")) (named 'Lid))
		(theorem F bpn_turnMade ((E class) (f s t set) (bound i n a b c d v e x g h p q j k u w m z o r l y set)) (str (turn-of "s" "t" "u" "w") " -> blp_turn E f s t") (named (ex turn-names 'Lid)))
		(theorem F bpn_opMade ((f i b set) (bound n a c d v e x o set)) #"f = blt_with (blt_put i n a b c d v) e x \/ (i = blc_op_start /\ E. o f = blt_with (pr i o) e x) -> bpn_opOf f i b"
			(named (ex '(n a c d v e x) 'Lid)))
		(define item "(blt_with (blt_put i n a b c d v) e x)")
		(define (called f) (str "E. r E. l (g = pr r l /\\ A. y (blp_calls " f " y -> paLT y r))"))
		(theorem F bpn_calledC ((F I class) (g set) (bound r l y set)) (str "F = I -> (" (called "F") " <-> " (called "I") ")") (proof (by congr)))
		(def F local bpn_floorAt ((I B C D G class) (dummy r s set)) wff #"E. r E. s (G = pr r s /\ blp_callsBelow I B C D r)")
		(theorem F bpn_floorMade ((I B G class) (bound c d r s set)) (str "bpn_floorAt I B c d G -> bpn_floor I B G") (named (ex '(c d) 'Lid)))
		(theorem F bpn_floorOf ((f set) (g set) (bound i n a b c d v e x r l y t set)) (str "f = " item #" /\ " (called "f") " -> bpn_floorAt i b c d g")
			(named `(Lsyl (!! blp_callsFold r l y t ,@(sets 9)) (mpbid (Lsyl (!! bpn_calledC r l y) anl) anr))))
		(define does-names '(i b g p j u m h q k w z))
		(define (remade v y s t) (str "(blp_books E I B G " v " " y " -> " s " = " (st "G" "P" "J" v "M") #" /\ " t " = " (st "H" "Q" "K" y "Z") " -> blp_turn E F " s " " t ")"))
		(define all-remade (str "A. v A. y A. s1 A. t1 " (remade "v" "y" "s1" "t1")))
		(def F local bpn_remakes ((E F I B G P J M H Q K Z class) (dummy v y s1 t1 set)) wff all-remade)
		(theorem F bpn_remakesAll ((E F I B G P J M H Q K Z class) (bound v y s1 t1 set)) (str "bpn_remakes E F I B G P J M H Q K Z -> " all-remade) (named 'Lid))
		(theorem F bpn_remadeC ((E F I B G P J M H Q K Z V Y S T L N O R class))
			(str #"V = L /\ (Y = N /\ (S = O /\ T = R)) -> (" (remade "V" "Y" "S" "T") " <-> " (remade "L" "N" "O" "R") ")") (proof (by congr)))
		(theorem F bpn_remakeFor ((E F I B G P J M H Q K Z V Y S T class) (hV "xSet V") (hY "xSet Y") (hS "xSet S") (hT "xSet T"))
			(str "bpn_remakes E F I B G P J M H Q K Z -> " (remade "V" "Y" "S" "T"))
			(named `(!! opsUse v (La1i hV) (!! opsUse y (La1i hY) (!! opsUse s1 (La1i hS) (!! opsUse t1 (La1i hT)
				(mpbid (Lsyl bpn_remadeC (iand ,(at 4 1) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4)))))
					(Lsyl (!! eal t1) (Lsyl (!! eal s1) (Lsyl (!! eal y) (Lsyl (!! eal v) (Lsyl (!! bpn_remakesAll v y s1 t1) ,(up 4)))))))))))))
		(define does-row (str "((s = " (st "g" "p" "j" "u" "m") " /\\ t = " (st "h" "q" "k" "w" "z") ") /\\ (bpn_does E f g u h w i b /\\ bpn_remakes E f i b g p j m h q k z))"))
		(def F local bpn_goes ((E F S T class) (dummy i b g p j u m h q k w z set)) wff
			(str (es does-names) "((S = " (st "g" "p" "j" "u" "m") " /\\ T = " (st "h" "q" "k" "w" "z") ") /\\ (bpn_does E F g u h w i b /\\ bpn_remakes E F i b g p j m h q k z))"))
		(theorem F bpn_goesMade ((E class) (f s t set) (bound i b g p j u m h q k w z set)) (str does-row " -> bpn_goes E f s t") (named (ex does-names 'Lid)))
		(theorem F bpn_goesAll ((E F S T class) (bound i b g p j u m h q k w z set))
			(str "bpn_goes E F S T -> " (es does-names) "((S = " (st "g" "p" "j" "u" "m") #" /\ T = " (st "h" "q" "k" "w" "z") #") /\ (bpn_does E F g u h w i b /\ bpn_remakes E F i b g p j m h q k z))") (named 'Lid))
		(theorem F bpn_turnGoes((E class) (f s t set)) "blp_turn E f s t -> bpn_goes E f s t"
			(let* ((is (λ steps (apply on (cons 'anr steps)))) (op-is (is 'anl 'anl 'anl)) (whole (is 'anl 'anr)))
				(named (open '(!! bpn_turnAll i n a b c d v e x g h p q j k u w m z o r l y) (list turn-names
					`(Lsyl (!! bpn_goesMade ,@does-names) (iand ,(is 'anl 'anl 'anr) (iand
						(iand (iand (Lsyl (!! bpn_opMade n a c d v e x o) ,op-is) (iand ,(pth whole 'anl 'anl) ,(pth whole 'anr 'anr 'anl)))
							(exp ,(cases (from 1 'anr 'anl 'anl 'anl) (list
								`(Lsyl (!! bpn_floorMade c d r2 s2) (Lsyl (!! bpn_floorOf i n a b c d v e x r l y t3) (iand anr ,(from 2 'anr 'anr))))
								`(sylc absurd ,(on 'anl 'anr) ,(on 'anr 'anl))))))
						,(ialds '(v2 y2 s1 t1) `(exp (exp (Lsyl (!! bpn_turnMade i n a b c d v e x g h p q j k v2 y2 m z o r l y)
							(iand (iand (iand ,(from 2 'anr 'anl 'anl 'anl) anr) (iand ,(from 2 'anr 'anl 'anr 'anl) (iand ,(from 2 'anr 'anl 'anr 'anr 'anl) (iand ,(on 'anl 'anr) ,(from 2 'anr 'anl 'anr 'anr 'anr 'anr)))))
								,(from 2 'anr 'anr))))))))))))))

		# --2 states in front of the same item
		(theorem F bpn_countOf ((I J G H class)) "I = J -> (bpn_count I G H <-> bpn_count J G H)" (proof (by congr)))
		(define (does i b g u h w) (str "bpn_does E f " g " " u " " h " " w " " i " " b))
		(theorem F bpn_doesTwo ((E K class) (f i b g u h w j d g2 x h2 y set))
			(str #"(blp_entries E K /\ bpn_share h h2) /\ (" (does "i" "b" "g" "u" "h" "w") #" /\ " (does "j" "d" "g2" "x" "h2" "y") #") -> bpn_share g g2 /\ (u = x \/ ((blp_books E i b g mz mz /\ (w = mz \/ ~ w = y)) \/ blp_books E i b g mz w))")
			(let* ((ops `(Lsyl bpn_opOne (iand ,(on 'anr 'anl 'anl 'anl) ,(on 'anr 'anr 'anl 'anl)))) (op-back (sym (fst ops)))
					(two `(mpbid (Lsyl bpn_booksC (iand ,op-back ,same)) ,(on 'anr 'anr 'anl 'anr 'anr)))
					(shared `(Lsyl bpn_shareBack (iand (iand (Lsyl bpn_counted ,(on 'anr 'anl 'anl 'anr 'anl)) (mpbid (Lsyl bpn_countOf ,op-back) (Lsyl bpn_counted ,(on 'anr 'anr 'anl 'anr 'anl)))) ,(on 'anl 'anr))))
					(books `(iand ,(on 'anr 'anl 'anl 'anr 'anr) ,two))
					(blocks `(exp ,(cases `(Lsyl ,(snd ops) anl) (list 'anr `(sylc absurd ,(on 'anl 'anr) anr))))))
				(named `(iand ,shared ,(cases `(Lsyl bpn_forced (iand (iand (iand ,(on 'anl 'anl 'anl) ,shared) (iand ,blocks ,(on 'anr 'anl 'anr))) ,books))
					(list '(orld anr) `(Lsyl bpn_dropped (iand anr (Lsyl ,books anl)))))))))

		# --2 states from which the items `R` go through: the 1st one may do so without names too, if they have others
		(define (free-at t) (str "(" t " = " (st "G" "P" "J" "mz" "D") " -> blp_course E K R " t ")"))
		(def F local bpn_free ((E K R G P J D class) (dummy t set)) wff (str "A. t " (free-at "t")))
		(theorem F bpn_freeAll ((E K R G P J D class) (bound t set)) (str "bpn_free E K R G P J D -> A. t " (free-at "t")) (named 'Lid))
		(theorem F bpn_freeC ((E K R G P J D S T class)) (str "S = T -> (" (free-at "S") " <-> " (free-at "T") ")") (proof (by congr)))
		(theorem F bpn_freeFor ((E K R G P J D T class) (hT "xSet T")) (str "bpn_free E K R G P J D -> " (free-at "T"))
			(named '(!! opsUse t (La1i hT) (mpbid (Lsyl bpn_freeC anr) (Lsyl (!! eal t) (Lsyl (!! bpn_freeAll t) anl))))))
		(define met-names '(g p j w d h q k x e))
		(define (met-row g p j w d h q k x e) (str "((S = " (st g p j w d) #" /\ T = " (st h q k x e) #") /\ (bpn_share " g " " h #" /\ (" w " = " x #" \/ bpn_free E K R " g " " p " " j " " d ")))"))
		(define met-text (str (es met-names) (apply met-row (map symbol->string met-names))))
		(def F local bpn_met ((E K R S T class) (dummy g p j w d h q k x e set)) wff met-text)
		(theorem F bpn_metAll ((E K R S T class) (bound g p j w d h q k x e set)) (str "bpn_met E K R S T -> " met-text) (named 'Lid))
		(theorem F bpn_metC ((E K R S T G P J W D H Q L X N G2 P2 J2 W2 D2 H2 Q2 L2 X2 N2 class))
			(str #"G = G2 /\ (P = P2 /\ (J = J2 /\ (W = W2 /\ (D = D2 /\ (H = H2 /\ (Q = Q2 /\ (L = L2 /\ (X = X2 /\ N = N2)))))))) -> ("
				(met-row "G" "P" "J" "W" "D" "H" "Q" "L" "X" "N") " <-> " (met-row "G2" "P2" "J2" "W2" "D2" "H2" "Q2" "L2" "X2" "N2") ")") (proof (by congr)))
		(theorem F bpn_metPut ((E K R S T G P J W D H Q L X N class) (hG "xSet G") (hP "xSet P") (hJ "xSet J") (hW "xSet W") (hD "xSet D") (hH "xSet H") (hQ "xSet Q") (hL "xSet L") (hX "xSet X") (hN "xSet N"))
			(str (met-row "G" "P" "J" "W" "D" "H" "Q" "L" "X" "N") " -> bpn_met E K R S T")
			(named (put met-names '(hG hP hJ hW hD hH hQ hL hX hN) 'bpn_metC 'Lid)))
		(theorem F bpn_shareOf ((G H J K class)) #"G = J /\ H = K -> (bpn_share G H <-> bpn_share J K)" (proof (by congr)))
		(define nameless `(xSetP ,pair (xSetP ,V (xSetP ,(num 0) ,V))))
		(define is-state 'bpn_stateIs)
		(define (goes s t) (str "bpn_goes E f " s " " t))
		(theorem F bpn_meetStep ((E K class) (f r s t s2 t2 set) (bound ia ba ga pa ja ua ma ha qa ka wa za ib bb gb pb jb ub mb hb qb kb wb zb gc pc jc wc dc hc qc kc xc ec set))
			(str #"((blp_entries E K /\ ~ blp_heads r) /\ (" (goes "s" "t") #" /\ " (goes "s2" "t2") #")) /\ (blp_course E K r t /\ bpn_met E K r t t2) -> bpn_met E K (pr f r) s s2")
			(let* ((one (λ (d . steps) (apply from (cons (+ d 2) (cons 'anr steps))))) (two (λ (d . steps) (apply from (cons (+ d 1) (cons 'anr steps)))))
					(met (λ (d . steps) (apply from (cons d (cons 'anr steps))))) (all (λ (d . steps) (apply from (cons (+ d 3) steps))))
					(parts (λ (d) (state-parts (tr (sym (one d 'anl 'anr)) (met d 'anl 'anl))))) (parts-2 (λ (d) (state-parts (tr (sym (two d 'anl 'anr)) (met d 'anl 'anr)))))
					(nth (λ (xs i) (list-ref xs i)))
					(shared `(mpbird (Lsyl bpn_shareOf (iand ,(nth (parts 0) 0) ,(nth (parts-2 0) 0))) ,(met 0 'anr 'anl)))
					(both `(Lsyl bpn_doesTwo (iand (iand ,(all 0 'anl 'anl 'anl) ,shared) (iand ,(one 0 'anr 'anl) ,(two 0 'anr 'anl)))))
					# D facts on: the course behind the item from a state that COURSE is of, with the set T-SET, whose turn TURN is
					(behind (λ (d t-set course turn) `(Lsyl (blp_courseStep ,V ,V ,V ,t-set) (iand ,course (iand ,turn ,(all d 'anl 'anl 'anr))))))
					(turn (λ (d y-set t-set books t-is) `(Lmpd (iand anr ,t-is) (Lmpd ,books (Lsyl (bpn_remakeFor ,(num 0) ,y-set ,V ,t-set) ,(one d 'anr 'anr))))))
					(none-behind (cases (on 'anl 'anr 'anr) (list
						`(mpbid (Lsyl blp_courseC (iand ,same ,(tr (one 4 'anl 'anr) `(Lsyl ,is-state (iand (iand ,same ,same) (iand ,same (iand anr ,same))))))) ,(all 4 'anr 'anl))
						(cases (met 4 'anr 'anr) (list
							`(sylc absurd ,(on 'anl 'anr) ,(tr (nth (parts 5) 3) 'anr (sym (nth (parts-2 5) 3))))
							`(Lmpd (Lsyl ,is-state (iand (iand ,(nth (parts 5) 0) ,(nth (parts 5) 1)) (iand ,(nth (parts 5) 2) (iand ,same ,(nth (parts 5) 4)))))
								(Lsyl (bpn_freeFor ,nameless) anr))))))))
				(named (open `(Lsyl (!! bpn_goesAll ia ba ga pa ja ua ma ha qa ka wa za) ,(on 'anl 'anr 'anl)) (list '(ia ba ga pa ja ua ma ha qa ka wa za)
					(open `(Lsyl (!! bpn_goesAll ib bb gb pb jb ub mb hb qb kb wb zb) ,(from 1 'anl 'anr 'anr)) (list '(ib bb gb pb jb ub mb hb qb kb wb zb)
						(open `(Lsyl (!! bpn_metAll gc pc jc wc dc hc qc kc xc ec) ,(from 2 'anr 'anr)) (list '(gc pc jc wc dc hc qc kc xc ec)
							`(Lsyl (bpn_metPut ,@(sets 10)) (iand (iand ,(one 0 'anl 'anl) ,(two 0 'anl 'anl)) (iand ,(fst both) ,(cases (snd both) (list
								'(orld anr)
								(cases 'anr (list
									`(orrd (!! iald t5 (exp ,(behind 3 nameless none-behind (turn 3 (num 0) nameless (on 'anl 'anr 'anl) same)))))
									`(orrd (!! iald t5 (exp ,(behind 3 V (all 3 'anr 'anl) (turn 3 V V (on 'anl 'anr) (one 3 'anl 'anr))))))))))))))))))))))

		# --All items
		(define (matched s2) (str "(blp_course E K R " s2 " -> bpn_met E K R S " s2 ")"))
		(def F local bpn_matches ((E K R S class) (dummy s2 set)) wff (str #"blp_course E K R S /\ A. s2 " (matched "s2")))
		(theorem F bpn_matchesAll ((E K R S class) (bound s2 set)) (str "bpn_matches E K R S -> A. s2 " (matched "s2")) (named 'anr))
		(theorem F bpn_matchedC ((E K R S T U class)) (str "T = U -> (" (matched "T") " <-> " (matched "U") ")") (proof (by congr)))
		(theorem F bpn_matchFor ((E K R S T class) (hT "xSet T")) (str "bpn_matches E K R S -> " (matched "T"))
			(named '(!! opsUse s2 (La1i hT) (mpbid (Lsyl bpn_matchedC anr) (Lsyl (!! eal s2) (Lsyl (!! bpn_matchesAll s2) anl))))))
		(theorem F bpn_matchesC ((E K R S T U class)) #"R = T /\ S = U -> (bpn_matches E K R S <-> bpn_matches E K T U)" (proof (by congr)))
		(define (meets r s) (str "(blp_entries E K -> Y = pr " r " " s " -> bpn_matches E K " r " " s ")"))
		(def F local bpn_meets ((E K Y class) (dummy r s set)) wff (str "A. r A. s " (meets "r" "s")))
		(theorem F bpn_meetsAll ((E K Y class) (bound r s set)) (str "bpn_meets E K Y -> A. r A. s " (meets "r" "s")) (named 'Lid))
		(theorem F bpn_meetsC ((E K Y R S T U class)) (str #"R = T /\ S = U -> (" (meets "R" "S") " <-> " (meets "T" "U") ")") (proof (by congr)))
		(theorem F bpn_meetsFor ((E K Y R S class) (hR "xSet R") (hS "xSet S")) (str "bpn_meets E K Y -> " (meets "R" "S"))
			(named `(!! opsUse r (La1i hR) (!! opsUse s (La1i hS) (mpbid (Lsyl bpn_meetsC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (!! eal s) (Lsyl (!! eal r) (Lsyl (!! bpn_meetsAll r s) ,(up 2)))))))))
		(theorem F bpn_meetsOf ((E K X Y class)) "X = Y -> (bpn_meets E K X <-> bpn_meets E K Y)" (proof (by congr)))
		(define (blocks l) (str "(pr K (pr K " l "))"))
		(define (end-state l z j w) (st (blocks l) (str "(pr u2 " z ")") (str "(pr " j " " j ")") w "mz"))
		(define (end-is l) (str #"((pNat K /\ pNat " l #") /\ paLT " l " u10000000000)"))
		(define (end-set w) `(xSetP (xSetP (xSetP hK (xSetP hK ,V)) (xSetP ,(num 2) ,V)) (xSetP (xSetP ,V ,V) (xSetP ,w ,(num 0)))))
		(define (ended s) (str "E. l E. z E. j E. w (" (end-is "l") #" /\ " s " = " (end-state "l" "z" "j" "w") ")"))
		(def F local bpn_ended ((K S class) (dummy l z j w set)) wff (ended "S"))
		(theorem F bpn_endedAll ((K S class) (bound l z j w set)) (str "bpn_ended K S -> " (ended "S")) (named 'Lid))
		(theorem F bpn_endedMade ((K S class) (bound l z j w set)) (str (end-is "l") #" /\ S = " (end-state "l" "z" "j" "w") " -> bpn_ended K S") (named (ex '(l z j w) 'Lid)))
		(theorem F bpn_endOnly ((E K S class) (bound l z j w set) (hK "xSet K") (hS "xSet S")) "blp_course E K mz S -> bpn_ended K S"
			(named (open 'blp_courseOpen
				(list '(l z j w) `(Lsyl (!! bpn_endedMade l z j w) (iand ,(on 'anr 'anl) ,(snd `(xInjD ,(num 0) hS ,(num 0) ,(end-set V) ,(on 'anr 'anr))))))
				(list '(f1 r1 s1 t1) `(sylc absurd (La1i (xPairNe ,V)) ,(sym (fst `(xInjD ,(num 0) hS ,pair ,V ,(on 'anr 'anr)))))))))
		# the end for each names, a class with the set W-SET, from the bound of its number and that S is it
		(theorem F bpn_endOf ((E K W S class) (bound l z j w set) (hK "xSet K") (hW "xSet W")) (str (end-is "l") #" /\ S = " (end-state "l" "z" "j" "W") " -> blp_course E K mz S")
			(named `(!! opsUse w (La1i hW) (mpbird (Lsyl blp_courseC (iand ,same ,(tr (on 'anl 'anr) `(Lsyl ,is-state (iand (iand ,same ,same) (iand ,same (iand ,(sym 'anr) ,same)))))))
				(Lsyl (!! blp_courseEnd l z j w hK) ,(on 'anl 'anl))))))
		(theorem F bpn_endMatches ((E K S class) (bound l z j w l2 z2 j2 w2 s2 t set) (hK "xSet K")) (str (end-is "l") #" /\ S = " (end-state "l" "z" "j" "w") " -> bpn_matches E K mz S")
			(let ((block-set `(xSetP hK (xSetP hK ,V))) (stage `(xSetP ,(num 2) ,V)))
				(named `(iand (Lsyl (!! bpn_endOf l z j w3 hK ,V) Lid) (!! iald s2 (exp ,(open `(Lsyl (!! bpn_endedAll l2 z2 j2 w2) (Lsyl (!! bpn_endOnly l5 z5 j5 w5 hK ,V) anr)) (list '(l2 z2 j2 w2)
					`(Lsyl (bpn_metPut ,block-set ,stage ,pair ,V ,(num 0) ,block-set ,stage ,pair ,V ,(num 0)) (iand (iand ,(from 2 'anr) ,(on 'anr 'anr)) (iand
						(Lsyl (bpn_sharePut hK (xSetP hK ,V) (xSetP hK ,V)) (iand ,same ,same))
						(orrd (!! iald t (exp (Lsyl (!! bpn_endOf l z j w3 hK ,(num 0)) (iand ,(from 3 'anl) anr))))))))))))))))
		# from EQ, that a pair is `pr r s`, and MATCHES of its parts with their sets
		(define (matching r-set s-set eq matches) `(mpbid (Lsyl bpn_matchesC (xInjD ,r-set ,s-set ,V ,V ,eq)) ,matches))
		(theorem F bpn_meetsEnd ((E K class) (y set) (bound l z j w set) (hK "xSet K")) (str (end-is "l") #" /\ y = pr mz " (end-state "l" "z" "j" "w") " -> bpn_meets E K y")
			(let ((parts `(xInjD ,(num 0) ,(end-set V) ,V ,V ,(tr (sym (from 2 'anr)) 'anr))))
				(named (ialds '(r s) `(exp (exp (mpbid (Lsyl bpn_matchesC (iand ,(fst parts) ,same))
					(Lsyl (!! bpn_endMatches l z j w l2 z2 j2 w2 s2 t hK) (iand ,(from 2 'anl) ,(sym (snd parts)))))))))))
		(theorem F bpn_meetsStep ((E K class) (f r s t y set)) #"(bpn_meets E K (pr r t) /\ blp_step E f r s t) /\ y = pr (pr f r) s -> bpn_meets E K y"
			(let ((had (λ (d) `(Lmpd ,same (Lmpd ,(from (+ d 1) 'anr) (Lsyl (bpn_meetsFor ,V ,V) ,(from (+ d 2) 'anl 'anl)))))))
				(named (ialds '(r5 s5) `(exp (exp ,(matching pair V (tr (sym (from 2 'anr)) 'anr) `(iand
					(Lsyl (blp_courseStep ,V ,V ,V ,V) (iand (Lsyl anl ,(had 0)) ,(from 2 'anl 'anr)))
					(!! iald s2 (exp ,(open '(Lsyl (!! blp_courseNext t2) anr) (list '(t2)
						`(Lsyl (!! bpn_meetStep ia ba ga pa ja ua ma ha qa ka wa za ib bb gb pb jb ub mb hb qb kb wb zb gc pc jc wc dc hc qc kc xc ec)
							(iand (iand (iand ,(from 3 'anr) ,(from 4 'anl 'anr 'anr)) (iand (Lsyl bpn_turnGoes ,(from 4 'anl 'anr 'anl)) (Lsyl bpn_turnGoes ,(on 'anr 'anr 'anl))))
								(iand (Lsyl anl ,(had 2)) (Lmpd ,(on 'anr 'anl) (Lsyl (bpn_matchFor ,V) ,(had 2))))))))))))))))))
		(define all #"A. o1 (o1 es. i -> o1 ec. {v | bpn_meets E K v})")
		(theorem F bpn_meetsRow ((E K class) (i y set) (bound o1 v l z j w f r s t set) (hK "xSet K")) (str "blp_courseRow E K i y -> " all " -> y ec. {v | bpn_meets E K v}")
			(named `(exp (Lsyl sx_elAt (Lsyl (ax_mp xSetS (!! sx_abI v w6 bpn_meetsOf)) ,(open 'anl
				(list '(l z j w) '(Lsyl (!! bpn_meetsEnd l z j w hK) anr))
				(list '(f r s t) `(Lsyl bpn_meetsStep (iand (iand
					(Lsyl (!! sx_abE v w6 bpn_meetsOf) (Lmpd ,(on 'anr 'anl 'anl) (Lsyl (!! sxuSub o1) ,(from 1 'anr)))) ,(on 'anr 'anl 'anr)) ,(on 'anr 'anr))))))))))
		(theorem F bpn_courseMeets ((E K X class) (bound i y o1 v set) (hK "xSet K")) "sx_ind (blp_courseRule E K) X -> bpn_meets E K X"
			(named '(Lsyl (!! sx_abE v w6 bpn_meetsOf) (!! sx_indInd2 i y o1 (Lcom12 (Lsyl (!! bpn_meetsRow o1 v l5 z5 j5 w5 f5 r5 s5 t5 hK) (bi1i blp_courseAt)))))))
		(theorem F bpn_coursesMeet ((E K R S T class) (hK "xSet K") (hR "xSet R") (hS "xSet S") (hT "xSet T")) #"blp_entries E K /\ (blp_course E K R S /\ blp_course E K R T) -> bpn_met E K R S T"
			(named `(Lmpd ,(on 'anr 'anr) (Lsyl (bpn_matchFor hT) (Lmpd ,same (Lmpd anl (Lsyl (bpn_meetsFor hR hS) (Lsyl (!! bpn_courseMeets i5 y5 o5 v5 hK) ,(on 'anr 'anl)))))))))
	))
