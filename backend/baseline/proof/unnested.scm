# `next-record` takes the start of a body only where no branch is open: how many are is what the items to come say
(define-library (backend baseline proof unnested)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(backend baseline proof induct)
		(prefix (only (backend baseline proof loopshapes) F) backend/baseline/proof/loopshapes:))
	(export F count-rows)
	(begin
		(define F (unit "backend/baseline/proof/unnested"))
		(import-unit F backend/baseline/proof/loopshapes:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define S 'xSetS)
		(define Z0 (num 0))
		(define (alls names p) (fold (λ (p v) `(Lsyl (!! eal ,v) ,p)) p names))

		# --1 item more in front, by how many bodies end and begin with it
		(define F (fold (over-classes '(Wt)) F
			(list (list 'blt_awaitsMore '(f r a b k) #"(blt_awaits Wt r (pAdd k b) /\ pr f (pr a b) e. Wt) /\ pNat k -> blt_awaits Wt (pr f r) (pAdd k a)"))))
		(theorem F blt_countNone ((K class)) "pNat K -> pAdd K mz = K" (proof (by lia)))
		(theorem F blt_countOne ((K class)) "pNat K -> pAdd K u1 = ms K" (proof (by lia)))
		(theorem F blt_countC ((Wt R K L class)) "K = L -> (blt_awaits Wt R K <-> blt_awaits Wt R L)" (proof (by congr)))
		(define nat (on 'anl 'anl))
		# A bodies end and B begin, each with the equation for what is added
		(define (count a b eq-a eq-b)
			`(mpbid (Lsyl blt_countC (Lsyl ,eq-a ,nat))
				(Lsyl (blt_awaitsMoreAt hF hR ,(num a) ,(num b) hK) (iand (iand (mpbird (Lsyl blt_countC (Lsyl ,eq-b ,nat)) ,(on 'anl 'anr)) anr) ,nat))))
		(define sets '((hF "xSet F") (hR "xSet R") (hK "xSet K")))
		(theorem F blt_countEnd ((Wt F R K class) (hF "xSet F") (hR "xSet R") (hK "xSet K"))
			#"(pNat K /\ blt_awaits Wt R K) /\ pr F (pr u1 mz) e. Wt -> blt_awaits Wt (pr F R) (ms K)" (count 1 0 'blt_countOne 'blt_countNone))
		(theorem F blt_countSame ((Wt F R K class) (hF "xSet F") (hR "xSet R") (hK "xSet K"))
			#"(pNat K /\ blt_awaits Wt R K) /\ pr F (pr mz mz) e. Wt -> blt_awaits Wt (pr F R) K" (count 0 0 'blt_countNone 'blt_countNone))
		(theorem F blt_countOpen ((Wt F R K class) (hF "xSet F") (hR "xSet R") (hK "xSet K"))
			#"(pNat K /\ blt_awaits Wt R (ms K)) /\ pr F (pr mz u1) e. Wt -> blt_awaits Wt (pr F R) K" (count 0 1 'blt_countNone 'blt_countOne))

		# --What a member says: from the items C behind it to those from R on
		(def F local blt_over ((Wt Q R C class) (dummy k set)) wff
			#"A. k (pNat k /\ blt_awaits Wt C k -> (Q = u1 -> blt_awaits Wt R k) /\ (~ Q = u1 -> blt_awaits Wt R (ms k)))")
		(theorem F blt_overC ((Wt Q R C K class) (k set)) (flat #"k = K -> ((pNat k /\ blt_awaits Wt C k -> (Q = u1 -> blt_awaits Wt R k) /\ (~ Q = u1 -> blt_awaits Wt R (ms k))) <->
			(pNat K /\ blt_awaits Wt C K -> (Q = u1 -> blt_awaits Wt R K) /\ (~ Q = u1 -> blt_awaits Wt R (ms K))))") (proof (by congr)))
		(theorem F blt_overAt ((Wt Q R C K class) (hK "xSet K")) #"blt_over Wt Q R C /\ (pNat K /\ blt_awaits Wt C K) -> (Q = u1 -> blt_awaits Wt R K) /\ (~ Q = u1 -> blt_awaits Wt R (ms K))"
			(named `(imp (!! opsUse k1 (La1i hK) (mpbid (Lsyl blt_overC anr) (Lsyl (!! eal k1) anl))))))
		(theorem F blt_overBody ((Wt Q R C K class) (hK "xSet K")) #"(blt_over Wt Q R C /\ ~ Q = u1) /\ (pNat K /\ blt_awaits Wt C K) -> pNat (ms K) /\ blt_awaits Wt R (ms K)"
			`(iand (Lsyl pSuccNat ,(on 'anr 'anl)) (Lmpd ,(on 'anl 'anr) (Lsyl anr (Lsyl (blt_overAt hK) (iand ,(on 'anl 'anl) anr))))))
		(theorem F blt_overBlocks ((Wt R C K class) (hK "xSet K")) #"blt_over Wt u1 R C /\ (pNat K /\ blt_awaits Wt C K) -> pNat K /\ blt_awaits Wt R K"
			`(iand ,(on 'anr 'anl) (Lmpd ,same (Lsyl anl (Lsyl (blt_overAt hK) Lid)))))
		# from what is so for each k, in the context of a proof IT for the case that Q has
		(define (body-is it) (named `(!! ialda k1 (iand (exp (sylc absurd ,(on 'anl 'anl 'anr) anr)) (Lsyl ax_1 ,it)))))
		(define (blocks-are it) (named `(!! ialda k1 (iand (Lsyl ax_1 ,it) (exp (sylc absurd anr ,same))))))
		(define suc '(obl_msSetC xSetS))

		# --The rows: Q is a mode that isn't of blocks, as P and T are
		(define given (on 'anl 'anl))
		(theorem F blt_overEnd ((Wt Q F R class) (hF "xSet F") (hR "xSet R")) #"pr F (pr u1 mz) e. Wt /\ ~ Q = u1 -> blt_over Wt Q (pr F R) R"
			(body-is `(Lsyl (blt_countEnd hF hR ,S) (iand anr ,given))))
		(theorem F blt_overSame ((Wt P Q F R C class) (hF "xSet F") (hR "xSet R"))
			#"((blt_over Wt P R C /\ ~ P = u1) /\ pr F (pr mz mz) e. Wt) /\ ~ Q = u1 -> blt_over Wt Q (pr F R) C"
			(body-is `(Lsyl (blt_countSame hF hR ,suc) (iand (Lsyl (blt_overBody ,S) (iand ,(pth given 'anl) anr)) ,(pth given 'anr)))))
		(theorem F blt_overArms ((Wt P Q T F R C J L class) (hF "xSet F") (hR "xSet R"))
			#"(((blt_over Wt P R J /\ ~ P = u1) /\ (blt_over Wt u1 J L /\ (blt_over Wt T L C /\ ~ T = u1))) /\ pr F (pr mz u1) e. Wt) /\ ~ Q = u1 -> blt_over Wt Q (pr F R) C"
			(let* ((second `(Lsyl (blt_overBody ,S) (iand ,(pth given 'anl 'anr 'anr) anr))) (between `(Lsyl (blt_overBlocks ,suc) (iand ,(pth given 'anl 'anr 'anl) ,second))))
				(body-is `(Lsyl (blt_countOpen hF hR ,suc) (iand (iand (Lsyl anl ,second) (Lsyl anr (Lsyl (blt_overBody ,suc) (iand ,(pth given 'anl 'anl) ,between)))) ,(pth given 'anr))))))
		(theorem F blt_overNone ((Wt R class)) "T. -> blt_over Wt u1 R R" (blocks-are (on 'anr 'anr)))
		(theorem F blt_overBlock ((Wt P F R C J class) (hF "xSet F") (hR "xSet R"))
			#"((blt_over Wt P R J /\ ~ P = u1) /\ blt_over Wt u1 J C) /\ pr F (pr mz u1) e. Wt -> blt_over Wt u1 (pr F R) C"
			(let ((next `(Lsyl (blt_overBlocks ,S) (iand ,(on 'anl 'anl 'anr) anr))))
				(blocks-are `(Lsyl (blt_countOpen hF hR ,S) (iand (iand ,(on 'anr 'anl) (Lsyl anr (Lsyl (blt_overBody ,S) (iand ,(on 'anl 'anl 'anl) ,next)))) ,(on 'anl 'anr))))))
		(define pair "pr (pr h (pr f r)) (pr k c) e. Rr")
		(define high (str #"blt_weighsHigh Rr Wt /\ (" pair #" /\ blt_awaits Wt c n) -> blt_awaits Wt (pr f r) n"))
		(theorem F blt_highOn ((Rr Wt class) (bound h f r k c n set)) high `(Lmpd anr ,(alls '(h f r k c n) 'anl)))
		(define F (fold (over-classes '(Rr Wt)) F (list (list 'blt_highOn '(h f r k c n) high))))
		(theorem F blt_overHigh ((Rr Wt Q C class) (h f r k c set)) (str #"blt_over Wt Q c C /\ (blt_weighsHigh Rr Wt /\ " pair #") -> blt_over Wt Q (pr f r) C")
			(let ((side (λ (half set) `(exp (Lsyl (blt_highOnAt ,S ,S ,S ,S ,S ,set) (iand ,(on 'anl 'anl 'anr 'anl) (iand ,(on 'anl 'anl 'anr 'anr)
						(Lmpd anr (Lsyl ,half (Lsyl (blt_overAt ,S) (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anr))))))))))))
				(named `(!! ialda k1 (iand ,(side 'anl S) ,(side 'anr suc))))))

		# --What the items of rank 0 weigh
		(define of-item (alls '(f e x) (on 'anl 'anr)))
		(define end-text #"blt_weighsLow Wt /\ blt_end f e x t -> pr (blt_with f e x) (pr u1 mz) e. Wt")
		(theorem F blt_lowEnd ((Wt class) (bound f e x t set)) end-text (named `(Lmpd anr ,(alls '(t) (pth of-item 'anl 'anl)))))
		(define branch-text #"blt_weighsLow Wt /\ blt_branch f n -> pr (blt_with f e x) (pr mz u1) e. Wt")
		(theorem F blt_lowBranch ((Wt class) (bound f e x n set)) branch-text (named `(Lmpd (orld anr) ,(alls '(n) (pth of-item 'anl 'anr)))))
		(define F (fold (over-classes '(Wt)) F (list (list 'blt_lowBranch '(f e x n) branch-text))))
		(theorem F blt_lowStart ((Ls Z Wt class) (a set) (bound f e x o set)) #"blt_weighsLow Wt /\ E. o (blt_starts f o /\ blt_address Ls o (pAdd Z a)) -> pr (blt_with f e x) (pr mz u1) e. Wt"
			(named `(imp (Lcom12 (!! eex o (exp (Lmpd (orrd ,(on 'anl 'anl)) ,(alls '(o) (pth (alls '(f e x) (on 'anr 'anr)) 'anl 'anr)))))))))
		(theorem F blt_lowLet ((Wt class) (bound f e x d n g w set)) #"blt_weighsLow Wt /\ blt_let d f n g w -> pr (blt_with f e x) (pr mz mz) e. Wt"
			(named `(Lmpd anr ,(alls '(d n g w) (pth of-item 'anr 'anl)))))
		(theorem F blt_lowDo ((Wt class) (bound f e x g set)) #"blt_weighsLow Wt /\ blt_do f g -> pr (blt_with f e x) (pr mz mz) e. Wt"
			(named `(Lmpd anr ,(alls '(g) (pth of-item 'anr 'anr)))))

		# --The induction
		(define weighs #"(blt_weighsLow Wt /\ blt_weighsHigh Rr Wt)")
		(def F local blt_counted ((Wt Rr Q S D H R I X C J class)) wff (str weighs " -> blt_over Wt Q R C"))
		(theorem F blt_countedOut ((Wt Rr Q S D H R I X C J class)) (str "blt_counted Wt Rr Q S D H R I X C J /\\ " weighs " -> blt_over Wt Q R C") '(imp Lid))
		(define not-blocks `(La1i ,(ne 0 1)))
		(define waits `(La1i ,(ne 2 1)))
		(define item-set (pS S S S))
		(define (known-as lemma path) `(Lsyl ,lemma (iand ,(on 'anr 'anl) (Lsyl ,path anl))))
		# a row from what its premises say and a way to its other parts
		(define (row name make)
			(cons name (λ (ps known) `(exp ,(make (λ (i) `(Lsyl blt_countedOut (iand (Lsyl ,(list-ref ps i) anl) anr))) (λ path (apply known path)))))))
		(define (a-body p mode) `(iand ,p ,mode))
		(define (arms in weight mode)
			`(Lsyl (blt_overArms ,(car weight) ,S) (iand (iand (iand ,(a-body (in 0) not-blocks) (iand ,(in 1) ,(a-body (in 2) not-blocks))) ,(cadr weight)) ,mode)))
		(define same-row (λ (lemma . path) (λ (in at) `(Lsyl (blt_overSame ,item-set ,S) (iand (iand ,(a-body (in 0) not-blocks) ,(known-as lemma (apply at path))) ,not-blocks)))))
		(define count-rows
			(list
				(row 'end (λ (in at) `(Lsyl (blt_overEnd ,item-set ,S) (iand ,(known-as '(!! blt_lowEnd f e x t) (at 'anl 'anl)) ,not-blocks))))
				(row 'let (same-row '(!! blt_lowLet f e x d n o w) 'anl 'anl 'anr 'anl))
				(row 'do (same-row '(!! blt_lowDo f e x o) 'anl 'anl 'anr))
				(row 'branch (λ (in at) (arms in (list item-set (known-as `(blt_lowBranchAt ,S ,S ,S ,S) (at 'anl 'anr))) not-blocks)))
				(row 'wait (λ (in at) `(Lsyl (blt_overSame ,item-set ,S) (iand (iand ,(a-body (in 0) waits) ,(known-as '(!! blt_lowLet f e x d n o w) (at 'anl 'anr 'anl))) ,not-blocks))))
				(row 'fused (λ (in at) (arms in (list (pS S Z0 Z0)(known-as `(blt_lowBranchAt ,S ,Z0 ,Z0 ,S) (at 'anl 'anr 'anl))) waits)))
				(row 'lift (λ (in at) `(Lsyl blt_overHigh (iand ,(in 0) (iand ,(on 'anr 'anr) (Lsyl ,(at 'anl 'anr 'anl) anl))))))
				(row 'none (λ (in at) '(La1i (ax_mp tru blt_overNone))))
				(row 'block (λ (in at) `(Lsyl (blt_overBlock ,item-set ,S) (iand (iand ,(a-body (in 0) not-blocks) ,(in 1)) ,(known-as '(!! blt_lowStart f e x o) (at 'anl 'anr 'anl 'anl))))))))
		(define F (shows-induction F "blt_counting" '(Wt Rr) '(V Ls Z Rr En) "blt_counted" count-rows))
		(theorem F pub blt_awaitsOver ((V Ls Z Rr En Wt class) (bound q s d h r i x c j k set))
			(str weighs #" /\ (blt_shows V Ls Z Rr En (blt_is q s d h r i x c j) /\ (pNat k /\ blt_awaits Wt c k)) -> (q = u1 -> blt_awaits Wt r k) /\ (~ q = u1 -> blt_awaits Wt r (ms k))")
			`(Lsyl (blt_overAt ,S) (iand (Lsyl blt_countedOut (iand (Lsyl (blt_countingAt ,S ,S ,S ,S ,S ,S ,S ,S ,S) (Lsyl blt_countingAll ,(on 'anr 'anl))) anl)) ,(on 'anr 'anr))))

		# --Where the stack is empty
		(define (word f x) (str "mem_raw_loadRel m (pAdd A blf_" f ") u8 " x))
		(define topped (str #"((pr m (pr u (pr f r)) e. Lo /\ blr_coming m A S Zs Dp (pr f r)) /\ (" (word "top" "(pAdd A blf_stack)") #" /\ (" (word "rank" "u2") #" /\ blt_opens f))) /\ blt_awaits Wt (pr f r) n -> n = mz"))
		(define top-text (str "blr_topmost A S Zs Dp Lo Wt -> " topped))
		(theorem F blr_toppedOn ((A S Zs Dp Lo Wt class) (bound m u f r n set)) top-text (alls '(m u f r n) 'Lid))
		(define F (fold (over-classes '(A S Zs Dp Lo Wt)) F (list (list 'blr_toppedOn '(m u f r n) top-text))))
		(theorem F blr_openNone ((B class)) "pNat B -> pAdd B (pMul blc_size_branch mz) = B" (proof (by lia)))
		(theorem F pub blr_unnestedAt ((M A B S Z Zs Dp Lo Wt Un F R K class) (hM "xSet M") (hF "xSet F") (hR "xSet R") (hU "xSet Un"))
			(str #"(blr_topmost A S Zs Dp Lo Wt /\ (pr M (pr Un (pr F R)) e. Lo /\ blr_coming M A S Zs Dp (pr F R))) /\ ((mem_raw_loadRel M (pAdd A blf_top) u8 (pAdd A blf_stack) /\ blt_awaits Wt (pr F R) K) /\ "
				#"(pNat B /\ (pNat K /\ Z = pAdd B (pMul blc_size_branch K)))) -> blr_unnested M A B Z F")
			(let ((none `(!! opsUse k1(Lsyl blr_natSet ,(on 'anl 'anr 'anr 'anr 'anl)) (mEqTrd (opsSym anr) (Lmpd
						(iand (iand ,(on 'anl 'anl 'anl 'anr) (iand ,(on 'anl 'anl 'anr 'anl 'anl) (iand ,(on 'anl 'anr 'anr) ,(on 'anl 'anr 'anl)))) (mpbird (Lsyl blt_countC anr) ,(on 'anl 'anl 'anr 'anl 'anr)))
						(Lsyl (blr_toppedOnAt hM hU hF hR xSetS) ,(on 'anl 'anl 'anl 'anl)))))))
				(named `(exp (mEqTrd ,(on 'anl 'anr 'anr 'anr 'anr) (mEqTrd (sylc pAddEq ,same (sylc pMulEq ,same ,none)) (Lsyl blr_openNone ,(on 'anl 'anr 'anr 'anl))))))))
))
