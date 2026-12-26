# What the procedures that take registers do to a state within a row: `blr_turn`, where the run goes on behind them, and what `assign` makes of the state
(define-library (backend baseline proof turncalls)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (bootstrap sx lib context) tr sym)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field)
		(only (backend baseline proof relate) core-of)
		(prefix (only (backend baseline proof turns) F) backend/baseline/proof/turns:)
		(prefix (only (backend baseline proof operands) F) backend/baseline/proof/operands:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/turncalls"))
		(import-unit F backend/baseline/proof/turns:F)
		(import-unit F backend/baseline/proof/operands:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define order "bls_order A B C O S")

		# --`bls_is` of the words of a place, for each kind: g, r, t and n are the block, the half of the word, the kind and the number
		(define (put-name text c by) (foldr (λ (x r) (str (if (eqv? x c) by (list->string (list x))) r)) "" (string->list text)))
		(define F (fold (λ (F k)
			(define t (car k))
			(define cell? (= t 0))
			(define kind (if cell? "mz" (number-text t)))
			(define (name s) (string->symbol (str s (number->string t))))
			(define value (if cell? "mz" "(natv D)"))
			(define place (cadr k))
			(define word (if cell? "(pAdd (pMul u100 J) (pMul u10000 G))" (str "(pAdd " kind " (pAdd (pMul u100 J) (pMul u10000 G)))")))
			(define half (str "(pAdd " kind " (pMul u100 J))"))
			(define (inner g r t n)
				(str "(((((pNat " g #" /\ pNat " r #") /\ paLT " r #" u10000) /\ " word " = pAdd " r " (pMul u10000 " g #")) /\ (" g #" = G /\ (((pNat " t #" /\ pNat J) /\ paLT " t #" u100) /\ "
					r " = pAdd " t #" (pMul u100 J)))) /\ (" t " = " (caddr k) (if cell? "" (str #" /\ ((sx_isNat " n #" /\ natv " n #" = natv D) /\ " place " = " (put-name place #\D n) ")")) "))"))
			(define sets (if cell? '(g r t) '(g r t n)))
			(define count (length sets))
			(define F1 (add-theorem F (name "bls_isC") (if cell? '((Gx Rx Tx G J class) (g r t set)) '((Gx Rx Tx G J D Dx class) (g r t n set)))
				(str #"((g = Gx /\ r = Rx) /\ t = Tx)" (if cell? "" #" /\ n = Dx") " -> (" (inner "g" "r" "t" "n") " <-> " (inner "Gx" "Rx" "Tx" "Dx") ")") '(:steps (by congr))))
			(define F2 (add-theorem F1 (name "bls_isE") (if cell? '((G J class) (bound g r t set)) '((G J D class) (bound g r t n set)))
				(str (inner "g" "r" "t" "n") " -> bls_is G " word " " value " " place " J")
				(named `(Lsyl (!! iex g) (Lsyl (!! iex r) (iand ,(on 'anl 'anl) (orld (iand ,(on 'anl 'anr 'anl) (Lsyl (!! iex t) (iand ,(on 'anl 'anr 'anr)
					,(if cell? `(orld (iand anr ,same)) `(orrd (Lsyl (!! iex n) (iand ,(on 'anr 'anr 'anl) ,(let ((is `(iand ,(on 'anr 'anl) ,(on 'anr 'anr 'anr))))
						(case t ((1) `(orld ,is)) ((2) `(orrd (orld ,is))) (else `(orrd (orrd ,is)))))))))))))))))))
			(define F3 (add-theorem F2 (name "bls_half") '((J class)) (str #"pNat J /\ paLT J u100 -> paLT " half " u10000") '(:steps (by lia :cert ((0 256))))))
			(define j (if cell? (on 'anr 'anl) (on 'anl 'anr 'anl)))
			(define g (if cell? 'anl (on 'anl 'anl)))
			(define below (if cell? 'anr (on 'anl 'anr)))
			(define kind-nat `(La1i ,(bkM-nat t)))
			(define half-nat `(sylc pAddNat ,kind-nat (sylc pMulNat (La1i ,(bkM-nat 256)) ,j)))
			(define parts
				`(iand (iand (iand (iand (iand ,g ,half-nat) (Lsyl ,(name "bls_half") ,below)) ,(sym `(Lsyl ,(name "blr_sum") (iand ,j ,g))))
					(iand ,same (iand (iand (iand ,kind-nat ,j) (La1i ,(bkM-lt t 256))) ,same))) ,(if cell? same `(iand ,same (iand (iand anr ,same) ,same)))))
			(define (eqs i) (if (= i 1) (at count 1) `(iand ,(eqs (- i 1)) ,(at count i))))
			(add-theorem F3 (name "bls_isOf") (list (if cell? '(G J class) '(G J D class)) (cons 'bound (append sets '(set))))
				(str #"(pNat G /\ (pNat J /\ paLT J u100))" (if cell? "" #" /\ sx_isNat D") " -> bls_is G " word " " value " " place " J")
				(foldr (λ (x p) `(!! opsUse ,(car x) (Lsyl ,(cdr x) ,(up (car (cddr (assq (car x) '((g 0 0) (r 0 1) (t 0 2) (n 0 3))))))) ,p))
					`(Lsyl (!! ,(name "bls_isE") ,@sets) (mpbird (Lsyl ,(name "bls_isC") ,(eqs count)) (Lsyl ,parts ,(up count))))
					(append (list (cons 'g `(Lsyl abl_natSet ,g)) (cons 'r '(La1i blm_addSet)) (cons 't `(La1i ,(num t)))) (if cell? '() (list (cons 'n '(Lsyl sx_indSet anr))))))))
			F '((0 "sx_pCell" "blc_cell") (1 "(sx_pReg D)" "blc_register") (2 "(sx_pConst D)" "blc_constant") (3 "(sx_pLab D)" "blc_label"))))

		# --The widths, when Y gets the width V
		(theorem F bls_edge ((a b set) (R class)) "iterEdge a b R <-> pr a b e. R" '(!! exeqi p @ aneq1i xOp))
		(theorem F bls_updC((G A V I X class) (i x set)) #"i = I /\ x = X -> ((i = A /\ x = V \/ ~ i = A /\ pr i x e. G -> pr i x e. yb_set G A V) <-> (I = A /\ X = V \/ ~ I = A /\ pr I X e. G -> pr I X e. yb_set G A V))" '(:steps (by congr)))
		(theorem F bls_updI ((G A V I X class) (bound i x set) (hi "xSet I") (hx "xSet X")) #"I = A /\ X = V \/ ~ I = A /\ pr I X e. G -> pr I X e. yb_set G A V"
			`(ax_mp tru (!! opsUse i (La1i hi) (!! opsUse x (La1i hx) (mpbid (Lsyl bls_updC (iand ,(at 2 1) ,(at 2 2))) (La1i (Lsyl (bi1i bls_edge) (Lsyl (bi2i abp_updAt)
				(Lmpd Lid (orimd (exp anr) (exp (iand (Lsyl anl anr) (Lsyl (bi2i bls_edge) (Lsyl anr anr))))))))))))))
		(theorem F bls_widensSet ((D Y V class)) "T. -> bls_widens D (yb_set D (natv Y) V) Y"
			(named '(!! iald n (!! iald w (La1i (exp (Lsyl (bls_updI sxd_natvSet xSetS) (orrd Lid))))))))
		(theorem F bls_widthSet ((D Y V class) (bound i x set) (hV "xSet V")) "T. -> pr (natv Y) V e. yb_set D (natv Y) V" `(Lsyl (!! bls_updI i x sxd_natvSet hV) (orld (iand ,same ,same))))

		# --The state behind `assign`
		(define marked (str #"(bls_core J V M A B C O S G I Q H U D E X Ls T /\ (blm_same (bls_marks A C O blf_assign_frame) M N /\ "
			#"(bla_words N (blk_name A (natv Y)) Kx Vx /\ bll_others M N A (natv Y))))"))
		(define (fresh r)
			(str #"(((sx_isNat Y /\ bls_isName (natv Y)) /\ sx_isPlace Px) /\ (bls_is G Kx Vx Px " r #" /\ (pr (natv Y) " r #" e. Dn /\ bls_widens D Dn Y)))"))
		(theorem F bls_freshC ((R Y Px G Kx Vx D Dn class) (r set)) (str "r = R -> (" (fresh "r") " <-> " (fresh "R") ")") '(:steps (by congr)))
		(theorem F pub bls_placed ((J V M N A B C O S G I Q H U D Dn E X Ls T Y Px Rw Kx Vx class) (bound r n x v w set)
				(hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hK "xSet Kx") (hV "xSet Vx"))
			(str marked #" /\ (" (fresh "Rw") #" /\ pNat Rw) -> bls_core J V N A B C O S G I Q H (bl_put U Y Px) Dn E X Ls T")
			`(!! opsUse r (Lsyl abl_natSet ,(on 'anr 'anr)) (Lsyl (!! bls_assigned n x v w hA hB hC hO hG hK hV xSetS) (iand anll (mpbird (Lsyl bls_freshC anr) ,(on 'anl 'anr 'anl))))))
		(theorem F pub bls_moreAssigned ((A B C O S W M N Z F Rg R Qu Hw class))
			(str "(" order #" /\ blm_same (bls_marks A C O blf_assign_frame) M N) /\ (bls_more W M A B C O Z F R Qu Hw /\ bll_within W N A B C O Z F Rg) -> bls_more W N A B C O Z F Rg Qu Hw")
			(let* ((af (field "assign-frame")) (args (field "args")) (ord (on 'anl 'anl))
					(far `(iand ,ord (iand (Lsyl bls_marksFar ,ord) (Lsyl blm_sameLess (iand (Lsyl (bls_marksMore ,(bkM-nat af) ,(bkM-nat args) ,(le af args)) ,ord) ,(on 'anl 'anr)))))))
				`(iand (iand (Lsyl bls_queueKeep (iand ,far ,(on 'anr 'anl 'anl 'anl))) (Lsyl bls_waitsKeep (iand ,far ,(on 'anr 'anl 'anl 'anr)))) ,(on 'anr 'anr))))
		(theorem F bll_openLess ((W M A B C O Z F R class)) #"bll_open W M A B C O Z F (ms R) /\ (pNat R /\ pNat O) -> bll_open W M A B C O Z F R"
			(named `(iand anll (Lmpd anlr (!! eximd k (exp (iand
				(iand ,(on 'anr 'anl 'anl) (Lsyl bll_fitsLess (iand (iand ,(on 'anr 'anl 'anr) ,(on 'anl 'anr 'anl)) ,(on 'anl 'anr 'anr)))) ,(on 'anr 'anr))))))))
		(theorem F pub bls_moreLess ((W M A B C O Z F R Qu Hw class)) #"bls_more W M A B C O Z F (ms R) Qu Hw /\ (pNat R /\ pNat O) -> bls_more W M A B C O Z F R Qu Hw"
			(named `(iand ,(on 'anl 'anl) (Lmpd ,(on 'anl 'anr) (!! eximd f (!! eximd t (exp (iand ,(on 'anr 'anl)
				(Lsyl bll_openLess (iand ,(on 'anr 'anr) (iand ,(on 'anl 'anr 'anl) ,(on 'anr 'anl 'anr 'anl))))))))))))

		# --`assign` as 1 step: the name Y gets the place Px and the width Rw, which costs 1 change
		(def F blr_put ((J V M A B C O S G I Q H U D E X Ls T P L R W N Wo Zo Fo Rl Qu Hw class) (b set) (dummy m set)) wff
			(str #"A. m (((bls_core J V m A B C O S G I Q H U D E X Ls T /\ bls_more Wo m A B C O Zo Fo Rl Qu Hw) /\ blm_same (bls_marks A C O blf_assign_frame) M m) -> "
				"blp_leads P L R W m (sxd_from1 (cgr_w A mz)) b N)"))
		(define F (congr-lemmas F '((bls_isName 1 #t))))
		(theorem F blr_wordsC ((M A Y class) (y set) (bound x v set)) "y = Y -> (E. x E. v bla_words M (blk_name A (natv y)) x v <-> E. x E. v bla_words M (blk_name A (natv Y)) x v)" '(:steps (by congr)))
		(theorem F blr_wordsAt ((M A G U D class) (bound y x v w set)) #"bls_places M A G U D /\ (sx_isNat y /\ bls_isName (natv y)) -> E. x E. v bla_words M (blk_name A (natv y)) x v"
			(named '(Lmpd (Lmpd anr (Lsyl (!! eal y) anl)) (!! eximd x (!! eximd v (La1i (!! eex w anl)))))))
		(theorem F blr_wordsOf ((M A G U D Y class) (bound y x v w set)) #"bls_places M A G U D /\ (sx_isNat Y /\ bls_isName (natv Y)) -> E. x E. v bla_words M (blk_name A (natv Y)) x v"
			`(!! opsUse y (Lsyl sx_indSet ,(on 'anr 'anl)) (mpbid (Lsyl blr_wordsC anr) (Lsyl (!! blr_wordsAt y x v w)
				(iand (Lsyl anl anl) (iand (mpbird (Lsyl sx_indCong anr) ,(on 'anl 'anr 'anl)) (mpbird ,(congr 'congr_bls_isName '(Lsyl natvEq anr)) ,(on 'anl 'anr 'anr))))))))
		(theorem F blr_assign ((J V M A B C O S G I Q H U D Dn E X Ls T Y Px Rw Kx Vx P L R W N Wo Zo Fo Rl Qu Hw class) (b set) (bound m m2 k i g j r n x v w y f t set)
				(hM "xSet M") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Zo") (hK "xSet Kx") (hV "xSet Vx") (hW "xSet W"))
			(str #"((blm_ready P L M A N /\ blr_put J V M A B C O S G I Q H (bl_put U Y Px) Dn E X Ls T P L R W N Wo Zo Fo Rl Qu Hw b) /\ "
				#"((bls_core J V M A B C O S G I Q H U D E X Ls T /\ mem_raw_loadRel M (pAdd A blf_assign_frame) u8 W) /\ (bls_more Wo M A B C O Zo Fo (ms Rl) Qu Hw /\ pNat Rl))) /\ "
				"((" (fresh "Rw") #" /\ pNat Rw) /\ (yb_bits u40 Kx /\ yb_bits u40 Vx)) -> "
				"blp_ok P L R bln_assign M (sxd_from1 (cgr_w A (cgr_w (blk_name A (natv Y)) (cgr_w Kx (cgr_w Vx mz))))) b (pAdd (Tb1 (Tb1 u8)) N)")
			# in the context with the words of before, and that with the mark f and the end t of the log
			(let* ((base (on 'anl 'anr 'anl)) (core (pth base 'anr 'anl 'anl)) (more (pth base 'anr 'anr 'anl)) (new (on 'anl 'anr 'anr)) (name (pth new 'anl 'anl 'anl 'anl)) (own `(Lsyl bls_isOwn (Lsyl anr ,name)))
					(up1 (λ (p) `(Lsyl ,p anl))) (open (on 'anr 'anr)) (upto `(iand ,(core-of core 'order) ,(on 'anr 'anl 'anr))) (order `(Lsyl bll_orderTo ,upto))
					(step `(Lsyl blm_sameLess (iand (Lsyl bll_marksUpTo ,(up1 upto)) (Lsyl blm_sameLess (iand (Lsyl bll_marksNames (iand ,(up1 order) ,(up1 `(Lsyl anr ,name)))) ,(on 'anr 'anl 'anl)))))))
				`(Lmpd (Lsyl (!! blr_wordsOf y x v w) (iand ,(core-of (on 'anl 'anr 'anl 'anl) 'places) ,(on 'anr 'anl 'anl 'anl 'anl)))
					(Lcom12 (!! eex x (!! eex v (exp (Lmpd (Lsyl (!! bll_withinIs f t) ,(on 'anr 'anl 'anr 'anr 'anl 'anr)) (!! opsElim f (!! opsElim t (exp (Lsyl (!! bll_assign m m2 k i g j hM hA hB sxd_natvSet hK hV xSetS xSetS hZ hW)
						(iand (iand ,(pth base 'anl 'anl) (!! iald m (exp (Lmpd
								(iand (iand
									(Lsyl (!! bls_placed r n x v w hA hB hC hO hG hK hV) (iand (iand ,(up1 core) (iand ,step ,(on 'anr 'anl 'anr))) ,(up1 (pth new 'anl))))
									(Lsyl bls_moreAssigned (iand (iand ,(up1 (core-of core 'order)) ,step) (iand ,(up1 more) (Lsyl (!! bll_withinSet f t) (iand ,(up1 (on 'anr 'anl)) ,(on 'anr 'anr)))))))
									,step)
								(Lsyl (!! eal m) ,(up1 (pth base 'anl 'anr)))))))
							(iand (iand (iand ,order (iand ,(core-of core 'area) ,(core-of core 'opens))) (iand ,own ,(pth new 'anr)))
								(iand (iand ,open (iand anll ,(pth base 'anr 'anr 'anr))) ,(pth base 'anr 'anl 'anr))))))))))))))))

		# --Where the run goes on behind a procedure that takes registers: from any state with the room Q, X to come, the places U, the widths D, the queue Qu, and
		# room for Rl changes, which differs from M only by what a procedure with the frame at Fr may write
		(def F blr_turn ((J V M A B C O S G I Q H U D E X Ls T Fr P L R W Rs N Wo Zo Fo Rl Qu Hw class) (b set) (dummy m i set)) wff
			(str #"A. m A. i (((bls_core J V m A B C O S G i Q H U D E X Ls T /\ bls_more Wo m A B C O Zo Fo Rl Qu Hw) /\ (blm_same (bls_turns A C O S Fr) M m /\ ~ paLT i I)) -> "
				"blp_leads P L R W m Rs b N)"))
		(theorem F blr_turnTo ((J V M A B C O S G I Ij Q H U D E X Ls T Fr P L R W Rs N Wo Zo Fo Rl Qu Hw class) (b set) (bound m i set))
			(str #"blr_turn J V M A B C O S G I Q H U D E X Ls T Fr P L R W Rs N Wo Zo Fo Rl Qu Hw b /\ ((bls_core J V m A B C O S G Ij Q H U D E X Ls T /\ "
				#"bls_more Wo m A B C O Zo Fo Rl Qu Hw) /\ (blm_same (bls_turns A C O S Fr) M m /\ ~ paLT Ij I)) -> blp_leads P L R W m Rs b N")
			`(!! opsUseNat i ,(core-of (on 'anr 'anl 'anl) 'nat-i) (Lmpd
				(iand (iand (mpbird ,(apply congr (cons 'congr_bls_core (map (λ (i) (if (= i 9) '(Lsyl anr anr) same)) (iota 0 1 18)))) ,(on 'anl 'anr 'anl 'anl)) ,(on 'anl 'anr 'anl 'anr))
					(iand ,(on 'anl 'anr 'anr 'anl) (mpbird (noteqd ,(congr 'congr_paLT '(Lsyl anr anr) same)) ,(on 'anl 'anr 'anr 'anr))))
				(Lsyl (!! eal i) (Lsyl (!! eal m) ,(on 'anl 'anl))))))
))
