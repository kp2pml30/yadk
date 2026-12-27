# The names of the items keep the block count through each pair, in a body and into the next one; and in a program of rank 2 a body starts right behind no item
(define-library (backend baseline proof fitted)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx text terms) el-ex ex leaf open)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof objects) add-public)
		(only (backend baseline proof pairs) cases new-cases named-of listed all-by pair-names)
		(only (backend baseline proof quiets) put)
		(prefix (only (backend baseline proof sized) F) backend/baseline/proof/sized:)
		(prefix (only (backend baseline proof pairs) F) backend/baseline/proof/pairs:)
		(prefix (only (backend baseline proof quiets) F) backend/baseline/proof/quiets:)
		(prefix (only (backend baseline proof enpairs) F) backend/baseline/proof/enpairs:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/fitted"))
		(import-unit F backend/baseline/proof/sized:F)
		(import-unit F backend/baseline/proof/pairs:F)
		(import-unit F backend/baseline/proof/quiets:F)
		(import-unit F backend/baseline/proof/enpairs:F)
		(define (str . parts) (foldr string-append "" parts))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define V 'xSetS)
		(define two '(xSetP xSetS xSetS))
		(define (fits eq p) `(mpbird (Lsyl blr_fittingC ,eq) ,p))
		(define (ialds names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))

		# --In a body: each case leaves the names as they are, or gives 1 name a value, or starts a block
		(theorem F blr_newNot ((X class)) "blr_isNew X -> ~ blc_names = X" '(Lsyl blr_sizeNot blr_newKnown))
		(define (kept c)
			(let* ((eq (on 'anl 'anr 'anr 'anl)) (new (if (equal? (car c) "Empty") (on 'anl 'anr 'anl) (on 'anl 'anr 'anl 'anl)))
					(p `(exp ,(fits eq (if (equal? (list-ref c 3) "Y") 'anr `(Lsyl (blr_fitsPut hC) (iand (Lsyl blr_newNot ,new) anr)))))))
				(foldr (λ (x p) `(!! eex ,x ,p)) p (if (listed c) '(o) (named-of c)))))
		(define F (add-theorem F 'blr_pairAtFits '((Bs Y Fo Fn Ax Bx Cx Dx Fv E X Is Yn Js C class) (bound o t s p v z set) (hC "xSet C"))
			"blr_pairAt Bs Y Fo Fn Ax Bx Cx Dx Fv E X Is Yn Js -> blr_fitting C Y -> blr_fitting C Yn"
			(named (all-by (λ (p r) `(eori ,p ,r)) (cons `(exp (Lsyl (blr_fitsKnows hC) (iand ,(on 'anl 'anr 'anr 'anl) anr))) (map kept (append (cases (cons "o" V) (cons "s" V)) (new-cases "t" "s" "p" "v" "z"))))))))
		(define F (add-theorem F 'blr_pairForFits '((Bs Y Fi E X Is Yn Js C class) (bound i n a b c d v o t s p w z set) (hC "xSet C"))
			"blr_pairFor Bs Y Fi E X Is Yn Js -> blr_fitting C Y -> blr_fitting C Yn"
			(named `(eori (exp ,(fits (on 'anl 'anr 'anl) 'anr))
				,(el-ex '(i n a b c d v) `(exp (Lmpd anr (Lsyl (!! blr_pairAtFits o t s p w z hC) ,(on 'anl 'anr)))))))))
		(define F (add-public F 'blr_objectPairsFit '((Bs C H I K J class) (hC "xSet C") (hH "xSet H") (hI "xSet I") (hK "xSet K") (hJ "xSet J"))
			#"pr (pr H I) (pr K J) e. blr_objectPairs Bs /\ blr_fitting C H -> blr_fitting C K"
			(let* ((item '(xSetP (xSetP xSetS (xSetP xSetS xSetS)) xSetS)) (both `(xInjD (xSetP hH hI) (xSetP hK hJ) (xSetP ,V ,item) ,two ,(on 'anr 'anl)))
					(front `(xInjD hH hI ,V ,item ,(fst both))) (back `(xInjD hK hJ ,V ,V ,(snd both))))
				(named `(sylc ,(el-ex pair-names (leaf (fits (fst back) `(Lmpd (mpbid (Lsyl blr_fittingC ,(fst front)) ,(on 'anl 'anr)) (Lsyl (!! blr_pairForFits i n a b c d v o t s p w z hC) ,(on 'anr 'anr))))))
					(Lsyl (!! sx_abE w0 v0 (!! bpr_memberC ,@pair-names)) anl) Lid)))))

		# --Into the next body: `En` of a program of rank 2, whose books are E
		(theorem F blp_madeKnows ((E H F X B Y class) (bound s n w set)) #"pr B (pr s (pr n w)) e. E /\ Y = yb_set (blr_args F X H) blr_lispKey (pr n w) -> blp_knows E H F X B Y"
			(named `(orld ,(ex '(s n w) 'Lid))))
		(theorem F blp_entryKnows ((E H F X B Y class) (bound s n w set)) #"blp_entry E B n w /\ Y = yb_set (blr_args F X H) blr_lispKey (pr n w) -> blp_knows E H F X B Y"
			(named (open 'anl (list '(s) `(Lsyl (!! blp_madeKnows s n w) (iand anr ,(on 'anl 'anr)))))))
		(theorem F blp_entryFits ((E C H F X B Y class) (bound n w set) (hC "xSet C")) #"E. n E. w (blp_entry E B n w /\ Y = yb_set (blr_args F X H) blr_lispKey (pr n w)) -> blr_fitting C H -> blr_fitting C Y"
			(named '(!! eex n (!! eex w (exp (Lsyl (blr_fitsKnows hC) (iand (Lsyl (!! blp_entryKnows s1 n w) anl) anr)))))))
		(define F (add-public F 'blp_enFits '((E C H G K class) (hC "xSet C") (hH "xSet H") (hG "xSet G") (hK "xSet K")) #"pr (pr H G) K e. blp_en E /\ blr_fitting C H -> blr_fitting C K"
			(let ((front `(xInjD hH hG ,V (xSetP ,V ,two) ,(on 'anr 'anl))))
				(named (open '(Lsyl (!! blp_enAll h f e x b n1 w1) (mpbid (Lsyl blp_enIs (La1i (iani (xSetP hH hG) hK))) anl)) (list '(h f e x b)
					`(Lmpd ,(on 'anr 'anr) (Lmpd (mpbid (Lsyl blr_fittingC ,(fst front)) ,(on 'anl 'anr)) (exp (eord
						(exp ,(fits (on 'anr 'anr) 'anlr))
						(exp (sylc (!! blp_entryFits n1 w1 hC) ,(on 'anr 'anr 'anr) ,(on 'anl 'anr)))))))))))))
		(define F (add-public F 'blp_enThrough '((E C class) (hC "xSet C")) "T. -> blr_fitsThrough C (blp_en E)"
			(named (ialds '(h f e x v) `(La1i (blp_enFits hC ,V (xSetP ,V ,two) ,V))))))

		# --Behind the item at work no body starts
		(define (lo r) (str "pr m (pr u (pr f " r ")) e. blp_lo A N K E G O W -> ~ blp_heads " r))
		(theorem F blp_stepNotHead ((E K class) (f r s set) (bound t set)) #"E. t (blp_course E K r t /\ blp_step E f r s t) -> ~ blp_heads r" (named '(!! eex t (Lsyl anr anr))))
		(theorem F blp_loBehind ((A N K E G O W class) (m u f r set) (bound s t set)) (lo "r")
			(named (open '(!! blp_loNext s t) (list '(s) '(Lsyl (!! blp_stepNotHead t) (Lsyl anr anr))))))
		(theorem F blp_loBehindC ((A N K E G O W R class) (m u f r set)) (str "r = R -> ((" (lo "r") ") <-> (" (lo "R") "))") (proof (by congr)))
		(theorem F blp_loBehindAt ((A N K E G O W R class) (m u f set) (bound r s t set) (hR "xSet R")) (lo "R")
			`(ax_mp tru ,(wits '((r hR)) '(mpbid (Lsyl blp_loBehindC anr) (La1i (!! blp_loBehind s t))))))
		(define front "pr (blt_with f e x) r")
		(define (head i n y z) (str "(" front " = pr (pr (pr " i " " n ") " y ") " z #" /\ (" i " = blc_op_block \\/ " i " = blc_op_start))"))
		(theorem F blp_headC ((I N Y Z class) (f e x r i n y z set)) (str #"i = I /\ (n = N /\ (y = Y /\ z = Z)) -> (" (head "i" "n" "y" "z") " <-> " (head "I" "N" "Y" "Z") ")") (proof (by congr)))
		(theorem F blp_headEq ((G class) (f e x r set)) "f = G -> pr (pr f (pr e x)) r = pr (pr G (pr e x)) r" (proof (by congr)))
		(theorem F blp_headOf ((I N class) (f e x r set) (bound i n y z set) (hI "xSet I") (hN "xSet N")) (str #"f = pr I N /\ (I = blc_op_block \/ I = blc_op_start) -> blp_heads (" front ")")
			(named (put '(i n y z) `(hI hN ,two ,V) 'blp_headC '(iand (Lsyl blp_headEq anl) anr))))
		(define same '(La1i mEqId))
		(define (op name) (num (offset name)))
		(define starts #"(E. l blt_starts f l \/ E. t f = pr blc_op_start t)")
		(theorem F blp_headsAre ((f e x r set) (bound l n a c d v t set)) (str starts " -> blp_heads (" front ")")
			(named `(eori ,(el-ex '(l n a c d v) `(Lsyl (blp_headOf ,(op "blc_op-block") (xSetP ,V (xSetP ,V (xSetP ,V (xSetP ,V ,two))))) (iand Lid (orld ,same))))
				(!! eex t (Lsyl (blp_headOf ,(op "blc_op-start") ,V) (iand Lid (orrd ,same)))))))
		(define F (add-public F 'blp_loneSized '((Ev Sz A N K E G O W class)) "T. -> blr_lone Sz Ev (blp_lo A N K E G O W)"
			(named (ialds '(m u i f e x r) `(exp (sylc absurd (Lsyl (blp_loBehindAt (xSetP (xSetP ,V ,two) ,V)) ,(on 'anr 'anl)) (Lsyl (!! blp_headsAre l1 n1 a1 c1 d1 v1 t1) ,(on 'anr 'anr))))))))
	))
