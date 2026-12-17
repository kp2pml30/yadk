# Transpiled once from R3.1.3/stagebe/R3.2.3/x/xsLib.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 x xsLib)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 x xiLib) F) R3.1.3/stagebe/R3.2.3/x/xiLib:)
		(prefix (only (R3.1.3 stagebe R3.2.3 x xiLib) xic-tab) xiLib:)
		(only (R0.2b library logic) foldl)
		(only (R3.2.2 stage R2.3.2b yair irData) ir_numNe)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-unfold)
		(only (R3.2.3 a64 sem) bkM-add bkM-lt bkM-mul bkM-nat bkM-suc)
		(only (R3.1.3 stagebe R3.2.3 x xiLib) xic-c xic-cong xic-lemma xic-w))
	(export F xic-tab xsH xs-inj xs-uses xs-iex xs-mp xs-dbody xs-sub xs-ex xs-injc xs-disj xs-immW xs-under xs-suba xs-opDisj xs-opOk xs-tr xs-wb xs-res xs-mem xs-is xs-isNum xs-tail xs-dropn xs-drop xs-nth xs-at xs-len xs-dropP xs-atP xs-nthP xs-listP xs-list xs-ballFrom xs-range xs-vty xs-sigok snum-x xs-walk1 xs-ns xs-no xs-pf-2 xs-pf xs-ev xs-cnat xs-clt xs-walk2 xs-pw xs-pw2)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/x/xsLib"))
		# xiLib's table
		(define xic-tab xiLib:xic-tab)
		(import-unit F R3.1.3/stagebe/R3.2.3/x/xiLib:F)
		# Bounded quantifiers over numerals, grown one numeral at a time
		(theorem F xs_b0 ((bound m set) (P (wff m))) #"A. m (word_below mz m -> P)"
			'(ax_gen @ sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anl)) anr))
		(theorem F xs_bS
			((bound m set) (N N2 class) (P (wff m)) (Q wff) (n #"pNat N") (e #"ms N = N2")
				(c #"m = N -> (P <-> Q)") (h #"A. m (word_below N m -> P)") (q #"Q"))
			#"A. m (word_below N2 m -> P)"
			'(ax_gen @ Lmpd
				(mpbid (sylc xi_ltSucc (Lsyl indNatCv anl) (La1i n)) (mpbird (La1i (ordLtCongR e)) anr)) @
				eord (exp @ Lsyl (ax_mp h eal) (iand anll anr)) (exp @ mpbird (Lsyl c anr) (La1i q))))
		(theorem F xs_c0 ((bound t set) (P (wff t))) #"A. t (word_below u1 t -> paLT mz t -> P)"
			'(ax_gen @ exp @ Lmpd
				(mpbid (sylc xi_ltSucc (Lsyl indNatCv anll) (La1i pZeroNat))
					(mpbid (La1i (ordLtCongR Tb10)) anlr)) @ eord
				(exp @ sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anll anl))) anr)
				(exp @ sylc absurd (La1i (ordZeroLeast pZeroNat)) (mpbid (Lsyl ordLtCongR anr) (Lsyl anr anl)))))
		(define (xsH k i) (if (= i k) 'anr (list 'Lsyl (xsH (- k 1) i) 'anl)))
		(define (xs-inj n i p)
			(if (= n 1) p (if (= i n) (list 'Lsyl 'orr p) (list 'Lsyl 'orl (xs-inj (- n 1) i p)))))
		(define (xs-uses specs body)
			(if (mm1-null? specs) body
				(list '!! 'ir_use (car (car specs)) (list 'La1i (mm1-nth 1 (car specs)))
					(xs-uses (cdr specs) body))))
		(define (xs-iex vs body)
			(if (mm1-null? vs) body (list 'Lsyl (list '!! 'iex (car vs)) (xs-iex (cdr vs) body))))
		(define xs-mp
			(mm1-fix-variadic
				(lambda (xs-mp %args)
					(let* ((f (list-ref %args 0)) (xs (list-tail %args 1)))
						(foldl xs f (lambda (acc x) (list 'ax_mp x acc)))))))
		# A class witness that is a set; a natural witness
		(theorem F xs_ex1
			((bound x set) (A class) (P (wff x)) (Q wff) (s #"ir_isSet A") (c #"x = A -> (P <-> Q)") (q #"Q"))
			#"E. x P"
			'(ax_mp s @ eximi @ mpbird c (La1i q)))
		(theorem F xs_exN ((bound x set) (A class) (P (wff x)) (n #"pNat A") (h #"finiteNat x /\ x = A -> P"))
			#"E. x P"
			'(ax_mp n (eximi h)))
		(define (xs-dbody f)
			(mm1-lazy (tac-bind (mm1-get-decl f) (lambda (%v2) (tac-return (mm1-nth 6 %v2))))))
		(define (xs-sub e v r)
			(if (mm1-atom? e) e
				(if (and (mm1-equal? (car e) 'cv) (mm1-equal? (mm1-nth 1 e) v)) r
					(map (lambda (x) (xs-sub x v r)) e))))
		(define (xs-ex xic-tab body vals sets inner)
			(mm1-lazy
				(if (mm1-null? vals) (tac-return inner)
					(let* ((v (mm1-nth 1 body)) (X (mm1-nth 2 body)))
						(tac-bind (xic-w xic-tab X (list (list v 'Lid)))
							(lambda (%v5)
								(tac-bind (xs-ex xic-tab (xs-sub X v (car vals)) (cdr vals) (cdr sets) inner) (lambda (%v6) (tac-return (list 'xs_ex1 (car sets) %v5 %v6))))))))))
		(define (xs-injc n i p)
			(if (= n 1) p (if (= i n) (list 'ax_mp p 'orr) (list 'ax_mp (xs-injc (- n 1) i p) 'orl))))
		(define (xs-disj e n i) (if (= n 1) e (if (= i n) (mm1-nth 2 e) (xs-disj (mm1-nth 1 e) (- n 1) i))))
		(define (xs-immW xic-tab c lt)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind (xic-c xic-tab (list c '(cv l)) '((l anr)))
								(lambda (%v11) (tac-return (list 'opsSym %v11))))
							(lambda (%v12) (tac-return (list 'iand %v12 '(La1i mEqId)))))
						(lambda (%v13)
							(tac-return
								(list 'iand %v13 (list 'iand 'anl (list 'mpbird '(Lsyl word_ltCongL anr) (list 'La1i lt)))))))
					(lambda (%v14) (tac-return (list 'xs_exN 'nX %v14))))))
		(define (xs-under body vs vals)
			(if (mm1-null? vs) body
				(xs-under (xs-sub (mm1-nth 2 body) (car vs) (car vals)) (cdr vs) (cdr vals))))
		(define (xs-suba e v r)
			(if (mm1-atom? e) (if (mm1-equal? e v) r e) (map (lambda (x) (xs-suba x v r)) e)))
		(define (xs-opDisj F% A i)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind (xs-dbody 'bk_opOk)
								(lambda (%v19) (tac-return (xs-under %v19 '(f a k) (list F% A 'K)))))
							(lambda (%v20) (tac-return (mm1-nth 2 %v20))))
						(lambda (%v21) (tac-return (mm1-nth 2 %v21))))
					(lambda (%v22) (tac-return (xs-disj %v22 6 i))))))
		(define (xs-opOk xic-tab F% A sF sA i pf)
			(mm1-lazy
				(tac-bind (xs-dbody 'bk_opOk)
					(lambda (%v34)
						(tac-bind
							(tac-bind (tac-bind (tac-bind (if (mm1-fn? pf) (tac-bind (xs-opDisj F% A i) (lambda (%v30) (mm1-call pf %v30))) (tac-return pf)) (lambda (%v31) (tac-return (xs-injc 6 i %v31)))) (lambda (%v32) (tac-return (list 'iani 'hl %v32)))) (lambda (%v33) (tac-return (list 'iani 'hn %v33))))
							(lambda (%v35) (xs-ex xic-tab %v34 (list F% A 'K) (list sF sA 'sK) %v35)))))))
		(define (xs-tr xic-tab e v pv pf)
			(mm1-lazy
				(tac-bind (xic-w xic-tab e (list (list v pv)))
					(lambda (%v38) (tac-return (list 'mpbird %v38 (list 'La1i pf)))))))
		(define (xs-wb lt) (list 'iand 'anl (list 'mpbird '(Lsyl word_ltCongL anr) (list 'La1i lt))))
		# Supported operations
		(theorem F xs_opC1
			((L D J M T X K class) (nX #"pNat X") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fConst1 X) cz K") (hl #"paLT (bk_en L J M T) bk_fs")
				(lx #"paLT X word_mod1"))
			#"bk_opOk L D J M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(tac-bind (xs-immW xic-tab 'ir_fConst1 'lx)
						(lambda (%v39)
							(xs-opOk xic-tab '(ir_fConst1 X) '(cz) '(ir_pairIsSet ir_czIsSet (xi_natSet nX)) 'ir_czIsSet 1
								%v39))))))
		(theorem F xs_opC64
			((L D J M T X K class) (nX #"pNat X") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op (ir_fConst64 X) cz K") (hl #"paLT (bk_en L J M T) bk_fs")
				(lx #"paLT X word_mod64"))
			#"bk_opOk L D J M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(tac-bind (xs-immW xic-tab 'ir_fConst64 'lx)
						(lambda (%v40)
							(xs-opOk xic-tab '(ir_fConst64 X) '(cz) '(ir_pairIsSet ir_n1IsSet (xi_natSet nX)) 'ir_czIsSet
								2 %v40))))))
		(theorem F xs_opBin
			((L D J M T F X Y K class) (sF #"ir_isSet F") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(sK #"ir_isSet K") (hf #"F = ir_fEq64 \/ F = ir_fAdd64 \/ F = ir_fSub64")
				(hn #"bk_node L J M T = ir_op F (ir_l2 X Y) K") (hl #"paLT (bk_en L J M T) bk_fs")
				(ax #"bk_arg L J M T X (ir_tWord ir_w64)") (ay #"bk_arg L J M T Y (ir_tWord ir_w64)"))
			#"bk_opOk L D J M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xs-opOk xic-tab 'F '(ir_l2 X Y) 'sF '(ir_pairIsSet sX (ir_pairIsSet sY ir_czIsSet)) 3
						(mm1-efn
							(lambda (d)
								(mm1-lazy
									(tac-bind (xs-ex xic-tab (mm1-nth 2 d) '(X Y) '(sX sY) '(iani mEqId (iani ax ay))) (lambda (%v41) (tac-return (list 'iani '(orl hf) %v41)))))))))))
		(theorem F pub bk_acceptLt
			((L D J M T X Y K class) (sX #"ir_isSet X") (sY #"ir_isSet Y") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_op ir_fLtU64 (ir_l2 X Y) K") (hl #"paLT (bk_en L J M T) bk_fs")
				(ax #"bk_arg L J M T X (ir_tWord ir_w64)") (ay #"bk_arg L J M T Y (ir_tWord ir_w64)"))
			#"bk_opOk L D J M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15)
					(xs-opOk xic-tab '(ir_fLtU64) '(ir_l2 X Y) '(ir_pairIsSet ir_n11IsSet ir_czIsSet)
						'(ir_pairIsSet sX (ir_pairIsSet sY ir_czIsSet)) 3
						(mm1-efn
							(lambda (d)
								(mm1-lazy
									(tac-bind (xs-ex xic-tab (mm1-nth 2 d) '(X Y) '(sX sY) '(iani mEqId (iani ax ay))) (lambda (%v42) (tac-return (list 'iani '(orr mEqId) %v42)))))))))))
		(theorem F xs_opAddr
			((L D J M T V S K J2 B2 class) (sV #"ir_isSet V") (sS #"ir_isSet S") (sK #"ir_isSet K")
				(sB #"ir_isSet B2") (nJ #"pNat J2") (lJ #"paLT J2 (bk_nb L)")
				(hat #"bk_at L J2 = ir_block V S B2") (hn #"bk_node L J M T = ir_op (ir_fAddr V S) cz K")
				(hl #"paLT (bk_en L J M T) bk_fs"))
			#"bk_opOk L D J M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(tac-bind
						(tac-bind (xic-w xic-tab '(wceq (bk_at L J2) (ir_block V S (cv b))) '((b Lid)))
							(lambda (%v43) (tac-return (list 'xs_ex1 'sB %v43 'hat))))
						(lambda (eb)
							(xs-opOk xic-tab '(ir_fAddr V S) '(cz) '(ir_pairIsSet ir_n8IsSet (ir_pairIsSet sV sS))
								'ir_czIsSet 4
								(mm1-efn
									(lambda (d) (mm1-lazy (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (xic-c xic-tab '(bk_at L (cv j)) '((j anr))) (lambda (%v44) (tac-return (list 'Lsyl %v44 'anl)))) (lambda (%v45) (tac-return (list 'mEqTrd %v45 'anr)))) (lambda (%v46) (tac-return (list 'iand (list 'Lsyl (xs-wb 'lJ) 'anl) %v46)))) (lambda (%v47) (tac-return (list 'exp %v47)))) (lambda (%v48) (tac-return (list 'eximd %v48)))) (lambda (%v49) (tac-return (list 'Lmpd (list 'La1i eb) %v49)))) (lambda (%v50) (tac-return (list 'xs_exN 'nJ %v50)))) (lambda (%v51) (tac-return (list 'iani '(iani mEqId mEqId) %v51)))) (lambda (%v52) (xs-ex xic-tab d '(V S) '(sV sS) %v52))))))))))))
		(theorem F xs_opTab
			((L D J M T H E K R class) (sH #"ir_isSet H") (sE #"ir_isSet E") (sK #"ir_isSet K") (nR #"pNat R")
				(lR #"paLT R (bk_nt D)") (hh #"bk_th D R = H") (he #"bk_te D R = E")
				(hn #"bk_node L J M T = ir_op (ir_fTable H E) cz K") (hl #"paLT (bk_en L J M T) bk_fs"))
			#"bk_opOk L D J M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(xs-opOk xic-tab '(ir_fTable H E) '(cz) '(ir_pairIsSet ir_n10IsSet (ir_pairIsSet sH sE)) 'ir_czIsSet 5
						(mm1-efn
							(lambda (d)
								(mm1-lazy
									(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (xic-c xic-tab '(bk_th D (cv r)) '((r anr))) (lambda (%v53) (tac-return (list 'mEqTrd %v53 '(La1i hh))))) (lambda (%v55) (tac-bind (tac-bind (xic-c xic-tab '(bk_te D (cv r)) '((r anr))) (lambda (%v54) (tac-return (list 'mEqTrd %v54 '(La1i he))))) (lambda (%v56) (tac-return (list 'iand %v55 %v56)))))) (lambda (%v57) (tac-return (list 'iand (xs-wb 'lR) %v57)))) (lambda (%v58) (tac-return (list 'xs_exN 'nR %v58)))) (lambda (%v59) (tac-return (list 'iani '(iani mEqId mEqId) %v59)))) (lambda (%v60) (xs-ex xic-tab d '(H E) '(sH sE) %v60))))))))))
		(theorem F xs_opGet
			((L D J M T E X Y K class) (sE #"ir_isSet E") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(sK #"ir_isSet K") (hn #"bk_node L J M T = ir_op (ir_fGet E) (ir_l2 X Y) K")
				(hl #"paLT (bk_en L J M T) bk_fs") (ax #"bk_arg L J M T X (ir_tTable ir_w64 E)")
				(ay #"bk_arg L J M T Y (ir_tWord ir_w64)"))
			#"bk_opOk L D J M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34)
					(xs-opOk xic-tab '(ir_fGet E) '(ir_l2 X Y) '(ir_pairIsSet ir_n7IsSet sE)
						'(ir_pairIsSet sX (ir_pairIsSet sY ir_czIsSet)) 6
						(mm1-efn
							(lambda (d)
								(mm1-lazy
									(tac-bind (tac-bind (xs-ex xic-tab (mm1-nth 2 (xs-under d '(e) '(E))) '(X Y) '(sX sY) '(iani mEqId (iani ax ay))) (lambda (%v61) (tac-return (list 'iani 'mEqId %v61)))) (lambda (%v62) (xs-ex xic-tab d '(E) '(sE) %v62))))))))))
		# Supported effect, terminators, groups
		(theorem F xs_effSet
			((L J M T E X Y Z K class) (sE #"ir_isSet E") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(sZ #"ir_isSet Z") (sK #"ir_isSet K")
				(hn #"bk_node L J M T = ir_eff (ir_eSet E) (ir_l3 X Y Z) K")
				(ax #"bk_arg L J M T X (ir_tTable ir_w64 E)") (ay #"bk_arg L J M T Y (ir_tWord ir_w64)")
				(az #"bk_arg L J M T Z E"))
			#"bk_effOk L J M T"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind (xs-dbody 'bk_effOk)
							(lambda (%v63)
								(tac-return (xs-under %v63 '(f a k) '((ir_eSet E) (ir_l3 X Y Z) K)))))
						(lambda (%v64) (tac-return (mm1-nth 2 %v64))))
					(lambda (b3)
						(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45 aux46 aux47 aux48)
							(tac-bind (xs-dbody 'bk_effOk)
								(lambda (%v68) (tac-bind (tac-bind (tac-bind (tac-bind (xs-ex xic-tab (mm1-nth 2 (xs-under b3 '(e) '(E))) '(X Y Z) '(sX sY sZ) '(iani mEqId (iani ax (iani ay az)))) (lambda (%v65) (tac-return (list 'iani 'mEqId %v65)))) (lambda (%v66) (xs-ex xic-tab b3 '(E) '(sE) %v66))) (lambda (%v67) (tac-return (list 'iani 'hn %v67)))) (lambda (%v69) (xs-ex xic-tab %v68 '((ir_eSet E) (ir_l3 X Y Z) K) '((ir_pairIsSet ir_n1IsSet sE) (ir_pairIsSet sX (ir_pairIsSet sY (ir_pairIsSet sZ ir_czIsSet))) sK) %v69))))))))))
		(theorem F xs_endExit
			((L J M T X class) (sX #"ir_isSet X") (hn #"bk_node L J M T = ir_exit X")
				(ax #"bk_arg L J M T X (ir_tWord ir_w1)") (hf #"~ paLT bk_fs (bk_en L J M T)"))
			#"bk_endOk L J M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(tac-bind
						(tac-bind
							(tac-bind (xs-dbody 'bk_endOk) (lambda (%v71) (tac-return (mm1-nth 1 %v71))))
							(lambda (%v72) (xs-ex xic-tab %v72 '(X) '(sX) '(iani hn (iani ax hf)))))
						(lambda (%v73) (tac-return (list 'ax_mp %v73 'orl)))))))
		(theorem F xs_endJmp
			((bound i t u y set) (L J M T X A S class) (sX #"ir_isSet X") (sA #"ir_isSet A")
				(sS #"ir_isSet S") (hn #"bk_node L J M T = ir_jmp X A") (ax #"bk_arg L J M T X (ir_tCode S)")
				(hl #"bk_list A (bk_len S)") (hf #"~ paLT bk_fs (pAdd (bk_en L J M T) (bk_len S))")
				(hall
					#"A. t A. i (word_below (bk_len S) t -> pAdd (pAdd i t) u1 = bk_len S -> E. y E. u ((bk_nth A t y /\ bk_nth S i u) /\ bk_arg L J M T y u))"))
			#"bk_endOk L J M T"
			(mm1-proof
				(tac-bind (tac-bind (xs-dbody 'bk_endOk) (lambda (%v75) (tac-return (mm1-nth 2 %v75))))
					(lambda (b)
						(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31)
							(tac-bind
								(tac-bind (tac-bind (xs-ex xic-tab (mm1-nth 2 (xs-under b '(x a) '(X A))) '(S) '(sS) '(iani ax (iani (iani hl hf) hall))) (lambda (%v76) (tac-return (list 'iani 'hn %v76)))) (lambda (%v77) (xs-ex xic-tab b '(X A) '(sX sA) %v77)))
								(lambda (%v78) (tac-return (list 'ax_mp %v78 'orr)))))))))
		(theorem F xs_grpMid ((L D J M class) (h #"bk_midOk L D J M mz")) #"bk_grpOk L D J M"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) '(ax_mp h orl)))
		(theorem F xs_grpBr
			((bound t set) (L D J M X B C G class) (sX #"ir_isSet X") (sB #"ir_isSet B") (sC #"ir_isSet C")
				(nG #"pNat G") (hn #"bk_node L J M mz = ir_br X B C")
				(ax #"bk_arg L J M mz X (ir_tWord ir_w1)") (hf #"~ paLT bk_fs (bk_en L J M mz)")
				(hg #"bk_glen L J M G")
				(ht
					#"A. t (word_below G t -> paLT mz t -> (ms t = G /\ bk_endOk L J M t) \/ (paLT (ms t) G /\ bk_midOk L D J M t))"))
			#"bk_grpOk L D J M"
			(mm1-proof
				(tac-bind (tac-bind (xs-dbody 'bk_grpOk) (lambda (%v80) (tac-return (mm1-nth 2 %v80))))
					(lambda (b)
						(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
							(tac-bind
								(tac-bind (tac-bind (tac-bind (xs-ex xic-tab (mm1-nth 2 (mm1-nth 2 (xs-under b '(x b c) '(X B C)))) '(G) '((xi_natSet nG)) '(iani hg ht)) (lambda (%v81) (tac-return (list 'iani 'hf %v81)))) (lambda (%v82) (tac-return (list 'iani '(iani hn ax) %v82)))) (lambda (%v83) (xs-ex xic-tab b '(X B C) '(sX sB sC) %v83)))
								(lambda (%v84) (tac-return (list 'ax_mp %v84 'orr)))))))))
		(theorem F xs_glenI
			((bound t set) (L J M G Tl class) (hb #"bk_isBr (bk_node L J M mz)") (nG #"pNat G")
				(lt #"paLT u1 G") (nT #"pNat Tl") (eT #"ms Tl = G") (he #"bk_isEnd (bk_node L J M Tl)")
				(hall
					#"A. t (word_below G t -> paLT mz t -> ms t = G \/ bk_isOp (bk_node L J M t) \/ bk_isEff (bk_node L J M t))"))
			#"bk_glen L J M G"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (xs-ex xic-tab '(wex t (wa (wceq (ms (cv t)) G) (bk_isEnd (bk_node L J M (cv t))))) '(Tl) '((xi_natSet nT)) '(iani eT he)) (lambda (%v86) (tac-return (list 'iani %v86 'hall))))
								(lambda (%v87) (tac-return (list 'iani '(iani nG lt) %v87))))
							(lambda (%v88) (tac-return (list 'iani 'hb %v88))))
						(lambda (%v89) (tac-return (list 'ax_mp %v89 'orr)))))))
		# Static types of indices and typed arguments
		(theorem F xs_tyS
			((L J M T N Y Mp A B class) (nM #"pNat Mp") (lt #"paLT Mp M")
				(hr #"bk_resTy (bk_node L J Mp mz) Y") (ha #"bk_en L J Mp mz = A") (hb #"bk_en L J M T = B")
				(q #"pAdd (pAdd A N) u1 = B"))
			#"bk_ty L J M T N Y"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (xs-tr xic-tab '(bk_isOp (bk_node L J (cv m) (mz))) 'm 'anr '(bkS_nresOp hr)) (lambda (%v91) (tac-return (list 'iand (xs-wb 'lt) %v91)))) (lambda (%v94) (tac-bind (tac-bind (xs-tr xic-tab '(wceq (pAdd (pAdd (bk_en L J (cv m) (mz)) N) (u1)) (bk_en L J M T)) 'm 'anr '(Teqtr (Taddeq1 (Taddeq1 ha)) (Teqtr q (Teqcom hb)))) (lambda (%v92) (tac-bind (xs-tr xic-tab '(bk_resTy (bk_node L J (cv m) (mz)) Y) 'm 'anr 'hr) (lambda (%v93) (tac-return (list 'iand %v92 %v93)))))) (lambda (%v95) (tac-return (list 'iand %v94 %v95))))))
								(lambda (%v96) (tac-return (list 'xs_exN 'nM %v96))))
							(lambda (%v97) (tac-return (list 'ax_mp %v97 'orl))))
						(lambda (%v98) (tac-return (list 'ax_mp %v98 'orl)))))))
		(theorem F xs_tyT
			((L J M T N Y Tp A B class) (nT #"pNat Tp") (lt #"paLT Tp T")
				(hr #"bk_resTy (bk_node L J M Tp) Y") (ha #"bk_en L J M Tp = A") (hb #"bk_en L J M T = B")
				(q #"pAdd (pAdd A N) u1 = B"))
			#"bk_ty L J M T N Y"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19)
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (xs-tr xic-tab '(bk_isOp (bk_node L J M (cv t))) 't 'anr '(bkS_nresOp hr)) (lambda (%v100) (tac-return (list 'iand (xs-wb 'lt) %v100)))) (lambda (%v103) (tac-bind (tac-bind (xs-tr xic-tab '(wceq (pAdd (pAdd (bk_en L J M (cv t)) N) (u1)) (bk_en L J M T)) 't 'anr '(Teqtr (Taddeq1 (Taddeq1 ha)) (Teqtr q (Teqcom hb)))) (lambda (%v101) (tac-bind (xs-tr xic-tab '(bk_resTy (bk_node L J M (cv t)) Y) 't 'anr 'hr) (lambda (%v102) (tac-return (list 'iand %v101 %v102)))))) (lambda (%v104) (tac-return (list 'iand %v103 %v104))))))
								(lambda (%v105) (tac-return (list 'xs_exN 'nT %v105))))
							(lambda (%v106) (tac-return (list 'ax_mp %v106 'orr))))
						(lambda (%v107) (tac-return (list 'ax_mp %v107 'orl)))))))
		(theorem F xs_tyP
			((L J M T N Y I K B class) (nI #"pNat I") (lI #"paLT I K") (hk #"bk_k L J = K")
				(hb #"bk_en L J M T = B") (q #"pAdd B I = pAdd N K") (hy #"bk_nth (bk_sig L J) I Y"))
			#"bk_ty L J M T N Y"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (xs-tr xic-tab '(wceq (pAdd (bk_en L J M T) (cv i)) (pAdd N (bk_k L J))) 'i 'anr '(Teqtr (Taddeq1 hb) (Teqtr q (Teqcom (Taddeq2 hk))))) (lambda (%v109) (tac-return (list 'iand (xs-wb '(mpbir (ordLtCongR hk) lI)) %v109))))
								(lambda (%v110) (tac-bind (xs-tr xic-tab '(bk_nth (bk_sig L J) (cv i) Y) 'i 'anr 'hy) (lambda (%v111) (tac-return (list 'iand %v110 %v111))))))
							(lambda (%v112) (tac-return (list 'xs_exN 'nI %v112))))
						(lambda (%v113) (tac-return (list 'ax_mp %v113 'orr)))))))
		(theorem F xs_argI
			((L J M T X Y N B class) (nN #"pNat N") (hx #"X = bk_num N") (hb #"bk_en L J M T = B")
				(lt #"paLT N B") (ht #"bk_ty L J M T N Y"))
			#"bk_arg L J M T X Y"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30)
					(tac-bind (xs-dbody 'bk_arg)
						(lambda (%v115)
							(xs-ex xic-tab %v115 '(N) '((xi_natSet nN))
								'(iani hx (iani (mpbir (ordLtCongR hb) lt) ht))))))))
		# Result types of operations
		(define (xs-res xic-tab Ty F% sF i pf)
			(mm1-lazy
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(tac-bind
						(tac-bind (xs-dbody 'bk_resTy) (lambda (%v120) (tac-return (xs-suba %v120 'T Ty))))
						(lambda (%v121)
							(xs-ex xic-tab %v121 (list F% 'A 'K) (list sF 'sA 'sK) (list 'iani 'hx (xs-injc 7 i pf))))))))
		(theorem F xs_resC1
			((X V A K class) (sV #"ir_isSet V") (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hx #"X = ir_op (ir_fConst1 V) A K"))
			#"bk_resTy X (ir_tWord ir_w1)"
			(mm1-proof
				(tac-bind
					(tac-bind (xs-ex xic-tab '(wex l (wceq (ir_fConst1 V) (ir_fConst1 (cv l)))) '(V) '(sV) 'mEqId)
						(lambda (%v123) (tac-return (list 'iani %v123 'mEqId))))
					(lambda (%v124)
						(xs-res xic-tab '(ir_tWord (ir_w1)) '(ir_fConst1 V) '(ir_pairIsSet ir_czIsSet sV) 1 %v124)))))
		(theorem F xs_resC64
			((X V A K class) (sV #"ir_isSet V") (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hx #"X = ir_op (ir_fConst64 V) A K"))
			#"bk_resTy X (ir_tWord ir_w64)"
			(mm1-proof
				(tac-bind
					(tac-bind (xs-ex xic-tab '(wex l (wceq (ir_fConst64 V) (ir_fConst64 (cv l)))) '(V) '(sV) 'mEqId)
						(lambda (%v125) (tac-return (list 'iani %v125 'mEqId))))
					(lambda (%v126)
						(xs-res xic-tab '(ir_tWord (ir_w64)) '(ir_fConst64 V) '(ir_pairIsSet ir_n1IsSet sV) 2 %v126)))))
		(theorem F xs_resEq
			((X A K class) (sA #"ir_isSet A") (sK #"ir_isSet K") (hx #"X = ir_op ir_fEq64 A K"))
			#"bk_resTy X (ir_tWord ir_w1)"
			(mm1-proof
				(xs-res xic-tab '(ir_tWord (ir_w1)) '(ir_fEq64) '(ir_pairIsSet ir_n2IsSet ir_czIsSet) 3
					'(iani (orl mEqId) mEqId))))
		(theorem F pub bk_typeLt
			((X A K class) (sA #"ir_isSet A") (sK #"ir_isSet K") (hx #"X = ir_op ir_fLtU64 A K"))
			#"bk_resTy X (ir_tWord ir_w1)"
			(mm1-proof
				(xs-res xic-tab '(ir_tWord (ir_w1)) '(ir_fLtU64) '(ir_pairIsSet ir_n11IsSet ir_czIsSet) 3
					'(iani (orr mEqId) mEqId))))
		(theorem F xs_resAdd
			((X A K class) (sA #"ir_isSet A") (sK #"ir_isSet K") (hx #"X = ir_op ir_fAdd64 A K"))
			#"bk_resTy X (ir_tWord ir_w64)"
			(mm1-proof
				(xs-res xic-tab '(ir_tWord (ir_w64)) '(ir_fAdd64) '(ir_pairIsSet ir_n3IsSet ir_czIsSet) 4
					'(iani (ax_mp mEqId orl) mEqId))))
		(theorem F xs_resSub
			((X A K class) (sA #"ir_isSet A") (sK #"ir_isSet K") (hx #"X = ir_op ir_fSub64 A K"))
			#"bk_resTy X (ir_tWord ir_w64)"
			(mm1-proof
				(xs-res xic-tab '(ir_tWord (ir_w64)) '(ir_fSub64) '(ir_pairIsSet ir_n4IsSet ir_czIsSet) 4
					'(iani (ax_mp mEqId orr) mEqId))))
		(theorem F xs_resAddr
			((X V S A K class) (sV #"ir_isSet V") (sS #"ir_isSet S") (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hx #"X = ir_op (ir_fAddr V S) A K"))
			#"bk_resTy X (ir_tCode S)"
			(mm1-proof
				(tac-bind
					(xs-ex xic-tab
						'(wex v
							(wex s
								(wa (wceq (ir_fAddr V S) (ir_fAddr (cv v) (cv s))) (wceq (ir_tCode S) (ir_tCode (cv s))))))
						'(V S) '(sV sS) '(iani mEqId mEqId))
					(lambda (%v127)
						(xs-res xic-tab '(ir_tCode S) '(ir_fAddr V S) '(ir_pairIsSet ir_n8IsSet (ir_pairIsSet sV sS))
							5 %v127)))))
		(theorem F xs_resTab
			((X H E A K class) (sH #"ir_isSet H") (sE #"ir_isSet E") (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hx #"X = ir_op (ir_fTable H E) A K"))
			#"bk_resTy X (ir_tTable ir_w64 E)"
			(mm1-proof
				(tac-bind
					(xs-ex xic-tab
						'(wex h
							(wex e
								(wa (wceq (ir_fTable H E) (ir_fTable (cv h) (cv e))) (wceq (ir_tTable (ir_w64) E) (ir_tTable (ir_w64) (cv e))))))
						'(H E) '(sH sE) '(iani mEqId mEqId))
					(lambda (%v128)
						(xs-res xic-tab '(ir_tTable (ir_w64) E) '(ir_fTable H E)
							'(ir_pairIsSet ir_n10IsSet (ir_pairIsSet sH sE)) 6 %v128)))))
		(theorem F xs_resGet
			((X E A K class) (sE #"ir_isSet E") (sA #"ir_isSet A") (sK #"ir_isSet K")
				(hx #"X = ir_op (ir_fGet E) A K"))
			#"bk_resTy X E"
			(mm1-proof
				(tac-bind
					(xs-ex xic-tab '(wex e (wa (wceq (ir_fGet E) (ir_fGet (cv e))) (wceq E (cv e)))) '(E) '(sE)
						'(iani mEqId mEqId))
					(lambda (%v129) (xs-res xic-tab 'E '(ir_fGet E) '(ir_pairIsSet ir_n7IsSet sE) 7 %v129)))))
		# Signature entries are value types
		(def F xs_sigOk ((S K class) (dummy i t set)) wff
			#"A. i (word_below K i -> E. t (bk_nth S i t /\ bk_valTy t))")
		(theorem F xs_sigOkC0 ((K Xc Yc class)) #"Xc = Yc -> (xs_sigOk Xc K <-> xs_sigOk Yc K)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'xs_sigOk 0))))
		(theorem F xs_sigOkC1 ((S Xc Yc class)) #"Xc = Yc -> (xs_sigOk S Xc <-> xs_sigOk S Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'xs_sigOk 1))))
		(theorem F xs_listC0 ((N Xc Yc class)) #"Xc = Yc -> (bk_list Xc N <-> bk_list Yc N)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_list 0))))
		(theorem F xs_listC1 ((L Xc Yc class)) #"Xc = Yc -> (bk_list L Xc <-> bk_list L Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'bk_list 1))))
		(define xic-tab (xic-lemma xic-tab 'bk_list 'xs_listC0 'xs_listC1))
		(define xic-tab (xic-lemma xic-tab 'xs_sigOk 'xs_sigOkC0 'xs_sigOkC1))
		(theorem F xs_ex3
			((X V S B class) (bound v s b set) (sv #"ir_isSet V") (ss #"ir_isSet S") (sb #"ir_isSet B")
				(h #"X = ir_block V S B"))
			#"E. v E. s E. b X = ir_block v s b"
			(mm1-proof
				(tac-bind (xic-w xic-tab '(wex s (wex b (wceq X (ir_block (cv v) (cv s) (cv b))))) '((v Lid)))
					(lambda (%v133)
						(tac-bind
							(tac-bind (xic-w xic-tab '(wex b (wceq X (ir_block V (cv s) (cv b)))) '((s Lid)))
								(lambda (%v131) (tac-bind (tac-bind (xic-w xic-tab '(wceq X (ir_block V S (cv b))) '((b Lid))) (lambda (%v130) (tac-return (list 'xs_ex1 'sb %v130 'h)))) (lambda (%v132) (tac-return (list 'xs_ex1 'ss %v131 %v132))))))
							(lambda (%v134) (tac-return (list 'xs_ex1 'sv %v133 %v134))))))))
		(theorem F xs_sig
			((L J V S B class) (sv #"ir_isSet V") (ss #"ir_isSet S") (sb #"ir_isSet B")
				(h #"bk_at L J = ir_block V S B"))
			#"bk_sig L J = S"
			'(Teqtr (xi_k_bk_fst_0 @ Teqtr (xi_k_bk_snd_0 h) (xi_snd sv (ir_pairIsSet ss sb))) (xi_fst ss sb)))
		(theorem F xs_body
			((L J V S B class) (sv #"ir_isSet V") (ss #"ir_isSet S") (sb #"ir_isSet B")
				(h #"bk_at L J = ir_block V S B"))
			#"bk_body L J = B"
			'(Teqtr (xi_k_bk_snd_0 @ Teqtr (xi_k_bk_snd_0 h) (xi_snd sv (ir_pairIsSet ss sb))) (xi_snd ss sb)))
		(theorem F xs_bv
			((L J V S B class) (sv #"ir_isSet V") (ss #"ir_isSet S") (sb #"ir_isSet B")
				(h #"bk_at L J = ir_block V S B"))
			#"bk_bv L J = V"
			'(Teqtr (xi_k_bk_fst_0 h) (xi_fst sv (ir_pairIsSet ss sb))))
		(theorem F xs_k ((L J S K class) (hs #"bk_sig L J = S") (hl #"bk_list S K")) #"bk_k L J = K"
			'(Teqtr (xi_k_bk_len_0 hs) (xi_listLen hl)))
		(def F xs_grps ((L D J N class) (dummy m set)) wff #"A. m (word_below N m -> bk_grpOk L D J m)")
		(theorem F xs_grpsC3 ((L D J Xc Yc class)) #"Xc = Yc -> (xs_grps L D J Xc <-> xs_grps L D J Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (xic-cong xic-tab 'xs_grps 3))))
		(theorem F xs_exChain ((L J N class) (bound n set) (h #"bk_chain L J N")) #"E. n bk_chain L J n"
			(with-dummies (aux1) '(xs_ex1 (xi_natSet (anli h)) xi_k_bk_chain_2 h)))
		# A supported block from its parts
		(theorem F xs_blockOkI
			((bound m set) (L D J V S B K N class) (sv #"ir_isSet V") (ss #"ir_isSet S") (sb #"ir_isSet B")
				(ha #"bk_at L J = ir_block V S B") (hl #"bk_list S K") (hv #"xs_sigOk S K")
				(hc #"bk_chain L J N") (he #"bk_endOk L J N mz")
				(hg #"A. m (word_below N m -> bk_grpOk L D J m)"))
			#"bk_blockOk L D J"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				'(iani
					(iani (xs_ex3 sv ss sb ha)
						(iani
							(mpbir
								(bitr (xs_listC0 (xs_sig sv ss sb ha)) (xs_listC1 (xs_k (xs_sig sv ss sb ha) hl)))
								hl)
							(mpbir
								(bitr (xs_sigOkC0 (xs_sig sv ss sb ha)) (xs_sigOkC1 (xs_k (xs_sig sv ss sb ha) hl)))
								hv)))
					(iani (xs_exChain hc)
						(iani (mpbir (bkLc_k_bk_endOk_2 (xi_nUniq hc)) he)
							(mpbir (xs_grpsC3 (xi_nUniq hc)) hg))))))
		# Addition on a set and a natural; `i + t + 1 = K` makes `i` natural
		(theorem F xs_addS ((A B class)) #"ir_isSet A -> pNat B -> pAdd A (ms B) = ms (pAdd A B)"
			'(exp @ !! ir_use x anl @ !! opsUseNat y anlr @ !! opsUseSucc d @ !! opsUsePlus y u
				(anwl anrl) @ !! opsUseSucc v @ !! opsAddStep x y d u v (anw4l anr) (anw3l anrr)
				(anw3l anrl) anllr anlr anr))
		(theorem F xs_add0 ((A class)) #"ir_isSet A -> pAdd A mz = A"
			'(!! ir_use x Lid @ !! ir_use x2 anl @ !! opsUse e (La1i emptySet) @ mEqTrd
				(opsSym @ !! opsAddPick x e x2 (Lsyl anlr anl) (Lsyl mZeroBridge anr)
					(Lsyl finiteZero anr)
					(mpbird (Lsyl plusZero anr)
						(Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anr anl) (opsSym (Lsyl anlr anl))))))
				(Lsyl anr anl)))
		(theorem F xs_addSet ((A B class)) #"ir_isSet A -> pNat B -> ir_isSet (pAdd A B)"
			'(exp @ !! ir_use x anl @ !! opsUseNat y anlr @ !! opsUsePlus y u anrl @ Lsyl (!! iex u) @ !!
				opsAddPick x y u (Lsyl anr anll) (Lsyl anr anlr) (Lsyl anl anlr) anr))
		(theorem F xs_sucNat ((X class)) #"ir_isSet X -> pNat (ms X) -> pNat X"
			'(exp @ !! ir_use x anl @ !! opsUse n anlr @ !! opsNatI x
				(sylc xi_finElem (Lsyl anl anr)
					(mpbird (xi_welD @ mEqTrd (Lsyl anr anr) (Lsyl Tsuceq (opsSym (Lsyl anr anl))))
						(La1i (mpbir mSuccBit (ax_mp eqid orr))))) (Lsyl anr anl)))
		(theorem F xs_peel ((X B class)) #"ir_isSet X -> pNat B -> pNat (pAdd X (ms B)) -> pNat (pAdd X B)"
			'(exp @ exp @ sylc xs_sucNat (sylc xs_addSet anll anlr)
				(mpbid (Lsyl bNatCong (sylc xs_addS anll anlr)) anr)))
		(theorem F xs_finZ ((i set)) #"pNat (pAdd i mz) -> finiteNat i"
			'(Lsyl xi_fin @ mpbid (Lsyl bNatCong (La1i (ax_mp ir_setIsSet xs_add0))) Lid))
		(theorem F xs_finStep
			((i set) (B B2 class) (n #"pNat B") (e #"ms B = B2") (h #"pNat (pAdd i B) -> finiteNat i"))
			#"pNat (pAdd i B2) -> finiteNat i"
			'(Lsyl h @ Lsyl (ax_mp n (ax_mp ir_setIsSet xs_peel)) @ mpbird (Lsyl bNatCong (La1i (Taddeq2 e)))
				Lid))
		(theorem F xs_finTop ((i set) (T K class))
			#"pNat T -> pNat K -> pAdd (pAdd i T) u1 = K -> pNat (pAdd i T)"
			(mm1-proof
				(let* ((sx '(sylc xs_addSet (La1i ir_setIsSet) anll)))
					(let*
						((np (list 'mpbird '(Lsyl bNatCong (mEqTrd (La1i (Taddeq2 (Teqcom Tb10))) anr)) 'anlr)))
						(refine
							(list 'exp
								(list 'exp (list 'mpbid (list 'Lsyl 'bNatCong (list 'Lsyl 'xs_add0 sx)) (list 'Lmpd np (list 'Lmpd '(La1i pZeroNat) (list 'Lsyl 'xs_peel sx)))))))))))
		# Jump arguments: argument `t` and signature entry `i` with `i + t + 1 = len S`
		(def F xs_jP ((L J M T A S Tt class) (dummy i u y set)) wff
			#"A. i (pAdd (pAdd i Tt) u1 = bk_len S -> E. y E. u ((bk_nth A Tt y /\ bk_nth S i u) /\ bk_arg L J M T y u))")
		(theorem F xs_jPC6 ((L J M T A S Xc Yc class))
			#"Xc = Yc -> (xs_jP L J M T A S Xc <-> xs_jP L J M T A S Yc)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(xic-cong xic-tab 'xs_jP 6))))
		(define xic-tab (xic-lemma xic-tab 'paLT 'word_ltCongL 'ordLtCongR))
		(define xic-tab (xic-lemma xic-tab 'ms 'Tsuceq))
		(define xic-tab (xic-lemma xic-tab 'pAdd 'Taddeq1 'Taddeq2))
		(define xic-tab (xic-lemma xic-tab 'bk_grpOk mm1-undef mm1-undef 'bkLc_k_bk_grpOk_2 'bkLc_k_bk_grpOk_3))
		(define xic-tab (xic-lemma xic-tab 'bk_endOk mm1-undef 'bkLc_k_bk_endOk_1 'bkLc_k_bk_endOk_2 'bkLc_k_bk_endOk_3))
		(define xic-tab
			(xic-lemma xic-tab 'bk_midOk mm1-undef mm1-undef 'bkLc_k_bk_midOk_2 'bkLc_k_bk_midOk_3 'bkLc_k_bk_midOk_4))
		(define xic-tab (xic-lemma xic-tab 'bk_blockOk mm1-undef mm1-undef 'bkLc_k_bk_blockOk_2))
		(define xic-tab (xic-lemma xic-tab 'xs_jP mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef 'xs_jPC6))
		(theorem F xs_jall
			((bound i t u y set) (L J M T A S class)
				(h #"A. t (word_below (bk_len S) t -> xs_jP L J M T A S t)"))
			#"A. t A. i (word_below (bk_len S) t -> pAdd (pAdd i t) u1 = bk_len S -> E. y E. u ((bk_nth A t y /\ bk_nth S i u) /\ bk_arg L J M T y u))"
			'(ax_mp h @ alimi @ iald @ exp @ Lsyl eal @ Lmpd anr anl))
		(theorem F xs_jT
			((L J M T A S T0 I0 K Y0 U0 class) (bound i set) (nT #"pNat T0") (nI #"pNat I0") (nK #"pNat K")
				(hk #"bk_len S = K") (hsum #"pAdd (pAdd I0 T0) u1 = K")
				(hf #"pNat (pAdd i T0) -> finiteNat i") (sY #"ir_isSet Y0") (sU #"ir_isSet U0")
				(ha #"bk_nth A T0 Y0") (hs #"bk_nth S I0 U0") (harg #"bk_arg L J M T Y0 U0"))
			#"xs_jP L J M T A S T0"
			(mm1-proof
				(let* ((eqK '(mEqTrd Lid (La1i hk))))
					(let*
						((ni
								(list 'Lsyl 'indNatCv (list 'Lsyl 'hf (list 'Lsyl '(ax_mp nK (ax_mp nT xs_finTop)) eqK)))))
						(let
							((eqI (list 'Lmpd (list 'mEqTrd eqK '(La1i (Teqcom hsum))) (list 'Lmpd '(La1i nT) (list 'Lmpd '(La1i nI) (list 'Lsyl 'bkS_ncan ni))))))
							(tac-bind
								(xs-ex xic-tab '(wex y (wex u (wa (wa (bk_nth A T0 (cv y)) (bk_nth S I0 (cv u))) (bk_arg L J M T (cv y) (cv u))))) '(Y0 U0) '(sY sU) '(iani (iani ha hs) harg))
								(lambda (cl) (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22) (tac-bind (xs-tr xic-tab '(wex y (wex u (wa (wa (bk_nth A T0 (cv y)) (bk_nth S (cv i) (cv u))) (bk_arg L J M T (cv y) (cv u))))) 'i eqI cl) (lambda (%v135) (tac-return (list 'ax_gen %v135))))))))))))
		(theorem F xs_al2 ((bound i j set) (P (wff i)) (Q (wff i j)) (h #"A. i (P -> A. j Q)"))
			#"A. i A. j (P -> Q)"
			'(ax_mp h @ alimi @ cases (exp @ Lsyl (alimi ax_1) (Lmpd anl anr)) (Lsyl ax_1 (iald absurd))))
		# Powers of two at numerals: `xs_pwF K V`, the doubling fold from 1 reaches `V` after `K` steps
		(theorem F xs_dblAt ((v w set)) #"iterEdge v w a64_dbl <-> w = pAdd v v"
			'(!! relationAt aux2 aux1 @ exp @ Teqeqd (Lsyl (bi2i mSetEq) anr)
				(sylc pAddEq (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anl))))
		(theorem F xs_dblFun () #"rightUnique a64_dbl"
			'(!! ax_gen aux2 @ !! ax_gen aux1 @ !! ax_gen aux3 @ exp @ Lsyl (bi1i mSetEq) @ sylc ir_eqtr4
				(Lsyl (bi1i xs_dblAt) anl) (Lsyl (bi1i xs_dblAt) anr)))
		(def F xs_pwF ((K V class) (dummy n v z set)) wff
			#"E. z E. n E. v (((z = u1 /\ n = K) /\ foldVal z a64_dbl n v) /\ v = V)")
		(theorem F xs_pwFC0 ((V Xc Yc class)) #"Xc = Yc -> (xs_pwF Xc V <-> xs_pwF Yc V)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'xs_pwF 0))))
		(theorem F xs_pwFC1 ((K Xc Yc class)) #"Xc = Yc -> (xs_pwF K Xc <-> xs_pwF K Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (xic-cong xic-tab 'xs_pwF 1))))
		(theorem F xs_pwZ () #"xs_pwF mz u1"
			'(ax_mp tru @ !! opsUse z (La1i (xi_natSet (gd1 pZeroNat))) @ !! opsUse e (La1i emptySet) @
				Lsyl (!! iex z) @ Lsyl (!! iex e) @ !! put v @ exp @ iand
				(iand (iand (Lsyl anlr anr) (Lsyl mZeroBridge (Lsyl anr anr)))
					(mpbird (Lsyl foldZeroEq (Lsyl anr anr)) anl))
				(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anlr anr))))
		(theorem F xs_pwS ((K V class) (nV #"pNat V") (h #"xs_pwF K V")) #"xs_pwF (ms K) (pAdd V V)"
			(mm1-proof
				(let* ((pP '(Lsyl anl anl)))
					(let*
						((zU (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl pP))))
							(nK (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl pP))))
							(fz (list 'Lsyl 'anr (list 'Lsyl 'anl pP))) (vV (list 'Lsyl 'anr pP)))
						(refine
							(list 'ax_mp 'h
								(list 'eex (list '!! 'eex 'aux1 (list '!! 'eex 'aux2 (list '!! 'opsUseSucc 'm (list '!! 'opsUse 'w '(La1i (xi_natSet (pAddNat nV nV))) (list 'Lsyl '(!! iex z) (list 'Lsyl '(!! iex m) (list 'Lsyl '(!! iex w) (list 'iand (list 'iand (list 'iand zU (list 'mEqTrd '(Lsyl mSuccBridge (Lsyl anr anl)) (list 'Lsyl 'Tsuceq nK))) (list 'Lmpd (list 'Lsyl '(bi2i xs_dblAt) (list 'mEqTrd 'anr (list 'opsSym (list 'sylc 'pAddEq vV vV)))) (list 'Lmpd '(Lsyl anr anl) (list 'Lsyl 'xi_foldSuccR fz)))) 'anr)))))))))))))))
		(theorem F xs_pwV ((K V class) (nV #"pNat V") (h #"xs_pwF K V")) #"a64_pow2 K = V"
			(mm1-proof
				(let* ((pE '(Lsyl anl (Lsyl anl (Lsyl anr anr)))) (pD '(Lsyl anl anl)))
					(let*
						((zU (lambda (p) (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl p)))))
							(nK (lambda (p) (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl p)))))
							(fz (lambda (p) (list 'Lsyl 'anr (list 'Lsyl 'anl p))))
							(vV (lambda (p) (list 'Lsyl 'anr p))))
						(let*
							((fwd (list 'opsElim (list 'opsElim (list 'exp (list 'mEqTrd (list 'Lsyl '(bi2i mSetEq) (list 'sylc '(ax_mp xs_dblFun xi_funR) (list 'mpbid (list 'Lsyl 'xi_foldBase (list 'Lsyl '(bi1i mSetEq) (list 'sylc 'ir_eqtr4 '(Lsyl anll anr) (zU pD)))) (list 'mpbid (list 'Lsyl 'foldL (list 'Lsyl '(bi1i mSetEq) (list 'sylc 'ir_eqtr4 '(Lsyl anlr anr) (nK pD)))) '(Lsyl anr anr))) (fz pD))) (vV pD))))))
								(bwd (list 'exp (list '!! 'put 'z3 (list 'exp (list '!! 'put 'n3 (list 'exp (list 'iand (list 'iand (list 'mEqTrd '(Lsyl (bi2i mSetEq) (Lsyl anl anr)) (zU pE)) (list 'mEqTrd '(Lsyl (bi2i mSetEq) anl) (nK pE))) (list 'mpbird '(Lsyl xi_foldBase (Lsyl anl anr)) (list 'mpbird '(Lsyl foldL anl) (list 'mpbird (list 'Lsyl 'foldR (list 'Lsyl '(bi1i mSetEq) (list 'sylc 'ir_eqtr4 '(Lsyl anr (Lsyl anr anr)) (vV pE)))) (fz pE))))))))))))
							(refine
								(list 'ax_mp 'h (list '!! 'eex 'aux2 (list '!! 'eex 'aux3 (list '!! 'eex 'aux1 (list 'Lmpd (list 'iald (list 'exp (list 'ibid fwd bwd))) '(La1i (ax_mp nV (!! xi_the aux4 aux5 (exeqd (exeqd (aneq2d foldR)))))))))))))))))
		# Data values: typed entries and cells
		(theorem F xs_valW
			((S Dp I Y X Pg class) (bound t x set) (hs #"bk_nth S I Y") (hd #"bk_nth Dp I X")
				(sY #"ir_isSet Y") (sX #"ir_isSet X")
				(hv #"A. t A. x (t = Y -> x = X -> ir_val word_V Pg t x)"))
			#"E. t E. x ((bk_nth S I t /\ bk_nth Dp I x) /\ ir_val word_V Pg t x)"
			'(ax_mp sY @ eximi @ Lmpd (La1i sX) @ eximd @ exp @ iand
				(iand (mpbird (Lsyl xi_k_bk_nth_2 anl) (La1i hs)) (mpbird (Lsyl xi_k_bk_nth_2 anr) (La1i hd)))
				(Lmpd anr (Lmpd anl (La1i (ax_mp (ax_mp hv eal) eal))))))
		(theorem F xs_cellV
			((C I X Te Y Pg class) (bound x t set) (hc #"bk_nth C I X") (sX #"ir_isSet X") (sY #"ir_isSet Y")
				(he #"Te = Y") (hv #"A. t A. x (t = Y -> x = X -> ir_val word_V Pg t x)"))
			#"E. x E. t ((bk_nth C I x /\ t = Te) /\ ir_val word_V Pg t x)"
			'(ax_mp sX @ eximi @ Lmpd (La1i sY) @ eximd @ exp @ iand
				(iand (mpbird (Lsyl xi_k_bk_nth_2 anl) (La1i hc)) (mEqTrd anr (La1i (Teqcom he))))
				(Lmpd anl (Lmpd anr (La1i (ax_mp (ax_mp hv eal) eal))))))
		(theorem F xs_vW64 ((Pg X class) (bound t x set) (nX #"pNat X") (lX #"paLT X word_mod64"))
			#"A. t A. x (t = ir_tWord ir_w64 -> x = X -> ir_val word_V Pg t x)"
			'(ax_gen @ ax_gen @ exp @ mpbird (Lsyl bkS_valW64 anl) @ iand
				(Lsyl xi_fin @ mpbird (Lsyl bNatCong anr) (La1i nX))
				(mpbird (Lsyl word_ltCongL anr) (La1i lX))))
		(theorem F xs_vW1 ((Pg X class) (bound t x set) (nX #"pNat X") (lX #"paLT X word_mod1"))
			#"A. t A. x (t = ir_tWord ir_w1 -> x = X -> ir_val word_V Pg t x)"
			'(ax_gen @ ax_gen @ exp @ mpbird (Lsyl bkS_valW1 anl) @ iand
				(Lsyl xi_fin @ mpbird (Lsyl bNatCong anr) (La1i nX))
				(mpbird (Lsyl word_ltCongL anr) (La1i lX))))
		(theorem F xs_vtyC ((Xc Yc class)) #"Xc = Yc -> (bk_valTy Xc <-> bk_valTy Yc)"
			(mm1-proof (mm1-with-dummies (aux1) (xic-cong xic-tab 'bk_valTy 0))))
		(theorem F xs_thC ((D Xc Yc class)) #"Xc = Yc -> bk_th D Xc = bk_th D Yc"
			(mm1-proof (xic-cong xic-tab 'bk_th 1)))
		(theorem F xs_teC ((D Xc Yc class)) #"Xc = Yc -> bk_te D Xc = bk_te D Yc"
			(mm1-proof (xic-cong xic-tab 'bk_te 1)))
		(theorem F xs_tcC ((D Xc Yc class)) #"Xc = Yc -> bk_tc D Xc = bk_tc D Yc"
			(mm1-proof (xic-cong xic-tab 'bk_tc 1)))
		(define xic-tab (xic-lemma xic-tab 'bk_valTy 'xs_vtyC))
		(define xic-tab (xic-lemma xic-tab 'bk_th mm1-undef 'xs_thC))
		(define xic-tab (xic-lemma xic-tab 'bk_te mm1-undef 'xs_teC))
		(define xic-tab (xic-lemma xic-tab 'bk_tc mm1-undef 'xs_tcC))
		(theorem F xs_asym ((A B class)) #"pNat A -> paLT A B -> ~ paLT B A"
			'(exp @ mtd (Lsyl ordIrrefl anl) (exp @ bkS_Tsyl3 ordTrans anll anlr anr)))
		(theorem F xs_ltFs ((E B class) (hb #"E = B") (lt #"paLT B bk_fs")) #"paLT E bk_fs"
			'(mpbir (word_ltCongL hb) lt))
		(theorem F xs_nfs
			((E1 E2 B K X class) (hb #"E1 = B") (hk #"E2 = K") (h #"pAdd B K = X") (nX #"pNat X")
				(lt #"paLT X bk_fs"))
			#"~ paLT bk_fs (pAdd E1 E2)"
			'(mt (bi1i (ordLtCongR (Teqtr (pAddEq hb hk) h))) (ax_mp lt (ax_mp nX xs_asym))))
		(theorem F xs_nfs1 ((E B class) (hb #"E = B") (nB #"pNat B") (lt #"paLT B bk_fs")) #"~ paLT bk_fs E"
			'(mt (bi1i (ordLtCongR hb)) (ax_mp lt (ax_mp nB xs_asym))))
		(theorem F xs_ballK
			((bound t set) (K K2 class) (P (wff t)) (e #"K = K2") (h #"A. t (word_below K t -> P)"))
			#"A. t (word_below K2 t -> P)"
			'(ax_mp h @ alimi @ exp @ Lmpd (Lsyl (iand anl (mpbird (La1i (ordLtCongR e)) anr)) anr) anl))
		# Proof-term generators used by the generated files: `(xs-pf e)` expands the tags
		# `(NAT k)` `pNat k`, `(SUC k)` `ms k = k + 1`, `(ADD a b)`, `(ADD1 a n)` `a + n + 1 = ..`, `(LT a b)`, `(ISS e)` `ir_isSet e`,
		# `(LST els)` `bk_list`, `(DROP els k)`, `(NTH els k)`, `(AT els k)` for the list of the s-expressions `els`,
		# `(SIGOK S els)` `xs_sigOk`, `(BALL v P q0 ..)` a bounded quantifier from its instances, `(CALL v P G q1 ..)` the same
		# over `0 < t < G`. A frontend `x` extends the walk (x/xsPf.mm1): `(x 'is e)` `ir_isSet e` for its closed terms and
		# `(x 'tag e)` for its tags, a proof or #f. `xs-walk2` takes the congruence table `tab` of
		# its caller, `xs-pf` uses the one here
		(define (xs-mem x l) (if (mm1-null? l) #false (if (mm1-equal? x (car l)) #true (xs-mem x (cdr l)))))
		(define-values
			(xs-is xs-isNum xs-tail xs-dropn xs-drop xs-nth xs-at xs-len xs-dropP xs-atP xs-nthP xs-listP
				xs-list xs-ballFrom xs-range xs-vty xs-sigok snum-x xs-walk1 xs-ns xs-no xs-pf-2 xs-pf xs-ev
				xs-cnat xs-clt xs-walk2 xs-pw xs-pw2)
			(letrec
				((xs-is
						(lambda (x e)
							(mm1-lazy
								(let* ((e (if (mm1-atom? e) (list e) e))) (let* ((f (car e))) (if (mm1-equal? f 'ir_pair) (tac-bind (xs-is x (mm1-nth 1 e)) (lambda (%v141) (tac-bind (xs-is x (mm1-nth 2 e)) (lambda (%v142) (tac-return (list 'ir_pairIsSet %v141 %v142)))))) (if (mm1-truthy (xs-mem f xs-isNum)) (tac-bind (xs-cnat e) (lambda (%v143) (tac-return (list 'xi_natSet %v143)))) (tac-bind (mm1-call x 'is e) (lambda (p) (if (mm1-truthy p) (tac-return p) (tac-bind (sem-unfold f (cdr e)) (lambda (%v144) (xs-is x %v144)))))))))))))
					(xs-isNum
						'(mz cz ms cS c1 c2 pMul ws_n4 ws_n7 Tb0 Tb1 pAdd u1 u2 u4 u8 u10 u20 u40 u80 u100
							u100000000))
					(xs-tail
						(lambda (els) (if (mm1-null? els) '(cz) (list 'ir_pair (car els) (xs-tail (cdr els))))))
					(xs-dropn (lambda (els k) (if (= k 0) els (xs-dropn (cdr els) (- k 1)))))
					(xs-drop
						(lambda (x els k)
							(mm1-lazy
								(if (= k 0) (tac-return 'xi_drop0) (tac-bind (xs-is x (mm1-nth (- k 1) els)) (lambda (%v148) (tac-bind (xs-is x (xs-tail (xs-dropn els k))) (lambda (%v149) (tac-bind (xs-drop x els (- k 1)) (lambda (%v150) (tac-return (list 'xi_dropS (bkM-nat (- k 1)) (bkM-suc (- k 1)) %v148 %v149 %v150))))))))))))
					(xs-nth
						(lambda (x els k)
							(mm1-lazy
								(tac-bind (xs-drop x els k) (lambda (%v154) (tac-bind (xs-is x (mm1-nth k els)) (lambda (%v155) (tac-bind (xs-is x (xs-tail (xs-dropn els (+ k 1)))) (lambda (%v156) (tac-return (list 'xi_nth %v154 %v155 %v156)))))))))))
					(xs-at
						(lambda (x els k)
							(mm1-lazy
								(tac-bind (xs-drop x els k) (lambda (%v160) (tac-bind (xs-is x (mm1-nth k els)) (lambda (%v161) (tac-bind (xs-is x (xs-tail (xs-dropn els (+ k 1)))) (lambda (%v162) (tac-return (list 'xi_at %v160 %v161 %v162)))))))))))
					(xs-len (lambda (l) (if (mm1-null? l) 0 (+ 1 (xs-len (cdr l))))))
					(xs-dropP
						(lambda (ps k)
							(if (= k 0) 'xi_drop0
								(list 'xi_dropS (bkM-nat (- k 1)) (bkM-suc (- k 1)) (mm1-nth (- k 1) (car ps)) (mm1-nth k (mm1-nth 1 ps)) (xs-dropP ps (- k 1))))))
					(xs-atP
						(lambda (ps k)
							(list 'xi_at (xs-dropP ps k) (mm1-nth k (car ps)) (mm1-nth (+ k 1) (mm1-nth 1 ps)))))
					(xs-nthP
						(lambda (ps k)
							(list 'xi_nth (xs-dropP ps k) (mm1-nth k (car ps))
								(mm1-nth (+ k 1) (mm1-nth 1 ps)))))
					(xs-listP (lambda (ps n) (list 'xi_list (bkM-nat n) (xs-dropP ps n))))
					(xs-list
						(lambda (x els)
							(mm1-lazy
								(tac-bind (xs-drop x els (xs-len els)) (lambda (%v164) (tac-return (list 'xi_list (bkM-nat (xs-len els)) %v164)))))))
					(xs-ballFrom
						(lambda (tab base k v P qs)
							(mm1-lazy
								(if (mm1-null? qs) (tac-return base) (tac-bind (tac-bind (xic-w tab P (list (list v 'Lid))) (lambda (%v167) (tac-return (list 'xs_bS (bkM-nat k) (bkM-suc k) %v167 base (car qs))))) (lambda (%v168) (xs-ballFrom tab %v168 (+ k 1) v P (cdr qs))))))))
					(xs-range (lambda (a b) (if (>= a b) '() (cons a (xs-range (+ a 1) b)))))
					(xs-vty
						(lambda (tab x t)
							(mm1-lazy
								(if (mm1-equal? (car t) 'ir_tCode) (tac-bind (tac-bind (xs-is x (mm1-nth 1 t)) (lambda (%v172) (tac-bind (xic-w tab (list 'wceq t '(ir_tCode (cv s))) '((s Lid))) (lambda (%v173) (tac-return (list 'xs_ex1 %v172 %v173 'mEqId)))))) (lambda (%v174) (tac-return (list 'ax_mp %v174 'orr)))) (tac-return (if (mm1-equal? (car (mm1-nth 1 t)) 'ir_w1) '(ax_mp (ax_mp mEqId orl) orl) '(ax_mp (ax_mp mEqId orr) orl)))))))
					(xs-sigok
						(lambda (tab x S els)
							(mm1-lazy
								(tac-bind (mm1-map (mm1-efn (lambda (k) (mm1-lazy (let* ((t (mm1-nth k els))) (tac-bind (xs-is x t) (lambda (%v183) (tac-bind (xic-w tab (list 'wa (list 'bk_nth S (snum-x k) '(cv t)) '(bk_valTy (cv t))) '((t Lid))) (lambda (%v184) (tac-bind (tac-bind (xs-nth x els k) (lambda (%v181) (tac-bind (xs-vty tab x t) (lambda (%v182) (tac-return (list 'iani %v181 %v182)))))) (lambda (%v185) (tac-return (list 'xs_ex1 %v183 %v184 %v185)))))))))))) (xs-range 0 (xs-len els))) (lambda (%v186) (xs-ballFrom tab 'xs_b0 0 'i (list 'wex 't (list 'wa (list 'bk_nth S '(cv i) '(cv t)) '(bk_valTy (cv t)))) %v186))))))
					(snum-x
						(lambda (k)
							(if (= k 0) '(mz) (list (if (= (modulo k 2) 0) 'Tb0 'Tb1) (snum-x (quotient k 2))))))
					(xs-walk1
						(lambda (tab x e)
							(mm1-lazy
								(if (mm1-not (mm1-pair? e)) (tac-return e) (if (mm1-null? e) (tac-return e) (let* ((h (car e))) (if (mm1-equal? h 'NAT) (tac-return (bkM-nat (mm1-nth 1 e))) (if (mm1-equal? h 'SUC) (tac-return (bkM-suc (mm1-nth 1 e))) (if (mm1-equal? h 'ADD) (tac-return (bkM-add (mm1-nth 1 e) (mm1-nth 2 e))) (if (mm1-equal? h 'ADD1) (tac-return (list 'Teqtr (list 'Taddeq1 (bkM-add (mm1-nth 1 e) (mm1-nth 2 e))) (bkM-add (+ (mm1-nth 1 e) (mm1-nth 2 e)) 1))) (if (mm1-equal? h 'LT) (tac-return (bkM-lt (mm1-nth 1 e) (mm1-nth 2 e))) (if (mm1-equal? h 'ISS) (xs-is x (mm1-nth 1 e)) (if (mm1-equal? h 'LST) (xs-list x (mm1-nth 1 e)) (if (mm1-equal? h 'DROP) (xs-drop x (mm1-nth 1 e) (mm1-nth 2 e)) (if (mm1-equal? h 'NTH) (xs-nth x (mm1-nth 1 e) (mm1-nth 2 e)) (if (mm1-equal? h 'AT) (xs-at x (mm1-nth 1 e) (mm1-nth 2 e)) (if (mm1-equal? h 'ATP) (tac-return (xs-atP (mm1-nth 1 e) (mm1-nth 2 e))) (if (mm1-equal? h 'NTHP) (tac-return (xs-nthP (mm1-nth 1 e) (mm1-nth 2 e))) (if (mm1-equal? h 'LSTP) (tac-return (xs-listP (mm1-nth 1 e) (mm1-nth 2 e))) (if (mm1-equal? h 'SIGOK) (xs-sigok tab x (mm1-nth 1 e) (mm1-nth 2 e)) (if (mm1-equal? h 'BALL) (tac-bind (mm1-map (mm1-efn (lambda (a) (mm1-lazy (xs-walk1 tab x a)))) (cdr (cdr (cdr e)))) (lambda (%v189) (xs-ballFrom tab 'xs_b0 0 (mm1-nth 1 e) (mm1-nth 2 e) %v189))) (if (mm1-equal? h 'CALL) (tac-bind (mm1-map (mm1-efn (lambda (a) (mm1-lazy (xs-walk1 tab x a)))) (cdr (cdr (cdr e)))) (lambda (%v190) (xs-ballFrom tab 'xs_c0 1 (mm1-nth 1 e) (mm1-nth 2 e) %v190))) (mm1-map (mm1-efn (lambda (a) (mm1-lazy (xs-walk1 tab x a)))) e)))))))))))))))))))))))
					(xs-ns
						(lambda (e)
							(if (mm1-pair? e) (map xs-ns e) (if (mm1-atom? e) (mm1-copy-span 'xs-ns e) e))))
					(xs-no (lambda (k e) #false)) (xs-pf-2 (lambda (e) (mm1-lazy (xs-walk2 xic-tab xs-no e))))
					(xs-pf
						(lambda (e) (mm1-lazy (xs-pf-2 (xs-ns e)))))
					(xs-ev
						(lambda (e)
							(mm1-lazy
								(let* ((e (if (mm1-atom? e) (list e) e))) (let* ((f (car e))) (if (mm1-equal? f 'mz) (tac-return (list 0 'mEqId)) (if (mm1-equal? f 'cz) (tac-return (list 0 '(Teqcom xi_mzCz))) (if (mm1-equal? f 'Tb0) (tac-bind (xs-ev (mm1-nth 1 e)) (lambda (r) (tac-return (list (* 2 (car r)) (list 'Tb0eq (mm1-nth 1 r)))))) (if (mm1-equal? f 'Tb1) (tac-bind (xs-ev (mm1-nth 1 e)) (lambda (r) (tac-return (list (+ (* 2 (car r)) 1) (list 'Tb1eq (mm1-nth 1 r)))))) (if (or (mm1-equal? f 'ms) (mm1-equal? f 'cS)) (tac-bind (xs-ev (mm1-nth 1 e)) (lambda (r) (tac-return (list (+ (car r) 1) (list 'Teqtr (list 'Tsuceq (mm1-nth 1 r)) (bkM-suc (car r))))))) (if (mm1-equal? f 'pAdd) (tac-bind (xs-ev (mm1-nth 1 e)) (lambda (a) (tac-bind (xs-ev (mm1-nth 2 e)) (lambda (b) (tac-return (list (+ (car a) (car b)) (list 'Teqtr (list 'pAddEq (mm1-nth 1 a) (mm1-nth 1 b)) (bkM-add (car a) (car b))))))))) (if (mm1-equal? f 'pMul) (tac-bind (xs-ev (mm1-nth 1 e)) (lambda (a) (tac-bind (xs-ev (mm1-nth 2 e)) (lambda (b) (tac-return (list (* (car a) (car b)) (list 'Teqtr (list 'pMulEq (mm1-nth 1 a) (mm1-nth 1 b)) (bkM-mul (car a) (car b))))))))) (tac-bind (sem-unfold f (cdr e)) (lambda (%v194) (xs-ev %v194)))))))))))))))
					(xs-cnat
						(lambda (e)
							(mm1-lazy
								(tac-bind (xs-ev e) (lambda (r) (tac-return (list 'mpbir (list 'bNatCong (mm1-nth 1 r)) (bkM-nat (car r)))))))))
					(xs-clt
						(lambda (e b)
							(mm1-lazy
								(tac-bind (xs-ev e) (lambda (r) (tac-return (list 'mpbir (list 'word_ltCongL (mm1-nth 1 r)) (bkM-lt (car r) b))))))))
					(xs-walk2
						(lambda (tab x e)
							(mm1-lazy
								(if (mm1-not (mm1-pair? e)) (tac-return e) (if (mm1-null? e) (tac-return e) (let* ((h (car e))) (if (mm1-equal? h 'CNAT) (xs-cnat (mm1-nth 1 e)) (if (mm1-equal? h 'CLT) (xs-clt (mm1-nth 1 e) (mm1-nth 2 e)) (if (mm1-equal? h 'IRNE) (tac-return (ir_numNe (mm1-nth 1 e) (mm1-nth 2 e))) (if (mm1-equal? h 'PW) (tac-return (xs-pw (mm1-nth 1 e))) (if (mm1-equal? h 'XTR) (tac-bind (xs-walk2 tab x (mm1-nth 3 e)) (lambda (%v202) (tac-bind (xs-walk2 tab x (mm1-nth 4 e)) (lambda (%v203) (xs-tr tab (mm1-nth 1 e) (mm1-nth 2 e) %v202 %v203))))) (if (or (mm1-equal? h 'BALL) (mm1-equal? h 'CALL)) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-map (mm1-efn (lambda (a) (mm1-lazy (xs-walk2 tab x a)))) (cdr (cdr (cdr e)))) (lambda (%v204) (tac-return (cons (mm1-nth 2 e) %v204)))) (lambda (%v205) (tac-return (cons (mm1-nth 1 e) %v205)))) (lambda (%v206) (tac-return (cons h %v206)))) (lambda (%v207) (xs-walk1 tab x %v207))) (tac-bind (mm1-call x 'tag e) (lambda (p) (if (mm1-truthy p) (tac-return p) (tac-bind (mm1-map (mm1-efn (lambda (a) (mm1-lazy (xs-walk2 tab x a)))) e) (lambda (%v208) (xs-walk1 tab x %v208))))))))))))))))))
					(xs-pw
						(lambda (k)
							(if (= k 0) 'xs_pwZ
								(let* ((v (xs-pw2 (- k 1)))) (list 'mpbi (list 'bitr (list 'xs_pwFC0 (bkM-suc (- k 1))) (list 'xs_pwFC1 (bkM-add v v))) (list 'xs_pwS (bkM-nat v) (xs-pw (- k 1))))))))
					(xs-pw2 (lambda (k) (if (= k 0) 1 (* 2 (xs-pw2 (- k 1)))))))
				(values xs-is xs-isNum xs-tail xs-dropn xs-drop xs-nth xs-at xs-len xs-dropP xs-atP xs-nthP
					xs-listP xs-list xs-ballFrom xs-range xs-vty xs-sigok snum-x xs-walk1 xs-ns xs-no xs-pf-2
					xs-pf xs-ev xs-cnat xs-clt xs-walk2 xs-pw xs-pw2)))))
