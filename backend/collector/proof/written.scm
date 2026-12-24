# What the block that saves the roots writes: the words at the front of the page, and behind them the lists of both targets
(define-library (backend collector proof written)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V nat mps congr)
		(prefix (only (backend collector proof target) F) backend/collector/proof/target:)
		(prefix (only (backend collector proof copy) F) backend/collector/proof/copy:))
	(export F head-stmt head-class)
	(begin
		(define F (unit "backend/collector/proof/written"))
		(import-unit F backend/collector/proof/target:F)
		(import-unit F backend/collector/proof/copy:F)
		(define str string-append)
		(define (bits k) (if (= k 1) "u1" (str (if (= 1 (remainder k 2)) "(Tb1 " "(Tb0 ") (bits (quotient k 2)) ")")))
		(define (n k) (case k ((8) "u8") ((16) "u10") ((32) "u20") ((64) "u40") (else (bits k))))
		(define (word at w) (str "cgc_word U (pAdd B " (n at) ") " w))
		(define head
			(str "(((" (word 8 "R") #" /\ " (word 16 "K") #") /\ (" (word 24 "(pMul u8 O)") #" /\ " (word 32 "W1") #")) /\ ((" (word 40 "(pMul u8 (ms O))") #" /\ " (word 48 "W2") #") /\ ("
				(word 56 "(pMul u8 N)") #" /\ " (word 64 "(pMul u8 (ms (pAdd O V)))") #"))) /\ (" (word 72 "C1") #" /\ " (word 80 "C2") ")"))
		(def F cgv_head ((U B R K O N V W1 W2 C1 C2 class)) wff head)
		(define filed
			#"(cgc_word U X mz /\ cgc_word U (pAdd X (pMul u8 O)) mz) /\ ((cgr_filed U X cgr_isAny (yod_ty S1) F1 H1 /\ cgr_filed U (pAdd X (pMul u8 N)) cgr_isAny (yod_ty S2) F2 H2) /\ (cgr_filed U (pAdd X (pMul u8 (ms O))) cgr_notAny (yod_ty S1) K1 H1 /\ cgr_filed U (pAdd X (pMul u8 (ms (pAdd O V)))) cgr_notAny (yod_ty S2) K2 H2))")
		(def F cgv_filed ((U X O N V S1 H1 F1 K1 S2 H2 F2 K2 class)) wff filed)
		(define numbers "(pAdd (cgv_numAny S1) (cgv_numAny S2)) (cgv_numAny S1) (cgv_numOther S1)")
		(def F cgv_saved ((U B R K W1 W2 C1 C2 S1 H1 F1 K1 S2 H2 F2 K2 class)) wff
			(str "cgv_head U B R K " numbers #" W1 W2 C1 C2 /\ cgv_filed U (pAdd B " (n 88) ") " numbers " S1 H1 F1 K1 S2 H2 F2 K2"))

		# --Each type is counted once
		(def F local cgsv_sumOk ((N class)) wff "pAdd (cgv_numAny N) (cgv_numOther N) = natv (list_len N)")
		(define F (congr-lemmas F '((cgsv_sumOk 1 #t))))
		(theorem F cgsv_sumNil () "cgsv_sumOk sx_Nil"
			(let ((none (λ (eq) `(mEqTrd (La1i (ax_mp (ax_mp sx_isList_Nil ,eq) natvEq)) (La1i natv_Z)))))
				(named `(ax_mp tru (mEqTrd (sylc pAddEq ,(none 'cgv_eq_TrueNil) ,(none 'cgv_eq_FalseNil)) (mEqTrd (Dadd02 (La1i pZeroNat)) (opsSym (La1i cgv_lenNil))))))))
		(theorem F cgsv_sumStep ((p q wff) (A B L class)) #"((pNat A /\ pNat B) /\ ((p -> ~ q) /\ (~ p -> q))) /\ pAdd A B = L -> pAdd (ws_if p (ms A) A) (ws_if q (ms B) B) = ms L"
			(let ((next '(Tsuceqd anlr)) (nats (pth 'anl 'anl 'anl)))
				`(casesd
					(exp (mEqTrd (sylc pAddEq (Lsyl ws_ifT anr) (Lsyl ws_ifF (Lmpd anr ,(pth 'anl 'anl 'anr 'anl)))) (mEqTrd (DaddS1 ,(fst nats) ,(snd nats)) ,next)))
					(exp (mEqTrd (sylc pAddEq (Lsyl ws_ifF anr) (Lsyl ws_ifT (Lmpd anr ,(pth 'anl 'anl 'anr 'anr)))) (mEqTrd (DaddS2 ,(fst nats) ,(snd nats)) ,next))))))
		(theorem F cgsv_side ((T class) (hT #"xSet T")) #"(T e. cgr_isAny -> ~ T e. cgr_notAny) /\ (~ T e. cgr_isAny -> T e. cgr_notAny)"
			'(iani (mtd (Lsyl notnot1 cgr_anyE) (La1i cgr_notE)) (Lsyl (cgr_notI hT) (ax_mp (cgr_anyI hT) con3))))
		(define (count-nat bool l) `(Lsyl natvNat (Lsyl (ax_mp ,bool cg_countTy) ,l)))
		(theorem F cgsv_sumCons ((o l set) (bound s set)) #"(sx_isOTy o /\ sx_isList__OTy l) /\ cgsv_sumOk l -> cgsv_sumOk (sx_Cons o l)"
			(let ((l '(Lsyl sx_isList__OTyInst (Lsyl anr anl))))
				(named `(mEqTrd (sylc pAddEq (Lsyl (!! cgv_countAny s) anl) (Lsyl (!! cgv_countOther s) anl)) (mEqTrd
					(Lsyl cgsv_sumStep (iand (iand (iand ,(count-nat 'sx_isBool_True l) ,(count-nat 'sx_isBool_False l)) (La1i (cgsv_side sxd_trSet))) anr))
					(opsSym (Lsyl anl (Lsyl cgv_lenCons anl))))))))
		(theorem F pub cgv_countBoth ((N class)) "sx_isList sxt_OTy N -> pAdd (cgv_numAny N) (cgv_numOther N) = natv (list_len N)"
			(let ((eq 'congr_cgsv_sumOk))
				`(Lsyl (!! sx_abE w v ,eq) (!! sx_isListInd o l (ax_mp cgsv_sumNil (ax_mp sx_Nil_set (!! sx_abI w v ,eq)))
					(exp (exp (sylc (!! sx_abI w v ,eq) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
						(Lsyl (!! cgsv_sumCons s) (iand (iand (Lsyl sx_isOTy_elE (Lsyl sx_elOf anll)) (Lsyl sx_isList__OTyMem anlr)) (Lsyl (!! sx_abE w v ,eq) (Lsyl sx_elOf anr)))))))))))

		# --The words at the front, from the word 1 on
		# (OP Y WORD FACT) for each: Y has the value WORD, by FACT
		(define low #"paLT (natv ")
		(define place "(Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))")
		(define (by-name y w) (str #"((yb_at G (natv " y ") (yb_bv u40) " w #" /\ yb_bits u40 " w #") /\ paLT (natv " y ") " place ")"))
		(define (by-num y w) (str "(natv " y " = " w #" /\ yb_bits u40 " w ")"))
		(define (by-block y w) (str "cgv_blockWord P L (natv " y ") " w))
		(define (by-code y w) (str "(cgv_codeWord G (natv " y ") " w #" /\ paLT (natv " y ") " place ")"))
		(define words
			(list (list 'put "Y1" "R" by-name) (list 'put "Y2" "K" by-name) (list 'num "Y3" "N3" by-num) (list 'block "Y4" "W1" by-block) (list 'num "Y5" "N5" by-num)
				(list 'block "Y6" "W2" by-block) (list 'num "Y7" "N7" by-num) (list 'num "Y8" "N8" by-num) (list 'code "Y9" "C1" by-code) (list 'code "Y10" "C2" by-code)))
		(define ops '((put "cg_put" cgv_goesPut cg_putTy) (num "cg_put_num" cgv_goesNum cg_put_numTy) (block "cg_put_block" cgv_goesBlock cg_put_blockTy) (code "cg_put_code" cgv_goesCode cg_put_codeTy)))
		(define (op w) (cdr (assq (car w) ops)))
		(define indexed (zip cons (iota 1 1 11) words))
		(define (head-class s) (fold (λ (s iw) (str "(cgv_with " s " B " (n (car iw)) " " (caddr (cdr iw)) ")")) s indexed))
		(define (terms l) (if (null? l) "J" (str "(" (car (op (car l))) " " (cadr (car l)) " " (terms (cdr l)) ")")))
		(define (conj l) (if (null? (cdr l)) (car l) (str "(" (car l) #" /\ " (conj (cdr l)) ")")))
		(define y-names (map cadr words))
		(define head-stmt
			(str #"((cgv_on P L S B u1 /\ (sx_isBTerm J /\ " (conj (map (λ (y) (str "sx_isNat " y)) y-names)) #")) /\ " (conj (map (λ (w) ((cadddr w) (cadr w) (caddr w))) words)) ") -> cgv_goes P L R1 G "
				(head-class "S") " B " (n 11) " J c -> cgv_goes P L R1 G S B u1 " (terms words) " c"))
		# the part I of N of the conjunction P
		(define (part p i n) (cond ((= n 1) p) ((= i 0) (fst p)) (else (part (snd p) (- i 1) (- n 1)))))
		(theorem F cgsv_ms1 () (str "T. -> ms " (n 1) " = " (n 2)) (proof (by lia)))
		(theorem F cgsv_ms2 () (str "T. -> ms " (n 2) " = " (n 3)) (proof (by lia)))
		(theorem F cgsv_ms3 () (str "T. -> ms " (n 3) " = " (n 4)) (proof (by lia)))
		(theorem F cgsv_ms4 () (str "T. -> ms " (n 4) " = " (n 5)) (proof (by lia)))
		(theorem F cgsv_ms5 () (str "T. -> ms " (n 5) " = " (n 6)) (proof (by lia)))
		(theorem F cgsv_ms6 () (str "T. -> ms " (n 6) " = " (n 7)) (proof (by lia)))
		(theorem F cgsv_ms7 () (str "T. -> ms " (n 7) " = " (n 8)) (proof (by lia)))
		(theorem F cgsv_ms8 () (str "T. -> ms " (n 8) " = " (n 9)) (proof (by lia)))
		(theorem F cgsv_ms9 () (str "T. -> ms " (n 9) " = " (n 10)) (proof (by lia)))
		(theorem F cgsv_ms10 () (str "T. -> ms " (n 10) " = " (n 11)) (proof (by lia)))
		(define (ms-is k) `(ax_mp tru ,(string->symbol (str "cgsv_ms" (number->string k)))))
		(define j-is (pth 'anl 'anl 'anr 'anl))
		(define (y-is i) (part (pth 'anl 'anl 'anr 'anr) i 10))
		(define (typed l i) (if (null? l) j-is `(sylc ,(caddr (op (car l))) ,(y-is i) ,(typed (cdr l) (+ i 1)))))
		(theorem F cgv_headOn ((P L S B R K N3 W1 N5 W2 N7 N8 C1 C2 class)) (str "cgv_on P L S B u1 -> cgv_on P L " (head-class "S") " B " (n 11))
			(fold (λ (p k) `(Lsyl (cgv_onNext ,(ms-is k)) (iand ,p (La1i ,(bkM-lt (+ k 1) 8192))))) 'Lid (iota 1 1 11)))
		(theorem F cgv_headRun ((P L R1 S B J class) (G Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 Y9 Y10 R K N3 W1 N5 W2 N7 N8 C1 C2 class) (c set)) head-stmt
			`(exp ,(let loop ((l words) (k 1) (on (pth 'anl 'anl 'anl)))
				(if (null? l) 'anr
					`(Lmpd ,(loop (cdr l) (+ k 1) `(Lsyl (cgv_onNext ,(ms-is k)) (iand ,on (La1i ,(bkM-lt (+ k 1) 8192)))))
						(Lsyl (,(cadr (op (car l))) ,(ms-is k)) (iand (iand ,on (iand ,(y-is (- k 1)) ,(typed (cdr l) k))) ,(part (pth 'anl 'anr) (- k 1) 10))))))))
		))
