# Transpiled once from R3.1.3/stagebe/R3.2.3/bk/bkScong.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stagebe R3.2.3 bk bkScong)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk inv) F) R3.1.3/stagebe/R3.2.3/bk/inv:)
		(prefix (only (R3.1.3 stagebe R3.2.3 bk sNode) F) R3.1.3/stagebe/R3.2.3/bk/sNode:)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-find sem-hasl sem-lemma sem-tab sem-unfold sem-with))
	(export F bkSc-has bkSc-tab bkSc-lemma bkSc-steps bkSc-directl bkSc-direct? bkSc-w bkSc-c bkSc-cong)
	(begin
		(define F (unit "R3.1.3/stagebe/R3.2.3/bk/bkScong"))
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/inv:F)
		(import-unit F R3.1.3/stagebe/R3.2.3/bk/sNode:F)
		# Congruence generator, copied from agent C2's xiLib with renamed lemmas
		(theorem F bkSc_celD ((G wff) (A B C D class) (h1 #"G -> A = C") (h2 #"G -> B = D"))
			#"G -> (A e. B <-> C e. D)"
			'(!! exeqd aux1 @ aneqd (sem_ceqd sem_ceqidd h1) (Lsyl bCEval h2)))
		(theorem F bkSc_natSet ((A class)) #"pNat A -> ir_isSet A"
			'(!! eximi n anr))
		(theorem F bkSc_welD ((G wff) (a b set) (B class) (h #"G -> b = B")) #"G -> (a es. b <-> a ec. B)"
			'(bitrd (La1i (bicom mMember)) (Lsyl bCEval h)))
		(define (bkSc-has e vs)
			(if (mm1-atom? e) (if (mm1-truthy (sem-find e vs)) #true #false)
				(if (mm1-pair? e) (sem-hasl e vs) #false)))
		# The lemma table: an ff of a definition → its congruence lemmas by argument, #undef for none. MM1 inserted
		# into one table as the file ran; here each insert defines bkSc-tab anew, and every generator takes the
		# table its caller sees. bkSc-sem is irSem's table with this file's sem-lemma entries, the same way
		(define bkSc-tab empty)
		(define (bkSc-lemma tab f . ls) (put tab f ls))
		(define bkSc-sem sem-tab)
		(define (bkSc-cong1 tab x v) (receive (sem-with tab) (lambda (cong ccong cong1) (cong1 x v))))
		(define-values (bkSc-steps bkSc-directl bkSc-direct? bkSc-w bkSc-c)
			(letrec
				((bkSc-steps
						(lambda (bkSc-tab f args j vs acc tr)
							(mm1-lazy
								(if (mm1-null? args) (tac-return acc) (tac-bind (if (mm1-truthy (bkSc-has (car args) vs)) (tac-bind (tac-bind (tac-return (get bkSc-tab f mm1-undef)) (lambda (%v4) (tac-return (mm1-nth j %v4)))) (lambda (%v5) (tac-bind (bkSc-c bkSc-tab (car args) vs) (lambda (%v6) (tac-return (list 'Lsyl %v5 %v6)))))) (tac-return #false)) (lambda (step) (bkSc-steps bkSc-tab f (cdr args) (+ j 1) vs (if (mm1-truthy step) (if (mm1-null? acc) step (list tr acc step)) acc) tr)))))))
					(bkSc-directl
						(lambda (ls args vs)
							(if (mm1-null? args) #true
								(if (mm1-truthy (if (mm1-truthy (bkSc-has (car args) vs)) (mm1-def? (car ls)) #true)) (bkSc-directl (cdr ls) (cdr args) vs) #false))))
					(bkSc-direct?
						(lambda (bkSc-tab f args vs)
							(mm1-lazy
								(tac-bind (tac-return (get bkSc-tab f mm1-undef)) (lambda (ls) (tac-return (if (mm1-def? ls) (bkSc-directl ls args vs) #false)))))))
					(bkSc-w
						(lambda (bkSc-tab e vs)
							(mm1-lazy
								(if (mm1-not (bkSc-has e vs)) (tac-return 'biidd) (let ((%m26 e)) (cond ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wi) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (bkSc-w bkSc-tab a vs) (lambda (%v28) (tac-bind (bkSc-w bkSc-tab b vs) (lambda (%v29) (tac-return (list 'imeqd %v28 %v29)))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wn) (mm1-pair? (cdr %m26)) (mm1-null? (cdr (cdr %m26)))) (let* ((a (car (cdr %m26)))) (tac-bind (bkSc-w bkSc-tab a vs) (lambda (%v30) (tac-return (list 'noteqd %v30)))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wa) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (bkSc-w bkSc-tab a vs) (lambda (%v31) (tac-bind (bkSc-w bkSc-tab b vs) (lambda (%v32) (tac-return (list 'aneqd %v31 %v32)))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'or) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (bkSc-w bkSc-tab a vs) (lambda (%v33) (tac-bind (bkSc-w bkSc-tab b vs) (lambda (%v34) (tac-return (list 'oreqd %v33 %v34)))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wb) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (bkSc-w bkSc-tab a vs) (lambda (%v35) (tac-bind (bkSc-w bkSc-tab b vs) (lambda (%v36) (tac-return (list 'bieqd %v35 %v36)))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wal) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr (cdr %m26))))) (tac-bind (bkSc-w bkSc-tab a vs) (lambda (%v37) (tac-return (list 'aleqd %v37)))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wex) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr (cdr %m26))))) (tac-bind (bkSc-w bkSc-tab a vs) (lambda (%v38) (tac-return (list 'exeqd %v38)))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wceq) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (bkSc-c bkSc-tab a vs) (lambda (%v39) (tac-bind (bkSc-c bkSc-tab b vs) (lambda (%v40) (tac-return (list 'sem_ceqd %v39 %v40)))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wcel) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (bkSc-c bkSc-tab a vs) (lambda (%v41) (tac-bind (bkSc-c bkSc-tab b vs) (lambda (%v42) (tac-return (list 'bkSc_celD %v41 %v42)))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'welc) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (if (mm1-truthy (bkSc-has a vs)) (mm1-error "xic: variable in a set position") (tac-bind (bkSc-c bkSc-tab b vs) (lambda (%v43) (tac-return (list 'Lsyl 'bCEval %v43))))))) ((and (mm1-pair? %m26) (mm1-equal? (car %m26) 'wel) (mm1-pair? (cdr %m26)) (mm1-pair? (cdr (cdr %m26))) (mm1-null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (if (mm1-truthy (bkSc-has a vs)) (mm1-error "xic: variable in a set position") (tac-bind (bkSc-c bkSc-tab (list 'cv b) vs) (lambda (%v44) (tac-return (list 'bkSc_welD %v44))))))) ((mm1-pair? %m26) (let* ((f (car %m26)) (args (cdr %m26))) (tac-bind (bkSc-direct? bkSc-tab f args vs) (lambda (%v46) (if (mm1-truthy %v46) (bkSc-steps bkSc-tab f args 0 vs '() 'bitrd) (tac-bind (sem-unfold f args) (lambda (%v45) (bkSc-w bkSc-tab %v45 vs)))))))) (else (mm1-error "match: no arm matches" %m26))))))))
					(bkSc-c
						(lambda (bkSc-tab e vs)
							(mm1-lazy
								(if (mm1-not (bkSc-has e vs)) (tac-return 'sem_ceqidd) (if (mm1-atom? e) (tac-return (sem-find e vs)) (let ((%m50 e)) (cond ((and (mm1-pair? %m50) (mm1-equal? (car %m50) 'cv) (mm1-pair? (cdr %m50)) (mm1-null? (cdr (cdr %m50)))) (let* ((v (car (cdr %m50)))) (tac-return ((lambda () (define p (sem-find v vs)) (if (mm1-truthy p) p (error "xic: variable in a set position"))))))) ((and (mm1-pair? %m50) (mm1-equal? (car %m50) 'cab) (mm1-pair? (cdr %m50)) (mm1-pair? (cdr (cdr %m50))) (mm1-null? (cdr (cdr (cdr %m50))))) (let* ((p (car (cdr (cdr %m50))))) (tac-bind (bkSc-w bkSc-tab p vs) (lambda (%v52) (tac-return (list 'mAbsCond %v52)))))) ((mm1-pair? %m50) (let* ((f (car %m50)) (args (cdr %m50))) (tac-bind (bkSc-direct? bkSc-tab f args vs) (lambda (%v54) (if (mm1-truthy %v54) (bkSc-steps bkSc-tab f args 0 vs '() 'mEqTrd) (tac-bind (sem-unfold f args) (lambda (%v53) (bkSc-c bkSc-tab %v53 vs)))))))) (else (mm1-error "match: no arm matches" %m50))))))))))
				(values bkSc-steps bkSc-directl bkSc-direct? bkSc-w bkSc-c)))
		# Congruence of definition `f` in argument `i`: `A = B -> f .. A .. = f .. B ..` (or `<->` for a formula)
		(define (bkSc-cong bkSc-tab f i)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind (mm1-get-decl f)
							(lambda (%m58)
								(cond ((and (mm1-pair? %m58) (mm1-pair? (cdr %m58)) (mm1-pair? (cdr (cdr %m58)))) (let* ((bis (car (cdr (cdr %m58))))) (tac-return bis))) (else (mm1-error "match: no arm matches" %m58)))))
						(lambda (%v60) (tac-return (map (lambda (bi) (car bi)) %v60))))
					(lambda (args)
						(tac-bind (sem-unfold f args)
							(lambda (body)
								(let ((vs (list (list (mm1-nth i args) 'Lid)))) (tac-bind (mm1-get-decl f) (lambda (%m60) (cond ((and (mm1-pair? %m60) (mm1-pair? (cdr %m60)) (mm1-pair? (cdr (cdr %m60))) (mm1-pair? (cdr (cdr (cdr %m60)))) (mm1-pair? (car (cdr (cdr (cdr %m60))))) (mm1-equal? (car (car (cdr (cdr (cdr %m60))))) 'wff)) (bkSc-w bkSc-tab body vs)) (#true (bkSc-c bkSc-tab body vs)) (else (mm1-error "match: no arm matches" %m60))))))))))))
		# Congruences of the definitions in each argument
		(define bkSc-tab (bkSc-lemma bkSc-tab 'x_at mm1-undef 'x_atCong))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_sum mm1-undef 'bkS_ucong))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_num 'bkS_NnumCong))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'wr_le64 'wrCode_le64Cong))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'wr_lo 'wrCode_loCong))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'wr_hi 'wrCode_hiCong))
		(theorem F bkSc_k_ir_pair_0 ((B Xc Yc class)) #"Xc = Yc -> ir_pair Xc B = ir_pair Yc B"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkSc-cong bkSc-tab 'ir_pair 0))))
		(theorem F bkSc_k_ir_pair_1 ((A Xc Yc class)) #"Xc = Yc -> ir_pair A Xc = ir_pair A Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkSc-cong bkSc-tab 'ir_pair 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'ir_pair 'bkSc_k_ir_pair_0 'bkSc_k_ir_pair_1))
		(theorem F bkSc_k_pThe_0 ((Xc Yc class)) #"Xc = Yc -> pThe Xc = pThe Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'pThe 0))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'pThe 'bkSc_k_pThe_0))
		(theorem F bkSc_k_bytes_one_0 ((Xc Yc class)) #"Xc = Yc -> bytes_one Xc = bytes_one Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bytes_one 0))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bytes_one 'bkSc_k_bytes_one_0))
		(theorem F bkSc_k_bytes_cat_0 ((N B Xc Yc class)) #"Xc = Yc -> bytes_cat Xc N B = bytes_cat Yc N B"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkSc-cong bkSc-tab 'bytes_cat 0))))
		(theorem F bkSc_k_bytes_cat_1 ((A B Xc Yc class)) #"Xc = Yc -> bytes_cat A Xc B = bytes_cat A Yc B"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkSc-cong bkSc-tab 'bytes_cat 1))))
		(theorem F bkSc_k_bytes_cat_2 ((A N Xc Yc class)) #"Xc = Yc -> bytes_cat A N Xc = bytes_cat A N Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkSc-cong bkSc-tab 'bytes_cat 2))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bytes_cat 'bkSc_k_bytes_cat_0 'bkSc_k_bytes_cat_1 'bkSc_k_bytes_cat_2))
		(theorem F bkSc_k_foldVal_1 ((Xc Yc class) (z n v set))
			#"Xc = Yc -> (foldVal z Xc n v <-> foldVal z Yc n v)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkSc-cong bkSc-tab 'foldVal 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'foldVal mm1-undef 'bkSc_k_foldVal_1 mm1-undef mm1-undef))
		(theorem F bkSc_k_bk_sum_0 ((N Xc Yc class)) #"Xc = Yc -> bk_sum Xc N = bk_sum Yc N"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21)
					(bkSc-cong bkSc-tab 'bk_sum 0))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_sum 'bkSc_k_bk_sum_0 'bkS_ucong))
		(theorem F bkSc_k_bk_drop_0 ((J Xc Yc class) (l set))
			#"Xc = Yc -> (bk_drop Xc J l <-> bk_drop Yc J l)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkSc-cong bkSc-tab 'bk_drop 0))))
		(theorem F bkSc_k_bk_drop_1 ((L Xc Yc class) (l set))
			#"Xc = Yc -> (bk_drop L Xc l <-> bk_drop L Yc l)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkSc-cong bkSc-tab 'bk_drop 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_drop 'bkSc_k_bk_drop_0 'bkSc_k_bk_drop_1 mm1-undef))
		(theorem F bkSc_k_bk_nth_0 ((J X Xc Yc class)) #"Xc = Yc -> (bk_nth Xc J X <-> bk_nth Yc J X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_nth 0))))
		(theorem F bkSc_k_bk_nth_1 ((L X Xc Yc class)) #"Xc = Yc -> (bk_nth L Xc X <-> bk_nth L Yc X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_nth 1))))
		(theorem F bkSc_k_bk_nth_2 ((L J Xc Yc class)) #"Xc = Yc -> (bk_nth L J Xc <-> bk_nth L J Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_nth 2))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_nth 'bkSc_k_bk_nth_0 'bkSc_k_bk_nth_1 'bkSc_k_bk_nth_2))
		(theorem F bkSc_k_bk_at_0 ((J Xc Yc class)) #"Xc = Yc -> bk_at Xc J = bk_at Yc J"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_at 0))))
		(theorem F bkSc_k_bk_at_1 ((L Xc Yc class)) #"Xc = Yc -> bk_at L Xc = bk_at L Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_at 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_at 'bkSc_k_bk_at_0 'bkSc_k_bk_at_1))
		(theorem F bkSc_k_bk_fst_0 ((Xc Yc class)) #"Xc = Yc -> bk_fst Xc = bk_fst Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkSc-cong bkSc-tab 'bk_fst 0))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_fst 'bkSc_k_bk_fst_0))
		(theorem F bkSc_k_bk_snd_0 ((Xc Yc class)) #"Xc = Yc -> bk_snd Xc = bk_snd Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkSc-cong bkSc-tab 'bk_snd 0))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_snd 'bkSc_k_bk_snd_0))
		(theorem F bkSc_k_bk_len_0 ((Xc Yc class)) #"Xc = Yc -> bk_len Xc = bk_len Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkSc-cong bkSc-tab 'bk_len 0))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_len 'bkSc_k_bk_len_0))
		(theorem F bkSc_k_bk_bv_1 ((L Xc Yc class)) #"Xc = Yc -> bk_bv L Xc = bk_bv L Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_bv 1)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_bv mm1-undef 'bkSc_k_bk_bv_1))
		(theorem F bkSc_k_bk_sig_1 ((L Xc Yc class)) #"Xc = Yc -> bk_sig L Xc = bk_sig L Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_sig 1)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_sig mm1-undef 'bkSc_k_bk_sig_1))
		(theorem F bkSc_k_bk_body_1 ((L Xc Yc class)) #"Xc = Yc -> bk_body L Xc = bk_body L Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_body 1)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_body mm1-undef 'bkSc_k_bk_body_1))
		(theorem F bkSc_k_bk_k_1 ((L Xc Yc class)) #"Xc = Yc -> bk_k L Xc = bk_k L Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_k 1)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_k mm1-undef 'bkSc_k_bk_k_1))
		(theorem F bkSc_k_bk_node_1 ((L M T Xc Yc class)) #"Xc = Yc -> bk_node L Xc M T = bk_node L Yc M T"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (bkSc-cong bkSc-tab 'bk_node 1))))
		(theorem F bkSc_k_bk_node_2 ((L J T Xc Yc class)) #"Xc = Yc -> bk_node L J Xc T = bk_node L J Yc T"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (bkSc-cong bkSc-tab 'bk_node 2))))
		(theorem F bkSc_k_bk_node_3 ((L J M Xc Yc class)) #"Xc = Yc -> bk_node L J M Xc = bk_node L J M Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (bkSc-cong bkSc-tab 'bk_node 3))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_node mm1-undef 'bkSc_k_bk_node_1 'bkSc_k_bk_node_2 'bkSc_k_bk_node_3))
		(theorem F bkSc_k_bk_isOp_0 ((Xc Yc class)) #"Xc = Yc -> (bk_isOp Xc <-> bk_isOp Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_isOp 0))))
		(theorem F bkSc_k_bk_isEff_0 ((Xc Yc class)) #"Xc = Yc -> (bk_isEff Xc <-> bk_isEff Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_isEff 0))))
		(theorem F bkSc_k_bk_isBr_0 ((Xc Yc class)) #"Xc = Yc -> (bk_isBr Xc <-> bk_isBr Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_isBr 0))))
		(theorem F bkSc_k_bk_isEnd_0 ((Xc Yc class)) #"Xc = Yc -> (bk_isEnd Xc <-> bk_isEnd Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkSc-cong bkSc-tab 'bk_isEnd 0))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_isOp 'bkSc_k_bk_isOp_0))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_isEff 'bkSc_k_bk_isEff_0))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_isBr 'bkSc_k_bk_isBr_0))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_isEnd 'bkSc_k_bk_isEnd_0))
		(theorem F bkSc_k_bk_op1_0 ((Xc Yc class)) #"Xc = Yc -> bk_op1 Xc = bk_op1 Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong bkSc-tab 'bk_op1 0))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_op1 'bkSc_k_bk_op1_0))
		(theorem F bkSc_k_bk_size_1 ((L M T Xc Yc class)) #"Xc = Yc -> bk_size L Xc M T = bk_size L Yc M T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (bkSc-cong bkSc-tab 'bk_size 1))))
		(theorem F bkSc_k_bk_size_2 ((L J T Xc Yc class)) #"Xc = Yc -> bk_size L J Xc T = bk_size L J Yc T"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (bkSc-cong bkSc-tab 'bk_size 2))))
		(theorem F bkSc_k_bk_size_3 ((L J M Xc Yc class)) #"Xc = Yc -> bk_size L J M Xc = bk_size L J M Yc"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (bkSc-cong bkSc-tab 'bk_size 3))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_size mm1-undef 'bkSc_k_bk_size_1 'bkSc_k_bk_size_2 'bkSc_k_bk_size_3))
		(theorem F bkSc_k_bk_szG_1 ((L M Xc Yc class)) #"Xc = Yc -> bk_szG L Xc M = bk_szG L Yc M"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_szG 1))))
		(theorem F bkSc_k_bk_szG_2 ((L J Xc Yc class)) #"Xc = Yc -> bk_szG L J Xc = bk_szG L J Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_szG 2))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_szG mm1-undef 'bkSc_k_bk_szG_1 'bkSc_k_bk_szG_2))
		(theorem F bkSc_k_bk_ns_1 ((L M T Xc Yc class)) #"Xc = Yc -> bk_ns L Xc M T = bk_ns L Yc M T"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_ns 1)))
		(theorem F bkSc_k_bk_ns_2 ((L J T Xc Yc class)) #"Xc = Yc -> bk_ns L J Xc T = bk_ns L J Yc T"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_ns 2)))
		(theorem F bkSc_k_bk_ns_3 ((L J M Xc Yc class)) #"Xc = Yc -> bk_ns L J M Xc = bk_ns L J M Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_ns 3)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_ns mm1-undef 'bkSc_k_bk_ns_1 'bkSc_k_bk_ns_2 'bkSc_k_bk_ns_3))
		(theorem F bkSc_k_bk_glen_1 ((L M G Xc Yc class))
			#"Xc = Yc -> (bk_glen L Xc M G <-> bk_glen L Yc M G)"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong bkSc-tab 'bk_glen 1))))
		(theorem F bkSc_k_bk_glen_2 ((L J G Xc Yc class))
			#"Xc = Yc -> (bk_glen L J Xc G <-> bk_glen L J Yc G)"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong bkSc-tab 'bk_glen 2))))
		(theorem F bkSc_k_bk_glen_3 ((L J M Xc Yc class))
			#"Xc = Yc -> (bk_glen L J M Xc <-> bk_glen L J M Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkSc-cong bkSc-tab 'bk_glen 3))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_glen mm1-undef 'bkSc_k_bk_glen_1 'bkSc_k_bk_glen_2 'bkSc_k_bk_glen_3))
		(theorem F bkSc_k_bk_gl_1 ((L M Xc Yc class)) #"Xc = Yc -> bk_gl L Xc M = bk_gl L Yc M"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong bkSc-tab 'bk_gl 1))))
		(theorem F bkSc_k_bk_gl_2 ((L J Xc Yc class)) #"Xc = Yc -> bk_gl L J Xc = bk_gl L J Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong bkSc-tab 'bk_gl 2))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_gl mm1-undef 'bkSc_k_bk_gl_1 'bkSc_k_bk_gl_2))
		(theorem F bkSc_k_bk_gsz_1 ((L M Xc Yc class)) #"Xc = Yc -> bk_gsz L Xc M = bk_gsz L Yc M"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_gsz 1)))
		(theorem F bkSc_k_bk_gsz_2 ((L J Xc Yc class)) #"Xc = Yc -> bk_gsz L J Xc = bk_gsz L J Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_gsz 2)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_gsz mm1-undef 'bkSc_k_bk_gsz_1 'bkSc_k_bk_gsz_2))
		(theorem F bkSc_k_bk_gszG_1 ((L Xc Yc class)) #"Xc = Yc -> bk_gszG L Xc = bk_gszG L Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_gszG 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_gszG mm1-undef 'bkSc_k_bk_gszG_1))
		(theorem F bkSc_k_bk_chain_1 ((L N Xc Yc class)) #"Xc = Yc -> (bk_chain L Xc N <-> bk_chain L Yc N)"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong bkSc-tab 'bk_chain 1))))
		(theorem F bkSc_k_bk_chain_2 ((L J Xc Yc class)) #"Xc = Yc -> (bk_chain L J Xc <-> bk_chain L J Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_chain 2))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_chain mm1-undef 'bkSc_k_bk_chain_1 'bkSc_k_bk_chain_2))
		(theorem F bkSc_k_bk_n_1 ((L Xc Yc class)) #"Xc = Yc -> bk_n L Xc = bk_n L Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong bkSc-tab 'bk_n 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_n mm1-undef 'bkSc_k_bk_n_1))
		(theorem F bkSc_k_bk_gs_1 ((L M Xc Yc class)) #"Xc = Yc -> bk_gs L Xc M = bk_gs L Yc M"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_gs 1)))
		(theorem F bkSc_k_bk_gs_2 ((L J Xc Yc class)) #"Xc = Yc -> bk_gs L J Xc = bk_gs L J Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_gs 2)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_gs mm1-undef 'bkSc_k_bk_gs_1 'bkSc_k_bk_gs_2))
		(theorem F bkSc_k_bk_sopG_1 ((L Xc Yc class)) #"Xc = Yc -> bk_sopG L Xc = bk_sopG L Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_sopG 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_sopG mm1-undef 'bkSc_k_bk_sopG_1))
		(theorem F bkSc_k_bk_topG_1 ((L M Xc Yc class)) #"Xc = Yc -> bk_topG L Xc M = bk_topG L Yc M"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_topG 1))))
		(theorem F bkSc_k_bk_topG_2 ((L J Xc Yc class)) #"Xc = Yc -> bk_topG L J Xc = bk_topG L J Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_topG 2))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_topG mm1-undef 'bkSc_k_bk_topG_1 'bkSc_k_bk_topG_2))
		(theorem F bkSc_k_bk_en_1 ((L M T Xc Yc class)) #"Xc = Yc -> bk_en L Xc M T = bk_en L Yc M T"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkSc-cong bkSc-tab 'bk_en 1))))
		(theorem F bkSc_k_bk_en_2 ((L J T Xc Yc class)) #"Xc = Yc -> bk_en L J Xc T = bk_en L J Yc T"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkSc-cong bkSc-tab 'bk_en 2))))
		(theorem F bkSc_k_bk_en_3 ((L J M Xc Yc class)) #"Xc = Yc -> bk_en L J M Xc = bk_en L J M Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkSc-cong bkSc-tab 'bk_en 3))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_en mm1-undef 'bkSc_k_bk_en_1 'bkSc_k_bk_en_2 'bkSc_k_bk_en_3))
		(theorem F bkSc_k_bk_bsz_1 ((L Xc Yc class)) #"Xc = Yc -> bk_bsz L Xc = bk_bsz L Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong bkSc-tab 'bk_bsz 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_bsz mm1-undef 'bkSc_k_bk_bsz_1))
		(theorem F bkSc_k_bk_bs_1 ((L Xc Yc class)) #"Xc = Yc -> bk_bs L Xc = bk_bs L Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_bs 1)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_bs mm1-undef 'bkSc_k_bk_bs_1))
		(theorem F bkSc_k_bk_idx_1 ((L M T Q Xc Yc class)) #"Xc = Yc -> bk_idx L Xc M T Q = bk_idx L Yc M T Q"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(bkSc-cong bkSc-tab 'bk_idx 1))))
		(theorem F bkSc_k_bk_idx_2 ((L J T Q Xc Yc class)) #"Xc = Yc -> bk_idx L J Xc T Q = bk_idx L J Yc T Q"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(bkSc-cong bkSc-tab 'bk_idx 2))))
		(theorem F bkSc_k_bk_idx_3 ((L J M Q Xc Yc class)) #"Xc = Yc -> bk_idx L J M Xc Q = bk_idx L J M Yc Q"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(bkSc-cong bkSc-tab 'bk_idx 3))))
		(theorem F bkSc_k_bk_idx_4 ((L J M T Xc Yc class)) #"Xc = Yc -> bk_idx L J M T Xc = bk_idx L J M T Yc"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(bkSc-cong bkSc-tab 'bk_idx 4))))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'bk_idx mm1-undef 'bkSc_k_bk_idx_1 'bkSc_k_bk_idx_2 'bkSc_k_bk_idx_3 'bkSc_k_bk_idx_4))
		(theorem F bkSc_k_bk_ca_1 ((L Xc Yc class)) #"Xc = Yc -> bk_ca L Xc = bk_ca L Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkSc-cong bkSc-tab 'bk_ca 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_ca mm1-undef 'bkSc_k_bk_ca_1))
		(theorem F bkSc_k_bk_xa_1 ((L X Xc Yc class)) #"Xc = Yc -> bk_xa L Xc X = bk_xa L Yc X"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkSc-cong bkSc-tab 'bk_xa 1))))
		(theorem F bkSc_k_bk_xa_2 ((L N Xc Yc class)) #"Xc = Yc -> bk_xa L N Xc = bk_xa L N Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkSc-cong bkSc-tab 'bk_xa 2))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_xa mm1-undef 'bkSc_k_bk_xa_1 'bkSc_k_bk_xa_2))
		(theorem F bkSc_k_bk_addr_0 ((Xc Yc class)) #"Xc = Yc -> bk_addr Xc = bk_addr Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkSc-cong bkSc-tab 'bk_addr 0))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_addr 'bkSc_k_bk_addr_0))
		(theorem F bkSc_k_bk_eLd_0 ((A Xc Yc class)) #"Xc = Yc -> bk_eLd Xc A = bk_eLd Yc A"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkSc-cong bkSc-tab 'bk_eLd 0))))
		(theorem F bkSc_k_bk_eLd_1 ((G Xc Yc class)) #"Xc = Yc -> bk_eLd G Xc = bk_eLd G Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_eLd 1)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_eLd 'bkSc_k_bk_eLd_0 'bkSc_k_bk_eLd_1))
		(theorem F bkSc_k_bk_eSt_0 ((A Xc Yc class)) #"Xc = Yc -> bk_eSt Xc A = bk_eSt Yc A"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkSc-cong bkSc-tab 'bk_eSt 0))))
		(theorem F bkSc_k_bk_eSt_1 ((G Xc Yc class)) #"Xc = Yc -> bk_eSt G Xc = bk_eSt G Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_eSt 1)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_eSt 'bkSc_k_bk_eSt_0 'bkSc_k_bk_eSt_1))
		(theorem F bkSc_k_bk_eMovI_0 ((X Xc Yc class)) #"Xc = Yc -> bk_eMovI Xc X = bk_eMovI Yc X"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44 aux45 aux46 aux47)
					(bkSc-cong bkSc-tab 'bk_eMovI 0))))
		(theorem F bkSc_k_bk_eMovI_1 ((G Xc Yc class)) #"Xc = Yc -> bk_eMovI G Xc = bk_eMovI G Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_eMovI 1)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_eMovI 'bkSc_k_bk_eMovI_0 'bkSc_k_bk_eMovI_1))
		(theorem F bkSc_k_bk_eShr_0 ((Xc Yc class)) #"Xc = Yc -> bk_eShr Xc = bk_eShr Yc"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_eShr 0)))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_eShr 'bkSc_k_bk_eShr_0))
		(theorem F bkSc_k_bk_cv_1 ((L Xc Yc class)) #"Xc = Yc -> bk_cv L Xc = bk_cv L Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong bkSc-tab 'bk_cv 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_cv mm1-undef 'bkSc_k_bk_cv_1))
		(theorem F bkSc_k_bk_tix_1 ((D Xc Yc class)) #"Xc = Yc -> bk_tix D Xc = bk_tix D Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong bkSc-tab 'bk_tix 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_tix mm1-undef 'bkSc_k_bk_tix_1))
		(theorem F bkSc_k_bk_ta_2 ((L D Xc Yc class)) #"Xc = Yc -> bk_ta L D Xc = bk_ta L D Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkSc-cong bkSc-tab 'bk_ta 2))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_ta mm1-undef mm1-undef 'bkSc_k_bk_ta_2))
		(theorem F bkSc_k_bk_mcode_2 ((L D X Y Q E Xc Yc class))
			#"Xc = Yc -> (bk_mcode L D Xc X Y Q E <-> bk_mcode L D Yc X Y Q E)"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_mcode 2)))
		(theorem F bkSc_k_bk_mcode_5 ((L D N X Y E Xc Yc class))
			#"Xc = Yc -> (bk_mcode L D N X Y Xc E <-> bk_mcode L D N X Y Yc E)"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_mcode 5)))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'bk_mcode mm1-undef mm1-undef 'bkSc_k_bk_mcode_2 mm1-undef mm1-undef
				'bkSc_k_bk_mcode_5 mm1-undef))
		(theorem F bkSc_k_bk_jcode_1 ((L A Q E Xc Yc class))
			#"Xc = Yc -> (bk_jcode L Xc A Q E <-> bk_jcode L Yc A Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkSc-cong bkSc-tab 'bk_jcode 1))))
		(theorem F bkSc_k_bk_jcode_3 ((L N A E Xc Yc class))
			#"Xc = Yc -> (bk_jcode L N A Xc E <-> bk_jcode L N A Yc E)"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong bkSc-tab 'bk_jcode 3))))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'bk_jcode mm1-undef 'bkSc_k_bk_jcode_1 mm1-undef 'bkSc_k_bk_jcode_3 mm1-undef))
		(theorem F bkSc_k_bk_ins_2 ((L D M T Q E Xc Yc class))
			#"Xc = Yc -> (bk_ins L D Xc M T Q E <-> bk_ins L D Yc M T Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(bkSc-cong bkSc-tab 'bk_ins 2))))
		(theorem F bkSc_k_bk_ins_3 ((L D J T Q E Xc Yc class))
			#"Xc = Yc -> (bk_ins L D J Xc T Q E <-> bk_ins L D J Yc T Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(bkSc-cong bkSc-tab 'bk_ins 3))))
		(theorem F bkSc_k_bk_ins_4 ((L D J M Q E Xc Yc class))
			#"Xc = Yc -> (bk_ins L D J M Xc Q E <-> bk_ins L D J M Yc Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(bkSc-cong bkSc-tab 'bk_ins 4))))
		(theorem F bkSc_k_bk_ins_5 ((L D J M T E Xc Yc class))
			#"Xc = Yc -> (bk_ins L D J M T Xc E <-> bk_ins L D J M T Yc E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(bkSc-cong bkSc-tab 'bk_ins 5))))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'bk_ins mm1-undef mm1-undef 'bkSc_k_bk_ins_2 'bkSc_k_bk_ins_3 'bkSc_k_bk_ins_4
				'bkSc_k_bk_ins_5 mm1-undef))
		# The node position in the block argument (agent S2)
		(theorem F bkSc_fetchD ((G wff) (M A B class) (ha #"G -> A = B"))
			#"G -> (x_fetch M A <-> x_fetch M B)"
			'(aneqd (aneqd (Lsyl x_rxCong ha) (Lsyl bNatCong (Lsyl x_byteCong ha)))
				(Lsyl word_ltCongL (Lsyl x_byteCong ha))))
		(theorem F bkSc_k_a64_rd_1 ((M X Xc Yc class)) #"Xc = Yc -> (a64_rd M Xc X <-> a64_rd M Yc X)"
			(let* ((f '(bkSc_fetchD (Lsyl Taddeq1 Lid))) (c '(Lsyl x_byteCong (Lsyl Taddeq1 Lid))))
				(let* ((half (list 'aneqd (list 'aneqd (list 'aneqd f f) f) f)))
					(list 'aneqd (list 'aneqd half half)
						(list 'Teqeqd '(La1i mEqId)
							(list 'x_digitEq c
								(list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c c))))))))))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'a64_rd mm1-undef 'bkSc_k_a64_rd_1 mm1-undef))
		(theorem F bkSc_k_bk_ty_1 ((L M T N Y Xc Yc class))
			#"Xc = Yc -> (bk_ty L Xc M T N Y <-> bk_ty L Yc M T N Y)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36 aux37 aux38 aux39 aux40 aux41 aux42 aux43 aux44)
					(bkSc-cong bkSc-tab 'bk_ty 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_ty mm1-undef 'bkSc_k_bk_ty_1 mm1-undef mm1-undef mm1-undef mm1-undef))
		(theorem F bkSc_k_bk_resTy_1 ((X Xc Yc class)) #"Xc = Yc -> (bk_resTy X Xc <-> bk_resTy X Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkSc-cong bkSc-tab 'bk_resTy 1))))
		(define bkSc-tab (bkSc-lemma bkSc-tab 'bk_resTy mm1-undef 'bkSc_k_bk_resTy_1))
		(theorem F bkSc_k_bk_ty_5 ((L J M T N Xc Yc class))
			#"Xc = Yc -> (bk_ty L J M T N Xc <-> bk_ty L J M T N Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong bkSc-tab 'bk_ty 5))))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'bk_ty mm1-undef 'bkSc_k_bk_ty_1 mm1-undef mm1-undef mm1-undef 'bkSc_k_bk_ty_5))
		(theorem F bkSc_k_bk_arg_1 ((L M T X Y Xc Yc class))
			#"Xc = Yc -> (bk_arg L Xc M T X Y <-> bk_arg L Yc M T X Y)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkSc-cong bkSc-tab 'bk_arg 1))))
		(theorem F bkSc_k_bk_arg_5 ((L J M T X Xc Yc class))
			#"Xc = Yc -> (bk_arg L J M T X Xc <-> bk_arg L J M T X Yc)"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong bkSc-tab 'bk_arg 5))))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'bk_arg mm1-undef 'bkSc_k_bk_arg_1 mm1-undef mm1-undef mm1-undef 'bkSc_k_bk_arg_5))
		(theorem F bkSc_k_bk_frame_2 ((L D M T Xc Yc class) (g m set))
			#"Xc = Yc -> (bk_frame L D Xc M T g m <-> bk_frame L D Yc M T g m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (bkSc-cong bkSc-tab 'bk_frame 2))))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'bk_frame mm1-undef mm1-undef 'bkSc_k_bk_frame_2 mm1-undef mm1-undef mm1-undef
				mm1-undef))
		(theorem F bkSc_k_bk_srcAt_2 ((L T Xc Yc class) (c0 g w s set))
			#"Xc = Yc -> (bk_srcAt L c0 Xc T g w s <-> bk_srcAt L c0 Yc T g w s)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (bkSc-cong bkSc-tab 'bk_srcAt 2))))
		(theorem F bkSc_k_bk_srcAt_3 ((L J Xc Yc class) (c0 g w s set))
			#"Xc = Yc -> (bk_srcAt L c0 J Xc g w s <-> bk_srcAt L c0 J Yc g w s)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) (bkSc-cong bkSc-tab 'bk_srcAt 3))))
		(define bkSc-tab
			(bkSc-lemma bkSc-tab 'bk_srcAt mm1-undef mm1-undef 'bkSc_k_bk_srcAt_2 'bkSc_k_bk_srcAt_3 mm1-undef
				mm1-undef mm1-undef))
		(theorem F bkSc_k_bk_here_3 ((L D M T Xc Yc class) (c0 g w s m set))
			#"Xc = Yc -> (bk_here L D c0 Xc M T g w s m <-> bk_here L D c0 Yc M T g w s m)"
			(mm1-proof (bkSc-cong bkSc-tab 'bk_here 3)))
		# The source position in its set arguments
		(theorem F bkSc_nthCg ((J X class) (g g2 set)) #"g =s g2 -> (bk_nth g J X <-> bk_nth g2 J X)"
			'(Lsyl bkS_LnthCongL (bi2i mSetEq)))
		(define bkSc-sem (sem-lemma bkSc-sem 'bk_nth 'bkSc_nthCg))
		(define bkSc-sem (sem-lemma bkSc-sem 'ir_out mm1-undef mm1-undef 'bkS_soutCong mm1-undef))
		(theorem F bkSc_tabCs ((h m s s2 set)) #"s =s s2 -> (state_table s h m <-> state_table s2 h m)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ aneq1d opCongP))
		(define bkSc-sem (sem-lemma bkSc-sem 'state_table 'bkSc_tabCs))
		(theorem F bkSc_cellCs ((h i x s s2 set)) #"s =s s2 -> (table_cell s h i x <-> table_cell s2 h i x)"
			(mm1-proof (mm1-with-dummies (aux1) (bkSc-cong1 bkSc-sem 'table_cell 's))))
		(define bkSc-sem (sem-lemma bkSc-sem 'table_cell 'bkSc_cellCs))
		(theorem F bkSc_srcCg ((L J T class) (c0 g w s g2 set))
			#"g =s g2 -> (bk_srcAt L c0 J T g w s <-> bk_srcAt L c0 J T g2 w s)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				'(exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ aneq2d @ aneq2d @ aneq1d @ exeqd @ exeqd @
					exeqd @ aneq2d @ aneq2d sem_stCg)))
		(theorem F bkSc_srcCw ((L J T class) (c0 g w s w2 set))
			#"w =s w2 -> (bk_srcAt L c0 J T g w s <-> bk_srcAt L c0 J T g w2 s)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
				'(exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ aneq2d @ aneq2d @ aneq1d @ exeqd @ exeqd @
					exeqd @ aneq2d @ aneq2d sem_stCw)))
		(theorem F bkSc_srcCs ((L J T class) (c0 g w s s2 set))
			#"s =s s2 -> (bk_srcAt L c0 J T g w s <-> bk_srcAt L c0 J T g w s2)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ !! exeqd aux5 @ !! exeqd aux6 @ aneq2d @ aneq2d @ aneqd
				(!! exeqd aux7 @ !! exeqd aux9 @ !! exeqd aux8 @ aneq2d @ aneq2d sem_stCs) (!! aleqd aux10 @ imeq1d bkS_soutCong)))
		(theorem F bkSc_frameCg ((L D J M T class) (g m g2 set))
			#"g =s g2 -> (bk_frame L D J M T g m <-> bk_frame L D J M T g2 m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong1 bkSc-sem 'bk_frame 'g))))
		(theorem F bkSc_worldCw ((L D class) (w m w2 set))
			#"w =s w2 -> (bk_world L D w m <-> bk_world L D w2 m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (bkSc-cong1 bkSc-sem 'bk_world 'w))))
		(define bkSc-sem
			(sem-lemma bkSc-sem 'bk_srcAt mm1-undef mm1-undef mm1-undef mm1-undef 'bkSc_srcCg 'bkSc_srcCw 'bkSc_srcCs))
		(define bkSc-sem
			(sem-lemma bkSc-sem 'bk_frame mm1-undef mm1-undef mm1-undef mm1-undef mm1-undef 'bkSc_frameCg mm1-undef))
		(define bkSc-sem (sem-lemma bkSc-sem 'bk_world mm1-undef mm1-undef 'bkSc_worldCw mm1-undef))
		(theorem F bkSc_atCongM ((A B I class)) #"A = B -> x_at A I = x_at B I"
			'(!! iald k @ bitr3g (bicom (!! xAtBit i b)) (bicom (!! xAtBit i b))
				(!! exeqd i @ !! exeqd b @ aneq1d @ aneq2d wrW_atCongM)))
		(theorem F bkSc_k_x_len_0 ((Xc Yc class)) #"Xc = Yc -> x_len Xc = x_len Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (bkSc-cong bkSc-tab 'x_len 0))))
		(theorem F bkSc_k_a64_rd_0 ((A X Xc Yc class)) #"Xc = Yc -> (a64_rd Xc A X <-> a64_rd Yc A X)"
			(let* ((c '(Lsyl bkSc_atCongM Lid)))
				(let*
					((f
							(list 'aneqd
								(list 'aneqd '(aneq2d (Lsyl ordLtCongR (Lsyl bkSc_k_x_len_0 Lid))) (list 'Lsyl 'bNatCong c))
								(list 'Lsyl 'word_ltCongL c))))
					(let* ((half (list 'aneqd (list 'aneqd (list 'aneqd f f) f) f)))
						(list 'aneqd (list 'aneqd half half)
							(list 'Teqeqd '(La1i mEqId)
								(list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c (list 'x_digitEq c c)))))))))))))
		(theorem F bkSc_rdCm ((A X class) (m m2 set)) #"m =s m2 -> (a64_rd m A X <-> a64_rd m2 A X)"
			'(Lsyl bkSc_k_a64_rd_0 (bi2i mSetEq)))
		(define bkSc-sem (sem-lemma bkSc-sem 'a64_rd 'bkSc_rdCm mm1-undef mm1-undef))
		(theorem F bkSc_k_bk_dcell_2 ((L D V Xc Yc class))
			#"Xc = Yc -> (bk_dcell L D Xc V <-> bk_dcell L D Yc V)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22)
					(bkSc-cong bkSc-tab 'bk_dcell 2))))
		(theorem F bkSc_k_bk_dcell_3 ((L D C Xc Yc class))
			#"Xc = Yc -> (bk_dcell L D C Xc <-> bk_dcell L D C Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkSc-cong bkSc-tab 'bk_dcell 3))))
		(theorem F bkSc_frameCm ((L D J M T class) (g m m2 set))
			#"m =s m2 -> (bk_frame L D J M T g m <-> bk_frame L D J M T g m2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (bkSc-cong1 bkSc-sem 'bk_frame 'm))))
		(theorem F bkSc_hereCg ((L D J M T class) (c0 g w s m g2 set))
			#"g =s g2 -> (bk_here L D c0 J M T g w s m <-> bk_here L D c0 J M T g2 w s m)"
			(mm1-proof (bkSc-cong1 bkSc-sem 'bk_here 'g)))
		(theorem F bkSc_hereCw ((L D J M T class) (c0 g w s m w2 set))
			#"w =s w2 -> (bk_here L D c0 J M T g w s m <-> bk_here L D c0 J M T g w2 s m)"
			(mm1-proof (bkSc-cong1 bkSc-sem 'bk_here 'w)))
		(theorem F bkSc_hereCs ((L D J M T class) (c0 g w s m s2 set))
			#"s =s s2 -> (bk_here L D c0 J M T g w s m <-> bk_here L D c0 J M T g w s2 m)"
			(mm1-proof (bkSc-cong1 bkSc-sem 'bk_here 's)))))
