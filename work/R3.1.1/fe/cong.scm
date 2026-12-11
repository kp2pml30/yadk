(define-library (R3.1.1 fe cong)
	(import (owl toplevel) (core file) (core mm1)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-any ws-chain ws-cong-add ws-cong-table ws-has ws-unfold)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth))
	(export early-cc fex-cc fex-cw)
	(begin
		(define fex-tab
			(ws-cong-add ws-cong-table '((ir_pair ir_pairEq (0 1)) (pNat bNatCong (0)) (ws_isSet ws_isSetCong (0)))))
		(define (fex-hasl e vs) (ws-any (lambda (v) (ws-has e (car v))) vs))
		(define (fex-find e vs)
			(if (mm1-null? vs) #false
				(if (and (mm1-atom? e) (mm1-equal? e (car (car vs)))) (car (cdr (car vs)))
					(fex-find e (cdr vs)))))
		(define (fex-other as vs is i)
			(if (mm1-null? as) #false
				(if (and (mm1-truthy (fex-hasl (car as) vs)) (mm1-not (ws-any (lambda (j) (= i j)) is))) #true
					(fex-other (cdr as) vs is (+ i 1)))))
		(define (fex-with table)
			(define (fex-look h) (tac-return (get table h #f)))
			(letrec
				((fex-table
						(lambda (e vs f)
							(mm1-lazy
								(tac-bind (fex-look (car e)) (lambda (%m6) (cond ((and (mm1-pair? %m6) (mm1-pair? (cdr %m6)) (mm1-null? (cdr (cdr %m6)))) (let* ((lem (car %m6)) (is (car (cdr %m6)))) (if (mm1-truthy (fex-other (cdr e) vs is 0)) (tac-bind (ws-unfold e) (lambda (%v8) (mm1-call f %v8 vs))) (tac-bind (mm1-map (mm1-efn (lambda (i) (mm1-lazy (fex-cc (nth i (cdr e)) vs)))) is) (lambda (%v9) (tac-return (ws-chain lem %v9))))))) (#true (tac-bind (ws-unfold e) (lambda (%v10) (mm1-call f %v10 vs)))) (else (mm1-error "match: no arm matches" %m6))))))))
					(fex-cc
						(lambda (e vs)
							(mm1-lazy
								(if (mm1-not (fex-hasl e vs)) (tac-return '(La1i mEqId)) (let ((r (fex-find e vs))) (if (mm1-truthy r) (tac-return r) (let ((%m15 e)) (cond ((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'ws_if) (mm1-pair? (cdr %m15)) (mm1-pair? (cdr (cdr %m15))) (mm1-pair? (cdr (cdr (cdr %m15)))) (mm1-null? (cdr (cdr (cdr (cdr %m15)))))) (let* ((p (car (cdr %m15))) (a (car (cdr (cdr %m15)))) (b (car (cdr (cdr (cdr %m15)))))) (tac-bind (fex-cw p vs) (lambda (%v17) (tac-bind (fex-cc a vs) (lambda (%v18) (tac-bind (fex-cc b vs) (lambda (%v19) (tac-return (list 'ws_ifEqd %v17 %v18 %v19)))))))))) ((and (mm1-pair? %m15) (mm1-equal? (car %m15) 'cab) (mm1-pair? (cdr %m15)) (mm1-pair? (cdr (cdr %m15))) (mm1-null? (cdr (cdr (cdr %m15))))) (let* ((p (car (cdr (cdr %m15))))) (tac-bind (fex-cw p vs) (lambda (%v20) (tac-return (list 'mAbsCond %v20)))))) (#true (fex-table e vs (mm1-efn fex-cc))) (else (mm1-error "match: no arm matches" %m15))))))))))
					(fex-cw
						(lambda (p vs)
							(mm1-lazy
								(if (mm1-not (fex-hasl p vs)) (tac-return 'biidd) (let ((%m35 p)) (cond ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wi) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fex-cw a vs) (lambda (%v37) (tac-bind (fex-cw b vs) (lambda (%v38) (tac-return (list 'imeqd %v37 %v38)))))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wn) (mm1-pair? (cdr %m35)) (mm1-null? (cdr (cdr %m35)))) (let* ((a (car (cdr %m35)))) (tac-bind (fex-cw a vs) (lambda (%v39) (tac-return (list 'noteqd %v39)))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wa) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fex-cw a vs) (lambda (%v40) (tac-bind (fex-cw b vs) (lambda (%v41) (tac-return (list 'aneqd %v40 %v41)))))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'or) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fex-cw a vs) (lambda (%v42) (tac-bind (fex-cw b vs) (lambda (%v43) (tac-return (list 'oreqd %v42 %v43)))))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wb) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fex-cw a vs) (lambda (%v44) (tac-bind (fex-cw b vs) (lambda (%v45) (tac-return (list 'bieqd %v44 %v45)))))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wal) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr (cdr %m35))))) (tac-bind (fex-cw a vs) (lambda (%v46) (tac-return (list 'aleqd %v46)))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wex) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr (cdr %m35))))) (tac-bind (fex-cw a vs) (lambda (%v47) (tac-return (list 'exeqd %v47)))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'welc) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr (cdr %m35))))) (tac-bind (fex-cc a vs) (lambda (%v48) (tac-return (list 'Lsyl 'bCEval %v48)))))) ((and (mm1-pair? %m35) (mm1-equal? (car %m35) 'wceq) (mm1-pair? (cdr %m35)) (mm1-pair? (cdr (cdr %m35))) (mm1-null? (cdr (cdr (cdr %m35))))) (let* ((a (car (cdr %m35))) (b (car (cdr (cdr %m35))))) (tac-bind (fex-cc a vs) (lambda (%v49) (tac-bind (fex-cc b vs) (lambda (%v50) (tac-return (list 'Teqeqd %v49 %v50)))))))) (#true (fex-table p vs (mm1-efn fex-cw))) (else (mm1-error "match: no arm matches" %m35)))))))))
				(values fex-cc fex-cw)))
		(define-values (early-cc early-cw) (fex-with fex-tab))
		(define-values (fex-cc fex-cw) (fex-with (put fex-tab 'fe_set '(fex_setEq (0)))))))
