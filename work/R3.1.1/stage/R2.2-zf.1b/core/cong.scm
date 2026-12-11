# Transpiled once from R3.1.1/stage/R2.2-zf.1b/core/cong.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.2-zf.1b core cong)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 stage R2.2-zf.1b core list) F) R3.1.1/stage/R2.2-zf.1b/core/list:))
	(export F ws-cong-table ws-any ws-any%m ws-has ws-look ws-subst ws-unfold ws-mpd ws-chain ws-other ws-table ws-cc ws-cw)
	(begin
		(define F (unit "R3.1.1/stage/R2.2-zf.1b/core/cong"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/core/list:F)
		(theorem F ws_consEq2 ((X S Y T class)) #"X = Y -> S = T -> seq_cons X S = seq_cons Y T"
			'(exp @ mEqTrd (Lsyl seq_consCongX anl) (Lsyl seq_consCong anr)))
		(define ws-cong-table
			(mm1-static-map F 'R3.1.1/stage/R2.2-zf.1b/core/cong:ws-cong-table '(ws_pr (ws_prEq (0 1)))
				'(ws_fst (ws_fstEq (0))) '(ws_snd (ws_sndEq (0))) '(seq_cons (ws_consEq2 (0 1)))
				'(ws_at (ws_atEq (0 1))) '(ws_pop (ws_popEq (0))) '(ws_app (ws_appEq (0 1)))
				'(ws_rev (ws_revEq (0))) '(ws_len (ws_lenEq (0))) '(seq_take (ws_takeEq (0 1)))
				'(seq_drop (ws_dropEq (0 1))) '(seq_rep (ws_repEq (1))) '(seq_write (ws_writeEq (0 1 2)))
				'(bytes_one (seq_oneCong (0))) '(pAdd (pAddEq (0 1))) '(pMul (pMulEq (0 1)))
				'(opsVal (opsCong (0 1))) '(ws_rem (ws_remEq (0))) '(ws_pred (ws_predEq (0)))
				'(ws_store1 (ws_store1Eq (0 1 2))) '(ws_ea (ws_eaEq (0 1))) '(ws_cost (ws_costEq (0)))
				'(ws_return (ws_returnEq (0 1 2))) '(ws_restore (ws_restoreEq (0 1 2 3)))
				'(ws_run (ws_runEq (0 1 2 3 4 5 6))) '(ms (Tsuceq (0))) '(ws_in (ws_inCong (1)))
				'(ws_le (ws_leCong (0 1))) '(bytes_at (seq_edgeCong (0))) '(seq_of (seq_ofCong (0)))))
		(define (ws-any f l) (if (mm1-null? l) #false (if (mm1-truthy (f (car l))) #true (ws-any f (cdr l)))))
		(define (ws-any%m f l)
			(mm1-lazy
				(if (mm1-null? l) (tac-return #false)
					(tac-bind (mm1-call f (car l))
						(lambda (%v1) (if (mm1-truthy %v1) (tac-return #true) (ws-any%m f (cdr l))))))))
		(define (ws-has e v)
			(if (mm1-atom? e) (mm1-equal? e v)
				(if (mm1-pair? e) (ws-any (lambda (x) (ws-has x v)) (cdr e)) #false)))
		(define (ws-look a ns as)
			(if (mm1-null? ns) a (if (mm1-equal? a (car ns)) (car as) (ws-look a (cdr ns) (cdr as)))))
		(define (ws-subst t ns as)
			(if (mm1-atom? t) (ws-look t ns as)
				(if (mm1-pair? t) (cons (car t) (map (lambda (x) (ws-subst x ns as)) (cdr t))) t)))
		(define (ws-unfold e)
			(mm1-lazy
				(tac-bind (mm1-get-decl (car e))
					(lambda (%m2)
						(cond
							((and (mm1-pair? %m2) (mm1-equal? (car %m2) 'def) (mm1-pair? (cdr %m2)) (mm1-pair? (cdr (cdr %m2))) (mm1-pair? (cdr (cdr (cdr %m2)))) (mm1-pair? (cdr (cdr (cdr (cdr %m2))))) (mm1-pair? (cdr (cdr (cdr (cdr (cdr %m2)))))) (mm1-pair? (cdr (cdr (cdr (cdr (cdr (cdr %m2))))))) (mm1-null? (cdr (cdr (cdr (cdr (cdr (cdr (cdr %m2)))))))))
								(let* ((bis (car (cdr (cdr %m2)))) (val (car (cdr (cdr (cdr (cdr (cdr (cdr %m2))))))))) (tac-return (ws-subst val (map car bis) (cdr e)))))
							(#true (mm1-error (string-append "ws-cong: no rule for " (mm1-string (car e)))))
							(else (mm1-error "match: no arm matches" %m2)))))))
		(define (ws-mpd acc ps) (if (mm1-null? ps) acc (ws-mpd (list 'Lmpd (car ps) acc) (cdr ps))))
		(define (ws-chain lem ps) (ws-mpd (list 'Lsyl lem (car ps)) (cdr ps)))
		(define (ws-other as v is i)
			(if (mm1-null? as) #false
				(if (and (mm1-truthy (ws-has (car as) v)) (mm1-not (ws-any (lambda (j) (= i j)) is))) #true
					(ws-other (cdr as) v is (+ i 1)))))
		(define-values (ws-table ws-cc ws-cw)
			(letrec
				((ws-table
						(lambda (e v f)
							(mm1-lazy
								(tac-bind (mm1-lookup ws-cong-table (car e)) (lambda (%m7) (cond ((and (mm1-pair? %m7) (mm1-pair? (cdr %m7)) (mm1-null? (cdr (cdr %m7)))) (let* ((lem (car %m7)) (is (car (cdr %m7)))) (if (mm1-truthy (ws-other (cdr e) v is 0)) (tac-bind (ws-unfold e) (lambda (%v9) (mm1-call f %v9 v))) (tac-bind (mm1-map (mm1-efn (lambda (i) (mm1-lazy (ws-cc (mm1-nth i (cdr e)) v)))) is) (lambda (%v10) (tac-return (ws-chain lem %v10))))))) (#true (tac-bind (ws-unfold e) (lambda (%v11) (mm1-call f %v11 v)))) (else (mm1-error "match: no arm matches" %m7))))))))
					(ws-cc
						(lambda (e v)
							(mm1-lazy
								(if (mm1-not (ws-has e v)) (tac-return '(La1i mEqId)) (if (mm1-equal? e v) (tac-return 'Lid) (let ((%m16 e)) (cond ((and (mm1-pair? %m16) (mm1-equal? (car %m16) 'ws_if) (mm1-pair? (cdr %m16)) (mm1-pair? (cdr (cdr %m16))) (mm1-pair? (cdr (cdr (cdr %m16)))) (mm1-null? (cdr (cdr (cdr (cdr %m16)))))) (let* ((p (car (cdr %m16))) (a (car (cdr (cdr %m16)))) (b (car (cdr (cdr (cdr %m16)))))) (tac-bind (ws-cw p v) (lambda (%v18) (tac-bind (ws-cc a v) (lambda (%v19) (tac-bind (ws-cc b v) (lambda (%v20) (tac-return (list 'ws_ifEqd %v18 %v19 %v20)))))))))) ((and (mm1-pair? %m16) (mm1-equal? (car %m16) 'cab) (mm1-pair? (cdr %m16)) (mm1-pair? (cdr (cdr %m16))) (mm1-null? (cdr (cdr (cdr %m16))))) (let* ((p (car (cdr (cdr %m16))))) (tac-bind (ws-cw p v) (lambda (%v21) (tac-return (list 'mAbsCond %v21)))))) (#true (ws-table e v (mm1-efn ws-cc))) (else (mm1-error "match: no arm matches" %m16)))))))))
					(ws-cw
						(lambda (p v)
							(mm1-lazy
								(if (mm1-not (ws-has p v)) (tac-return 'biidd) (let ((%m36 p)) (cond ((and (mm1-pair? %m36) (mm1-equal? (car %m36) 'wi) (mm1-pair? (cdr %m36)) (mm1-pair? (cdr (cdr %m36))) (mm1-null? (cdr (cdr (cdr %m36))))) (let* ((a (car (cdr %m36))) (b (car (cdr (cdr %m36))))) (tac-bind (ws-cw a v) (lambda (%v38) (tac-bind (ws-cw b v) (lambda (%v39) (tac-return (list 'imeqd %v38 %v39)))))))) ((and (mm1-pair? %m36) (mm1-equal? (car %m36) 'wn) (mm1-pair? (cdr %m36)) (mm1-null? (cdr (cdr %m36)))) (let* ((a (car (cdr %m36)))) (tac-bind (ws-cw a v) (lambda (%v40) (tac-return (list 'noteqd %v40)))))) ((and (mm1-pair? %m36) (mm1-equal? (car %m36) 'wa) (mm1-pair? (cdr %m36)) (mm1-pair? (cdr (cdr %m36))) (mm1-null? (cdr (cdr (cdr %m36))))) (let* ((a (car (cdr %m36))) (b (car (cdr (cdr %m36))))) (tac-bind (ws-cw a v) (lambda (%v41) (tac-bind (ws-cw b v) (lambda (%v42) (tac-return (list 'aneqd %v41 %v42)))))))) ((and (mm1-pair? %m36) (mm1-equal? (car %m36) 'or) (mm1-pair? (cdr %m36)) (mm1-pair? (cdr (cdr %m36))) (mm1-null? (cdr (cdr (cdr %m36))))) (let* ((a (car (cdr %m36))) (b (car (cdr (cdr %m36))))) (tac-bind (ws-cw a v) (lambda (%v43) (tac-bind (ws-cw b v) (lambda (%v44) (tac-return (list 'oreqd %v43 %v44)))))))) ((and (mm1-pair? %m36) (mm1-equal? (car %m36) 'wb) (mm1-pair? (cdr %m36)) (mm1-pair? (cdr (cdr %m36))) (mm1-null? (cdr (cdr (cdr %m36))))) (let* ((a (car (cdr %m36))) (b (car (cdr (cdr %m36))))) (tac-bind (ws-cw a v) (lambda (%v45) (tac-bind (ws-cw b v) (lambda (%v46) (tac-return (list 'bieqd %v45 %v46)))))))) ((and (mm1-pair? %m36) (mm1-equal? (car %m36) 'wal) (mm1-pair? (cdr %m36)) (mm1-pair? (cdr (cdr %m36))) (mm1-null? (cdr (cdr (cdr %m36))))) (let* ((a (car (cdr (cdr %m36))))) (tac-bind (ws-cw a v) (lambda (%v47) (tac-return (list 'aleqd %v47)))))) ((and (mm1-pair? %m36) (mm1-equal? (car %m36) 'wex) (mm1-pair? (cdr %m36)) (mm1-pair? (cdr (cdr %m36))) (mm1-null? (cdr (cdr (cdr %m36))))) (let* ((a (car (cdr (cdr %m36))))) (tac-bind (ws-cw a v) (lambda (%v48) (tac-return (list 'exeqd %v48)))))) ((and (mm1-pair? %m36) (mm1-equal? (car %m36) 'welc) (mm1-pair? (cdr %m36)) (mm1-pair? (cdr (cdr %m36))) (mm1-null? (cdr (cdr (cdr %m36))))) (let* ((a (car (cdr (cdr %m36))))) (tac-bind (ws-cc a v) (lambda (%v49) (tac-return (list 'Lsyl 'bCEval %v49)))))) ((and (mm1-pair? %m36) (mm1-equal? (car %m36) 'wceq) (mm1-pair? (cdr %m36)) (mm1-pair? (cdr (cdr %m36))) (mm1-null? (cdr (cdr (cdr %m36))))) (let* ((a (car (cdr %m36))) (b (car (cdr (cdr %m36))))) (tac-bind (ws-cc a v) (lambda (%v50) (tac-bind (ws-cc b v) (lambda (%v51) (tac-return (list 'Teqeqd %v50 %v51)))))))) (#true (ws-table p v (mm1-efn ws-cw))) (else (mm1-error "match: no arm matches" %m36)))))))))
				(values ws-table ws-cc ws-cw)))))
