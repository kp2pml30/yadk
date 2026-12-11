# Transpiled once from R2.2-zf.3/core/cong.mm1 at b4bcc39179ce; this is the source
(define-library (R2.2-zf.3 core cong)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.2-zf.1b core list) F) R2.2-zf.1b/core/list:)
		# the base rules, R2.2-zf.1b's; a rule this tree adds is a theorem ws_cong_HEAD (ws-cong-find)
		(only (R2.2-zf.1b core cong) ws-cong-table))
	(export F ws-cong-idx ws-cong-concl ws-cong-find ws-any ws-any%m ws-has ws-look ws-subst ws-unfold ws-mpd ws-chain ws-other ws-table ws-cc ws-cw)
	(begin
		(define F (unit "R2.2-zf.3/core/cong"))
		(import-unit F R2.2-zf.1b/core/list:F)
		(theorem F ws_consEq2 ((X S Y T class)) #"X = Y -> S = T -> seq_cons X S = seq_cons Y T"
			'(exp @ mEqTrd (Lsyl seq_consCongX anl) (Lsyl seq_consCong anr)))
		(define (ws-cong-idx a b i)
			(if (null? a) '()
				(if (equal? (car a) (car b)) (ws-cong-idx (cdr a) (cdr b) (+ i 1))
					(cons i (ws-cong-idx (cdr a) (cdr b) (+ i 1))))))
		(define (ws-cong-concl e)
			(let ((%m0 e))
				(cond
					((and (pair? %m0) (equal? (car %m0) 'wi) (pair? (cdr %m0)) (pair? (cdr (cdr %m0)))
							(null? (cdr (cdr (cdr %m0)))))
						(let* ((b (car (cdr (cdr %m0))))) (ws-cong-concl b))) (#true e)
					(else (error "match: no arm matches" %m0)))))
		(define (ws-cong-find h)
			(mm1-lazy
				(let ((%m4 (get ws-cong-table h #false)))
					(cond
						((and (pair? %m4) (pair? (cdr %m4)) (null? (cdr (cdr %m4))))
							(let* ((lem (car %m4)) (is (car (cdr %m4)))) (tac-return (list lem is))))
						(#true
							(let* ((n (string->symbol (string-append "ws_cong_" (mm1-string h))))) (tac-bind (mm1-get-decl n) (lambda (%m5) (cond ((and (pair? %m5) (equal? (car %m5) 'theorem) (pair? (cdr %m5)) (pair? (cdr (cdr %m5))) (pair? (cdr (cdr (cdr %m5)))) (pair? (cdr (cdr (cdr (cdr %m5))))) (pair? (cdr (cdr (cdr (cdr (cdr %m5)))))) (pair? (cdr (cdr (cdr (cdr (cdr (cdr %m5))))))) (null? (cdr (cdr (cdr (cdr (cdr (cdr (cdr %m5))))))))) (let* ((ret (car (cdr (cdr (cdr (cdr %m5))))))) (tac-return (let ((%m6 (ws-cong-concl ret))) (cond ((and (pair? %m6) (pair? (cdr %m6)) (pair? (cdr (cdr %m6))) (null? (cdr (cdr (cdr %m6))))) (let* ((a (car (cdr %m6))) (b (car (cdr (cdr %m6))))) (list n (ws-cong-idx (cdr a) (cdr b) 0)))) (else (error "match: no arm matches" %m6))))))) (#true (tac-return #false)) (else (mm1-error "match: no arm matches" %m5)))))))
						(else (mm1-error "match: no arm matches" %m4))))))
		(define (ws-any f l) (if (null? l) #false (if (f (car l)) #true (ws-any f (cdr l)))))
		(define (ws-any%m f l)
			(mm1-lazy
				(if (null? l) (tac-return #false)
					(tac-bind (mm1-call f (car l))
						(lambda (%v8) (if %v8 (tac-return #true) (ws-any%m f (cdr l))))))))
		(define (ws-has e v)
			(if (mm1-atom? e) (equal? e v) (if (pair? e) (ws-any (lambda (x) (ws-has x v)) (cdr e)) #false)))
		(define (ws-look a ns as)
			(if (null? ns) a (if (equal? a (car ns)) (car as) (ws-look a (cdr ns) (cdr as)))))
		(define (ws-subst t ns as)
			(if (mm1-atom? t) (ws-look t ns as)
				(if (pair? t) (cons (car t) (map (lambda (x) (ws-subst x ns as)) (cdr t))) t)))
		(define (ws-unfold e)
			(mm1-lazy
				(tac-bind (mm1-get-decl (car e))
					(lambda (%m9)
						(cond
							((and (pair? %m9) (equal? (car %m9) 'def) (pair? (cdr %m9)) (pair? (cdr (cdr %m9))) (pair? (cdr (cdr (cdr %m9)))) (pair? (cdr (cdr (cdr (cdr %m9))))) (pair? (cdr (cdr (cdr (cdr (cdr %m9)))))) (pair? (cdr (cdr (cdr (cdr (cdr (cdr %m9))))))) (null? (cdr (cdr (cdr (cdr (cdr (cdr (cdr %m9)))))))))
								(let* ((bis (car (cdr (cdr %m9)))) (val (car (cdr (cdr (cdr (cdr (cdr (cdr %m9))))))))) (tac-return (ws-subst val (map car bis) (cdr e)))))
							(#true (mm1-error (string-append "ws-cong: no rule for " (mm1-string (car e)))))
							(else (mm1-error "match: no arm matches" %m9)))))))
		(define (ws-mpd acc ps) (if (null? ps) acc (ws-mpd (list 'Lmpd (car ps) acc) (cdr ps))))
		(define (ws-chain lem ps) (ws-mpd (list 'Lsyl lem (car ps)) (cdr ps)))
		(define (ws-other as v is i)
			(if (null? as) #false
				(if (and (ws-has (car as) v) (not (ws-any (lambda (j) (= i j)) is))) #true
					(ws-other (cdr as) v is (+ i 1)))))
		(define-values (ws-table ws-cc ws-cw)
			(letrec
				((ws-table
						(lambda (e v f)
							(mm1-lazy
								(tac-bind (ws-cong-find (car e)) (lambda (%m14) (cond ((and (pair? %m14) (pair? (cdr %m14)) (null? (cdr (cdr %m14)))) (let* ((lem (car %m14)) (is (car (cdr %m14)))) (if (ws-other (cdr e) v is 0) (tac-bind (ws-unfold e) (lambda (%v16) (mm1-call f %v16 v))) (tac-bind (mm1-map (mm1-efn (lambda (i) (mm1-lazy (ws-cc (mm1-nth i (cdr e)) v)))) is) (lambda (%v17) (tac-return (ws-chain lem %v17))))))) (#true (tac-bind (ws-unfold e) (lambda (%v18) (mm1-call f %v18 v)))) (else (mm1-error "match: no arm matches" %m14))))))))
					(ws-cc
						(lambda (e v)
							(mm1-lazy
								(if (not (ws-has e v)) (tac-return '(La1i mEqId)) (if (equal? e v) (tac-return 'Lid) (let ((%m23 e)) (cond ((and (pair? %m23) (equal? (car %m23) 'ws_if) (pair? (cdr %m23)) (pair? (cdr (cdr %m23))) (pair? (cdr (cdr (cdr %m23)))) (null? (cdr (cdr (cdr (cdr %m23)))))) (let* ((p (car (cdr %m23))) (a (car (cdr (cdr %m23)))) (b (car (cdr (cdr (cdr %m23)))))) (tac-bind (ws-cw p v) (lambda (%v25) (tac-bind (ws-cc a v) (lambda (%v26) (tac-bind (ws-cc b v) (lambda (%v27) (tac-return (list 'ws_ifEqd %v25 %v26 %v27)))))))))) ((and (pair? %m23) (equal? (car %m23) 'cab) (pair? (cdr %m23)) (pair? (cdr (cdr %m23))) (null? (cdr (cdr (cdr %m23))))) (let* ((p (car (cdr (cdr %m23))))) (tac-bind (ws-cw p v) (lambda (%v28) (tac-return (list 'mAbsCond %v28)))))) (#true (ws-table e v (mm1-efn ws-cc))) (else (mm1-error "match: no arm matches" %m23)))))))))
					(ws-cw
						(lambda (p v)
							(mm1-lazy
								(if (not (ws-has p v)) (tac-return 'biidd) (let ((%m43 p)) (cond ((and (pair? %m43) (equal? (car %m43) 'wi) (pair? (cdr %m43)) (pair? (cdr (cdr %m43))) (null? (cdr (cdr (cdr %m43))))) (let* ((a (car (cdr %m43))) (b (car (cdr (cdr %m43))))) (tac-bind (ws-cw a v) (lambda (%v45) (tac-bind (ws-cw b v) (lambda (%v46) (tac-return (list 'imeqd %v45 %v46)))))))) ((and (pair? %m43) (equal? (car %m43) 'wn) (pair? (cdr %m43)) (null? (cdr (cdr %m43)))) (let* ((a (car (cdr %m43)))) (tac-bind (ws-cw a v) (lambda (%v47) (tac-return (list 'noteqd %v47)))))) ((and (pair? %m43) (equal? (car %m43) 'wa) (pair? (cdr %m43)) (pair? (cdr (cdr %m43))) (null? (cdr (cdr (cdr %m43))))) (let* ((a (car (cdr %m43))) (b (car (cdr (cdr %m43))))) (tac-bind (ws-cw a v) (lambda (%v48) (tac-bind (ws-cw b v) (lambda (%v49) (tac-return (list 'aneqd %v48 %v49)))))))) ((and (pair? %m43) (equal? (car %m43) 'or) (pair? (cdr %m43)) (pair? (cdr (cdr %m43))) (null? (cdr (cdr (cdr %m43))))) (let* ((a (car (cdr %m43))) (b (car (cdr (cdr %m43))))) (tac-bind (ws-cw a v) (lambda (%v50) (tac-bind (ws-cw b v) (lambda (%v51) (tac-return (list 'oreqd %v50 %v51)))))))) ((and (pair? %m43) (equal? (car %m43) 'wb) (pair? (cdr %m43)) (pair? (cdr (cdr %m43))) (null? (cdr (cdr (cdr %m43))))) (let* ((a (car (cdr %m43))) (b (car (cdr (cdr %m43))))) (tac-bind (ws-cw a v) (lambda (%v52) (tac-bind (ws-cw b v) (lambda (%v53) (tac-return (list 'bieqd %v52 %v53)))))))) ((and (pair? %m43) (equal? (car %m43) 'wal) (pair? (cdr %m43)) (pair? (cdr (cdr %m43))) (null? (cdr (cdr (cdr %m43))))) (let* ((a (car (cdr (cdr %m43))))) (tac-bind (ws-cw a v) (lambda (%v54) (tac-return (list 'aleqd %v54)))))) ((and (pair? %m43) (equal? (car %m43) 'wex) (pair? (cdr %m43)) (pair? (cdr (cdr %m43))) (null? (cdr (cdr (cdr %m43))))) (let* ((a (car (cdr (cdr %m43))))) (tac-bind (ws-cw a v) (lambda (%v55) (tac-return (list 'exeqd %v55)))))) ((and (pair? %m43) (equal? (car %m43) 'welc) (pair? (cdr %m43)) (pair? (cdr (cdr %m43))) (null? (cdr (cdr (cdr %m43))))) (let* ((a (car (cdr (cdr %m43))))) (tac-bind (ws-cc a v) (lambda (%v56) (tac-return (list 'Lsyl 'bCEval %v56)))))) ((and (pair? %m43) (equal? (car %m43) 'wceq) (pair? (cdr %m43)) (pair? (cdr (cdr %m43))) (null? (cdr (cdr (cdr %m43))))) (let* ((a (car (cdr %m43))) (b (car (cdr (cdr %m43))))) (tac-bind (ws-cc a v) (lambda (%v57) (tac-bind (ws-cc b v) (lambda (%v58) (tac-return (list 'Teqeqd %v57 %v58)))))))) (#true (ws-table p v (mm1-efn ws-cw))) (else (mm1-error "match: no arm matches" %m43)))))))))
				(values ws-table ws-cc ws-cw)))))
