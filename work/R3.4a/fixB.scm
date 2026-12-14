# Transpiled once from R3.4a/fixB.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a fixB)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a fixZ) F) R3.4a/fixZ:)
		(prefix (only (R3.4a dataD) F) R3.4a/dataD:)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-unfold)
		(only (R3.2.3 a64 sem) bkM-add bkM-mul bkM-nat bkM-suc)
		(only (R3.2.3 x xsLib) xs-len xs-list xs-no)
		(only (R3.4a dataD) r34d-by)
		(only (R3.4a tmplGen) tm-is))
	(export F r34f-name r34f-formals r34f-shape r34f-vec r34f-leaf r34f-sum r34f-tail r34f-spine)
	(begin
		(define F (unit "R3.4a/fixB"))
		(import-unit F R3.4a/fixZ:F)
		(import-unit F R3.4a/dataD:F)
		# Read the template nodes and sum their slot proofs, first along each group then along the spine
		(define (r34f-name tag kind i j)
			(string->symbol (string-append "tm" tag "_" kind (mm1-string i) "_" (mm1-string j))))
		(define (r34f-formals f)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-get-decl f)
						(lambda (%m2)
							(cond
								((and (mm1-pair? %m2) (mm1-pair? (cdr %m2)) (mm1-pair? (cdr (cdr %m2)))) (let* ((bs (car (cdr (cdr %m2))))) (tac-return bs)))
								(else (mm1-error "match: no arm matches" %m2)))))
					(lambda (%v4) (tac-return (map car %v4))))))
		(define (r34f-shape tag i j)
			(mm1-lazy
				(let ((f (r34f-name tag "n" i j)))
					(tac-bind (r34f-formals f) (lambda (%v6) (sem-unfold f %v6))))))
		(define (r34f-vec e) (if (mm1-equal? (car e) 'cz) '() (cons (nth 1 e) (r34f-vec (nth 2 e)))))
		(define (r34f-leaf shape d)
			(mm1-lazy
				(let ((%m52 shape))
					(cond
						((and (mm1-pair? %m52) (mm1-equal? (car %m52) 'ir_op) (mm1-pair? (cdr %m52))
								(mm1-pair? (cdr (cdr %m52))) (mm1-pair? (cdr (cdr (cdr %m52))))
								(mm1-null? (cdr (cdr (cdr (cdr %m52))))))
							(let*
								((f (car (cdr %m52))) (a (car (cdr (cdr %m52)))) (k (car (cdr (cdr (cdr %m52))))))
								(let ((%m53 f)) (cond ((and (mm1-pair? %m53) (mm1-equal? (car %m53) 'ir_fConst64) (mm1-pair? (cdr %m53)) (mm1-null? (cdr (cdr %m53)))) (let* ((x (car (cdr %m53)))) (tac-bind (tac-bind (tm-is x) (lambda (%v55) (tac-bind (tm-is k) (lambda (%v56) (tac-return (list 'r34f_sz64 %v55 %v56 d)))))) (lambda (%v57) (tac-return (list 2 %v57)))))) ((and (mm1-pair? %m53) (mm1-equal? (car %m53) 'ir_fConst1) (mm1-pair? (cdr %m53)) (mm1-null? (cdr (cdr %m53)))) (let* ((x (car (cdr %m53)))) (tac-bind (tac-bind (tm-is x) (lambda (%v58) (tac-bind (tm-is k) (lambda (%v59) (tac-return (list 'r34f_sz1 %v58 %v59 d)))))) (lambda (%v60) (tac-return (list 2 %v60)))))) ((and (mm1-pair? %m53) (mm1-equal? (car %m53) 'ir_fAddr) (mm1-pair? (cdr %m53)) (mm1-pair? (cdr (cdr %m53))) (mm1-null? (cdr (cdr (cdr %m53))))) (let* ((v (car (cdr %m53))) (s (car (cdr (cdr %m53))))) (tac-bind (tac-bind (tm-is v) (lambda (%v61) (tac-bind (tm-is s) (lambda (%v62) (tac-bind (tm-is k) (lambda (%v63) (tac-return (list 'r34f_szAd %v61 %v62 %v63 d)))))))) (lambda (%v64) (tac-return (list 2 %v64)))))) ((and (mm1-pair? %m53) (mm1-equal? (car %m53) 'ir_fTable) (mm1-pair? (cdr %m53)) (mm1-pair? (cdr (cdr %m53))) (mm1-null? (cdr (cdr (cdr %m53))))) (let* ((h (car (cdr %m53))) (e (car (cdr (cdr %m53))))) (tac-bind (tac-bind (tm-is h) (lambda (%v65) (tac-bind (tm-is e) (lambda (%v66) (tac-bind (tm-is k) (lambda (%v67) (tac-return (list 'r34f_szTb %v65 %v66 %v67 d)))))))) (lambda (%v68) (tac-return (list 2 %v68)))))) ((and (mm1-pair? %m53) (mm1-equal? (car %m53) 'ir_fGet) (mm1-pair? (cdr %m53)) (mm1-null? (cdr (cdr %m53)))) (let* ((e (car (cdr %m53)))) (tac-bind (tac-bind (tm-is e) (lambda (%v69) (tac-bind (tm-is a) (lambda (%v70) (tac-bind (tm-is k) (lambda (%v71) (tac-return (list 'r34f_szGet %v69 %v70 %v71 d)))))))) (lambda (%v72) (tac-return (list 9 %v72)))))) ((and (mm1-pair? %m53) (mm1-equal? (car %m53) 'ir_fEq64) (mm1-null? (cdr %m53))) (tac-bind (tac-bind (tm-is a) (lambda (%v73) (tac-bind (tm-is k) (lambda (%v74) (tac-return (list 'r34f_szEq %v73 %v74 d)))))) (lambda (%v75) (tac-return (list 7 %v75))))) ((and (mm1-pair? %m53) (mm1-equal? (car %m53) 'ir_fLtU64) (mm1-null? (cdr %m53))) (tac-bind (tac-bind (tm-is a) (lambda (%v76) (tac-bind (tm-is k) (lambda (%v77) (tac-return (list 'r34f_szLt %v76 %v77 d)))))) (lambda (%v78) (tac-return (list 14 %v78))))) (#true (tac-bind (tac-bind (tm-is f) (lambda (%v79) (tac-bind (tm-is a) (lambda (%v80) (tac-bind (tm-is k) (lambda (%v81) (tac-return (list 'r34f_szAS %v79 %v80 %v81 (if (mm1-equal? (car f) 'ir_fAdd64) '(orl mEqId) '(orr mEqId)) d)))))))) (lambda (%v82) (tac-return (list 4 %v82))))) (else (mm1-error "match: no arm matches" %m53))))))
						((and (mm1-pair? %m52) (mm1-equal? (car %m52) 'ir_eff) (mm1-pair? (cdr %m52))
								(mm1-pair? (cdr (cdr %m52))) (mm1-pair? (cdr (cdr (cdr %m52))))
								(mm1-null? (cdr (cdr (cdr (cdr %m52))))))
							(let*
								((f (car (cdr %m52))) (a (car (cdr (cdr %m52)))) (k (car (cdr (cdr (cdr %m52))))))
								(tac-bind (tac-bind (tm-is f) (lambda (%v83) (tac-bind (tm-is a) (lambda (%v84) (tac-bind (tm-is k) (lambda (%v85) (tac-return (list 'r34f_szSet %v83 %v84 %v85 d)))))))) (lambda (%v86) (tac-return (list 9 %v86))))))
						((and (mm1-pair? %m52) (mm1-equal? (car %m52) 'ir_exit) (mm1-pair? (cdr %m52))
								(mm1-null? (cdr (cdr %m52))))
							(let* ((x (car (cdr %m52))))
								(tac-bind (tac-bind (tm-is x) (lambda (%v87) (tac-return (list 'r34f_szExit %v87 d)))) (lambda (%v88) (tac-return (list 3 %v88))))))
						((and (mm1-pair? %m52) (mm1-equal? (car %m52) 'ir_br) (mm1-pair? (cdr %m52))
								(mm1-pair? (cdr (cdr %m52))) (mm1-pair? (cdr (cdr (cdr %m52))))
								(mm1-null? (cdr (cdr (cdr (cdr %m52))))))
							(let*
								((x (car (cdr %m52))) (b (car (cdr (cdr %m52)))) (c (car (cdr (cdr (cdr %m52))))))
								(tac-bind (tac-bind (tm-is x) (lambda (%v89) (tac-bind (tm-is b) (lambda (%v90) (tac-bind (tm-is c) (lambda (%v91) (tac-return (list 'r34f_szBr %v89 %v90 %v91 d)))))))) (lambda (%v92) (tac-return (list 6 %v92))))))
						((and (mm1-pair? %m52) (mm1-equal? (car %m52) 'ir_jmp) (mm1-pair? (cdr %m52))
								(mm1-pair? (cdr (cdr %m52))) (mm1-null? (cdr (cdr (cdr %m52)))))
							(let* ((x (car (cdr %m52))) (a (car (cdr (cdr %m52)))))
								(let ((v (r34f-vec a))) (let ((n (xs-len v))) (tac-bind (tac-bind (tac-bind (tm-is x) (lambda (%v94) (tac-bind (tm-is a) (lambda (%v95) (tac-bind (tac-bind (xs-list xs-no v) (lambda (%v93) (tac-return (list 'xi_listLen %v93)))) (lambda (%v96) (tac-return (list 'r34f_szJmp %v94 %v95 %v96 d)))))))) (lambda (%v97) (tac-return (list 'Teqtr %v97 (list 'Teqtr (list 'Taddeq1 (bkM-mul 4 n)) (bkM-add (* 4 n) 2)))))) (lambda (%v98) (tac-return (list (+ (* 4 n) 2) %v98))))))))
						(else (mm1-error "match: no arm matches" %m52))))))
		(define (r34f-sum i kind prev term%) (define s (car prev)) (define n (car term%))
			(list (+ s n)
				(list 'xi_sumS (bkM-nat i) (bkM-suc i) (nth 1 prev)
					(list kind (bkM-nat i) (bkM-nat n) (nth 1 term%)) (bkM-add s n))))
		(define (r34f-tail tag hs i j acc)
			(mm1-lazy
				(tac-bind (r34f-shape tag i j)
					(lambda (e)
						(let ((d (cons (r34f-name tag "d" i j) hs)))
							(tac-bind
								(tac-bind (r34f-leaf e d) (lambda (%v100) (tac-return (r34f-sum j 'xi_gSz acc %v100))))
								(lambda (r) (if (or (mm1-equal? (car e) 'ir_exit) (mm1-equal? (car e) 'ir_jmp)) (tac-return r) (r34f-tail tag hs i (+ j 1) r)))))))))
		(define (r34f-spine tag hs i acc)
			(mm1-lazy
				(tac-bind (r34f-shape tag i 0)
					(lambda (e)
						(let ((d (cons (r34f-name tag "d" i 0) hs)))
							(let ((zero '(0 xi_sumZero)))
								(tac-bind (tac-bind (r34f-leaf e d) (lambda (%v107) (tac-return (r34f-sum 0 'xi_gSz zero %v107)))) (lambda (root) (let ((br (mm1-equal? (car e) 'ir_br))) (tac-bind (if (mm1-truthy br) (r34f-tail tag hs i 1 root) (tac-return root)) (lambda (r) (tac-bind (if (mm1-truthy br) (tac-return (cons (string->symbol (string-append "tm" tag "_glen" (mm1-string i))) hs)) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-map (mm1-efn tm-is) (cdr e)) (lambda (%v109) (tac-return (cons (let ((%m107 (car e))) (cond ((mm1-equal? %m107 'ir_op) 'xi_nBrO) ((mm1-equal? %m107 'ir_eff) 'xi_nBrE) ((mm1-equal? %m107 'ir_jmp) 'xi_nBrJ) ((mm1-equal? %m107 'ir_exit) 'xi_nBrX) (else (error "match: no arm matches" %m107)))) %v109)))) (lambda (%v110) (tac-return (list 'mt (list 'bi1i (list 'xi_k_bk_isBr_0 d)) %v110)))) (lambda (%v111) (tac-return (list 'iani %v111 'mEqId)))) (lambda (%v112) (tac-return (list 'orl %v112))))) (lambda (gl) (let ((grp (list (car r) (list 'Teqtr (list 'xi_k_bk_ns_3 (list 'xi_glUniq gl)) (nth 1 r))))) (let ((s (r34f-sum i 'xi_gGsz acc grp))) (if (or (mm1-equal? (car e) 'ir_exit) (mm1-equal? (car e) 'ir_jmp)) (tac-return (list 'Teqtr (list 'xi_k_bk_gs_2 (list 'Teqtr (list 'Tsuceq (cons (string->symbol (string-append "tm" tag "_nsp")) hs)) (bkM-suc i))) (nth 1 s))) (r34f-spine tag hs (+ i 1) s)))))))))))))))))
		(theorem F r34f_bszTrap
			((L J V class) (sV #"ir_isSet V") (ha #"bk_at L J = ir_block V fe_S0 fe_tTrap"))
			#"bk_bsz L J = Tb1 u2"
			(mm1-proof
				(tac-bind (r34f-spine "Trap" '(sV ha) 0 '(0 xi_sumZero)) (lambda (%v113) (r34d-by %v113)))))
		(theorem F r34f_bszRet ((L J V class) (sV #"ir_isSet V") (ha #"bk_at L J = ir_block V fe_S0 fe_tRet"))
			#"bk_bsz L J = Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u1)))))"
			(mm1-proof
				(tac-bind (r34f-spine "Ret" '(sV ha) 0 '(0 xi_sumZero)) (lambda (%v114) (r34d-by %v114)))))
		(theorem F r34f_bszEnd ((L J V class) (sV #"ir_isSet V") (ha #"bk_at L J = ir_block V fe_S0 fe_tEnd"))
			#"bk_bsz L J = Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))"
			(mm1-proof
				(tac-bind (r34f-spine "End" '(sV ha) 0 '(0 xi_sumZero)) (lambda (%v115) (r34d-by %v115)))))
		(theorem F r34f_bszCall
			((L J V Np Nl Nr Cc Bd R class) (sV #"ir_isSet V") (sNp #"ir_isSet Np") (sNl #"ir_isSet Nl")
				(sNr #"ir_isSet Nr") (sCc #"ir_isSet Cc") (sBd #"ir_isSet Bd") (sR #"ir_isSet R")
				(ha #"bk_at L J = ir_block V fe_S0 (fe_tCall Np Nl Nr Cc Bd R)"))
			#"bk_bsz L J = Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 u1))))))"
			(mm1-proof
				(tac-bind (r34f-spine "Call" '(sV sNp sNl sNr sCc sBd sR ha) 0 '(0 xi_sumZero))
					(lambda (%v116) (r34d-by %v116)))))
		(theorem F r34f_bszZf ((L J V class) (sV #"ir_isSet V") (ha #"bk_at L J = ir_block V fe_sZf fe_tZf"))
			#"bk_bsz L J = Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 u1)))))"
			(mm1-proof
				(tac-bind (r34f-spine "Zf" '(sV ha) 0 '(0 xi_sumZero)) (lambda (%v117) (r34d-by %v117)))))
		(theorem F r34f_bszCp ((L J V class) (sV #"ir_isSet V") (ha #"bk_at L J = ir_block V fe_sCp fe_tCp"))
			#"bk_bsz L J = Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))"
			(mm1-proof
				(tac-bind (r34f-spine "Cp" '(sV ha) 0 '(0 xi_sumZero)) (lambda (%v118) (r34d-by %v118)))))
		(theorem F r34f_bszHRet
			((L J V class) (sV #"ir_isSet V") (ha #"bk_at L J = ir_block V fe_S0 fe_tHRet"))
			#"bk_bsz L J = Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))"
			(mm1-proof
				(tac-bind (r34f-spine "HRet" '(sV ha) 0 '(0 xi_sumZero)) (lambda (%v119) (r34d-by %v119)))))))
