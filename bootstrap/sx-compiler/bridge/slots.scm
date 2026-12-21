# Slot graphs (bridge shape (b)) of R3.1.3's backend: a lookup in an `ir_pair` chain of the slot octets is the
# old relation `(Q = 0 /\ E = A0) \/ (Q = 1 /\ E = A1) \/ ..`
(define-library (bootstrap sx-compiler bridge slots)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend amd64 block xiLib) xiSuc)
		(prefix (only (bootstrap sx-compiler bridge node) F) bootstrap/sx-compiler/bridge/node:)
		(prefix (only (bootstrap sx-compiler decode bridge) F) bootstrap/sx-compiler/decode/bridge:))
	(export F sxbs-slots)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/slots"))
		(import-unit F bootstrap/sx-compiler/bridge/node:F)
		(import-unit F bootstrap/sx-compiler/decode/bridge:F)
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		(define (iota0 n) (let loop ((k (- n 1)) (out '())) (if (< k 0) out (loop (- k 1) (cons k out)))))
		# `G -> NUM = ms (.. (ms mz))`, NUM the binary numeral of n
		(define (unary n)
			(if (= n 0) '(La1i mEqId) `(mEqTrd (La1i (ax_mp ,(xiSuc (- n 1)) Teqcom)) (Tsuceqd ,(unary (- n 1))))))
		# `pNat (ms (.. (ms mz)))`, m successors
		(define (unat m) (if (= m 0) 'pZeroNat `(ax_mp ,(unat (- m 1)) pSuccNat)))
		# `G -> ms^k A = ms^k B` from `G -> A = B`
		(define (tsuc k p) (if (= k 0) p `(Tsuceqd ,(tsuc (- k 1) p))))
		# disjunction trees: 1 a disjunct, (A B) `A \/ B`; (flat n) as `\/` nests n disjuncts
		(define (flat n) (if (= n 1) 1 (list (flat (- n 1)) 1)))
		(define (leaves t) (if (eqv? t 1) 1 (+ (leaves (car t)) (leaves (cadr t)))))
		# disjunct k of tree t from its proof
		(define (inj k t p)
			(cond ((eqv? t 1) p)
				((< k (leaves (car t))) `(Lsyl orl ,(inj k (car t) p)))
				(else `(Lsyl orr ,(inj (- k (leaves (car t))) (cadr t) p)))))
		# `G -> t -> C` from the proofs of `G -> Dk -> C`, in order
		(define (disj t ps)
			(if (eqv? t 1) (car ps)
				(let ((n (leaves (car t)))) `(eord ,(disj (car t) (take ps n)) ,(disj (cadr t) (drop ps n))))))
		(define (chain es) (if (null? es) "cz" (string-append "ir_pair (" (car es) ") (" (chain (cdr es)) ")")))
		# the statement of the slot lemma of elements es (strings) and the old relation rel
		(define (slots-stmt es rel)
			(string-append (string-concatenate (map (λ (e) (string-append "ir_isSet (" e ") -> ")) es))
				"(bk_nth (" (chain es) ") Q E <-> " rel ")"))
		# The proof of `ir_isSet A0 -> .. -> ir_isSet A(n-1) -> (bk_nth (ir_pair A0 (.. (ir_pair A(n-1) cz))) Q E <-> D)`,
		# D the disjunction of `Q = k /\ E = Ak` (k a numeral) nested as `tree` (n leaves; default left-nested), as an old
		# def unfolds
		(define (sxbs-slots n . tree)
			(define t (if (pair? tree) (car tree) (flat n)))
			(if (not (= (leaves t) n)) (error "sxbs-slots: the tree's leaves are not n:" n))
			# set k of the premises' context G, read from a context whose path to G is p
			(define (st k p) (Ll (append (if (= k 0) (rep 'anl (- n 1)) (cons 'anr (rep 'anl (- n 1 k)))) p '(Lid))))
			# the tail from k on is a set
			(define (rt k p) (if (= k n) '(La1i ir_czIsSet) `(sylc ir_pairIsSet ,(st k p) ,(rt (+ k 1) p))))
			# `G /\ (Q = k /\ E = Ak) -> bk_nth R0 Q E`: down the chain by sxb_nthS, sxb_nthZ at k
			(define (bwd k)
				(let loop ((j k) (pf `(mpbird (sylc sxb_nthZ ,(st k '(anl)) ,(rt (+ k 1) '(anl))) (Lsyl anr anr))))
					(if (= j 0)
						`(exp @ mpbird (Lsyl sxb_nthEqJ (mEqTrd (Lsyl anl anr) ,(unary k))) ,pf)
						(loop (- j 1)
							`(mpbird (sxn_syl3 sxb_nthS ,(st (- j 1) '(anl)) ,(rt j '(anl)) (La1i ,(unat (- k j)))) ,pf)))))
			(define (qd k hq jz) (if hq `(mEqTrd ,hq ,(tsuc k jz)) jz))
			(define (lift x) (and x `(Lsyl ,x anl)))
			(define (here k hq pj) `(iand (mEqTrd ,(qd k hq `(Lsyl anl ,pj)) (opsSym ,(unary k))) (Lsyl anr ,pj)))
			# level k, its context reaching G by p, `hq` proving `Q = ms^k J` (#f at k = 0, where J is Q), `hn`
			# proving `bk_nth Rk J E`
			(define (fwd k p hq hn)
				(if (= k (- n 1))
					(inj k t (here k hq `(mpbid (Lsyl sxb_slotLast ,(st k p)) ,hn)))
					(let ((kk (string->symbol (string-append "k" (number->string k 10)))))
						`(Lmpd (mpbid (sylc (!! sxb_slot ,kk) ,(st k p) ,(rt (+ k 1) p)) ,hn) @
							eord (exp ,(inj k t (here k (lift hq) 'anr)))
								(Lcom12 @ !! eex ,kk @ Lcom12 @ exp
									,(fwd (+ k 1) (append p '(anl)) (qd k (lift hq) '(Lsyl anl (Lsyl anr anr))) '(Lsyl anr (Lsyl anr anr))))))))
			(define (exps k x) (if (= k 0) x `(exp ,(exps (- k 1) x))))
			(exps (- n 1) `(ibid (exp ,(fwd 0 '(anl) #f 'anr)) ,(disj t (map bwd (iota0 n))))))
		(theorem F pub sxbs_ucode ((F X Z Q E class))
			(slots-stmt '("bk_eLd (p4c_ureg F) X" "p4c_uop F" "bk_eSt (p4c_ureg F) Z") "p4c_ucode F X Z Q E") (sxbs-slots 3))
		(define lt-es
			'("bk_eLd x_rcx X" "bk_eLd x_rax Y" "bk_eSub x_rax x_rcx" "bk_eShr bk_sh63" "bk_eMovR x_rcx x_rdx"
				"bk_eMovR x_rax x_rcx" "bk_eShr bk_sh63" "bk_eMovR x_rcx x_rax" "bk_eLd x_rcx X" "bk_eShr bk_sh63"
				"bk_eSub x_rax x_rcx" "bk_eJrcxz (Tb0 (Tb1 u4))" "bk_eMovR x_rax x_rdx" "bk_eSt x_rdx Z"))
		(theorem F pub sxbs_ltCode ((X Y Z Q E class)) (slots-stmt lt-es "bk_ltCode X Y Z Q E") (sxbs-slots 14))
		(define m-es
			'("bk_eLd x_rcx (p4c_xa L N Y)" "bk_eShr (bk_dk (p4_old D))" "bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))"
				"bk_eMovI x_rcx mz" "bk_eJmp" "bk_eLd x_rcx (p4c_xa L N Y)" "bk_eLd x_rdx (p4c_xa L N X)"))
		(theorem F pub sxbs_mcode ((L D N X Y Q E class)) (slots-stmt m-es "p4c_mcode L D N X Y Q E") (sxbs-slots 7))
		(define g-es
			'("bk_eLd x_rcx Y" "bk_eShr bk_sh63" "bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))" "bk_eMovI x_rcx mz" "bk_eJmp"
				"bk_eLd x_rcx Y" "bk_eMovI x_rax Z" "bk_eSub x_rax x_rcx" "bk_eShr bk_sh63" "bk_eMovI x_rax u1"
				"bk_eSub x_rax x_rcx" "bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))" "bk_eMovI x_rcx mz" "bk_eJmp" "bk_eLd x_rdx X"
				"bk_eLd x_rcx Y"))
		(theorem F pub sxbs_gcode ((X Y Z Q E class)) (slots-stmt g-es "p4c_gcode X Y Z Q E")
			(sxbs-slots 16 (list (list (flat 5) (flat 6)) (flat 5))))))
