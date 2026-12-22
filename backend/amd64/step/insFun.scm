# `p4c_ins` fixes the slot: it is a legacy or a byte encoding, and the same one for the same phase
(define-library (backend amd64 step insFun)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step bkLcong) F) backend/amd64/step/bkLcong:)
		(prefix (only (backend amd64 block table) F) backend/amd64/block/table:)
		(only (model yair irSem) sem-app sem-unfold sem-unfold-from)
		(prefix (only (backend amd64 step bkLcong) bkLc-tab) bkLcong:)
		(only (backend amd64 block bkLcong) bkLc-c bkLc-cong bkLc-lemma)
		(only (backend amd64 block table) bkL-encOk bkL-mem bkL-other bkL-check bkL-lift3 bkL-bvs))
	(export F bkLc-tab)
	(begin
		(define F (unit "backend/amd64/step/insFun"))
		(import-unit F backend/amd64/step/bkLcong:F)
		(import-unit F backend/amd64/block/table:F)
		(theorem F p4cL_hlenCong ((D Xc Yc class)) #"Xc = Yc -> p4_hlen D Xc = p4_hlen D Yc"
			(mm1-proof (mm1-with-dummies () (bkLc-cong bkLcong:bkLc-tab 'p4_hlen 1))))
		(theorem F p4cL_hixCong ((D Xc Yc class)) #"Xc = Yc -> p4c_hix D Xc = p4c_hix D Yc"
			(with-dummies (aux1) '(Lsyl wrCode_theCong @ mAbsCond @ aneq2d @ aneq2d Teqeq2)))
		(theorem F p4cL_handleCong ((D Xc Yc class)) #"Xc = Yc -> p4_handle D Xc = p4_handle D Yc"
			(mm1-proof (mm1-with-dummies () (bkLc-cong bkLcong:bkLc-tab 'p4_handle 1))))
		(define bkLc-tab
			(pipe bkLcong:bkLc-tab
				(bkLc-lemma 'pMul 'Tmuleq1 'Tmuleq2)
				(bkLc-lemma 'pAdd 'Taddeq1 'Taddeq2)
				(bkLc-lemma 'p4_hlen mm1-undef 'p4cL_hlenCong)
				(bkLc-lemma 'p4c_hix mm1-undef 'p4cL_hixCong)))
		(theorem F p4cL_haCong ((L D Xc Yc class)) #"Xc = Yc -> p4c_ha L D Xc = p4c_ha L D Yc"
			(mm1-proof (mm1-with-dummies () (bkLc-cong bkLc-tab 'p4c_ha 2))))
		(theorem F p4cL_uregCong ((Xc Yc class)) #"Xc = Yc -> p4c_ureg Xc = p4c_ureg Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4c_ureg 0))))
		(theorem F p4cL_uopCong ((Xc Yc class)) #"Xc = Yc -> p4c_uop Xc = p4c_uop Yc"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (bkLc-cong bkLc-tab 'p4c_uop 0))))
		(theorem F p4cL_wideCong ((Xc Yc class)) #"Xc = Yc -> (p4c_wide Xc <-> p4c_wide Yc)" '(oreqd Teqeq1 Teqeq1))
		(theorem F p4cL_limF ((Z Xc Yc class)) #"Xc = Yc -> p4c_lim Xc Z = p4c_lim Yc Z"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4c_lim 0))))
		(define bkLc-tab (bkLc-lemma bkLc-tab 'p4_lim64 'p4_lim64Cong))
		(theorem F p4cL_limZ ((F Xc Yc class)) #"Xc = Yc -> p4c_lim F Xc = p4c_lim F Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4c_lim 1))))
		(theorem F p4cL_stTyCong ((Xc Yc class)) #"Xc = Yc -> p4c_stTy Xc = p4c_stTy Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4c_stTy 0))))
		(theorem F p4cL_ldOpCong ((Xc Yc class)) #"Xc = Yc -> p4c_ldOp Xc = p4c_ldOp Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4c_ldOp 0))))
		(theorem F p4cL_stOpCong ((Xc Yc class)) #"Xc = Yc -> p4c_stOp Xc = p4c_stOp Yc"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4c_stOp 0))))
		(define bkLc-tab
			(pipe bkLc-tab
				(bkLc-lemma 'p4c_ha mm1-undef mm1-undef 'p4cL_haCong)
				(bkLc-lemma 'p4c_ureg 'p4cL_uregCong)
				(bkLc-lemma 'p4c_uop 'p4cL_uopCong)
				(bkLc-lemma 'p4c_lim 'p4cL_limF 'p4cL_limZ)
				(bkLc-lemma 'p4c_ldOp 'p4cL_ldOpCong)
				(bkLc-lemma 'p4c_stOp 'p4cL_stOpCong)))
		# Every encoding is a byte sequence of a slot's length
		(theorem F p4cL_uopOk ((X class)) #"bkL_ok (p4c_uop X)"
			'(ax_mp tru @ casesd
				(exp @ mpbird (Lsyl bkL_okCong (Lsyl wr_iteT anr)) (La1i bkL_okE4))
				(exp @ mpbird (Lsyl bkL_okCong (Lsyl wr_iteF anr))
					(casesd (exp @ mpbird (Lsyl bkL_okCong (Lsyl wr_iteT anr)) (La1i bkL_okE4))
						(exp @ mpbird (Lsyl bkL_okCong (Lsyl wr_iteF anr)) (La1i bkL_okE3))))))
		(theorem F p4cL_iteOk ((p wff) (A B class) (hA #"bkL_ok A") (hB #"bkL_ok B")) #"bkL_ok (wr_ite p A B)"
			'(ax_mp tru @ casesd (exp @ mpbird (Lsyl bkL_okCong (Lsyl wr_iteT anr)) (La1i hA))
				(exp @ mpbird (Lsyl bkL_okCong (Lsyl wr_iteF anr)) (La1i hB))))
		(define (enc-ok x)
			(define new
				(assq (car x) '((p4c_ldOp . (p4cL_iteOk bkL_okE4 bkL_okE4)) (p4c_stOp . (p4cL_iteOk bkL_okE4 bkL_okE3)) (p4_eZx8 . bkL_okE3) (p4_eShl32 . bkL_okE4) (p4c_uop . p4cL_uopOk))))
			(if new (cdr new) (bkL-encOk x)))
		(define codes '(p4c_ins0 p4c_ins1 p4c_mcode p4c_jcode bk_ltCode p4c_ucode p4c_gcode))
		# `(slot-ok e)` proves `e -> bkL_ok E` for a formula whose disjuncts each fix `E` to an encoding, else `#false`
		(define (slot-ok e)
			(mm1-lazy
				(case (and (pair? e) (car e))
					((or)
						(tac-bind (slot-ok (cadr e))
							(lambda (a) (tac-bind (slot-ok (caddr e)) (lambda (b) (tac-return (and a b `(eori ,a ,b))))))))
					((wex) (tac-bind (slot-ok (caddr e)) (lambda (a) (tac-return (and a `(eex ,a))))))
					((wa)
						(tac-bind (slot-ok (caddr e))
							(lambda (b)
								(if b (tac-return `(Lsyl ,b anr))
									(tac-bind (slot-ok (cadr e)) (lambda (a) (tac-return (and a `(Lsyl ,a anl)))))))))
					((wceq)
						(let ((ok (and (equal? (cadr e) 'E) (enc-ok (caddr e)))))
							(tac-return (and ok `(mpbird (Lsyl bkL_okCong Lid) (La1i ,ok))))))
					(else
						(if (and (pair? e) (memq (car e) codes)) (tac-bind (sem-unfold (car e) (cdr e)) slot-ok)
							(tac-return #false))))))
		(theorem F p4cL_insOk ((L D J M T Q E class)) #"p4c_ins L D J M T Q E -> bkL_ok E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22) (tac-bind (sem-unfold 'p4c_ins '(L D J M T Q E)) slot-ok))))
		(theorem F p4cL_insSet ((L D J M T Q E class) (bound e set)) #"p4c_ins L D J M T Q E -> E. e e = E"
			'(Lsyl bkL_mat p4cL_insOk))
		# Functionality: both sides split into atoms; node terms and heads are matched as `ir_pair` trees, phases as
		# numerals, and what is left has the same encoding on both sides
		(define heads
			'(p4c_unary p4c_load p4c_store ir_fMem ir_fLoad8 ir_fShr32 ir_fShl32 ir_fZext8 ir_fTrunc8 ir_fLoad64 ir_eStore8 ir_eStore64
				ir_n14 ir_n15 u10 u20))
		# The definition `h` at `args`, its dummies named on from counter `k`: `agree` tells variables by their names
		(define (unfold h args k)
			(tac-bind (mm1-lookup k 'n 1)
				(lambda (n)
					(tac-bind (sem-unfold-from h args n)
						(lambda (en) (tac-bind (mm1-insert! k 'n (cadr en)) (lambda (_) (tac-return (car en)))))))))
		# `e` without the definitions of `codes` and `heads`; `c` has the `codes` already unfolded, whose arguments are fixed
		(define (unfold-all e c k)
			(mm1-lazy
				(cond
					((not (pair? e)) (tac-return e))
					((memq (car e) codes)
						(tac-bind (mm1-lookup c (car e))
							(lambda (r)
								(if (mm1-def? r) (tac-return r)
									(tac-bind (tac-bind (unfold (car e) (cdr e) k) (lambda (u) (unfold-all u c k)))
										(lambda (u) (tac-bind (mm1-insert! c (car e) u) (lambda (_) (tac-return u)))))))))
					((memq (car e) heads)
						(tac-bind (sem-unfold (car e) (cdr e)) (lambda (u) (unfold-all u c k))))
					(else
						(tac-bind (mm1-map (mm1-efn (lambda (x) (unfold-all x c k))) (cdr e))
							(lambda (args) (tac-return (cons (car e) args))))))))
		(define (side e k)
			(tac-bind (mm1-atom-map!) (lambda (c) (unfold-all e c k))))
		(define (head-atom head x)
			(lambda (f) (and (pair? f) (eq? (car f) head) (or (not x) (equal? (cadr f) x)))))
		# `(agree pend atoms eqs)` proves `G -> f1 -> .. -> fn -> E = E2` for the pending `(f side)`; `atoms` are
		# `(f side proof)` and `eqs` are `(x y proof)`, `x` of side 1 and `y` of side 2, the proofs from `G`
		(define (same-slot atoms eqs)
			(lets
				((a (bkL-other atoms 2 (head-atom 'wceq 'E))) (b (bkL-other atoms 1 (head-atom 'wceq 'E2)))
					(x (caddr (car a))) (y (caddr (car b))))
				(if (eq? (car x) (car y))
					(tac-bind (bkLc-c bkLc-tab x (map (lambda (t) (list (car t) (caddr t))) eqs))
						(lambda (p) (tac-return `(mEqTrd ,(caddr a) (mEqTrd ,p (opsSym ,(caddr b)))))))
					(mm1-error "different slots" (map car atoms)))))
		(define (last-arg f) (car (reverse f)))
		# the heaps of 2 accesses of a node are the same
		(define (same-heap f s p atoms)
			(let ((o (bkL-other atoms s (head-atom 'p4c_direct #false))) (h (bkL-other atoms 1 (head-atom 'p4c_heapsOk #false))))
				(if o
					(list
						(list (last-arg (car o)) (last-arg f) `(bkS_Tsyl3 p4cL_heapOne ,(caddr h) ,(caddr o) ,p)))
					'())))
		(define (agree pend atoms eqs)
			(mm1-lazy
				(if (null? pend) (same-slot atoms eqs)
					(lets ((f (car (car pend))) (s (cadr (car pend))) (rest (cdr pend)))
						(case (and (pair? f) (car f))
							((wa)
								(tac-bind (agree (cons (list (cadr f) s) (cons (list (caddr f) s) rest)) atoms eqs)
									(lambda (p) (tac-return `(bkL_cd ,p)))))
							((or)
								(tac-bind (agree (cons (list (cadr f) s) rest) atoms eqs)
									(lambda (a)
										(tac-bind (agree (cons (list (caddr f) s) rest) atoms eqs)
											(lambda (b) (tac-return `(eord ,a ,b)))))))
							((wex)
								(tac-bind (agree (cons (list (caddr f) s) rest) atoms eqs)
									(lambda (p) (tac-return `(!! opsElim ,(cadr f) ,p)))))
							(else
								(let ((atoms (bkL-lift3 atoms)) (eqs (bkL-lift3 eqs)))
									(tac-bind
										(if (eq? (car f) 'p4c_direct) (tac-return (list 'ok (same-heap f s 'anr atoms)))
											(bkL-check f s 'anr atoms eqs))
										(lambda (r)
											(if (eq? (car r) 'clash) (tac-return `(exp ,(cadr r)))
												(tac-bind (agree rest (cons (list f s 'anr) atoms) (append (cadr r) eqs))
													(lambda (p) (tac-return `(exp ,p))))))))))))))
		# The proof of `G -> a -> b -> E = E2`
		(define (agree-of G a b)
			(tac-bind (mm1-atom-map!)
				(lambda (k)
					(tac-bind (side a k)
						(lambda (a)
							(tac-bind (side b k)
								(lambda (b)
									(map (lambda (x) (mm1-dummy x 'set)) (bkL-bvs a (bkL-bvs b '())))
									(tac-bind (agree (list (list a 1) (list b 2)) (list (list G 0 'Lid)) '())
										(lambda (p)
											(tac-bind (mm1-have 'same `(wi ,G (wi ,a (wi ,b (wceq E E2)))) p)
												(lambda (_) (tac-return 'same))))))))))))
		(theorem F p4cL_heapOne ((L D J M T J2 M2 T2 X X2 class) (r s set))
			#"p4c_heapsOk D -> p4c_direct L D J M T X r -> p4c_direct L D J2 M2 T2 X2 s -> r = s"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (let
				((hM
						(lambda (w)
							`(Lmpd ,w (Lsyl (!! get i @ bi1d @ imeqd xBelowIdx @ Lsyl Teqeq1 (Lsyl p4cL_handleCong (bi2i mSetEq))) (Lsyl anr anll))))))
				`(exp @ exp @ Lmpd (mEqTrd ,(hM '(Lsyl anl anlr)) (opsSym ,(hM '(Lsyl anl anr)))) @ Lmpd (Lsyl anl anr) @ Lmpd
					(Lsyl anl anlr)
					(Lsyl
						(Lsyl
							(!! get j @ bi1d @ imeq2d @ imeqd xBelowIdx @ imeqd (Lsyl Teqeq2 (Lsyl p4cL_handleCong (bi2i mSetEq)))
								(Lsyl Teqeq2 (bi2i mSetEq)))
							(!! get i @ bi1d @ !! aleqd j @ imeqd xBelowIdx @ imeq2d @ imeqd (Lsyl Teqeq1 (Lsyl p4cL_handleCong (bi2i mSetEq)))
								(Lsyl Teqeq1 (bi2i mSetEq)))) (Lsyl anr (Lsyl anl anll)))))))
		# Nodes of the 2 slot tables differ
		(theorem F p4cL_newNode ((L D J M T Q E class) (bound f a k h set))
			#"p4c_ins1 L D J M T Q E -> E. f E. a E. k (bk_node L J M T = ir_op f a k /\ ((E. h f = ir_fMem h \/ p4c_unary f) \/ p4c_load f)) \/ E. f E. a E. k (bk_node L J M T = ir_eff f a k /\ p4c_store f)"
			(with-dummies (aux1 aux2 aux3 aux4) '(eori
				(Lsyl orl @ !! eximi f @ !! eximi a @ !! eximi k @ iand anl
					(Lsyl (eori (eori (Lsyl orl (Lsyl orl (!! eximi h anl))) (Lsyl orl (Lsyl orr anl))) (Lsyl orr anl)) anr))
				(Lsyl orr @ !! eximi f @ !! eximi a @ !! eximi k @ iand anl (Lsyl anl anr)))))
		(define new-node
			'(or
				(wex f (wex a (wex k (wa (wceq (bk_node L J M T) (ir_op (cv f) (cv a) (cv k)))
					(or (or (wex h (wceq (cv f) (ir_fMem (cv h)))) (p4c_unary (cv f))) (p4c_load (cv f)))))))
				(wex f (wex a (wex k (wa (wceq (bk_node L J M T) (ir_eff (cv f) (cv a) (cv k))) (p4c_store (cv f))))))))
		(theorem F p4cL_ins1Fun ((L D J M T Q E E2 class))
			#"p4c_heapsOk D -> p4c_ins1 L D J M T Q E -> p4c_ins1 L D J M T Q E2 -> E = E2"
			(mm1-proof
				(tac-bind (agree-of '(p4c_heapsOk D) '(p4c_ins1 L D J M T Q E) '(p4c_ins1 L D J M T Q E2)) mm1-refine)))
		(theorem F p4cL_ins0Fun ((L D J M T Q E E2 class))
			#"p4c_ins0 L D J M T Q E -> p4c_ins0 L D J M T Q E2 -> E = E2"
			(mm1-proof
				(tac-bind (agree-of '(wtru) '(p4c_ins0 L D J M T Q E) '(p4c_ins0 L D J M T Q E2))
					(lambda (p) (mm1-refine `(ax_mp tru ,p))))))
		(theorem F p4cL_insClash ((L D J M T Q E E2 class))
			#"p4c_ins0 L D J M T Q E -> p4c_ins1 L D J M T Q E2 -> E = E2"
			(mm1-proof
				(tac-bind (agree-of '(wtru) '(p4c_ins0 L D J M T Q E) new-node)
					(lambda (p) (mm1-refine `(syl5 p4cL_newNode (ax_mp tru ,p)))))))
		(theorem F p4cL_insFun ((L D J M T Q E E2 class))
			#"p4c_heapsOk D -> p4c_ins L D J M T Q E -> p4c_ins L D J M T Q E2 -> E = E2"
			'(eord (exp @ eord (Lsyl p4cL_ins0Fun anr) (Lsyl p4cL_insClash anr))
				(exp @ eord (exp @ opsSym @ sylc p4cL_insClash anr (Lsyl anr anl)) (imp p4cL_ins1Fun))))))
