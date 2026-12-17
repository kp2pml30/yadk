# Transpiled once from R3.2.2/sum/image.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 sum image)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 sum elf) F) R3.2.2/sum/elf:)
		(prefix (only (R3.2.2 sum accept) F) R3.2.2/sum/accept:)
		(prefix (only (R3.2.2 bk enc) F) R3.2.2/bk/enc:)
		(only (R3.2.2 bk enc) bkAdd bkLt bkMul bkNat bkSuc)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-find sem-hasl sem-unfold)
		(only (R3.2.2 sum accept) sx-kG)
		(only (R3.2.2 sum valid) sx-by))
	(export F sxic-has sxic-with sxic-lemmas sxic-tab sxic-before sxic-w sxic-c sxic-cong sxic-deref sxic-top sxic-name! sxic-ex sxic-exd sxic-ex1 sxic-times sxic-exdn sxic-exn sxic-find sxic-nat sxic-set sxic-sets sxic-fin sxiL-pairPf sxiL-proj sxiL-vsl sxiL-len sxiL-vs sxiL-uses sxiL-app sxiL-app2 sxiL-conv sxiL-body sxiL-wrap sxiL-pj sxiL-pm sxiL-pq sxiL-eq sxiL-fin sxiL-evs sxiL-wb sxiL-wbr sxiL-l sxiI-hyps sxiI-wrap sxiI-p sxiI-exps sxiI-iex sxiI-op sxiI-qe sxiI-bin sxiI-eq sxiI-exit sxiI-br sxiB-nd sxiB-below sxiB-below%m sxiP-pf)
	(begin
		(define F (unit "R3.2.2/sum/image"))
		(import-unit F R3.2.2/sum/elf:F)
		(import-unit F R3.2.2/sum/accept:F)
		(import-unit F R3.2.2/bk/enc:F)
		# Membership in a class built from two class equalities
		(theorem F sxic_celD ((G wff) (A B C D class) (h1 #"G -> A = C") (h2 #"G -> B = D"))
			#"G -> (A e. B <-> C e. D)"
			'(!! exeqd aux1 @ aneqd (sem_ceqd sem_ceqidd h1) (Lsyl bCEval h2)))
		(theorem F sxiI_natSet ((A class)) #"pNat A -> ir_isSet A"
			'(!! eximi n anr))
		(theorem F sxic_welD ((G wff) (a b set) (B class) (h #"G -> b = B")) #"G -> (a es. b <-> a ec. B)"
			'(bitrd (La1i (bicom mMember)) (Lsyl bCEval h)))
		# Witness: `P` at a set equal to `A` is `Q`
		(theorem F sxiI_exI
			((bound x set) (P (wff x)) (Q wff) (A class) (h #"x = A -> (P <-> Q)") (q #"Q") (s #"ir_isSet A"))
			#"E. x P"
			'(eximi (mpbird h (La1i q)) s))
		(theorem F sxiI_exId
			((bound x set) (G wff) (P (wff x)) (Q wff) (A class) (h #"x = A -> (P <-> Q)") (q #"G -> Q")
				(s #"ir_isSet A"))
			#"G -> E. x P"
			'(Lmpd (La1i s) (eximd (exp (mpbird (Lsyl h anr) (Lsyl q anl))))))
		# Congruence generator: `(sxic-w e vs)` proves `G -> (e <-> e')` and `(sxic-c e vs)` proves `G -> e = e'`, `vs` listing
		# `(v p)` with `p` a proof of `G -> v = V`; definitions in `sxic-tab` use their per-argument lemmas, others are unfolded
		(define (sxic-has e vs)
			(if (mm1-atom? e) (if (sem-find e vs) #true #false) (if (pair? e) (sem-hasl e vs) #false)))
		# sxic-w, sxic-c and sxic-cong on the lemma table tab: an ff of a definition → its congruence
		# lemmas by argument, #undef for none
		(define (sxic-with tab)
			(letrec
				((sxic-steps
						(lambda (f args j vs acc tr)
							(mm1-lazy
								(if (null? args) (tac-return acc) (tac-bind (if (sxic-has (car args) vs) (tac-bind (tac-return (mm1-nth j (get tab f mm1-undef))) (lambda (%v5) (tac-bind (sxic-c (car args) vs) (lambda (%v6) (tac-return (list 'Lsyl %v5 %v6)))))) (tac-return #false)) (lambda (step) (sxic-steps f (cdr args) (+ j 1) vs (if step (if (null? acc) step (list tr acc step)) acc) tr)))))))
					(sxic-directl
						(lambda (ls args vs)
							(if (null? args) #true
								(if (if (sxic-has (car args) vs) (mm1-def? (car ls)) #true) (sxic-directl (cdr ls) (cdr args) vs) #false))))
					(sxic-direct?
						(lambda (f args vs)
							(mm1-lazy
								(let ((ls (get tab f mm1-undef))) (tac-return (if (mm1-def? ls) (sxic-directl ls args vs) #false))))))
					(sxic-w
						(lambda (e vs)
							(mm1-lazy
								(if (not (sxic-has e vs)) (tac-return 'biidd) (let ((%m26 e)) (cond ((and (pair? %m26) (equal? (car %m26) 'wi) (pair? (cdr %m26)) (pair? (cdr (cdr %m26))) (null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (sxic-w a vs) (lambda (%v28) (tac-bind (sxic-w b vs) (lambda (%v29) (tac-return (list 'imeqd %v28 %v29)))))))) ((and (pair? %m26) (equal? (car %m26) 'wn) (pair? (cdr %m26)) (null? (cdr (cdr %m26)))) (let* ((a (car (cdr %m26)))) (tac-bind (sxic-w a vs) (lambda (%v30) (tac-return (list 'noteqd %v30)))))) ((and (pair? %m26) (equal? (car %m26) 'wa) (pair? (cdr %m26)) (pair? (cdr (cdr %m26))) (null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (sxic-w a vs) (lambda (%v31) (tac-bind (sxic-w b vs) (lambda (%v32) (tac-return (list 'aneqd %v31 %v32)))))))) ((and (pair? %m26) (equal? (car %m26) 'or) (pair? (cdr %m26)) (pair? (cdr (cdr %m26))) (null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (sxic-w a vs) (lambda (%v33) (tac-bind (sxic-w b vs) (lambda (%v34) (tac-return (list 'oreqd %v33 %v34)))))))) ((and (pair? %m26) (equal? (car %m26) 'wb) (pair? (cdr %m26)) (pair? (cdr (cdr %m26))) (null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (sxic-w a vs) (lambda (%v35) (tac-bind (sxic-w b vs) (lambda (%v36) (tac-return (list 'bieqd %v35 %v36)))))))) ((and (pair? %m26) (equal? (car %m26) 'wal) (pair? (cdr %m26)) (pair? (cdr (cdr %m26))) (null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr (cdr %m26))))) (tac-bind (sxic-w a vs) (lambda (%v37) (tac-return (list 'aleqd %v37)))))) ((and (pair? %m26) (equal? (car %m26) 'wex) (pair? (cdr %m26)) (pair? (cdr (cdr %m26))) (null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr (cdr %m26))))) (tac-bind (sxic-w a vs) (lambda (%v38) (tac-return (list 'exeqd %v38)))))) ((and (pair? %m26) (equal? (car %m26) 'wceq) (pair? (cdr %m26)) (pair? (cdr (cdr %m26))) (null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (sxic-c a vs) (lambda (%v39) (tac-bind (sxic-c b vs) (lambda (%v40) (tac-return (list 'sem_ceqd %v39 %v40)))))))) ((and (pair? %m26) (equal? (car %m26) 'wcel) (pair? (cdr %m26)) (pair? (cdr (cdr %m26))) (null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (tac-bind (sxic-c a vs) (lambda (%v41) (tac-bind (sxic-c b vs) (lambda (%v42) (tac-return (list 'sxic_celD %v41 %v42)))))))) ((and (pair? %m26) (equal? (car %m26) 'welc) (pair? (cdr %m26)) (pair? (cdr (cdr %m26))) (null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (if (sxic-has a vs) (mm1-error "sxc: variable in a set position") (tac-bind (sxic-c b vs) (lambda (%v43) (tac-return (list 'Lsyl 'bCEval %v43))))))) ((and (pair? %m26) (equal? (car %m26) 'wel) (pair? (cdr %m26)) (pair? (cdr (cdr %m26))) (null? (cdr (cdr (cdr %m26))))) (let* ((a (car (cdr %m26))) (b (car (cdr (cdr %m26))))) (if (sxic-has a vs) (mm1-error "sxc: variable in a set position") (tac-bind (sxic-c (list 'cv b) vs) (lambda (%v44) (tac-return (list 'sxic_welD %v44))))))) ((pair? %m26) (let* ((f (car %m26)) (args (cdr %m26))) (tac-bind (sxic-direct? f args vs) (lambda (%v46) (if %v46 (sxic-steps f args 0 vs '() 'bitrd) (tac-bind (sem-unfold f args) (lambda (%v45) (sxic-w %v45 vs)))))))) (else (mm1-error "match: no arm matches" %m26))))))))
					(sxic-c
						(lambda (e vs)
							(mm1-lazy
								(if (not (sxic-has e vs)) (tac-return 'sem_ceqidd) (if (mm1-atom? e) (tac-return (sem-find e vs)) (let ((%m50 e)) (cond ((and (pair? %m50) (equal? (car %m50) 'cv) (pair? (cdr %m50)) (null? (cdr (cdr %m50)))) (let* ((v (car (cdr %m50)))) (tac-return ((lambda () (define p (sem-find v vs)) (if p p (error "sxc: variable in a set position"))))))) ((and (pair? %m50) (equal? (car %m50) 'cab) (pair? (cdr %m50)) (pair? (cdr (cdr %m50))) (null? (cdr (cdr (cdr %m50))))) (let* ((p (car (cdr (cdr %m50))))) (tac-bind (sxic-w p vs) (lambda (%v52) (tac-return (list 'mAbsCond %v52)))))) ((pair? %m50) (let* ((f (car %m50)) (args (cdr %m50))) (tac-bind (sxic-direct? f args vs) (lambda (%v54) (if %v54 (sxic-steps f args 0 vs '() 'mEqTrd) (tac-bind (sem-unfold f args) (lambda (%v53) (sxic-c %v53 vs)))))))) (else (mm1-error "match: no arm matches" %m50))))))))))
				(values sxic-w sxic-c)))
		# The lemma table, in the order its lemmas are proved (MM1 inserted each entry after them)
		(define sxic-lemmas
			(list
				(list 'wr_le64 'wrCode_le64Cong)
				(list 'ir_pair 'sxik_ir_pair0 'sxik_ir_pair1)
				(list 'x_at 'sxik_x_at0 'x_atCong)
				(list 'pThe 'sxik_pThe0)
				(list 'bytes_one 'sxik_bytes_one0)
				(list 'bytes_cat 'sxik_bytes_cat0 'sxik_bytes_cat1 'sxik_bytes_cat2)
				(list 'bk_hi 'sxik_bk_hi0)
				(list 'bk_lo 'sxik_bk_lo0)
				(list 'a64_rex 'sxik_a64_rex0 'sxik_a64_rex1)
				(list 'a64_modrm 'sxik_a64_modrm0 'sxik_a64_modrm1)
				(list 'bk_pad 'sxik_bk_pad0)
				(list 'bk_e2 'sxik_bk_e20 'sxik_bk_e21)
				(list 'bk_e3 'sxik_bk_e30 'sxik_bk_e31 'sxik_bk_e32)
				(list 'bk_eMovI 'sxik_bk_eMovI0 'sxik_bk_eMovI1)
				(list 'bk_eMovR 'sxik_bk_eMovR0 'sxik_bk_eMovR1)
				(list 'bk_eAdd 'sxik_bk_eAdd0 'sxik_bk_eAdd1)
				(list 'bk_eSub 'sxik_bk_eSub0 'sxik_bk_eSub1)
				(list 'bk_eJrcxz 'sxik_bk_eJrcxz0)
				(list 'foldVal mm1-undef 'sxik_foldVal1 mm1-undef mm1-undef)
				(list 'bk_drop 'sxik_bk_drop0 'sxik_bk_drop1 mm1-undef)
				(list 'bk_nth 'sxik_bk_nth0 'sxik_bk_nth1 'sxik_bk_nth2)
				(list 'bk_at 'sxik_bk_at0 'sxik_bk_at1)
				(list 'bk_fst 'sxik_bk_fst0)
				(list 'bk_snd 'sxik_bk_snd0)
				(list 'bk_bv mm1-undef 'sxik_bk_bv1)
				(list 'bk_sig mm1-undef 'sxik_bk_sig1)
				(list 'bk_body mm1-undef 'sxik_bk_body1)
				(list 'bk_len 'sxik_bk_len0)
				(list 'bk_k mm1-undef 'sxik_bk_k1)
				(list 'bk_node mm1-undef 'sxik_bk_node1 'sxik_bk_node2)
				(list 'bk_isOp 'sxik_bk_isOp0)
				(list 'bk_chain mm1-undef 'sxik_bk_chain1 'sxik_bk_chain2)
				(list 'bk_n mm1-undef 'sxik_bk_n1)
				(list 'bk_size mm1-undef 'sxik_bk_size1 'sxik_bk_size2)
				(list 'bk_szG mm1-undef 'sxik_bk_szG1)
				(list 'bk_sumStep 'sxik_bk_sumStep0)
				(list 'bk_sum 'sxik_bk_sum0 'sxik_bk_sum1)
				(list 'bk_no mm1-undef 'sxik_bk_no1 'sxik_bk_no2)
				(list 'bk_bs mm1-undef 'sxik_bk_bs1)
				(list 'bk_idx mm1-undef 'sxik_bk_idx1 'sxik_bk_idx2 'sxik_bk_idx3)
				(list 'bk_num 'sxik_bk_num0)
				(list 'bk_reg 'sxik_bk_reg0)
				(list 'bk_slotOf 'sxik_bk_slotOf0 'sxik_bk_slotOf1 'sxik_bk_slotOf2)
				(list 'bk_regOf 'sxik_bk_regOf0 'sxik_bk_regOf1 'sxik_bk_regOf2)
				(list 'bk_addrOf mm1-undef 'sxik_bk_addrOf1 'sxik_bk_addrOf2 'sxik_bk_addrOf3)
				(list 'bk_tgt mm1-undef 'sxik_bk_tgt1 'sxik_bk_tgt2 'sxik_bk_tgt3)
				(list 'bk_addr 'sxik_bk_addr0)
				(list 'bk_jsz 'sxik_bk_jsz0)
				(list 'bk_jcode mm1-undef 'sxik_bk_jcode1 'sxik_bk_jcode2 'sxik_bk_jcode3 'sxik_bk_jcode4 'sxik_bk_jcode5
					'sxik_bk_jcode6 'sxik_bk_jcode7)
				(list 'bk_ins mm1-undef 'sxik_bk_ins1 'sxik_bk_ins2 'sxik_bk_ins3 'sxik_bk_ins4)))
		(define sxic-tab (list->ff sxic-lemmas))
		# The entries before f's (proved before f's lemmas), all of them for a definition with no entry
		(define (sxic-before f)
			(let loop ((es sxic-lemmas) (acc '()))
				(if (or (null? es) (eq? (car (car es)) f)) (list->ff acc) (loop (cdr es) (cons (car es) acc)))))
		(define-values (sxic-w sxic-c) (sxic-with sxic-tab))
		# Congruence of definition `f` in argument `i`: `A = B -> f .. A .. = f .. B ..` (or `<->` for a formula),
		# on the table as it was when f's lemmas were proved
		(define (sxic-cong f i)
			(receive (sxic-with (sxic-before f))
				(lambda (sxic-w sxic-c)
					(mm1-lazy
						(tac-bind
							(tac-bind
								(tac-bind (mm1-get-decl f)
									(lambda (%m58)
										(cond ((and (pair? %m58) (pair? (cdr %m58)) (pair? (cdr (cdr %m58)))) (let* ((bis (car (cdr (cdr %m58))))) (tac-return bis))) (else (mm1-error "match: no arm matches" %m58)))))
								(lambda (%v60) (tac-return (map (lambda (bi) (car bi)) %v60))))
							(lambda (args)
								(tac-bind (sem-unfold f args)
									(lambda (body)
										(let ((vs (list (list (mm1-nth i args) 'Lid)))) (tac-bind (mm1-get-decl f) (lambda (%m60) (cond ((and (pair? %m60) (pair? (cdr %m60)) (pair? (cdr (cdr %m60))) (pair? (cdr (cdr (cdr %m60)))) (pair? (car (cdr (cdr (cdr %m60))))) (equal? (car (car (cdr (cdr (cdr %m60))))) 'wff)) (sxic-w body vs)) (#true (sxic-c body vs)) (else (mm1-error "match: no arm matches" %m60))))))))))))))
		(define (sxic-deref e)
			(mm1-lazy
				(if (mm1-ref? e) (tac-bind (mm1-get! e) (lambda (%v64) (sxic-deref %v64)))
					(if (pair? e) (mm1-map (mm1-efn sxic-deref) e) (tac-return e)))))
		(define (sxic-top t)
			(mm1-lazy
				(if (mm1-ref? t)
					(let ((%m66 t))
						(cond ((mm1-mvar? %m66) (tac-return t))
							(#true (tac-bind (mm1-get! t) (lambda (%v68) (sxic-top %v68))))
							(else (mm1-error "match: no arm matches" %m66)))) (tac-return t))))
		# Name the metavariable v sxv1, sxv2... by the counter c (a ref of the calling proof; MM1 counted
		# through the run, and its 1 caller began at 0)
		(define (sxic-name! c v)
			(mm1-lazy
				(if (mm1-ref? v)
					(let ((%m76 v))
						(cond
							((mm1-mvar? %m76)
								(let* ((s (mm1-mvar-sort %m76))) (tac-bind (tac-bind (tac-bind (mm1-get! c) (lambda (%v78) (tac-return (+ %v78 1)))) (lambda (%v79) (mm1-set! c %v79))) (lambda (%_) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-get! c) (lambda (%v80) (tac-return (mm1-string %v80)))) (lambda (%v81) (tac-return (string-append "sxv" %v81)))) (lambda (%v82) (tac-return (string->symbol %v82)))) (lambda (%v83) (tac-return (mm1-dummy %v83 s)))) (lambda (%v84) (mm1-set! v %v84)))))))
							(#true (tac-return mm1-undef)) (else (mm1-error "match: no arm matches" %m76))))
					(tac-return mm1-undef))))
		# Tactic: the first goal `E. x P` becomes `P` at a metavariable witness, its setness goal comes second
		(define-values (sxic-ex sxic-exd sxic-ex1)
			(letrec
				((sxic-ex
						(lambda (c)
							(mm1-lazy
								(tac-bind (mm1-get-goals) (lambda (%m89) (cond ((pair? %m89) (let* ((g (car %m89))) (tac-bind (tac-bind (tac-bind (mm1-goal-type g) (lambda (%v92) (sxic-top %v92))) (lambda (%m90) (cond ((and (pair? %m90) (equal? (car %m90) 'wex) (pair? (cdr %m90)) (pair? (cdr (cdr %m90))) (null? (cdr (cdr (cdr %m90))))) (let* ((x (car (cdr %m90)))) (sxic-name! c x))) (#true (tac-return mm1-undef)) (else (mm1-error "match: no arm matches" %m90))))) (lambda (%_) (tac-bind (tac-bind (mm1-goal-type g) (lambda (%v93) (sxic-deref %v93))) (lambda (%v94) (sxic-ex1 %v94))))))) (else (mm1-error "match: no arm matches" %m89))))))))
					(sxic-exd
						(lambda (c)
							(mm1-lazy
								(tac-bind (mm1-get-goals) (lambda (%m104) (cond ((pair? %m104) (let* ((g (car %m104))) (tac-bind (tac-bind (tac-bind (mm1-goal-type g) (lambda (%v107) (sxic-top %v107))) (lambda (%m105) (cond ((and (pair? %m105) (equal? (car %m105) 'wi) (pair? (cdr %m105)) (pair? (cdr (cdr %m105))) (null? (cdr (cdr (cdr %m105))))) (let* ((e (car (cdr (cdr %m105))))) (tac-bind (sxic-top e) (lambda (%m107) (cond ((and (pair? %m107) (equal? (car %m107) 'wex) (pair? (cdr %m107)) (pair? (cdr (cdr %m107))) (null? (cdr (cdr (cdr %m107))))) (let* ((x (car (cdr %m107)))) (sxic-name! c x))) (#true (tac-return mm1-undef)) (else (mm1-error "match: no arm matches" %m107))))))) (#true (tac-return mm1-undef)) (else (mm1-error "match: no arm matches" %m105))))) (lambda (%_) (tac-bind (tac-bind (mm1-goal-type g) (lambda (%v110) (sxic-deref %v110))) (lambda (%m108) (cond ((and (pair? %m108) (equal? (car %m108) 'wi) (pair? (cdr %m108)) (pair? (cdr (cdr %m108))) (pair? (car (cdr (cdr %m108)))) (equal? (car (car (cdr (cdr %m108)))) 'wex) (pair? (cdr (car (cdr (cdr %m108))))) (pair? (cdr (cdr (car (cdr (cdr %m108)))))) (null? (cdr (cdr (cdr (car (cdr (cdr %m108))))))) (null? (cdr (cdr (cdr %m108))))) (let* ((x (car (cdr (car (cdr (cdr %m108)))))) (p (car (cdr (cdr (car (cdr (cdr %m108)))))))) (tac-bind (tac-bind (sxic-w p (list (list x 'Lid))) (lambda (%v111) (tac-return (list 'sxiI_exId %v111 '_ '_)))) (lambda (%v112) (mm1-refine %v112))))) (#true (let* ((t %m108)) (tac-bind (tac-bind (mm1-pp t) (lambda (%v113) (tac-return (string-append "sxic-exd: not G -> E. x P: " %v113)))) (lambda (%v114) (mm1-error %v114))))) (else (mm1-error "match: no arm matches" %m108))))))))) (else (mm1-error "match: no arm matches" %m104))))))))
					(sxic-ex1
						(lambda (t)
							(mm1-lazy
								(let ((%m121 t)) (cond ((and (pair? %m121) (equal? (car %m121) 'wex) (pair? (cdr %m121)) (pair? (cdr (cdr %m121))) (null? (cdr (cdr (cdr %m121))))) (let* ((x (car (cdr %m121))) (p (car (cdr (cdr %m121))))) (tac-bind (tac-bind (sxic-w p (list (list x 'Lid))) (lambda (%v123) (tac-return (list 'sxiI_exI %v123 '_ '_)))) (lambda (%v124) (mm1-refine %v124))))) ((pair? %m121) (let* ((f (car %m121)) (args (cdr %m121))) (tac-bind (mm1-get-decl f) (lambda (%m124) (cond ((and (pair? %m124) (equal? (car %m124) 'def)) (tac-bind (sem-unfold f args) (lambda (%v126) (sxic-ex1 %v126)))) (#true (tac-bind (tac-bind (mm1-pp t) (lambda (%v127) (tac-return (string-append "sxic-ex: not an existential: " %v127)))) (lambda (%v128) (mm1-error %v128)))) (else (mm1-error "match: no arm matches" %m124))))))) (else (mm1-error "match: no arm matches" %m121))))))))
				(values sxic-ex sxic-exd sxic-ex1)))
		# k steps of sxic-ex or sxic-exd on 1 counter
		(define (sxic-times step k)
			(mm1-lazy
				(tac-bind (mm1-ref! 0)
					(lambda (c)
						(let loop ((k k))
							(if (= k 0) (tac-return mm1-undef) (tac-bind (step c) (lambda (%_) (loop (- k 1))))))))))
		(define (sxic-exn k) (sxic-times sxic-ex k))
		(define (sxic-exdn k) (sxic-times sxic-exd k))
		(define (sxic-find t hs)
			(mm1-lazy
				(let ((%m132 hs))
					(cond ((null? %m132) (tac-return mm1-undef))
						((pair? %m132)
							(let* ((h (car %m132)) (r (cdr %m132)))
								(tac-bind (tac-bind (tac-bind (mm1-infer-type h) (lambda (%v134) (sxic-deref %v134))) (lambda (%v135) (tac-return (equal? %v135 t)))) (lambda (%v136) (if %v136 (tac-return h) (sxic-find t r))))))
						(else (mm1-error "match: no arm matches" %m132))))))
		# `pNat` of a numeral built from `mz`, `ms`, `Tb0`, `Tb1` and constant definitions of them
		(define (sxic-nat e)
			(mm1-lazy
				(let ((%m139 e))
					(cond
						((and (pair? %m139) (equal? (car %m139) 'mz) (null? (cdr %m139)))
							(tac-return 'pZeroNat))
						((and (pair? %m139) (equal? (car %m139) 'cz) (null? (cdr %m139)))
							(tac-return 'pZeroNat))
						((and (pair? %m139) (equal? (car %m139) 'Tb0) (pair? (cdr %m139))
								(null? (cdr (cdr %m139))))
							(let* ((a (car (cdr %m139))))
								(tac-bind (sxic-nat a) (lambda (p) (tac-return (if p (list 'gd0 p) #false))))))
						((and (pair? %m139) (equal? (car %m139) 'Tb1) (pair? (cdr %m139))
								(null? (cdr (cdr %m139))))
							(let* ((a (car (cdr %m139))))
								(tac-bind (sxic-nat a) (lambda (p) (tac-return (if p (list 'gd1 p) #false))))))
						((and (pair? %m139) (equal? (car %m139) 'ms) (pair? (cdr %m139))
								(null? (cdr (cdr %m139))))
							(let* ((a (car (cdr %m139))))
								(tac-bind (sxic-nat a) (lambda (p) (tac-return (if p (list 'pSuccNat p) #false))))))
						((and (pair? %m139) (equal? (car %m139) 'cS) (pair? (cdr %m139))
								(null? (cdr (cdr %m139))))
							(let* ((a (car (cdr %m139))))
								(tac-bind (sxic-nat a) (lambda (p) (tac-return (if p (list 'pSuccNat p) #false))))))
						((and (pair? %m139) (null? (cdr %m139)))
							(let* ((f (car %m139)))
								(tac-bind (mm1-get-decl f) (lambda (%m140) (cond ((and (pair? %m140) (equal? (car %m140) 'def)) (tac-bind (sem-unfold f '()) (lambda (%v142) (sxic-nat %v142)))) (#true (tac-return #false)) (else (mm1-error "match: no arm matches" %m140)))))))
						(#true (tac-return #false)) (else (mm1-error "match: no arm matches" %m139))))))
		(define (sxic-set e)
			(mm1-lazy
				(let ((%m143 e))
					(cond
						((and (pair? %m143) (equal? (car %m143) 'ir_isSet) (pair? (cdr %m143))
								(pair? (car (cdr %m143))) (equal? (car (car (cdr %m143))) 'cz)
								(null? (cdr (car (cdr %m143)))) (null? (cdr (cdr %m143))))
							(tac-bind (mm1-refine 'ir_czIsSet) (lambda (%_) (tac-return #true))))
						((and (pair? %m143) (equal? (car %m143) 'ir_isSet) (pair? (cdr %m143))
								(pair? (car (cdr %m143))) (equal? (car (car (cdr %m143))) 'cv)
								(pair? (cdr (car (cdr %m143)))) (null? (cdr (cdr (car (cdr %m143)))))
								(null? (cdr (cdr %m143))))
							(tac-bind (mm1-refine 'ir_setIsSet) (lambda (%_) (tac-return #true))))
						((and (pair? %m143) (equal? (car %m143) 'ir_isSet) (pair? (cdr %m143))
								(pair? (car (cdr %m143))) (equal? (car (car (cdr %m143))) 'mvar)
								(null? (cdr (cdr %m143))))
							(mm1-error "sxic-set: setness of an unassigned metavariable"))
						((and (pair? %m143) (equal? (car %m143) 'ir_isSet) (pair? (cdr %m143))
								(null? (cdr (cdr %m143))))
							(let* ((a (car (cdr %m143))))
								(tac-bind (sxic-nat a) (lambda (p) (tac-bind (mm1-refine (if p (list 'sxiI_natSet p) '(ir_pairIsSet _ _))) (lambda (%_) (tac-return #true)))))))
						(#true (tac-return #false)) (else (mm1-error "match: no arm matches" %m143))))))
		# Close the setness goals left by `sxic-ex`, then name the remaining bound metavariables
		(define (sxic-sets)
			(mm1-lazy
				(tac-bind (mm1-get-goals)
					(lambda (%m152)
						(cond ((null? %m152) (tac-return mm1-undef))
							((pair? %m152)
								(let* ((g (car %m152)) (gs (cdr %m152))) (tac-bind (tac-bind (tac-bind (mm1-get! g) (lambda (%v154) (tac-return (mm1-goal? %v154)))) (lambda (%v160) (if %v160 (tac-bind (tac-bind (mm1-goal-type g) (lambda (%v155) (sxic-deref %v155))) (lambda (t) (tac-bind (tac-bind (mm1-local-ctx) (lambda (%v156) (sxic-find t %v156))) (lambda (h) (if (mm1-def? h) (mm1-refine h) (tac-bind (sxic-set t) (lambda (%v159) (if %v159 (tac-return mm1-undef) (tac-bind (tac-bind (mm1-pp t) (lambda (%v157) (tac-return (string-append "sxic-sets: open goal " %v157)))) (lambda (%v158) (mm1-error %v158))))))))))) (mm1-apply (mm1-efn mm1-set-goals) gs)))) (lambda (%_) (sxic-sets)))))
							(else (mm1-error "match: no arm matches" %m152)))))))
		(define (sxic-fin)
			(mm1-lazy
				(tac-bind (sxic-sets)
					(lambda (%_)
						(tac-bind (mm1-ref! 0)
							(lambda (n)
								(tac-bind (tac-bind (mm1-get-mvars) (lambda (%v178) (mm1-map (mm1-efn (lambda (v) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v170) (tac-return (+ %v170 1)))) (lambda (%v171) (mm1-set! n %v171))) (lambda (%_) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v172) (tac-return (mm1-string %v172)))) (lambda (%v173) (tac-return (string-append "aux" %v173)))) (lambda (%v174) (tac-return (string->symbol %v174)))) (lambda (%v176) (tac-return (mm1-dummy %v176 (let ((%m174 v)) (cond ((mm1-mvar? %m174) (let* ((s (mm1-mvar-sort %m174))) s)) (else (error "match: no arm matches" %m174)))))))) (lambda (%v177) (mm1-set! v %v177)))))))) %v178))) (lambda (%_) (tac-return mm1-undef)))))))))
		(theorem F sxic_addeq1d ((G wff) (A B C class) (h #"G -> A = B")) #"G -> pAdd A C = pAdd B C"
			'(Lsyl Taddeq1 h))
		# Congruences of the definitions in each argument
		(theorem F sxik_ir_pair0 ((B Xc Yc class)) #"Xc = Yc -> (ir_pair Xc B = ir_pair Yc B)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (sxic-cong 'ir_pair 0))))
		(theorem F sxik_ir_pair1 ((A Xc Yc class)) #"Xc = Yc -> (ir_pair A Xc = ir_pair A Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (sxic-cong 'ir_pair 1))))
		(theorem F sxik_x_at0 ((I Xc Yc class)) #"Xc = Yc -> (x_at Xc I = x_at Yc I)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (sxic-cong 'x_at 0))))
		(theorem F sxik_pThe0 ((Xc Yc class)) #"Xc = Yc -> (pThe Xc = pThe Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sxic-cong 'pThe 0))))
		(theorem F sxik_bytes_one0 ((Xc Yc class)) #"Xc = Yc -> (bytes_one Xc = bytes_one Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sxic-cong 'bytes_one 0))))
		(theorem F sxik_bytes_cat0 ((N B Xc Yc class)) #"Xc = Yc -> (bytes_cat Xc N B = bytes_cat Yc N B)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (sxic-cong 'bytes_cat 0))))
		(theorem F sxik_bytes_cat1 ((A B Xc Yc class)) #"Xc = Yc -> (bytes_cat A Xc B = bytes_cat A Yc B)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sxic-cong 'bytes_cat 1))))
		(theorem F sxik_bytes_cat2 ((A N Xc Yc class)) #"Xc = Yc -> (bytes_cat A N Xc = bytes_cat A N Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (sxic-cong 'bytes_cat 2))))
		(theorem F sxik_bk_hi0 ((Xc Yc class)) #"Xc = Yc -> (bk_hi Xc = bk_hi Yc)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13)
					(sxic-cong 'bk_hi 0))))
		(theorem F sxik_bk_lo0 ((Xc Yc class)) #"Xc = Yc -> (bk_lo Xc = bk_lo Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (sxic-cong 'bk_lo 0))))
		(theorem F sxik_a64_rex0 ((B Xc Yc class)) #"Xc = Yc -> (a64_rex Xc B = a64_rex Yc B)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(sxic-cong 'a64_rex 0))))
		(theorem F sxik_a64_rex1 ((R Xc Yc class)) #"Xc = Yc -> (a64_rex R Xc = a64_rex R Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sxic-cong 'a64_rex 1))))
		(theorem F sxik_a64_modrm0 ((E Xc Yc class)) #"Xc = Yc -> (a64_modrm Xc E = a64_modrm Yc E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(sxic-cong 'a64_modrm 0))))
		(theorem F sxik_a64_modrm1 ((G Xc Yc class)) #"Xc = Yc -> (a64_modrm G Xc = a64_modrm G Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sxic-cong 'a64_modrm 1))))
		(theorem F sxik_bk_pad0 ((Xc Yc class)) #"Xc = Yc -> (bk_pad Xc = bk_pad Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (sxic-cong 'bk_pad 0))))
		(theorem F sxik_bk_e20 ((C Xc Yc class)) #"Xc = Yc -> (bk_e2 Xc C = bk_e2 Yc C)"
			(mm1-proof (sxic-cong 'bk_e2 0)))
		(theorem F sxik_bk_e21 ((B Xc Yc class)) #"Xc = Yc -> (bk_e2 B Xc = bk_e2 B Yc)"
			(mm1-proof (sxic-cong 'bk_e2 1)))
		(theorem F sxik_bk_e30 ((C D Xc Yc class)) #"Xc = Yc -> (bk_e3 Xc C D = bk_e3 Yc C D)"
			(mm1-proof (sxic-cong 'bk_e3 0)))
		(theorem F sxik_bk_e31 ((B D Xc Yc class)) #"Xc = Yc -> (bk_e3 B Xc D = bk_e3 B Yc D)"
			(mm1-proof (sxic-cong 'bk_e3 1)))
		(theorem F sxik_bk_e32 ((B C Xc Yc class)) #"Xc = Yc -> (bk_e3 B C Xc = bk_e3 B C Yc)"
			(mm1-proof (sxic-cong 'bk_e3 2)))
		(theorem F sxik_bk_eMovI0 ((X Xc Yc class)) #"Xc = Yc -> (bk_eMovI Xc X = bk_eMovI Yc X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (sxic-cong 'bk_eMovI 0))))
		(theorem F sxik_bk_eMovI1 ((G Xc Yc class)) #"Xc = Yc -> (bk_eMovI G Xc = bk_eMovI G Yc)"
			(mm1-proof (sxic-cong 'bk_eMovI 1)))
		(theorem F sxik_bk_eMovR0 ((D Xc Yc class)) #"Xc = Yc -> (bk_eMovR Xc D = bk_eMovR Yc D)"
			(mm1-proof (sxic-cong 'bk_eMovR 0)))
		(theorem F sxik_bk_eMovR1 ((S Xc Yc class)) #"Xc = Yc -> (bk_eMovR S Xc = bk_eMovR S Yc)"
			(mm1-proof (sxic-cong 'bk_eMovR 1)))
		(theorem F sxik_bk_eAdd0 ((D Xc Yc class)) #"Xc = Yc -> (bk_eAdd Xc D = bk_eAdd Yc D)"
			(mm1-proof (sxic-cong 'bk_eAdd 0)))
		(theorem F sxik_bk_eAdd1 ((S Xc Yc class)) #"Xc = Yc -> (bk_eAdd S Xc = bk_eAdd S Yc)"
			(mm1-proof (sxic-cong 'bk_eAdd 1)))
		(theorem F sxik_bk_eSub0 ((D Xc Yc class)) #"Xc = Yc -> (bk_eSub Xc D = bk_eSub Yc D)"
			(mm1-proof (sxic-cong 'bk_eSub 0)))
		(theorem F sxik_bk_eSub1 ((S Xc Yc class)) #"Xc = Yc -> (bk_eSub S Xc = bk_eSub S Yc)"
			(mm1-proof (sxic-cong 'bk_eSub 1)))
		(theorem F sxik_bk_eJrcxz0 ((Xc Yc class)) #"Xc = Yc -> (bk_eJrcxz Xc = bk_eJrcxz Yc)"
			(mm1-proof (sxic-cong 'bk_eJrcxz 0)))
		(theorem F sxik_foldVal1 ((Xc Yc class) (z n v set))
			#"Xc = Yc -> (foldVal z Xc n v <-> foldVal z Yc n v)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sxic-cong 'foldVal 1))))
		(theorem F sxik_bk_drop0 ((J Xc Yc class) (l set)) #"Xc = Yc -> (bk_drop Xc J l <-> bk_drop Yc J l)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (sxic-cong 'bk_drop 0))))
		(theorem F sxik_bk_drop1 ((L Xc Yc class) (l set)) #"Xc = Yc -> (bk_drop L Xc l <-> bk_drop L Yc l)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (sxic-cong 'bk_drop 1))))
		(theorem F sxik_bk_nth0 ((J X Xc Yc class)) #"Xc = Yc -> (bk_nth Xc J X <-> bk_nth Yc J X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sxic-cong 'bk_nth 0))))
		(theorem F sxik_bk_nth1 ((L X Xc Yc class)) #"Xc = Yc -> (bk_nth L Xc X <-> bk_nth L Yc X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sxic-cong 'bk_nth 1))))
		(theorem F sxik_bk_nth2 ((L J Xc Yc class)) #"Xc = Yc -> (bk_nth L J Xc <-> bk_nth L J Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sxic-cong 'bk_nth 2))))
		(theorem F sxik_bk_at0 ((J Xc Yc class)) #"Xc = Yc -> (bk_at Xc J = bk_at Yc J)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sxic-cong 'bk_at 0))))
		(theorem F sxik_bk_at1 ((L Xc Yc class)) #"Xc = Yc -> (bk_at L Xc = bk_at L Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sxic-cong 'bk_at 1))))
		(theorem F sxik_bk_fst0 ((Xc Yc class)) #"Xc = Yc -> (bk_fst Xc = bk_fst Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (sxic-cong 'bk_fst 0))))
		(theorem F sxik_bk_snd0 ((Xc Yc class)) #"Xc = Yc -> (bk_snd Xc = bk_snd Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (sxic-cong 'bk_snd 0))))
		(theorem F sxik_bk_bv1 ((L Xc Yc class)) #"Xc = Yc -> (bk_bv L Xc = bk_bv L Yc)"
			(mm1-proof (sxic-cong 'bk_bv 1)))
		(theorem F sxik_bk_sig1 ((L Xc Yc class)) #"Xc = Yc -> (bk_sig L Xc = bk_sig L Yc)"
			(mm1-proof (sxic-cong 'bk_sig 1)))
		(theorem F sxik_bk_body1 ((L Xc Yc class)) #"Xc = Yc -> (bk_body L Xc = bk_body L Yc)"
			(mm1-proof (sxic-cong 'bk_body 1)))
		(theorem F sxik_bk_len0 ((Xc Yc class)) #"Xc = Yc -> (bk_len Xc = bk_len Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (sxic-cong 'bk_len 0))))
		(theorem F sxik_bk_k1 ((L Xc Yc class)) #"Xc = Yc -> (bk_k L Xc = bk_k L Yc)"
			(mm1-proof (sxic-cong 'bk_k 1)))
		(theorem F sxik_bk_node1 ((L M Xc Yc class)) #"Xc = Yc -> (bk_node L Xc M = bk_node L Yc M)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (sxic-cong 'bk_node 1))))
		(theorem F sxik_bk_node2 ((L J Xc Yc class)) #"Xc = Yc -> (bk_node L J Xc = bk_node L J Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (sxic-cong 'bk_node 2))))
		(theorem F sxik_bk_isOp0 ((Xc Yc class)) #"Xc = Yc -> (bk_isOp Xc <-> bk_isOp Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sxic-cong 'bk_isOp 0))))
		(theorem F sxik_bk_chain1 ((L N Xc Yc class)) #"Xc = Yc -> (bk_chain L Xc N <-> bk_chain L Yc N)"
			(mm1-proof (mm1-with-dummies (aux1) (sxic-cong 'bk_chain 1))))
		(theorem F sxik_bk_chain2 ((L J Xc Yc class)) #"Xc = Yc -> (bk_chain L J Xc <-> bk_chain L J Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sxic-cong 'bk_chain 2))))
		(theorem F sxik_bk_n1 ((L Xc Yc class)) #"Xc = Yc -> (bk_n L Xc = bk_n L Yc)"
			(mm1-proof (mm1-with-dummies (aux1) (sxic-cong 'bk_n 1))))
		(theorem F sxik_bk_size1 ((L M Xc Yc class)) #"Xc = Yc -> (bk_size L Xc M = bk_size L Yc M)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(sxic-cong 'bk_size 1))))
		(theorem F sxik_bk_size2 ((L J Xc Yc class)) #"Xc = Yc -> (bk_size L J Xc = bk_size L J Yc)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(sxic-cong 'bk_size 2))))
		(theorem F sxik_bk_szG1 ((L Xc Yc class)) #"Xc = Yc -> (bk_szG L Xc = bk_szG L Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sxic-cong 'bk_szG 1))))
		(theorem F sxik_bk_sumStep0 ((Xc Yc class)) #"Xc = Yc -> (bk_sumStep Xc = bk_sumStep Yc)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) (sxic-cong 'bk_sumStep 0))))
		(theorem F sxik_bk_sum0 ((N Xc Yc class)) #"Xc = Yc -> (bk_sum Xc N = bk_sum Yc N)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sxic-cong 'bk_sum 0))))
		(theorem F sxik_bk_sum1 ((F Xc Yc class)) #"Xc = Yc -> (bk_sum F Xc = bk_sum F Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sxic-cong 'bk_sum 1))))
		(theorem F sxik_bk_no1 ((L M Xc Yc class)) #"Xc = Yc -> (bk_no L Xc M = bk_no L Yc M)"
			(mm1-proof (sxic-cong 'bk_no 1)))
		(theorem F sxik_bk_no2 ((L J Xc Yc class)) #"Xc = Yc -> (bk_no L J Xc = bk_no L J Yc)"
			(mm1-proof (sxic-cong 'bk_no 2)))
		(theorem F sxik_bk_bs1 ((L Xc Yc class)) #"Xc = Yc -> (bk_bs L Xc = bk_bs L Yc)"
			(mm1-proof (sxic-cong 'bk_bs 1)))
		(theorem F sxik_bk_idx1 ((L M Q Xc Yc class)) #"Xc = Yc -> (bk_idx L Xc M Q = bk_idx L Yc M Q)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sxic-cong 'bk_idx 1))))
		(theorem F sxik_bk_idx2 ((L J Q Xc Yc class)) #"Xc = Yc -> (bk_idx L J Xc Q = bk_idx L J Yc Q)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sxic-cong 'bk_idx 2))))
		(theorem F sxik_bk_idx3 ((L J M Xc Yc class)) #"Xc = Yc -> (bk_idx L J M Xc = bk_idx L J M Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sxic-cong 'bk_idx 3))))
		(theorem F sxik_bk_num0 ((Xc Yc class)) #"Xc = Yc -> (bk_num Xc = bk_num Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (sxic-cong 'bk_num 0))))
		(theorem F sxik_bk_reg0 ((Xc Yc class)) #"Xc = Yc -> (bk_reg Xc = bk_reg Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4) (sxic-cong 'bk_reg 0))))
		(theorem F sxik_bk_slotOf0 ((M X Xc Yc class)) #"Xc = Yc -> (bk_slotOf Xc M X = bk_slotOf Yc M X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sxic-cong 'bk_slotOf 0))))
		(theorem F sxik_bk_slotOf1 ((K X Xc Yc class)) #"Xc = Yc -> (bk_slotOf K Xc X = bk_slotOf K Yc X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sxic-cong 'bk_slotOf 1))))
		(theorem F sxik_bk_slotOf2 ((K M Xc Yc class)) #"Xc = Yc -> (bk_slotOf K M Xc = bk_slotOf K M Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (sxic-cong 'bk_slotOf 2))))
		(theorem F sxik_bk_regOf0 ((M X Xc Yc class)) #"Xc = Yc -> (bk_regOf Xc M X = bk_regOf Yc M X)"
			(mm1-proof (sxic-cong 'bk_regOf 0)))
		(theorem F sxik_bk_regOf1 ((K X Xc Yc class)) #"Xc = Yc -> (bk_regOf K Xc X = bk_regOf K Yc X)"
			(mm1-proof (sxic-cong 'bk_regOf 1)))
		(theorem F sxik_bk_regOf2 ((K M Xc Yc class)) #"Xc = Yc -> (bk_regOf K M Xc = bk_regOf K M Yc)"
			(mm1-proof (sxic-cong 'bk_regOf 2)))
		(theorem F sxik_bk_addrOf1 ((L M X Xc Yc class))
			#"Xc = Yc -> (bk_addrOf L Xc M X = bk_addrOf L Yc M X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sxic-cong 'bk_addrOf 1))))
		(theorem F sxik_bk_addrOf2 ((L J X Xc Yc class))
			#"Xc = Yc -> (bk_addrOf L J Xc X = bk_addrOf L J Yc X)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sxic-cong 'bk_addrOf 2))))
		(theorem F sxik_bk_addrOf3 ((L J M Xc Yc class))
			#"Xc = Yc -> (bk_addrOf L J M Xc = bk_addrOf L J M Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sxic-cong 'bk_addrOf 3))))
		(theorem F sxik_bk_tgt1 ((L M X Xc Yc class)) #"Xc = Yc -> (bk_tgt L Xc M X = bk_tgt L Yc M X)"
			(mm1-proof (mm1-with-dummies (aux1) (sxic-cong 'bk_tgt 1))))
		(theorem F sxik_bk_tgt2 ((L J X Xc Yc class)) #"Xc = Yc -> (bk_tgt L J Xc X = bk_tgt L J Yc X)"
			(mm1-proof (mm1-with-dummies (aux1) (sxic-cong 'bk_tgt 2))))
		(theorem F sxik_bk_tgt3 ((L J M Xc Yc class)) #"Xc = Yc -> (bk_tgt L J M Xc = bk_tgt L J M Yc)"
			(mm1-proof (mm1-with-dummies (aux1) (sxic-cong 'bk_tgt 3))))
		(theorem F sxik_bk_addr0 ((Xc Yc class)) #"Xc = Yc -> (bk_addr Xc = bk_addr Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sxic-cong 'bk_addr 0))))
		(theorem F sxik_bk_jsz0 ((Xc Yc class)) #"Xc = Yc -> (bk_jsz Xc = bk_jsz Yc)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (sxic-cong 'bk_jsz 0))))
		(theorem F sxik_bk_jcode1 ((L M X A O Q E Xc Yc class))
			#"Xc = Yc -> (bk_jcode L Xc M X A O Q E <-> bk_jcode L Yc M X A O Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17)
					(sxic-cong 'bk_jcode 1))))
		(theorem F sxik_bk_jcode2 ((L J X A O Q E Xc Yc class))
			#"Xc = Yc -> (bk_jcode L J Xc X A O Q E <-> bk_jcode L J Yc X A O Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17)
					(sxic-cong 'bk_jcode 2))))
		(theorem F sxik_bk_jcode3 ((L J M A O Q E Xc Yc class))
			#"Xc = Yc -> (bk_jcode L J M Xc A O Q E <-> bk_jcode L J M Yc A O Q E)"
			(mm1-proof (mm1-with-dummies (aux1) (sxic-cong 'bk_jcode 3))))
		(theorem F sxik_bk_jcode4 ((L J M X O Q E Xc Yc class))
			#"Xc = Yc -> (bk_jcode L J M X Xc O Q E <-> bk_jcode L J M X Yc O Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31)
					(sxic-cong 'bk_jcode 4))))
		(theorem F sxik_bk_jcode5 ((L J M X A Q E Xc Yc class))
			#"Xc = Yc -> (bk_jcode L J M X A Xc Q E <-> bk_jcode L J M X A Yc Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17)
					(sxic-cong 'bk_jcode 5))))
		(theorem F sxik_bk_jcode6 ((L J M X A O E Xc Yc class))
			#"Xc = Yc -> (bk_jcode L J M X A O Xc E <-> bk_jcode L J M X A O Yc E)"
			(mm1-proof (mm1-with-dummies (aux1) (sxic-cong 'bk_jcode 6))))
		(theorem F sxik_bk_jcode7 ((L J M X A O Q Xc Yc class))
			#"Xc = Yc -> (bk_jcode L J M X A O Q Xc <-> bk_jcode L J M X A O Q Yc)"
			(mm1-proof (mm1-with-dummies (aux1) (sxic-cong 'bk_jcode 7))))
		(theorem F sxik_bk_ins1 ((L M Q E Xc Yc class))
			#"Xc = Yc -> (bk_ins L Xc M Q E <-> bk_ins L Yc M Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28)
					(sxic-cong 'bk_ins 1))))
		(theorem F sxik_bk_ins2 ((L J Q E Xc Yc class))
			#"Xc = Yc -> (bk_ins L J Xc Q E <-> bk_ins L J Yc Q E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28)
					(sxic-cong 'bk_ins 2))))
		(theorem F sxik_bk_ins3 ((L J M E Xc Yc class))
			#"Xc = Yc -> (bk_ins L J M Xc E <-> bk_ins L J M Yc E)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(sxic-cong 'bk_ins 3))))
		(theorem F sxik_bk_ins4 ((L J M Q Xc Yc class))
			#"Xc = Yc -> (bk_ins L J M Q Xc <-> bk_ins L J M Q Yc)"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(sxic-cong 'bk_ins 4))))
		# Lists given as `ir_pair` chains: the drops, entries and lengths
		(theorem F sxiL_ex1 ((P class) (l set) (bound m x set))
			#"ir_isSet P -> (E. m (m = P /\ E. x zOp x l m) <-> E. x P = ir_pair x l)"
			'(ibid
				(La1i @ !! eex m @ imp @ !! eximd x @ exp @ mEqTrd (opsSym anl) (Lsyl (bi1i ir_pairOp) anr))
				(exp @ Lmpd anl @ !! eximd m @ exp @ iand anr @ Lmpd (anwl anr) @ Lsyl exim @ Lsyl
					(!! iald x @ exp @ Lsyl (bi2i ir_pairOp) @ mEqTrd anl anr) anr)))
		(theorem F sxiL_ex2 ((Y T class) (l set) (bound x set))
			#"ir_isSet Y -> ir_isSet T -> (E. x ir_pair Y T = ir_pair x l <-> l = T)"
			'(exp @ ibid
				(Lcom12 @ !! eex x @ Lcom12 @ exp @ Lsyl anr @ Lmpd (Lsyl ir_eqcom anr)
					(sylc ir_pairInjR (Lsyl anl anl) (Lsyl anr anl)))
				(exp @ Lmpd (Lsyl anl anl) @ !! eximd x @ exp @ sylc ir_pairEq (Lsyl ir_eqcom anr)
					(Lsyl ir_eqcom (anwl anr)))))
		(theorem F sxiL_drop0 ((L class) (bound l set)) #"A. l (bk_drop L mz l <-> l = L)"
			'(!! ax_gen l bk_dropZero))
		(theorem F sxiL_dropS
			((L N N2 Y T class) (bound l m set) (n #"pNat N") (e #"ms N = N2") (y #"ir_isSet Y")
				(t #"ir_isSet T") (h #"A. m (bk_drop L N m <-> m = ir_pair Y T)"))
			#"A. l (bk_drop L N2 l <-> l = T)"
			'(!! ax_gen l @ bitr3 (sxik_bk_drop1 e) @ bitr (!! bk_dropSucc m x n) @ bitr
				(exeqi @ aneq1i @ ax_mp h eal) @ bitr (sxiL_ex1 (ir_pairIsSet y t)) (sxiL_ex2 y t)))
		(theorem F sxiL_nth
			((L N Y T class) (bound l set) (h #"A. l (bk_drop L N l <-> l = ir_pair Y T)") (y #"ir_isSet Y")
				(t #"ir_isSet T"))
			#"bk_nth L N Y"
			'(ax_mp (ir_pairIsSet y t) @ eximi @ Lmpd (La1i t) @ !! eximd r @ exp @ Lmpd (La1i y) @ !!
				eximd x @ exp @ iand (iand (mpbird (La1i (ax_mp h eal)) anll) anr)
				(Lsyl (bi2i ir_pairOp) @ mEqTrd anll @ sylc ir_pairEq (Lsyl ir_eqcom anr)
					(Lsyl ir_eqcom anlr))))
		(theorem F sxiL_at
			((L N Y T class) (bound l set) (h #"A. l (bk_drop L N l <-> l = ir_pair Y T)") (y #"ir_isSet Y")
				(t #"ir_isSet T"))
			#"bk_at L N = Y"
			'(ax_mp y @ !! eex x @ mEqTrd (Lsyl bk_nthAt @ mpbird sxik_bk_nth2 @ La1i @ sxiL_nth h y t)
				Lid))
		(theorem F sxiL_list ((L N class) (bound l set) (n #"pNat N") (h #"A. l (bk_drop L N l <-> l = cz)"))
			#"bk_list L N"
			'(iani n @ ax_mp ir_czIsSet @ eximi @ iand (mpbird (La1i (ax_mp h eal)) Lid)
				(Lsyl (bi2i ir_emptyCz) Lid)))
		(theorem F sxiL_len ((L N class) (bound l set) (n #"pNat N") (h #"A. l (bk_drop L N l <-> l = cz)"))
			#"bk_len L = N"
			'(bk_listLen (sxiL_list n h)))
		# Components of a pair of sets
		(theorem F sxiL_sndIs ((X class) (bound x a b set)) #"x = X /\ zOp a b x -> bk_snd X = b"
			'(!! iald z @ syl6bbr mMember @ ibid
				(syl5 (bi1i @ !! mBeta w @ !! exeqd x2 @ !! exeqd a2 @ !! exeqd b2 @ aneq2d elemEq) @
					Lcom12 @ !! eex x2 @ !! eex a2 @ !! eex b2 @ Lcom12 @ exp @ mpbid
					(Lsyl memREq @ anrd @ sylc opInject
						(mpbid
							(Lsyl opOut @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anll anr) (opsSym @ Lsyl anl anl))
							(Lsyl anlr anr)) (Lsyl anr anl)) (Lsyl anr anr))
				(syl6 (bi2i @ !! mBeta w @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq) @ exp @
					Lsyl (!! iex x) @ Lsyl (!! iex a) @ Lsyl (!! iex b) @ iand anl anr)))
		(theorem F sxiL_fstIs ((X class) (bound x a b set)) #"x = X /\ zOp a b x -> bk_fst X = a"
			'(!! iald z @ syl6bbr mMember @ ibid
				(syl5 (bi1i @ !! mBeta w @ !! exeqd x2 @ !! exeqd a2 @ !! exeqd b2 @ aneq2d elemEq) @
					Lcom12 @ !! eex x2 @ !! eex a2 @ !! eex b2 @ Lcom12 @ exp @ mpbid
					(Lsyl memREq @ anld @ sylc opInject
						(mpbid
							(Lsyl opOut @ Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anll anr) (opsSym @ Lsyl anl anl))
							(Lsyl anlr anr)) (Lsyl anr anl)) (Lsyl anr anr))
				(syl6 (bi2i @ !! mBeta w @ !! exeqd x @ !! exeqd a @ !! exeqd b @ aneq2d elemEq) @ exp @
					Lsyl (!! iex x) @ Lsyl (!! iex a) @ Lsyl (!! iex b) @ iand anl anr)))
		(define (sxiL-pairPf is)
			(mm1-lazy
				(refine
					(list 'ax_mp 'tru
						(list '!! 'ir_use 'a '(La1i ha)
							(list '!! 'ir_use 'b '(La1i hb)
								(list '!! 'ir_use 'x '(La1i (ir_pairIsSet ha hb)) (list 'mEqTrd (list 'Lsyl is (list 'iand 'anr '(Lsyl (bi2i ir_pairOp) (mEqTrd anr (sylc ir_pairEq (Lsyl ir_eqcom anllr) (Lsyl ir_eqcom anlr)))))) (if (equal? is 'sxiL_fstIs) 'anllr 'anlr)))))))))
		(theorem F sxiL_fst ((A B class) (ha #"ir_isSet A") (hb #"ir_isSet B")) #"bk_fst (ir_pair A B) = A"
			(mm1-proof (sxiL-pairPf 'sxiL_fstIs)))
		(theorem F sxiL_snd ((A B class) (ha #"ir_isSet A") (hb #"ir_isSet B")) #"bk_snd (ir_pair A B) = B"
			(mm1-proof (sxiL-pairPf 'sxiL_sndIs)))
		# Class instances of lemmas stated for sets: `(sxiL-wrap vars stub hyps)` takes sets `v = C` (from `ir_isSet C`
		# hypotheses), converts each hypothesis `(name expr)` to `expr` at the sets and applies `stub`
		(define (sxiL-proj n i) (if (= i n) 'anr (list 'Lsyl (sxiL-proj (- n 1) i) 'anl)))
		(define (sxiL-vsl vars n i)
			(if (null? vars) '()
				(cons (list (car (car vars)) (sxiL-proj n i)) (sxiL-vsl (cdr vars) n (+ i 1)))))
		(define (sxiL-len l) (if (null? l) 0 (+ 1 (sxiL-len (cdr l)))))
		(define (sxiL-vs vars) (sxiL-vsl vars (sxiL-len vars) 1))
		(define (sxiL-uses vars body)
			(if (null? vars) body
				(list '!! 'ir_use (car (car vars)) (list 'La1i (mm1-nth 2 (car vars)))
					(sxiL-uses (cdr vars) body))))
		(define-values (sxiL-app sxiL-app2)
			(letrec
				((sxiL-app (lambda (f ps) (if (null? ps) (list 'La1i f) (sxiL-app2 (list 'La1i f) ps))))
					(sxiL-app2
						(lambda (acc ps) (if (null? ps) acc (sxiL-app2 (list 'Lmpd (car ps) acc) (cdr ps))))))
				(values sxiL-app sxiL-app2)))
		(define (sxiL-conv vs h)
			(mm1-lazy
				(tac-bind (sxic-w (car (cdr h)) vs)
					(lambda (%v180) (tac-return (list 'mpbird %v180 (list 'La1i (car h))))))))
		(define (sxiL-body vars stub hyps)
			(mm1-lazy
				(let ((vs (sxiL-vs vars)))
					(tac-bind (mm1-map (mm1-efn (lambda (h) (mm1-lazy (sxiL-conv vs h)))) hyps)
						(lambda (%v182) (tac-return (sxiL-app stub %v182)))))))
		(define (sxiL-wrap vars stub hyps)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind (sxiL-body vars stub hyps)
							(lambda (%v186) (tac-return (sxiL-uses vars %v186))))
						(lambda (%v187) (tac-return (list 'ax_mp 'tru %v187)))) (lambda (%v188) (refine %v188)))))
		(theorem F sxiL_nodeS
			((L J M M2 F A K class) (n #"pNat M") (e #"ms M = M2") (sf #"ir_isSet F") (sa #"ir_isSet A")
				(sk #"ir_isSet K") (h #"bk_node L J M = ir_op F A K"))
			#"bk_node L J M2 = K"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind (sxiL-body '((f F sf) (a A sa) (k K sk)) '(bk_nodeSucc n) '((h (wceq (bk_node L J M) (ir_op (cv f) (cv a) (cv k)))))) (lambda (%v189) (tac-return (list 'mEqTrd %v189 'anr))))
							(lambda (%v190) (tac-return (list 'mEqTrd '(La1i (Teqcom (sxik_bk_node2 e))) %v190))))
						(lambda (%v191) (tac-return (sxiL-uses '((f F sf) (a A sa) (k K sk)) %v191))))
					(lambda (%v192) (tac-return (list 'ax_mp 'tru %v192))))))
		(theorem F sxiL_sizeK1
			((bound l v s set) (L J M F A K class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(h #"bk_node L J M = ir_op F A K")
				(d #"E. l F = ir_fConst1 l \/ E. l F = ir_fConst64 l \/ E. v E. s F = ir_fAddr v s"))
			#"bk_size L J M = u1"
			(mm1-proof
				(sxiL-wrap '((f F sf) (a A sa) (k K sk)) 'bk_sizeK1
					'((h (wceq (bk_node L J M) (ir_op (cv f) (cv a) (cv k))))
						(d
							(or
								(or (wex l (wceq (cv f) (ir_fConst1 (cv l)))) (wex l (wceq (cv f) (ir_fConst64 (cv l)))))
								(wex v (wex s (wceq (cv f) (ir_fAddr (cv v) (cv s)))))))))))
		(theorem F sxiL_sizeK3
			((L J M F A K class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(h #"bk_node L J M = ir_op F A K") (d #"F = ir_fAdd64 \/ F = ir_fSub64"))
			#"bk_size L J M = Tb1 u1"
			(mm1-proof
				(sxiL-wrap '((f F sf) (a A sa) (k K sk)) 'bk_sizeK3
					'((h (wceq (bk_node L J M) (ir_op (cv f) (cv a) (cv k))))
						(d (or (wceq (cv f) (ir_fAdd64)) (wceq (cv f) (ir_fSub64))))))))
		(theorem F sxiL_sizeK5
			((L J M A K class) (sa #"ir_isSet A") (sk #"ir_isSet K") (h #"bk_node L J M = ir_op ir_fEq64 A K"))
			#"bk_size L J M = Tb1 u2"
			(mm1-proof
				(sxiL-wrap '((a A sa) (k K sk)) 'bk_sizeK5
					'((h (wceq (bk_node L J M) (ir_op (ir_fEq64) (cv a) (cv k))))))))
		(theorem F sxiL_sizeExit ((L J M X class) (sx #"ir_isSet X") (h #"bk_node L J M = ir_exit X"))
			#"bk_size L J M = Tb1 u1"
			(mm1-proof (sxiL-wrap '((x X sx)) 'bk_sizeExit '((h (wceq (bk_node L J M) (ir_exit (cv x))))))))
		(theorem F sxiL_sizeJmp
			((L J M X A class) (sx #"ir_isSet X") (sa #"ir_isSet A") (h #"bk_node L J M = ir_jmp X A"))
			#"bk_size L J M = bk_jsz A"
			(mm1-proof
				(tac-bind
					(tac-bind
						(tac-bind
							(sxiL-body '((x X sx) (a A sa)) 'bk_sizeJmp '((h (wceq (bk_node L J M) (ir_jmp (cv x) (cv a))))))
							(lambda (%v194) (tac-return (list 'mEqTrd %v194 '(Lsyl sxik_bk_jsz0 anr)))))
						(lambda (%v195) (tac-return (sxiL-uses '((x X sx) (a A sa)) %v195))))
					(lambda (%v196) (tac-return (list 'ax_mp 'tru %v196))))))
		(theorem F sxiL_sizeBr
			((L J M X X1 A1 X2 A2 class) (sx #"ir_isSet X") (s1 #"ir_isSet X1") (t1 #"ir_isSet A1")
				(s2 #"ir_isSet X2") (t2 #"ir_isSet A2")
				(h #"bk_node L J M = ir_br X (ir_jmp X1 A1) (ir_jmp X2 A2)"))
			#"bk_size L J M = pAdd u2 (pAdd (bk_jsz A1) (bk_jsz A2))"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(tac-bind
						(tac-bind
							(tac-bind
								(sxiL-body '((x X sx) (x1 X1 s1) (a1 A1 t1) (x2 X2 s2) (a2 A2 t2)) 'bk_sizeBr '((h (wceq (bk_node L J M) (ir_br (cv x) (ir_jmp (cv x1) (cv a1)) (ir_jmp (cv x2) (cv a2)))))))
								(lambda (%v198) (tac-bind (sxic-c '(pAdd (u2) (pAdd (bk_jsz (cv a1)) (bk_jsz (cv a2)))) (list (list 'a1 (sxiL-proj 5 3)) (list 'a2 (sxiL-proj 5 5)))) (lambda (%v199) (tac-return (list 'mEqTrd %v198 %v199))))))
							(lambda (%v200)
								(tac-return (sxiL-uses '((x X sx) (x1 X1 s1) (a1 A1 t1) (x2 X2 s2) (a2 A2 t2)) %v200))))
						(lambda (%v201) (tac-return (list 'ax_mp 'tru %v201)))))))
		# Chains: operations, terminators, the terminator position
		(theorem F sxiL_isOp ((F A K class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K"))
			#"bk_isOp (ir_op F A K)"
			(mm1-proof
				(mm1-focus
					(tac-bind (tac-bind (sxic-exn 3) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (mm1-refine 'mEqId) mm1-refine-value)
								(lambda (%_) (tac-bind (sxic-fin) mm1-refine-value))))))))
		(theorem F sxiL_isOpAt
			((L J M F A K class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(h #"bk_node L J M = ir_op F A K"))
			#"bk_isOp (bk_node L J M)"
			'(mpbir (sxik_bk_isOp0 h) (sxiL_isOp sf sa sk)))
		(theorem F sxiL_notOp ((A B class) (sa #"ir_isSet A") (sb #"ir_isSet B"))
			#"~ bk_isOp (ir_pair (ir_s A) B)"
			'(mt
				(!! eex f @ !! eex a @ !! eex k @ Lsyl anl @ ir_pairInjC (ir_sIsSet sa) sb ir_czIsSet
					(ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))) ir_sNeCz))
		(theorem F sxiL_notOpAt
			((L J M A B class) (sa #"ir_isSet A") (sb #"ir_isSet B") (h #"bk_node L J M = ir_pair (ir_s A) B"))
			#"~ bk_isOp (bk_node L J M)"
			'(mtbir (sxik_bk_isOp0 h) (sxiL_notOp sa sb)))
		(theorem F sxiL_n
			((L J N class) (bound i set) (n #"pNat N") (t #"~ bk_isOp (bk_node L J N)")
				(h #"A. i (word_below N i -> bk_isOp (bk_node L J i))"))
			#"bk_n L J = N"
			'(bk_nUniq (iani n (iani t h))))
		# Peel the top index off a bound `K < A + 1`
		(theorem F sxiL_split
			((G wff) (K A B class) (P wff) (na #"pNat A") (s #"ms A = B") (nk #"G -> pNat K")
				(here #"G -> K = A -> P") (below #"G -> paLT K A -> P"))
			#"G -> paLT K B -> P"
			'(exp @ Lmpd (sylc ordSuccBound (anwl nk) (Lsyl (bi2i @ ordLtCongR s) anr)) @ eord
				(exp @ Lmpd (mpbid (sylc pPeano2 (anwll nk) (La1i na)) anr) (anwll here))
				(exp @ Lmpd (ordSuccDown (anwll nk) (La1i na) anr) (anwll below))))
		(theorem F sxiL_none ((G wff) (K class) (P wff) (nk #"G -> pNat K")) #"G -> paLT K mz -> P"
			'(Lsyl absurd @ Lsyl ordZeroLeast nk))
		# Over a set index `i` below `N`, from one fact per numeral below `N` (built with `sxiL_split`)
		(theorem F sxiL_below ((N class) (bound i set) (P (wff i)) (h #"finiteNat i -> paLT i N -> P"))
			#"A. i (word_below N i -> P)"
			'(!! ax_gen i @ imp h))
		# Prefix sums
		(theorem F sxiL_no0 ((L J class)) #"bk_no L J mz = mz"
			'bk_sumZero)
		(theorem F sxiL_noS
			((L J M M2 S P Q class) (n #"pNat M") (e #"ms M = M2") (hp #"bk_no L J M = P")
				(hs #"bk_size L J M = S") (q #"pAdd P S = Q"))
			#"bk_no L J M2 = Q"
			'(Teqtr (Teqcom (sxik_bk_no2 e)) @ Teqtr (bk_sumSucc n) @ Teqtr (pAddEq hp (Teqtr bk_szAt hs)) q))
		(theorem F sxiL_bsz
			((L J N N2 B class) (hn #"bk_n L J = N") (e #"ms N = N2") (hb #"bk_no L J N2 = B"))
			#"bk_bsz L J = B"
			'(Teqtr (sxik_bk_no2 (Teqtr (Tsuceq hn) e)) hb))
		(theorem F sxiL_bs0 ((L class)) #"bk_bs L mz = mz"
			'bk_sumZero)
		(theorem F sxiL_bsS
			((L J J2 B P Q class) (n #"pNat J") (e #"ms J = J2") (hp #"bk_bs L J = P") (hb #"bk_bsz L J = B")
				(q #"pAdd P B = Q"))
			#"bk_bs L J2 = Q"
			'(Teqtr (Teqcom (sxik_bk_bs1 e)) @ Teqtr (bk_sumSucc n) @ Teqtr (pAddEq hp (Teqtr bk_bszAt hb)) q))
		(theorem F sxiL_idx
			((L J M Q B O R S class) (hb #"bk_bs L J = B") (ho #"bk_no L J M = O") (r #"pAdd O Q = R")
				(s #"pAdd B R = S"))
			#"bk_idx L J M Q = S"
			'(Teqtr (pAddEq hb (Teqtr (Taddeq1 ho) r)) s))
		# The slot table at class indexes
		(define sxiL-pj '(Lsyl anr (Lsyl anl anl)))
		(define sxiL-pm '(Lsyl anr anl))
		(define sxiL-pq 'anr)
		(define (sxiL-eq p) (list 'Lsyl 'anr p))
		(define (sxiL-fin p) (list 'Lsyl 'anl p))
		(define sxiL-evs
			(list (list 'j (sxiL-eq sxiL-pj)) (list 'm (sxiL-eq sxiL-pm)) (list 'q (sxiL-eq sxiL-pq))))
		(define (sxiL-wb p lt)
			(list 'iand (sxiL-fin p) (list 'mpbird (list 'Lsyl 'word_ltCongL (sxiL-eq p)) lt)))
		(define (sxiL-wbr p e lt)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind (sxic-c e sxiL-evs)
							(lambda (%v206) (tac-return (list 'Lsyl 'ordLtCongR %v206))))
						(lambda (%v207) (tac-return (list 'mpbird %v207 (list 'La1i lt)))))
					(lambda (%v208) (tac-return (sxiL-wb p %v208))))))
		(theorem F sxiL_EAt
			((L E J M Q class) (src #"bk_src L") (nj #"pNat J") (lj #"paLT J (bk_nb L)") (nm #"pNat M")
				(lm #"paLT M (ms (bk_n L J))") (nq #"pNat Q") (lq #"paLT Q (bk_size L J M)")
				(h #"bk_ins L J M Q E"))
			#"x_at (bk_E L) (bk_idx L J M Q) = E"
			(mm1-proof
				(mm1-with-dummies (aux1)
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (sxic-c '(bk_idx L (cv j) (cv m) (cv q)) sxiL-evs) (lambda (%v209) (tac-return (list 'opsSym %v209)))) (lambda (%v210) (tac-return (list 'Lsyl 'x_atCong %v210)))) (lambda (%v216) (tac-bind (tac-bind (tac-bind (sxiL-wbr sxiL-pm '(ms (bk_n L (cv j))) 'lm) (lambda (%v212) (tac-bind (sxiL-wbr sxiL-pq '(bk_size L (cv j) (cv m)) 'lq) (lambda (%v213) (tac-bind (tac-bind (sxic-w '(bk_ins L (cv j) (cv m) (cv q) E) sxiL-evs) (lambda (%v211) (tac-return (list 'mpbird %v211 '(La1i h))))) (lambda (%v214) (tac-return (list '(La1i src) (sxiL-wb sxiL-pj '(La1i lj)) %v212 %v213 %v214)))))))) (lambda (%v215) (tac-return (sxiL-app 'bk_EAt %v215)))) (lambda (%v217) (tac-return (list 'mEqTrd %v216 %v217)))))) (lambda (%v218) (tac-return (list '!! 'opsUseNat 'q '(La1i nq) %v218))))
								(lambda (%v219) (tac-return (list '!! 'opsUseNat 'm '(La1i nm) %v219))))
							(lambda (%v220) (tac-return (list '!! 'opsUseNat 'j '(La1i nj) %v220))))
						(lambda (%v221) (tac-return (list 'ax_mp 'tru %v221)))))))
		# `pThe` of a class with exactly one natural element; `pAdd` with a non-natural right side is empty
		(theorem F sxiL_the ((bound n y set) (P (wff n)) (Q (wff y)) (A class) (hs #"n =s y -> (P <-> Q)"))
			#"pNat A -> A. y (finiteNat y -> (Q <-> y = A)) -> pThe (pAb n P) = A"
			'(exp @ sylc (!! pTheid aux1) anl @ Lsyl
				(alimi @ exp @ bitrd (Lsyl (syl5bb (bitr bElCv (!! mBeta n @ aneqd bFin hs)) bian1) anr) @
					bitrd (Lmpd anr anl) (bicomd (Lsyl bSingleAt anr))) anr))
		(def F local sxiL_finC ((dummy a b set)) class #"relationClass a b (finiteNat a)")
		(theorem F sxiL_finAt ((n v set)) #"iterEdge n v sxiL_finC <-> finiteNat n"
			'(!! relationAt a b @ exp @ Lsyl bFin anl))
		(theorem F sxiL_finStable ((z set) (R class)) #"foldStable z R sxiL_finC"
			'(iani (!! ax_gen e (Lsyl (bi2i sxiL_finAt) finiteZero))
				(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ a1d @ Lsyl
					(bi2i sxiL_finAt) @ sylc finiteStep (Lsyl (bi1i sxiL_finAt) anl) anr)))
		(theorem F sxiL_foldFin ((z set) (R class) (n v set)) #"foldVal z R n v -> finiteNat n"
			'(Lsyl (bi1i sxiL_finAt) (foldInduction sxiL_finStable)))
		(theorem F sxiL_addZ ((A B class)) #"~ pNat B -> pAdd A B = mz"
			'(!! iald i @ binthd
				(ax_mp
					(Lsyl
						(!! eex a @ !! eex b @ !! eex c @ mpbid (Lsyl bNatCong (Lsyl anr anll))
							(Lsyl bNatCv (Lsyl sxiL_foldFin anlr))) (bi1i (!! opsBit a b c))) con3)
				(La1i (mtbir mEmptyBit (notnot1 tru)))))
		# Arithmetic
		(theorem F sxiL_add1d ((G wff) (A class) (h #"G -> pNat A")) #"G -> pAdd A u1 = ms A"
			'(mEqTrd (sylc pAddS h (La1i (gd0 pZeroNat)))
				(mSuccEqd @ mEqTrd (Taddeq2d (La1i (Tadd0 pZeroNat))) (Lsyl pAdd0 h))))
		(theorem F sxiL_cancel ((A B N class))
			#"pNat A -> pNat B -> pNat N -> pAdd (pAdd A N) u1 = pAdd (pAdd B N) u1 -> A = B"
			'(exp @ exp @ exp @ Lmpd
				(mEqTrd (Daddcom anlr an3l) @ mEqTrd
					(mpbid (sylc pPeano2 (sylc pAddNat an3l anlr) (sylc pAddNat anllr anlr))
						(mEqTrd (opsSym @ sxiL_add1d @ sylc pAddNat an3l anlr)
							(mEqTrd anr @ sxiL_add1d @ sylc pAddNat anllr anlr))) (Daddcom anllr anlr)) @ Lmpd
				anlr @ sylc word_cancel an3l anllr))
		# Register slot of a de Bruijn index
		(theorem F sxiL_slot
			((K M X N S class) (nn #"pNat N") (ns #"pNat S") (ex #"X = bk_num N")
				(es #"pAdd (pAdd S N) u1 = pAdd K M") (ne #"~ pAdd K M = u1"))
			#"bk_slotOf K M X = S"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17)
					(tac-bind
						(sxic-w
							'(wex n
								(wa (wceq X (bk_num (cv n))) (wceq (pAdd (pAdd (cv s) (cv n)) (u1)) (pAdd K M))))
							'((s sem_cvEq)))
						(lambda (%v231)
							(tac-bind
								(tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (sxic-c '(pAdd (pAdd (cv y) (cv n)) (u1)) '((y (Lsyl anr anl)) (n (Lsyl anr anr)))) (lambda (%v223) (tac-return (list 'mEqTrd %v223 '(La1i es))))) (lambda (%v224) (tac-return (list 'iand '(mEqTrd (La1i ex) (Lsyl sxik_bk_num0 (opsSym (Lsyl anr anr)))) %v224)))) (lambda (%v225) (tac-return (list 'exp %v225)))) (lambda (%v226) (tac-return (list '!! 'eximd 'n %v226)))) (lambda (%v227) (tac-return (list 'Lmpd '(La1i nn) %v227)))) (lambda (%v228) (tac-return (list 'exp %v228)))) (lambda (%v229) (tac-return (list 'ibid '(Lcom12 (!! eex n (Lcom12 (exp (casesd (exp (Lmpd (Lmpd (mEqTrd (opsSym (Lsyl anl (Lsyl anr anl))) (La1i ex)) (Lmpd (La1i nn) (Lsyl bk_numInj anr))) (exp (Lmpd (mEqTrd (sxic_addeq1d (Taddeq2d (opsSym anr))) (mEqTrd (Lsyl anr (Lsyl anr anll)) (La1i (Teqcom es)))) (Lmpd (La1i nn) (Lmpd (La1i ns) (Lsyl sxiL_cancel (Lsyl bNatCv (Lsyl anl anll))))))))) (exp (Lmpd (mEqTrd (opsSym (Lsyl anr (Lsyl anr anl))) (mEqTrd (sxic_addeq1d (Lsyl sxiL_addZ anr)) (mEqTrd (sxiL_add1d (La1i pZeroNat)) (La1i wrW_s0)))) (La1i (ax_mp ne absurd))))))))) %v229)))) (lambda (%v230) (tac-return (list '!! 'ax_gen 'y %v230))))
								(lambda (%v232) (tac-return (list 'sxiL_the %v231 'ns %v232)))))))))
		(theorem F sxiL_regOf
			((K M X N S class) (nn #"pNat N") (ns #"pNat S") (ex #"X = bk_num N")
				(es #"pAdd (pAdd S N) u1 = pAdd K M") (ne #"~ pAdd K M = u1"))
			#"bk_regOf K M X = bk_reg S"
			'(sxik_bk_reg0 (sxiL_slot nn ns ex es ne)))
		(theorem F sxiL_numS ((N N2 X class) (n #"pNat N") (e #"ms N = N2") (h #"bk_num N = X"))
			#"bk_num N2 = ir_s X"
			'(Teqtr (Teqcom (sxik_bk_num0 e)) @ Teqtr (bk_numSucc n) (sxik_ir_pair1 h)))
		# The code value named by an `addr` result
		(theorem F sxiL_nodeNone ((L J M class)) #"~ pNat M -> bk_node L J M = mz"
			'(!! iald z @ binthd
				(ax_mp
					(Lsyl
						(!! eex b @ !! eex m @ !! eex t @ mpbid (Lsyl bNatCong (Lsyl anr anl))
							(Lsyl bNatCv (Lsyl sxiL_foldFin anrl)))
						(bi1i @ !! mBeta w @ !! exeqd b @ !! exeqd m @ !! exeqd t @ aneq2d @ aneq2d elemEq))
					con3) (La1i mNoBits)))
		(theorem F sxiL_opAddrInj
			((v s k set) (V S K class) (sv #"ir_isSet V") (ss #"ir_isSet S") (sk #"ir_isSet K"))
			#"ir_op (ir_fAddr v s) cz k = ir_op (ir_fAddr V S) cz K -> v = V"
			'(Lsyl anl @ Lsyl (ir_pairInjR sv ss) @ Lsyl anr @ Lsyl
				(ir_pairInjC ir_n8IsSet (ir_pairIsSet ir_setIsSet ir_setIsSet) ir_n8IsSet (ir_pairIsSet sv ss))
				@ Lsyl anl @ Lsyl
				(ir_pairInjC (ir_pairIsSet ir_n8IsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))
					(ir_pairIsSet ir_czIsSet ir_setIsSet) (ir_pairIsSet ir_n8IsSet (ir_pairIsSet sv ss))
					(ir_pairIsSet ir_czIsSet sk)) @ Lsyl anr @ ir_pairInjC ir_czIsSet
				(ir_pairIsSet (ir_pairIsSet ir_n8IsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))
					(ir_pairIsSet ir_czIsSet ir_setIsSet)) ir_czIsSet
				(ir_pairIsSet (ir_pairIsSet ir_n8IsSet (ir_pairIsSet sv ss)) (ir_pairIsSet ir_czIsSet sk))))
		(define (sxiL-l n p) (if (= n 0) p (sxiL-l (- n 1) (list 'Lsyl p 'anl))))
		(theorem F sxiL_addrVal
			((L J M X N I V S K class) (n i v s k set) (nn #"pNat N") (ni #"pNat I") (ex #"X = bk_num N")
				(ei #"pAdd (pAdd I N) u1 = M") (ne #"~ M = u1") (sv #"ir_isSet V") (ss #"ir_isSet S")
				(sk #"ir_isSet K") (hn #"bk_node L J I = ir_op (ir_fAddr V S) cz K"))
			#"(X = bk_num n /\ pAdd (pAdd i n) u1 = M) /\ bk_node L J i = ir_op (ir_fAddr v s) cz k -> v = V"
			(mm1-proof
				(let*
					((xn (lambda (d) (sxiL-l d '(Lsyl anl anl))))
						(ein (lambda (d) (sxiL-l d '(Lsyl anr anl)))) (nd (lambda (d) (sxiL-l d 'anr))))
					(refine
						(list 'casesd
							(list 'exp
								(list 'casesd (list 'exp (list 'Lmpd (list 'Lmpd (list 'mEqTrd (list 'opsSym (xn 2)) '(La1i ex)) '(Lmpd (La1i nn) (Lsyl bk_numInj anr))) (list 'exp (list 'Lmpd (list 'Lmpd (list 'mEqTrd '(sxic_addeq1d (Taddeq2d (opsSym anr))) (list 'mEqTrd (ein 3) '(La1i (Teqcom ei)))) (list 'Lmpd '(La1i nn) (list 'Lmpd '(La1i ni) (list 'Lsyl 'sxiL_cancel '(Lsyl anr anll))))) (list 'exp (list 'Lsyl '(sxiL_opAddrInj sv ss sk) (list 'mEqTrd (list 'opsSym (nd 4)) '(mEqTrd (Lsyl sxik_bk_node2 anr) (La1i hn))))))))) (list 'exp (list 'Lmpd (list 'mEqTrd (list 'opsSym (ein 2)) '(mEqTrd (sxic_addeq1d (Lsyl sxiL_addZ anr)) (mEqTrd (sxiL_add1d (La1i pZeroNat)) (La1i wrW_s0)))) '(La1i (ax_mp ne absurd))))))
							(list 'exp
								(list 'Lmpd (list 'mEqTrd (list 'opsSym (nd 1)) '(Lsyl sxiL_nodeNone anr)) '(La1i (ax_mp (ir_pairNeCz ir_czIsSet) absurd)))))))))
		(theorem F sxiL_addrHas
			((L J M X N I V S K class) (z set) (bound n i v s k set) (ex #"X = bk_num N")
				(ei #"pAdd (pAdd I N) u1 = M") (sv #"ir_isSet V") (ss #"ir_isSet S") (sk #"ir_isSet K")
				(hn #"bk_node L J I = ir_op (ir_fAddr V S) cz K") (sn #"ir_isSet N") (si #"ir_isSet I"))
			#"z ec. V -> E. n E. i E. v E. s E. k (((X = bk_num n /\ pAdd (pAdd i n) u1 = M) /\ bk_node L J i = ir_op (ir_fAddr v s) cz k) /\ z es. v)"
			(mm1-proof
				(let* ((vs '((n an4lr) (i an3lr) (v anllr) (s anlr) (k anr))))
					(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
						(tac-bind (sxic-c '(pAdd (pAdd (cv i) (cv n)) (u1)) vs)
							(lambda (%u234)
								(tac-bind (sxic-c '(ir_op (ir_fAddr (cv v) (cv s)) (cz) (cv k)) vs) (lambda (%u235) (tac-return `(Lmpd (La1i sn) (!! eximd n (exp (Lmpd (La1i si) (!! eximd i (exp (Lmpd (La1i sv) (!! eximd v (exp (Lmpd (La1i ss) (!! eximd s (exp (Lmpd (La1i sk) (!! eximd k (exp (iand (iand (iand (mEqTrd (La1i ex) (Lsyl sxik_bk_num0 (opsSym an4lr))) (mEqTrd ,%u234 (La1i ei))) (mEqTrd (Lsyl sxik_bk_node2 an3lr) (mEqTrd (La1i hn) (opsSym ,%u235)))) (mpbird (sxic_welD anllr) an5l))))))))))))))))))))))))))
		(theorem F sxiL_addrOf
			((L J M X N I V S K class) (nn #"pNat N") (ni #"pNat I") (ex #"X = bk_num N")
				(ei #"pAdd (pAdd I N) u1 = M") (ne #"~ M = u1") (sv #"ir_isSet V") (ss #"ir_isSet S")
				(sk #"ir_isSet K") (hn #"bk_node L J I = ir_op (ir_fAddr V S) cz K"))
			#"bk_addrOf L J M X = V"
			'(!! ax_gen z @ ibii
				(Lsyl
					(!! eex n @ !! eex i @ !! eex v @ !! eex s @ !! eex k @ mpbid
						(Lsyl bCEval @ Lsyl (sxiL_addrVal nn ni ex ei ne sv ss sk hn) anl)
						(Lsyl (bi2i mMember) anr))
					(bi1i @ !! mBeta w @ !! exeqd n @ !! exeqd i @ !! exeqd v @ !! exeqd s @ !! exeqd k @
						aneq2d elemEq))
				(Lsyl
					(bi2i @ !! mBeta w @ !! exeqd n @ !! exeqd i @ !! exeqd v @ !! exeqd s @ !! exeqd k @
						aneq2d elemEq)
					(!! sxiL_addrHas n i v s k ex ei sv ss sk hn (sxiI_natSet nn) (sxiI_natSet ni)))))
		# Slot table entries: `sxiIs_*` prove one disjunct of `bk_ins` at sets, `sxiI_*` at classes (premises `h1 .. hn`)
		(define (sxiI-hyps e n)
			(let ((%m236 e))
				(cond
					((and (pair? %m236) (equal? (car %m236) 'wi) (pair? (cdr %m236)) (pair? (cdr (cdr %m236)))
							(null? (cdr (cdr (cdr %m236)))))
						(let* ((a (car (cdr %m236))) (b (car (cdr (cdr %m236)))))
							(cons (list (string->symbol (string-append "h" (mm1-string n))) a)
								(sxiI-hyps b (+ n 1))))) (#true '())
					(else (error "match: no arm matches" %m236)))))
		(define (sxiI-wrap vars stub)
			(mm1-lazy
				(tac-bind (mm1-get-decl stub)
					(lambda (%m241)
						(cond
							((and (pair? %m241) (pair? (cdr %m241)) (pair? (cdr (cdr %m241))) (pair? (cdr (cdr (cdr %m241)))) (pair? (cdr (cdr (cdr (cdr %m241))))))
								(let* ((ret (car (cdr (cdr (cdr (cdr %m241))))))) (tac-bind (tac-bind (sxiL-body vars stub (sxiI-hyps ret 1)) (lambda (%v243) (tac-return (sxiL-uses vars %v243)))) (lambda (%v244) (tac-return (list 'ax_mp 'tru %v244))))))
							(else (mm1-error "match: no arm matches" %m241)))))))
		# Hypothesis `i` of `n` in the context built by `n - 1` uses of `exp`
		(define (sxiI-p n i) (if (= i n) (if (= n 1) 'Lid 'anr) (list 'Lsyl (sxiI-p (- n 1) i) 'anl)))
		# `n` premises curried
		(define (sxiI-exps n body) (if (<= n 1) body (list 'exp (sxiI-exps (- n 1) body))))
		# `E. v` over each of `vs`; `_` leaves the witness to unification
		(define (sxiI-iex vs body)
			(if (null? vs) body
				(list 'Lsyl (if (equal? (car vs) '_) 'iex (list '!! 'iex (car vs))) (sxiI-iex (cdr vs) body))))
		# `ins` path to an operation node, with `inner` proving the operation disjunction
		(define (sxiI-op n inner)
			(sxiI-exps n
				(list 'orld (list 'orld (list 'orld (sxiI-iex '(f a k) (list 'iand (sxiI-p n 1) inner)))))))
		(define (sxiI-qe n i) (list 'iand (sxiI-p n i) (sxiI-p n (+ i 1))))
		(theorem F sxiIs_c64 ((L J M Q E class) (bound f a k l set))
			#"bk_node L J M = ir_op f a k -> f = ir_fConst64 l -> Q = mz -> E = bk_eMovI (bk_reg (pAdd (bk_k L J) M)) l -> bk_ins L J M Q E"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				(sxiI-op 4
					(list 'orld
						(list 'orld (sxiI-iex '(l) (list 'iand (list 'orrd (sxiI-p 4 2)) (sxiI-qe 4 3))))))))
		(theorem F sxiIs_addr ((L J M Q E class) (bound f a k v s set))
			#"bk_node L J M = ir_op f a k -> f = ir_fAddr v s -> Q = mz -> E = bk_eNop -> bk_ins L J M Q E"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				(sxiI-op 4 (list 'orld (list 'orrd (sxiI-iex '(v s) (list 'iand (sxiI-p 4 2) (sxiI-qe 4 3))))))))
		(define (sxiI-bin sel)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (mm1-call sel (list 'iand (sxiI-p 5 3) (sxiI-qe 5 4))) (lambda (%v246) (tac-return (list 'iand (sxiI-p 5 2) %v246))))
								(lambda (%v247) (tac-return (list 'orld %v247))))
							(lambda (%v248) (tac-return (sxiI-iex '(x y) %v248))))
						(lambda (%v249) (tac-return (list 'orrd %v249)))) (lambda (%v250) (tac-return (sxiI-op 5 %v250))))))
		(define (sxiI-eq sel)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (mm1-call sel (sxiI-qe 4 3)) (lambda (%v251) (tac-return (list 'iand (sxiI-p 4 2) %v251))))
								(lambda (%v252) (tac-return (list 'orrd %v252))))
							(lambda (%v253) (tac-return (sxiI-iex '(_ _) %v253))))
						(lambda (%v254) (tac-return (list 'orrd %v254)))) (lambda (%v255) (tac-return (sxiI-op 4 %v255))))))
		(theorem F sxiIs_bin0 ((L J M Q E class) (bound f a k x y set))
			#"bk_node L J M = ir_op f a k -> a = ir_l2 x y -> (f = ir_fAdd64 \/ f = ir_fSub64) \/ f = ir_fEq64 -> Q = mz -> E = bk_eMovR (bk_regOf (bk_k L J) M x) x_rcx -> bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(sxiI-bin (lambda (p) (list 'orld (list 'orld (list 'orld p))))))))
		(theorem F sxiIs_add1 ((L J M Q E class) (bound f a k x y set))
			#"bk_node L J M = ir_op f a k -> a = ir_l2 x y -> f = ir_fAdd64 -> Q = u1 -> E = bk_eAdd (bk_regOf (bk_k L J) M y) x_rcx -> bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(sxiI-bin (lambda (p) (list 'orld (list 'orld (list 'orrd p))))))))
		(theorem F sxiIs_sub1 ((L J M Q E class) (bound f a k x y set))
			#"bk_node L J M = ir_op f a k -> a = ir_l2 x y -> f = ir_fSub64 \/ f = ir_fEq64 -> Q = u1 -> E = bk_eSub (bk_regOf (bk_k L J) M y) x_rcx -> bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(sxiI-bin (lambda (p) (list 'orld (list 'orrd p)))))))
		(theorem F sxiIs_bin2 ((L J M Q E class) (bound f a k x y set))
			#"bk_node L J M = ir_op f a k -> a = ir_l2 x y -> f = ir_fAdd64 \/ f = ir_fSub64 -> Q = u2 -> E = bk_eMovR x_rcx (bk_reg (pAdd (bk_k L J) M)) -> bk_ins L J M Q E"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) (sxiI-bin (lambda (p) (list 'orrd p))))))
		(theorem F sxiIs_eq2 ((L J M Q E class) (bound f a k set))
			#"bk_node L J M = ir_op f a k -> f = ir_fEq64 -> Q = u2 -> E = bk_eMovI (bk_reg (pAdd (bk_k L J) M)) u1 -> bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(sxiI-eq (lambda (p) (list 'orld (list 'orld p)))))))
		(theorem F sxiIs_eq3 ((L J M Q E class) (bound f a k set))
			#"bk_node L J M = ir_op f a k -> f = ir_fEq64 -> Q = Tb1 u1 -> E = bk_eJrcxz (Tb0 (Tb1 (Tb0 (Tb0 u1)))) -> bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9)
					(sxiI-eq (lambda (p) (list 'orld (list 'orrd p)))))))
		(theorem F sxiIs_eq4 ((L J M Q E class) (bound f a k set))
			#"bk_node L J M = ir_op f a k -> f = ir_fEq64 -> Q = u4 -> E = bk_eMovI (bk_reg (pAdd (bk_k L J) M)) mz -> bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (sxiI-eq (lambda (p) (list 'orrd p))))))
		(define (sxiI-exit sel)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind
								(tac-bind (tac-bind (mm1-call sel (sxiI-qe 3 2)) (lambda (%v256) (tac-return (list 'iand (sxiI-p 3 1) %v256)))) (lambda (%v257) (tac-return (sxiI-iex '(x) %v257))))
								(lambda (%v258) (tac-return (list 'orrd %v258))))
							(lambda (%v259) (tac-return (list 'orld %v259))))
						(lambda (%v260) (tac-return (list 'orld %v260)))) (lambda (%v261) (tac-return (sxiI-exps 3 %v261))))))
		(define (sxiI-br sel)
			(mm1-lazy
				(tac-bind
					(tac-bind
						(tac-bind
							(tac-bind (mm1-call sel (sxiI-qe 3 2))
								(lambda (%v262) (tac-return (list 'iand (sxiI-p 3 1) %v262))))
							(lambda (%v263) (tac-return (sxiI-iex '(x x1 a1 x2 a2) %v263))))
						(lambda (%v264) (tac-return (list 'orrd %v264)))) (lambda (%v265) (tac-return (sxiI-exps 3 %v265))))))
		(theorem F sxiIs_exit0 ((L J M Q E class) (bound x set))
			#"bk_node L J M = ir_exit x -> Q = mz -> E = bk_eMovR (bk_regOf (bk_k L J) M x) x_rdi -> bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(sxiI-exit (lambda (p) (list 'orld (list 'orld p)))))))
		(theorem F sxiIs_exit1 ((L J M Q E class) (bound x set))
			#"bk_node L J M = ir_exit x -> Q = u1 -> E = bk_eMovI x_rax x_exitNr -> bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(sxiI-exit (lambda (p) (list 'orld (list 'orrd p)))))))
		(theorem F sxiIs_exit2 ((L J M Q E class) (bound x set))
			#"bk_node L J M = ir_exit x -> Q = u2 -> E = bk_eSys -> bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					(sxiI-exit (lambda (p) (list 'orrd p))))))
		(theorem F sxiIs_jmp ((L J M Q E class) (bound x a set))
			#"bk_node L J M = ir_jmp x a -> bk_jcode L J M x a mz Q E -> bk_ins L J M Q E"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10) '(exp @ orld @ orrd @ Lsyl (!! iex x) @ Lsyl (!! iex a) @ iand anl anr)))
		(theorem F sxiIs_br0 ((L J M Q E class) (bound x x1 a1 x2 a2 set))
			#"bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> Q = mz -> E = bk_eMovR (bk_regOf (bk_k L J) M x) x_rcx -> bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(sxiI-br (lambda (p) (list 'orld (list 'orld (list 'orld p))))))))
		(theorem F sxiIs_br1 ((L J M Q E class) (bound x x1 a1 x2 a2 set))
			#"bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> Q = u1 -> E = bk_eJrcxz (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb0 u1)))) (bk_len a1)) (Tb0 (Tb0 (Tb1 (Tb1 u1))))) -> bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
					(sxiI-br (lambda (p) (list 'orld (list 'orld (list 'orrd p))))))))
		(theorem F sxiIs_brJ1 ((L J M Q E class) (bound x x1 a1 x2 a2 set))
			#"bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> bk_jcode L J M x1 a1 u2 Q E -> bk_ins L J M Q E"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				'(exp @ orrd @ Lsyl (!! iex x) @ Lsyl (!! iex x1) @ Lsyl (!! iex a1) @ Lsyl (!! iex x2) @ Lsyl
					(!! iex a2) @ iand anl @ orld @ orrd anr)))
		(theorem F sxiIs_brJ2 ((L J M Q E class) (bound x x1 a1 x2 a2 set))
			#"bk_node L J M = ir_br x (ir_jmp x1 a1) (ir_jmp x2 a2) -> bk_jcode L J M x2 a2 (pAdd u2 (bk_jsz a1)) Q E -> bk_ins L J M Q E"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				'(exp @ orrd @ Lsyl (!! iex x) @ Lsyl (!! iex x1) @ Lsyl (!! iex a1) @ Lsyl (!! iex x2) @ Lsyl
					(!! iex a2) @ iand anl @ orrd anr)))
		(theorem F sxiI_c64
			((L J M F A K Lt Q E class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(sl #"ir_isSet Lt") (h1 #"bk_node L J M = ir_op F A K") (h2 #"F = ir_fConst64 Lt")
				(h3 #"Q = mz") (h4 #"E = bk_eMovI (bk_reg (pAdd (bk_k L J) M)) Lt"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((f F sf) (a A sa) (k K sk) (l Lt sl)) 'sxiIs_c64)))
		(theorem F sxiI_addr
			((L J M F A K V S Q E class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(sv #"ir_isSet V") (ss #"ir_isSet S") (h1 #"bk_node L J M = ir_op F A K")
				(h2 #"F = ir_fAddr V S") (h3 #"Q = mz") (h4 #"E = bk_eNop"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((f F sf) (a A sa) (k K sk) (v V sv) (s S ss)) 'sxiIs_addr)))
		(theorem F sxiI_bin0
			((L J M F A K X Y Q E class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(sx #"ir_isSet X") (sy #"ir_isSet Y") (h1 #"bk_node L J M = ir_op F A K")
				(h2 #"A = ir_l2 X Y") (h3 #"(F = ir_fAdd64 \/ F = ir_fSub64) \/ F = ir_fEq64") (h4 #"Q = mz")
				(h5 #"E = bk_eMovR (bk_regOf (bk_k L J) M X) x_rcx"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((f F sf) (a A sa) (k K sk) (x X sx) (y Y sy)) 'sxiIs_bin0)))
		(theorem F sxiI_add1
			((L J M F A K X Y Q E class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(sx #"ir_isSet X") (sy #"ir_isSet Y") (h1 #"bk_node L J M = ir_op F A K")
				(h2 #"A = ir_l2 X Y") (h3 #"F = ir_fAdd64") (h4 #"Q = u1")
				(h5 #"E = bk_eAdd (bk_regOf (bk_k L J) M Y) x_rcx"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((f F sf) (a A sa) (k K sk) (x X sx) (y Y sy)) 'sxiIs_add1)))
		(theorem F sxiI_sub1
			((L J M F A K X Y Q E class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(sx #"ir_isSet X") (sy #"ir_isSet Y") (h1 #"bk_node L J M = ir_op F A K")
				(h2 #"A = ir_l2 X Y") (h3 #"F = ir_fSub64 \/ F = ir_fEq64") (h4 #"Q = u1")
				(h5 #"E = bk_eSub (bk_regOf (bk_k L J) M Y) x_rcx"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((f F sf) (a A sa) (k K sk) (x X sx) (y Y sy)) 'sxiIs_sub1)))
		(theorem F sxiI_bin2
			((L J M F A K X Y Q E class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(sx #"ir_isSet X") (sy #"ir_isSet Y") (h1 #"bk_node L J M = ir_op F A K")
				(h2 #"A = ir_l2 X Y") (h3 #"F = ir_fAdd64 \/ F = ir_fSub64") (h4 #"Q = u2")
				(h5 #"E = bk_eMovR x_rcx (bk_reg (pAdd (bk_k L J) M))"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((f F sf) (a A sa) (k K sk) (x X sx) (y Y sy)) 'sxiIs_bin2)))
		(theorem F sxiI_eq2
			((L J M F A K Q E class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(h1 #"bk_node L J M = ir_op F A K") (h2 #"F = ir_fEq64") (h3 #"Q = u2")
				(h4 #"E = bk_eMovI (bk_reg (pAdd (bk_k L J) M)) u1"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((f F sf) (a A sa) (k K sk)) 'sxiIs_eq2)))
		(theorem F sxiI_eq3
			((L J M F A K Q E class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(h1 #"bk_node L J M = ir_op F A K") (h2 #"F = ir_fEq64") (h3 #"Q = Tb1 u1")
				(h4 #"E = bk_eJrcxz (Tb0 (Tb1 (Tb0 (Tb0 u1))))"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((f F sf) (a A sa) (k K sk)) 'sxiIs_eq3)))
		(theorem F sxiI_eq4
			((L J M F A K Q E class) (sf #"ir_isSet F") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(h1 #"bk_node L J M = ir_op F A K") (h2 #"F = ir_fEq64") (h3 #"Q = u4")
				(h4 #"E = bk_eMovI (bk_reg (pAdd (bk_k L J) M)) mz"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((f F sf) (a A sa) (k K sk)) 'sxiIs_eq4)))
		(theorem F sxiI_exit0
			((L J M X Q E class) (sx #"ir_isSet X") (h1 #"bk_node L J M = ir_exit X") (h2 #"Q = mz")
				(h3 #"E = bk_eMovR (bk_regOf (bk_k L J) M X) x_rdi"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((x X sx)) 'sxiIs_exit0)))
		(theorem F sxiI_exit1
			((L J M X Q E class) (sx #"ir_isSet X") (h1 #"bk_node L J M = ir_exit X") (h2 #"Q = u1")
				(h3 #"E = bk_eMovI x_rax x_exitNr"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((x X sx)) 'sxiIs_exit1)))
		(theorem F sxiI_exit2
			((L J M X Q E class) (sx #"ir_isSet X") (h1 #"bk_node L J M = ir_exit X") (h2 #"Q = u2")
				(h3 #"E = bk_eSys"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((x X sx)) 'sxiIs_exit2)))
		(theorem F sxiI_jmp
			((L J M X A Q E class) (sx #"ir_isSet X") (sa #"ir_isSet A") (h1 #"bk_node L J M = ir_jmp X A")
				(h2 #"bk_jcode L J M X A mz Q E"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((x X sx) (a A sa)) 'sxiIs_jmp)))
		(theorem F sxiI_br0
			((L J M X X1 A1 X2 A2 Q E class) (sx #"ir_isSet X") (s1 #"ir_isSet X1") (t1 #"ir_isSet A1")
				(s2 #"ir_isSet X2") (t2 #"ir_isSet A2")
				(h1 #"bk_node L J M = ir_br X (ir_jmp X1 A1) (ir_jmp X2 A2)") (h2 #"Q = mz")
				(h3 #"E = bk_eMovR (bk_regOf (bk_k L J) M X) x_rcx"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((x X sx) (x1 X1 s1) (a1 A1 t1) (x2 X2 s2) (a2 A2 t2)) 'sxiIs_br0)))
		(theorem F sxiI_br1
			((L J M X X1 A1 X2 A2 Q E class) (sx #"ir_isSet X") (s1 #"ir_isSet X1") (t1 #"ir_isSet A1")
				(s2 #"ir_isSet X2") (t2 #"ir_isSet A2")
				(h1 #"bk_node L J M = ir_br X (ir_jmp X1 A1) (ir_jmp X2 A2)") (h2 #"Q = u1")
				(h3
					#"E = bk_eJrcxz (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb0 u1)))) (bk_len A1)) (Tb0 (Tb0 (Tb1 (Tb1 u1)))))"))
			#"bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
					(sxiI-wrap '((x X sx) (x1 X1 s1) (a1 A1 t1) (x2 X2 s2) (a2 A2 t2)) 'sxiIs_br1))))
		(theorem F sxiI_brJ1
			((L J M X X1 A1 X2 A2 Q E class) (sx #"ir_isSet X") (s1 #"ir_isSet X1") (t1 #"ir_isSet A1")
				(s2 #"ir_isSet X2") (t2 #"ir_isSet A2")
				(h1 #"bk_node L J M = ir_br X (ir_jmp X1 A1) (ir_jmp X2 A2)")
				(h2 #"bk_jcode L J M X1 A1 u2 Q E"))
			#"bk_ins L J M Q E"
			(mm1-proof (sxiI-wrap '((x X sx) (x1 X1 s1) (a1 A1 t1) (x2 X2 s2) (a2 A2 t2)) 'sxiIs_brJ1)))
		(theorem F sxiI_brJ2
			((L J M X X1 A1 X2 A2 Q E class) (sx #"ir_isSet X") (s1 #"ir_isSet X1") (t1 #"ir_isSet A1")
				(s2 #"ir_isSet X2") (t2 #"ir_isSet A2")
				(h1 #"bk_node L J M = ir_br X (ir_jmp X1 A1) (ir_jmp X2 A2)")
				(h2 #"bk_jcode L J M X2 A2 (pAdd u2 (bk_jsz A1)) Q E"))
			#"bk_ins L J M Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(sxiI-wrap '((x X sx) (x1 X1 s1) (a1 A1 t1) (x2 X2 s2) (a2 A2 t2)) 'sxiIs_brJ2))))
		# Slot counts at classes
		(theorem F sxiL_szC64
			((L J M Lt A K class) (sl #"ir_isSet Lt") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(h #"bk_node L J M = ir_op (ir_fConst64 Lt) A K"))
			#"bk_size L J M = u1"
			(mm1-proof
				(sx-by
					'(!! sxiL_sizeK1 l v s _ sa sk h
						(ax_mp (ax_mp sl (!! eximi l (Lsyl sxik_ir_pair1 Teqcom))) (Lsyl orl orr))))))
		(theorem F sxiL_szAddr
			((L J M V S A K class) (sv #"ir_isSet V") (ss #"ir_isSet S") (sa #"ir_isSet A") (sk #"ir_isSet K")
				(h #"bk_node L J M = ir_op (ir_fAddr V S) A K"))
			#"bk_size L J M = u1"
			(mm1-proof
				(tac-bind
					(tac-bind (sxic-c '(ir_fAddr (cv v) (cv s)) '((v anl) (s anr)))
						(lambda (%u266)
							(tac-return
								`(!! sxiL_sizeK1 l v s _ sa sk h (ax_mp (ax_mp sv (!! eximi v (Lmpd (La1i ss) (!! eximd s (exp (opsSym ,%u266)))))) orr)))))
					(lambda (%v267) (sx-by %v267)))))
		(theorem F sxiL_jsz1 ((X class) (sx #"ir_isSet X")) #"bk_jsz (ir_l1 X) = u4"
			`(Teqtr (Taddeq1 (Tb0eq (bk_listLen (sxa_l1list sx)))) ,(bkAdd 2 2)))
		(theorem F sxiL_jsz2 ((X Y class) (sx #"ir_isSet X") (sy #"ir_isSet Y"))
			#"bk_jsz (ir_l2 X Y) = Tb0 (Tb1 u1)"
			`(Teqtr (Taddeq1 (Tb0eq (bk_listLen (sxa_l2list sx sy)))) ,(bkAdd 4 2)))
		(define (sxiB-nd j a) (string->symbol (string-append "sxiB_nd" (mm1-string j) "_" (mm1-string a))))
		# `finiteNat i -> paLT i N -> P` from `here a: finiteNat i -> i = a -> P` for each `a < N`
		(define (sxiB-below n here)
			(if (= n 0) '(sxiL_none indNatCv)
				`(sxiL_split ,(bkNat (- n 1)) ,(bkSuc (- n 1)) indNatCv ,(here (- n 1))
					,(sxiB-below (- n 1) here))))
		(define (sxiB-below%m n here)
			(mm1-lazy
				(if (= n 0) (tac-return '(sxiL_none indNatCv))
					(tac-bind (mm1-call here (- n 1))
						(lambda (%u268)
							(tac-bind (sxiB-below%m (- n 1) here)
								(lambda (%u269) (tac-return `(sxiL_split ,(bkNat (- n 1)) ,(bkSuc (- n 1)) indNatCv ,%u268 ,%u269)))))))))
		# Jump code entries
		(theorem F sxiJ_1
			((L J M X A O Q E T class) (nt #"pNat T") (lt #"paLT T (bk_len A)") (q #"Q = pAdd O T")
				(e #"E = bk_eMovR (bk_regOf (bk_k L J) M (bk_at A T)) (bk_reg (pAdd (pAdd (bk_k L J) M) T))"))
			#"bk_jcode L J M X A O Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(tac-bind
						(sxic-c
							'(bk_eMovR (bk_regOf (bk_k L J) M (bk_at A (cv t)))
								(bk_reg (pAdd (pAdd (bk_k L J) M) (cv t)))) '((t Lid)))
						(lambda (%u270)
							(tac-return
								`(ax_mp (ax_mp (sxiI_natSet nt) (!! eximi t (iand (iand (iand (bytes_catFin (La1i nt) Teqcom) (mpbird word_ltCongL (La1i lt))) (mEqTrd (La1i q) (Taddeq2d Teqcom))) (mEqTrd (La1i e) (opsSym ,%u270))))) (Lsyl orl (Lsyl orl orl)))))))))
		(theorem F sxiJ_2
			((L J M X A O Q E T class) (nt #"pNat T") (lt #"paLT T (bk_len A)")
				(q #"Q = pAdd O (pAdd (bk_len A) T)")
				(e #"E = bk_eMovR (bk_reg (pAdd (pAdd (bk_k L J) M) T)) (bk_reg T)"))
			#"bk_jcode L J M X A O Q E"
			(mm1-proof
				(mm1-with-dummies (aux1 aux2 aux3 aux4)
					(tac-bind
						(sxic-c '(bk_eMovR (bk_reg (pAdd (pAdd (bk_k L J) M) (cv t))) (bk_reg (cv t)))
							'((t Lid)))
						(lambda (%u272)
							(tac-return
								`(ax_mp (ax_mp (sxiI_natSet nt) (!! eximi t (iand (iand (iand (bytes_catFin (La1i nt) Teqcom) (mpbird word_ltCongL (La1i lt))) (mEqTrd (La1i q) (Taddeq2d (Taddeq2d Teqcom)))) (mEqTrd (La1i e) (opsSym ,%u272))))) (Lsyl orl (Lsyl orl orr)))))))))
		(theorem F sxiJ_3
			((L J M X A O Q E class) (q #"Q = pAdd O (Tb0 (bk_len A))")
				(e #"E = bk_eMovI x_rcx (bk_addr (bk_bs L (bk_tgt L J M X)))"))
			#"bk_jcode L J M X A O Q E"
			(with-dummies (aux1) '(ax_mp (iani q e) (Lsyl orl orr))))
		(theorem F sxiJ_4
			((L J M X A O Q E class) (q #"Q = pAdd O (pAdd (Tb0 (bk_len A)) u1)") (e #"E = bk_eJmp"))
			#"bk_jcode L J M X A O Q E"
			(with-dummies (aux1) '(ax_mp (iani q e) orr)))
		# The block a jump names, from the code value of its `addr` result
		(theorem F sxiL_tgt
			((J M X V N class) (hv #"bk_addrOf sx_L J M X = V") (hn #"V = bk_num N") (nn #"pNat N")
				(lt #"paLT N u4"))
			#"bk_tgt sx_L J M X = N"
			(mm1-proof
				(let*
					((wb '(iand anl (mpbird (Lsyl word_ltCongL anr) (La1i (mpbir (ordLtCongR sxv_nb) lt))))))
					(refine
						`(ax_mp
							(!! ax_gen y
								(ibid (exp (Lmpd (mEqTrd (opsSym (Lsyl sxa_bvNum anrl)) (mEqTrd anrr (La1i (Teqtr hv hn)))) (sylc bk_numInj (Lsyl indNatCv anl) (La1i nn)))) (exp (iand ,wb (mEqTrd (Lsyl sxa_bvNum ,wb) (mEqTrd (Lsyl sxik_bk_num0 anr) (La1i (Teqcom (Teqtr hv hn)))))))))
							(ax_mp nn
								(!! sxiL_the j y (aneqd xBelowIdx (Lsyl Teqeq1 (Lsyl sxik_bk_bv1 (bi2i mSetEq)))))))))))
		# `~ A = u1` from `A = C` with `1 < C`
		(theorem F sxiL_ne1 ((A C class) (e #"A = C") (lt #"paLT u1 C")) #"~ A = u1"
			'(mt (Teqtr (Teqcom e)) (mt Teqcom (bkT_neOf tu1 lt))))
		# NOP runs: `bk_pad (A + B)` is `bk_pad A` followed by `bk_pad B`
		(theorem F sxiP_body ((A B class) (i b set) (bound k set) (na #"pNat A") (nb #"pNat B"))
			#"(word_below (pAdd A B) i /\ b = bk_nopB) <-> ((word_below A i /\ b = bk_nopB) \/ E. k ((word_below B k /\ b = bk_nopB) /\ pAdd A k = i))"
			'(ibii
				(Lmpd (sylc word_compare (Lsyl indNatCv anll) (La1i na))
					(eord
						(syl6 orr
							(!! eximd k
								(exp (iand (iand (iand anrl (bytes_catUnshift (La1i na) (Lsyl indNatCv anrl) (La1i nb) anrr (Lsyl anlr anl))) (Lsyl anr anl)) anrr))))
						(exp (orld (iand (iand (Lsyl anll anl) anr) (Lsyl anr anl))))))
				(ax_mp tru
					(eord
						(La1i
							(iand (iand anll (Lmpd anlr (sylc wrW_ltAddR (Lsyl indNatCv anll) (La1i nb)))) anr))
						(La1i
							(!! eex k
								(iand (iand (bytes_catFin (sylc pAddNat (La1i na) (Lsyl indNatCv an3l)) anr) (mpbid (Lsyl word_ltCongL anr) (Lmpd anllr (sylc wrW_ltAddL (Lsyl indNatCv an3l) (La1i na))))) anlr)))))))
		(theorem F sxiP_split ((A B class) (na #"pNat A") (nb #"pNat B"))
			#"bk_pad (pAdd A B) = bytes_cat (bk_pad A) A (bk_pad B)"
			'(ax_mp tru
				(!! mAbsCond aux1
					(exeqd
						(exeqd
							(aneq2d (La1i (bitr (! sxiP_body _ _ aux2 aux3 aux4 na nb) (ax_mp tru (oreqd (La1i (bicom bkE_padAt)) (exeqd (aneq1d (La1i (bicom bkE_padAt))))))))))))))
		(theorem F sxiP_one () #"bk_pad u1 = bytes_one bk_nopB"
			`(ax_mp tru
				(!! mAbsCond aux1
					(!! exeqd aux3
						(!! exeqd aux2
							(aneq2d (La1i (aneq1i (ibii (sylc sxa_lt1 (Lsyl indNatCv anl) anr) (iand (bytes_catFin (La1i pZeroNat) Teqcom) (mpbird word_ltCongL (La1i ,(bkLt 0 1)))))))))))))
		# The code as a fold over the slots: the first `N` slots
		(def F local sxiC_pre ((E N class) (dummy b i j k set)) class
			#"relationClass i b (E. k E. j ((word_below N k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at E k) j b)))")
		(theorem F sxiC_preCong ((E N N2 class)) #"N = N2 -> sxiC_pre E N = sxiC_pre E N2"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) (sxic-cong 'sxiC_pre 1))))
		(theorem F sxiC_belCong ((A B N class)) #"A = B -> (bkE_bel A N <-> bkE_bel B N)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (sxic-cong 'bkE_bel 0))))
		(theorem F sxiC_bit ((E N class) (i b set) (bound k j set))
			#"bytes_at (sxiC_pre E N) i b <-> E. k E. j ((word_below N k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at E k) j b))"
			'(!! relationAt x y @ exp @ !! exeqd k @ !! exeqd j @ aneq2d @ aneqd
				(Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl)) (Lsyl edgeR anr)))
		(theorem F sxiC_body
			((E N class) (bound i b k j set) (nn #"pNat N") (bel #"bkE_bel (x_at E N) bk_ten"))
			#"E. k E. j ((word_below (ms N) k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at E k) j b)) <-> (E. k E. j ((word_below N k /\ word_below bk_ten j) /\ (pAdd (pMul bk_ten k) j = i /\ bytes_at (x_at E k) j b)) \/ E. j (bytes_at (x_at E N) j b /\ pAdd (pMul bk_ten N) j = i))"
			(let* ((ls '(sylc sxv_ltSucc (Lsyl indNatCv (Lsyl anl anll)) (La1i nn))))
				(let*
					((split
							`(Lmpd (mpbid ,ls (Lsyl anr anll))
								(eord (exp (orld (iand (iand (iand (Lsyl anl (Lsyl anll anl)) anr) (Lsyl anlr anl)) (Lsyl anr anl)))) (exp (orrd (iand anr (iand (mpbid (Lsyl wrW_atCongM (Lsyl x_atCong anr)) (Lsyl anrr anl)) (mEqTrd (opsSym (Lsyl Taddeq1 (Lsyl Tmuleq2 anr))) (Lsyl anrl anl)))))))))
						(low '(ax_mp tru (eord (La1i orl) (La1i (Lsyl orr (!! eex k (!! eximi j anr))))))))
					`(ibii
						(Lsyl ,low
							(Lsyl (bi1i exor) (Lsyl (!! eximi k (bi1i exor)) (!! eximi k (!! eximi j ,split)))))
						(ax_mp tru
							(eord
								(La1i (!! eximi k (!! eximi j (iand (iand (iand (Lsyl anl anll) (mpbird ,ls (orld (Lsyl anr anll)))) anlr) anr))))
								(La1i (Lsyl excom (!! eximi j (Lmpd (La1i (sxiI_natSet nn)) (!! eximd k (exp (iand (iand (iand (bytes_catFin (La1i nn) (Lsyl Teqcom anr)) (mpbird (Lsyl word_ltCongL anr) (La1i (ordLtSuccSelf nn)))) (Lsyl (ax_mp bel bkE_belUse) (Lsyl anl anl))) (iand (mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq2 anr)) (Lsyl anr anl)) (mpbird (Lsyl wrW_atCongM (Lsyl x_atCong anr)) (Lsyl anl anl))))))))))))))))
		(theorem F sxiC_succ ((E N class) (nn #"pNat N") (bel #"bkE_bel (x_at E N) bk_ten"))
			#"sxiC_pre E (ms N) = bytes_cat (sxiC_pre E N) (pMul bk_ten N) (x_at E N)"
			'(ax_mp tru
				(!! mAbsCond aux1
					(exeqd
						(exeqd
							(aneq2d (La1i (bitr (!! sxiC_body aux2 aux3 aux4 aux5 nn bel) (ax_mp tru (oreqd (La1i (bicom sxiC_bit)) biidd))))))))))
		(theorem F sxiC_zero ((E class)) #"sxiC_pre E mz = bytes_empty"
			'(!! ax_gen z
				(ibii
					(Lsyl
						(!! eex a
							(!! eex b (Lsyl (!! eex k (!! eex j (Lsyl (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anl)) anr) (Lsyl anl anl)))) anr)))
						(bi1i relationBit)) (sylc absurd (La1i mNoBits) Lid))))
		# `bk_pad n` is the NOP tree of the `sx_pad` defs (`sum/elf`)
		(define (sxiP-pf n)
			(if (= n 1) 'sxiP_one
				(let* ((h (quotient n 2)))
					`(Teqtr (sxik_bk_pad0 (Teqcom ,(bkAdd h (- n h))))
						(Teqtr (sxiP_split ,(bkNat h) ,(bkNat (- n h)))
							(Teqtr (sxik_bytes_cat0 ,(sxiP-pf h)) (sxik_bytes_cat2 ,(sxiP-pf (- n h)))))))))
		(theorem F sxiP_7 () #"bk_pad (Tb1 (Tb1 u1)) = sx_pad7"
			(sxiP-pf 7))
		(theorem F sxiP_8 () #"bk_pad u8 = sx_pad8"
			(sxiP-pf 8))
		(theorem F sxiP_10 () #"bk_pad bk_ten = sx_pad10"
			(sxiP-pf 10))
		# Octets
		(theorem F sxiW_hiEq ((A B class)) #"A = B -> wr_hi A = wr_hi B"
			'(bkC_hi Lid))
		(theorem F sxiW_loEq ((A B class)) #"A = B -> wr_lo A = wr_lo B"
			'(bkC_lo Lid))
		(theorem F sxiE_e3 ((B C D B2 D2 class) (hb #"B = B2") (hd #"D = D2"))
			#"bk_e3 B C D = bytes_cat (bytes_cat (bytes_cat (bytes_one B2) (Tb1 mz) (bytes_one C)) (Tb0 (Tb1 mz)) (bytes_one D2)) (Tb1 (Tb1 mz)) sx_pad7"
			'(Teqtr (ax_mp tru (bkC_e3 (La1i hb) (La1i hd))) (sxik_bytes_cat2 sxiP_7)))
		(theorem F sxiE_e2 ((B C class))
			#"bk_e2 B C = bytes_cat (bytes_cat (bytes_one B) (Tb1 mz) (bytes_one C)) (Tb0 (Tb1 mz)) sx_pad8"
			'(sxik_bytes_cat2 sxiP_8))
		(theorem F sxiE_movI
			((G X B0 B1 W class) (h0 #"a64_rex mz (bk_hi G) = B0") (h1 #"pAdd x_movRax (bk_lo G) = B1")
				(hw #"wr_le64 X = W"))
			#"bk_eMovI G X = bytes_cat (bytes_cat (bytes_one B0) (Tb1 mz) (bytes_one B1)) (Tb0 (Tb1 mz)) W"
			'(Teqtr
				(sxik_bytes_cat0
					(Teqtr (sxik_bytes_cat0 (sxik_bytes_one0 h0)) (sxik_bytes_cat2 (sxik_bytes_one0 h1))))
				(sxik_bytes_cat2 hw)))
		# An empty prefix is no prefix
		(theorem F sxiH_catE ((X N class) (s #"bytes_seq X N")) #"bytes_cat bytes_empty mz X = X"
			(mm1-proof
				(let* ((bnd '(ax_mp s xSqBound)))
					(refine
						`(ax_mp
							(!! ax_gen i
								(!! ax_gen b (ibii (Lsyl (ax_mp tru (eord (La1i (ax_mp bytes_emptyAt absurd)) (La1i (!! eex j (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) (mEqTrd (opsSym (Dadd01 (Lsyl indNatCv (Lsyl anl (Lsyl ,bnd anl))))) anr))) anl))))) (bi1i bytes_catAt)) (Lsyl (bi2i bytes_catAt) (Lsyl orr (Lmpd (La1i (!! bkT_cp j)) (!! eximd j (exp (iand (mpbird (Lsyl edgeL anr) anl) (mEqTrd (Dadd01 (Lsyl indNatCv (mpbird (Lsyl bFin anr) (Lsyl anl (Lsyl ,bnd anl))))) (Lsyl (bi2i mSetEq) anr)))))))))))
							(ax_mp s
								(ax_mp (mpbi (xSqCong (Tadd01 (xSqNat s))) (bytes_catSeq bytes_emptySeq s)) bytes_ext)))))))
		# Block facts of `sum`: nodes, parameter counts, terminators, slot counts and offsets
		(theorem F sxiB_nd0_0 ()
			#"bk_node sx_L mz mz = (ir_op (ir_fConst64 c3) cz (ir_op (ir_fConst64 cz) cz (ir_op (ir_fAddr ir_n1 sx_sigL) cz (ir_jmp cz (ir_l2 ir_n1 ir_n2)))))"
			(mm1-proof (sx-by '(Teqtr bk_nodeZero (ax_mp sxa_at0 (sxa_atBody _ _ _))))))
		(theorem F sxiB_nd0_1 ()
			#"bk_node sx_L mz (Tb1 mz) = (ir_op (ir_fConst64 cz) cz (ir_op (ir_fAddr ir_n1 sx_sigL) cz (ir_jmp cz (ir_l2 ir_n1 ir_n2))))"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 0) ,(bkSuc 0) _ _ _ sxiB_nd0_0))))
		(theorem F sxiB_nd0_2 ()
			#"bk_node sx_L mz (Tb0 (Tb1 mz)) = (ir_op (ir_fAddr ir_n1 sx_sigL) cz (ir_jmp cz (ir_l2 ir_n1 ir_n2)))"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 1) ,(bkSuc 1) _ _ _ sxiB_nd0_1))))
		(theorem F sxiB_nd0_3 () #"bk_node sx_L mz (Tb1 (Tb1 mz)) = (ir_jmp cz (ir_l2 ir_n1 ir_n2))"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 2) ,(bkSuc 2) _ _ _ sxiB_nd0_2))))
		(theorem F sxiB_k0 () #"bk_k sx_L mz = mz"
			(mm1-proof (sx-by `(ax_mp sxa_at0 ,(sx-kG 'sxa_czList)))))
		(theorem F sxiB_n0 () #"bk_n sx_L mz = (Tb1 (Tb1 mz))"
			(mm1-proof
				(sx-by
					`(sxiL_n ,(bkNat 3) (sxiL_notOpAt _ _ sxiB_nd0_3)
						(sxiL_below
							,(sxiB-below 3
								(lambda (a) `(exp (mpbird (Lsyl sxik_bk_isOp0 (Lsyl sxik_bk_node2 anr)) (La1i (sxiL_isOpAt _ _ _ ,(sxiB-nd 0 a))))))))))))
		(theorem F sxiB_sz0_0 () #"bk_size sx_L mz mz = (Tb1 mz)"
			(mm1-proof (sx-by '(sxiL_szC64 sxv_c3Set _ _ sxiB_nd0_0))))
		(theorem F sxiB_sz0_1 () #"bk_size sx_L mz (Tb1 mz) = (Tb1 mz)"
			(mm1-proof (sx-by '(sxiL_szC64 ir_czIsSet _ _ sxiB_nd0_1))))
		(theorem F sxiB_sz0_2 () #"bk_size sx_L mz (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof (sx-by '(sxiL_szAddr _ _ _ _ sxiB_nd0_2))))
		(theorem F sxiB_sz0_3 () #"bk_size sx_L mz (Tb1 (Tb1 mz)) = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof (sx-by '(Teqtr (sxiL_sizeJmp _ _ sxiB_nd0_3) (sxiL_jsz2 _ _)))))
		(theorem F sxiB_no0_0 () #"bk_no sx_L mz mz = mz"
			'sxiL_no0)
		(theorem F sxiB_no0_1 () #"bk_no sx_L mz (Tb1 mz) = (Tb1 mz)"
			`(sxiL_noS ,(bkNat 0) ,(bkSuc 0) sxiB_no0_0 sxiB_sz0_0 ,(bkAdd 0 1)))
		(theorem F sxiB_no0_2 () #"bk_no sx_L mz (Tb0 (Tb1 mz)) = (Tb0 (Tb1 mz))"
			`(sxiL_noS ,(bkNat 1) ,(bkSuc 1) sxiB_no0_1 sxiB_sz0_1 ,(bkAdd 1 1)))
		(theorem F sxiB_no0_3 () #"bk_no sx_L mz (Tb1 (Tb1 mz)) = (Tb1 (Tb1 mz))"
			`(sxiL_noS ,(bkNat 2) ,(bkSuc 2) sxiB_no0_2 sxiB_sz0_2 ,(bkAdd 2 1)))
		(theorem F sxiB_no0_4 () #"bk_no sx_L mz (Tb0 (Tb0 (Tb1 mz))) = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			`(sxiL_noS ,(bkNat 3) ,(bkSuc 3) sxiB_no0_3 sxiB_sz0_3 ,(bkAdd 3 6)))
		(theorem F sxiB_bsz0 () #"bk_bsz sx_L mz = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			`(sxiL_bsz sxiB_n0 ,(bkSuc 3) sxiB_no0_4))
		(theorem F sxiB_nd1_0 ()
			#"bk_node sx_L (Tb1 mz) mz = (ir_op (ir_fConst64 cz) cz (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_op (ir_fAddr ir_n3 sx_sigD) cz (ir_op (ir_fAddr ir_n2 sx_sigL) cz (ir_br ir_n2 (ir_jmp ir_n1 (ir_l1 ir_n5)) (ir_jmp cz (ir_l2 ir_n5 ir_n4)))))))"
			(mm1-proof (sx-by '(Teqtr bk_nodeZero (ax_mp sxa_at1 (sxa_atBody _ _ _))))))
		(theorem F sxiB_nd1_1 ()
			#"bk_node sx_L (Tb1 mz) (Tb1 mz) = (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_op (ir_fAddr ir_n3 sx_sigD) cz (ir_op (ir_fAddr ir_n2 sx_sigL) cz (ir_br ir_n2 (ir_jmp ir_n1 (ir_l1 ir_n5)) (ir_jmp cz (ir_l2 ir_n5 ir_n4))))))"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 0) ,(bkSuc 0) _ _ _ sxiB_nd1_0))))
		(theorem F sxiB_nd1_2 ()
			#"bk_node sx_L (Tb1 mz) (Tb0 (Tb1 mz)) = (ir_op (ir_fAddr ir_n3 sx_sigD) cz (ir_op (ir_fAddr ir_n2 sx_sigL) cz (ir_br ir_n2 (ir_jmp ir_n1 (ir_l1 ir_n5)) (ir_jmp cz (ir_l2 ir_n5 ir_n4)))))"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 1) ,(bkSuc 1) _ _ _ sxiB_nd1_1))))
		(theorem F sxiB_nd1_3 ()
			#"bk_node sx_L (Tb1 mz) (Tb1 (Tb1 mz)) = (ir_op (ir_fAddr ir_n2 sx_sigL) cz (ir_br ir_n2 (ir_jmp ir_n1 (ir_l1 ir_n5)) (ir_jmp cz (ir_l2 ir_n5 ir_n4))))"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 2) ,(bkSuc 2) _ _ _ sxiB_nd1_2))))
		(theorem F sxiB_nd1_4 ()
			#"bk_node sx_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) = (ir_br ir_n2 (ir_jmp ir_n1 (ir_l1 ir_n5)) (ir_jmp cz (ir_l2 ir_n5 ir_n4)))"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 3) ,(bkSuc 3) _ _ _ sxiB_nd1_3))))
		(theorem F sxiB_k1 () #"bk_k sx_L (Tb1 mz) = (Tb0 (Tb1 mz))"
			(mm1-proof (sx-by `(ax_mp sxa_at1 ,(sx-kG '(sxa_l2list _ _))))))
		(theorem F sxiB_n1 () #"bk_n sx_L (Tb1 mz) = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(sx-by
					`(sxiL_n ,(bkNat 4) (sxiL_notOpAt _ _ sxiB_nd1_4)
						(sxiL_below
							,(sxiB-below 4
								(lambda (a) `(exp (mpbird (Lsyl sxik_bk_isOp0 (Lsyl sxik_bk_node2 anr)) (La1i (sxiL_isOpAt _ _ _ ,(sxiB-nd 1 a))))))))))))
		(theorem F sxiB_sz1_0 () #"bk_size sx_L (Tb1 mz) mz = (Tb1 mz)"
			(mm1-proof (sx-by '(sxiL_szC64 ir_czIsSet _ _ sxiB_nd1_0))))
		(theorem F sxiB_sz1_1 () #"bk_size sx_L (Tb1 mz) (Tb1 mz) = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof (sx-by '(sxiL_sizeK5 _ _ sxiB_nd1_1))))
		(theorem F sxiB_sz1_2 () #"bk_size sx_L (Tb1 mz) (Tb0 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof (sx-by '(sxiL_szAddr _ _ _ _ sxiB_nd1_2))))
		(theorem F sxiB_sz1_3 () #"bk_size sx_L (Tb1 mz) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof (sx-by '(sxiL_szAddr _ _ _ _ sxiB_nd1_3))))
		(theorem F sxiB_sz1_4 () #"bk_size sx_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(sx-by
					`(Teqtr (sxiL_sizeBr _ _ _ _ _ sxiB_nd1_4)
						(Teqtr (Taddeq2 (Teqtr (pAddEq (sxiL_jsz1 _) (sxiL_jsz2 _ _)) ,(bkAdd 4 6)))
							,(bkAdd 2 10))))))
		(theorem F sxiB_no1_0 () #"bk_no sx_L (Tb1 mz) mz = mz"
			'sxiL_no0)
		(theorem F sxiB_no1_1 () #"bk_no sx_L (Tb1 mz) (Tb1 mz) = (Tb1 mz)"
			`(sxiL_noS ,(bkNat 0) ,(bkSuc 0) sxiB_no1_0 sxiB_sz1_0 ,(bkAdd 0 1)))
		(theorem F sxiB_no1_2 () #"bk_no sx_L (Tb1 mz) (Tb0 (Tb1 mz)) = (Tb0 (Tb1 (Tb1 mz)))"
			`(sxiL_noS ,(bkNat 1) ,(bkSuc 1) sxiB_no1_1 sxiB_sz1_1 ,(bkAdd 1 5)))
		(theorem F sxiB_no1_3 () #"bk_no sx_L (Tb1 mz) (Tb1 (Tb1 mz)) = (Tb1 (Tb1 (Tb1 mz)))"
			`(sxiL_noS ,(bkNat 2) ,(bkSuc 2) sxiB_no1_2 sxiB_sz1_2 ,(bkAdd 6 1)))
		(theorem F sxiB_no1_4 () #"bk_no sx_L (Tb1 mz) (Tb0 (Tb0 (Tb1 mz))) = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			`(sxiL_noS ,(bkNat 3) ,(bkSuc 3) sxiB_no1_3 sxiB_sz1_3 ,(bkAdd 7 1)))
		(theorem F sxiB_no1_5 ()
			#"bk_no sx_L (Tb1 mz) (Tb1 (Tb0 (Tb1 mz))) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			`(sxiL_noS ,(bkNat 4) ,(bkSuc 4) sxiB_no1_4 sxiB_sz1_4 ,(bkAdd 8 12)))
		(theorem F sxiB_bsz1 () #"bk_bsz sx_L (Tb1 mz) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			`(sxiL_bsz sxiB_n1 ,(bkSuc 4) sxiB_no1_5))
		(theorem F sxiB_nd2_0 ()
			#"bk_node sx_L (Tb0 (Tb1 mz)) mz = (ir_op ir_fAdd64 (ir_l2 ir_n1 cz) (ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_l2 ir_n2 cz) (ir_op (ir_fAddr ir_n1 sx_sigL) cz (ir_jmp cz (ir_l2 ir_n3 ir_n1))))))"
			(mm1-proof (sx-by '(Teqtr bk_nodeZero (ax_mp sxa_at2 (sxa_atBody _ _ _))))))
		(theorem F sxiB_nd2_1 ()
			#"bk_node sx_L (Tb0 (Tb1 mz)) (Tb1 mz) = (ir_op (ir_fConst64 c1) cz (ir_op ir_fSub64 (ir_l2 ir_n2 cz) (ir_op (ir_fAddr ir_n1 sx_sigL) cz (ir_jmp cz (ir_l2 ir_n3 ir_n1)))))"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 0) ,(bkSuc 0) _ _ _ sxiB_nd2_0))))
		(theorem F sxiB_nd2_2 ()
			#"bk_node sx_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) = (ir_op ir_fSub64 (ir_l2 ir_n2 cz) (ir_op (ir_fAddr ir_n1 sx_sigL) cz (ir_jmp cz (ir_l2 ir_n3 ir_n1))))"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 1) ,(bkSuc 1) _ _ _ sxiB_nd2_1))))
		(theorem F sxiB_nd2_3 ()
			#"bk_node sx_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 mz)) = (ir_op (ir_fAddr ir_n1 sx_sigL) cz (ir_jmp cz (ir_l2 ir_n3 ir_n1)))"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 2) ,(bkSuc 2) _ _ _ sxiB_nd2_2))))
		(theorem F sxiB_nd2_4 ()
			#"bk_node sx_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) = (ir_jmp cz (ir_l2 ir_n3 ir_n1))"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 3) ,(bkSuc 3) _ _ _ sxiB_nd2_3))))
		(theorem F sxiB_k2 () #"bk_k sx_L (Tb0 (Tb1 mz)) = (Tb0 (Tb1 mz))"
			(mm1-proof (sx-by `(ax_mp sxa_at2 ,(sx-kG '(sxa_l2list _ _))))))
		(theorem F sxiB_n2 () #"bk_n sx_L (Tb0 (Tb1 mz)) = (Tb0 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(sx-by
					`(sxiL_n ,(bkNat 4) (sxiL_notOpAt _ _ sxiB_nd2_4)
						(sxiL_below
							,(sxiB-below 4
								(lambda (a) `(exp (mpbird (Lsyl sxik_bk_isOp0 (Lsyl sxik_bk_node2 anr)) (La1i (sxiL_isOpAt _ _ _ ,(sxiB-nd 2 a))))))))))))
		(theorem F sxiB_sz2_0 () #"bk_size sx_L (Tb0 (Tb1 mz)) mz = (Tb1 (Tb1 mz))"
			(mm1-proof (sx-by '(sxiL_sizeK3 _ _ _ sxiB_nd2_0 (ax_mp mEqId orl)))))
		(theorem F sxiB_sz2_1 () #"bk_size sx_L (Tb0 (Tb1 mz)) (Tb1 mz) = (Tb1 mz)"
			(mm1-proof (sx-by '(sxiL_szC64 ir_c1IsSet _ _ sxiB_nd2_1))))
		(theorem F sxiB_sz2_2 () #"bk_size sx_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) = (Tb1 (Tb1 mz))"
			(mm1-proof (sx-by '(sxiL_sizeK3 _ _ _ sxiB_nd2_2 (ax_mp mEqId orr)))))
		(theorem F sxiB_sz2_3 () #"bk_size sx_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof (sx-by '(sxiL_szAddr _ _ _ _ sxiB_nd2_3))))
		(theorem F sxiB_sz2_4 () #"bk_size sx_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) = (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof (sx-by '(Teqtr (sxiL_sizeJmp _ _ sxiB_nd2_4) (sxiL_jsz2 _ _)))))
		(theorem F sxiB_no2_0 () #"bk_no sx_L (Tb0 (Tb1 mz)) mz = mz"
			'sxiL_no0)
		(theorem F sxiB_no2_1 () #"bk_no sx_L (Tb0 (Tb1 mz)) (Tb1 mz) = (Tb1 (Tb1 mz))"
			`(sxiL_noS ,(bkNat 0) ,(bkSuc 0) sxiB_no2_0 sxiB_sz2_0 ,(bkAdd 0 3)))
		(theorem F sxiB_no2_2 () #"bk_no sx_L (Tb0 (Tb1 mz)) (Tb0 (Tb1 mz)) = (Tb0 (Tb0 (Tb1 mz)))"
			`(sxiL_noS ,(bkNat 1) ,(bkSuc 1) sxiB_no2_1 sxiB_sz2_1 ,(bkAdd 3 1)))
		(theorem F sxiB_no2_3 () #"bk_no sx_L (Tb0 (Tb1 mz)) (Tb1 (Tb1 mz)) = (Tb1 (Tb1 (Tb1 mz)))"
			`(sxiL_noS ,(bkNat 2) ,(bkSuc 2) sxiB_no2_2 sxiB_sz2_2 ,(bkAdd 4 3)))
		(theorem F sxiB_no2_4 ()
			#"bk_no sx_L (Tb0 (Tb1 mz)) (Tb0 (Tb0 (Tb1 mz))) = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			`(sxiL_noS ,(bkNat 3) ,(bkSuc 3) sxiB_no2_3 sxiB_sz2_3 ,(bkAdd 7 1)))
		(theorem F sxiB_no2_5 ()
			#"bk_no sx_L (Tb0 (Tb1 mz)) (Tb1 (Tb0 (Tb1 mz))) = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			`(sxiL_noS ,(bkNat 4) ,(bkSuc 4) sxiB_no2_4 sxiB_sz2_4 ,(bkAdd 8 6)))
		(theorem F sxiB_bsz2 () #"bk_bsz sx_L (Tb0 (Tb1 mz)) = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			`(sxiL_bsz sxiB_n2 ,(bkSuc 4) sxiB_no2_5))
		(theorem F sxiB_nd3_0 ()
			#"bk_node sx_L (Tb1 (Tb1 mz)) mz = (ir_op (ir_fConst64 c6) cz (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_exit cz)))"
			(mm1-proof (sx-by '(Teqtr bk_nodeZero (ax_mp sxa_at3 (sxa_atBody _ _ _))))))
		(theorem F sxiB_nd3_1 ()
			#"bk_node sx_L (Tb1 (Tb1 mz)) (Tb1 mz) = (ir_op ir_fEq64 (ir_l2 ir_n1 cz) (ir_exit cz))"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 0) ,(bkSuc 0) _ _ _ sxiB_nd3_0))))
		(theorem F sxiB_nd3_2 () #"bk_node sx_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 mz)) = (ir_exit cz)"
			(mm1-proof (sx-by `(sxiL_nodeS ,(bkNat 1) ,(bkSuc 1) _ _ _ sxiB_nd3_1))))
		(theorem F sxiB_k3 () #"bk_k sx_L (Tb1 (Tb1 mz)) = (Tb1 mz)"
			(mm1-proof (sx-by `(ax_mp sxa_at3 ,(sx-kG '(sxa_l1list _))))))
		(theorem F sxiB_n3 () #"bk_n sx_L (Tb1 (Tb1 mz)) = (Tb0 (Tb1 mz))"
			(mm1-proof
				(sx-by
					`(sxiL_n ,(bkNat 2) (sxiL_notOpAt _ _ sxiB_nd3_2)
						(sxiL_below
							,(sxiB-below 2
								(lambda (a) `(exp (mpbird (Lsyl sxik_bk_isOp0 (Lsyl sxik_bk_node2 anr)) (La1i (sxiL_isOpAt _ _ _ ,(sxiB-nd 3 a))))))))))))
		(theorem F sxiB_sz3_0 () #"bk_size sx_L (Tb1 (Tb1 mz)) mz = (Tb1 mz)"
			(mm1-proof (sx-by '(sxiL_szC64 sxv_c6Set _ _ sxiB_nd3_0))))
		(theorem F sxiB_sz3_1 () #"bk_size sx_L (Tb1 (Tb1 mz)) (Tb1 mz) = (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof (sx-by '(sxiL_sizeK5 _ _ sxiB_nd3_1))))
		(theorem F sxiB_sz3_2 () #"bk_size sx_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 mz)) = (Tb1 (Tb1 mz))"
			(mm1-proof (sx-by '(sxiL_sizeExit _ sxiB_nd3_2))))
		(theorem F sxiB_no3_0 () #"bk_no sx_L (Tb1 (Tb1 mz)) mz = mz"
			'sxiL_no0)
		(theorem F sxiB_no3_1 () #"bk_no sx_L (Tb1 (Tb1 mz)) (Tb1 mz) = (Tb1 mz)"
			`(sxiL_noS ,(bkNat 0) ,(bkSuc 0) sxiB_no3_0 sxiB_sz3_0 ,(bkAdd 0 1)))
		(theorem F sxiB_no3_2 () #"bk_no sx_L (Tb1 (Tb1 mz)) (Tb0 (Tb1 mz)) = (Tb0 (Tb1 (Tb1 mz)))"
			`(sxiL_noS ,(bkNat 1) ,(bkSuc 1) sxiB_no3_1 sxiB_sz3_1 ,(bkAdd 1 5)))
		(theorem F sxiB_no3_3 () #"bk_no sx_L (Tb1 (Tb1 mz)) (Tb1 (Tb1 mz)) = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			`(sxiL_noS ,(bkNat 2) ,(bkSuc 2) sxiB_no3_2 sxiB_sz3_2 ,(bkAdd 6 3)))
		(theorem F sxiB_bsz3 () #"bk_bsz sx_L (Tb1 (Tb1 mz)) = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			`(sxiL_bsz sxiB_n3 ,(bkSuc 2) sxiB_no3_3))
		(theorem F sxiB_bs0 () #"bk_bs sx_L mz = mz"
			'sxiL_bs0)
		(theorem F sxiB_bs1 () #"bk_bs sx_L (Tb1 mz) = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			`(sxiL_bsS ,(bkNat 0) ,(bkSuc 0) sxiB_bs0 sxiB_bsz0 ,(bkAdd 0 9)))
		(theorem F sxiB_bs2 () #"bk_bs sx_L (Tb0 (Tb1 mz)) = (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			`(sxiL_bsS ,(bkNat 1) ,(bkSuc 1) sxiB_bs1 sxiB_bsz1 ,(bkAdd 9 20)))
		(theorem F sxiB_bs3 () #"bk_bs sx_L (Tb1 (Tb1 mz)) = (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			`(sxiL_bsS ,(bkNat 2) ,(bkSuc 2) sxiB_bs2 sxiB_bsz2 ,(bkAdd 29 14)))
		(theorem F sxiB_bs4 () #"bk_bs sx_L (Tb0 (Tb0 (Tb1 mz))) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			`(sxiL_bsS ,(bkNat 3) ,(bkSuc 3) sxiB_bs3 sxiB_bsz3 ,(bkAdd 43 9)))
		(theorem F sxiB_total () #"bk_total sx_L = (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(Teqtr (sxik_bk_bs1 sxv_nb) sxiB_bs4))
		# Code addresses of the blocks
		(theorem F sxiA_base ()
			#"bk_base = (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			`(Teqtr (Teqcom (Teqtr (Taddeq2 (Tmul0 ,(bkNat 10))) (Tadd0 bkE_baseNat)))
				(Teqtr (Teqcom bk_entryNext) (Teqtr (Taddeq1 ,(bkAdd 4194304 120)) ,(bkAdd 4194424 10)))))
		(theorem F sxiA_addr0 ()
			#"bk_addr mz = (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			`(Teqtr (Taddeq1 sxiA_base) (Teqtr (Taddeq2 ,(bkMul 10 0)) ,(bkAdd 4194434 0))))
		(theorem F sxiA_addr1 ()
			#"bk_addr (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			`(Teqtr (Taddeq1 sxiA_base) (Teqtr (Taddeq2 ,(bkMul 10 9)) ,(bkAdd 4194434 90))))
		(theorem F sxiA_addr2 ()
			#"bk_addr (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			`(Teqtr (Taddeq1 sxiA_base) (Teqtr (Taddeq2 ,(bkMul 10 29)) ,(bkAdd 4194434 290))))
		(theorem F sxiA_addr3 ()
			#"bk_addr (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			`(Teqtr (Taddeq1 sxiA_base) (Teqtr (Taddeq2 ,(bkMul 10 43)) ,(bkAdd 4194434 430))))
		# The slot table of `sum`
		(theorem F sxiS_0 () #"x_at (bk_E sx_L) mz = bk_eMovI (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs0 sxiB_no0_0 ,(bkAdd 0 0) ,(bkAdd 0 0))))
						(sxiL_EAt sx_src ,(bkNat 0) (mpbir (ordLtCongR sxv_nb) ,(bkLt 0 4)) ,(bkNat 0)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n0) ,(bkSuc 3))) ,(bkLt 0 4)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz0_0) ,(bkLt 0 1))
							(sxiI_c64 _ _ _ sxv_c3Set sxiB_nd0_0 mEqId mEqId
								(Teqcom (Teqtr (sxik_bk_eMovI0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 sxiB_k0) ,(bkAdd 0 0))) ,(bkAdd 5 0))) (sxik_bk_eMovI1 sxv_c3)))))))))
		(theorem F sxiS_1 () #"x_at (bk_E sx_L) (Tb1 mz) = bk_eMovI (Tb0 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs0 sxiB_no0_1 ,(bkAdd 1 0) ,(bkAdd 0 1))))
						(sxiL_EAt sx_src ,(bkNat 0) (mpbir (ordLtCongR sxv_nb) ,(bkLt 0 4)) ,(bkNat 1)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n0) ,(bkSuc 3))) ,(bkLt 1 4)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz0_1) ,(bkLt 0 1))
							(sxiI_c64 _ _ _ ir_czIsSet sxiB_nd0_1 mEqId mEqId
								(Teqcom (Teqtr (sxik_bk_eMovI0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 sxiB_k0) ,(bkAdd 0 1))) ,(bkAdd 5 1))) (sxik_bk_eMovI1 sxa_ecz)))))))))
		(theorem F sxiS_2 () #"x_at (bk_E sx_L) (Tb0 (Tb1 mz)) = bk_eNop"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs0 sxiB_no0_2 ,(bkAdd 2 0) ,(bkAdd 0 2))))
						(sxiL_EAt sx_src ,(bkNat 0) (mpbir (ordLtCongR sxv_nb) ,(bkLt 0 4)) ,(bkNat 2)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n0) ,(bkSuc 3))) ,(bkLt 2 4)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz0_2) ,(bkLt 0 1))
							(sxiI_addr _ _ _ _ _ sxiB_nd0_2 mEqId mEqId mEqId))))))
		(theorem F sxiS_3 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb1 mz)) = bk_eMovR (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs0 sxiB_no0_3 ,(bkAdd 3 0) ,(bkAdd 0 3))))
						(sxiL_EAt sx_src ,(bkNat 0) (mpbir (ordLtCongR sxv_nb) ,(bkLt 0 4)) ,(bkNat 3)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n0) ,(bkSuc 3))) ,(bkLt 3 4)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz0_3) ,(bkLt 0 6))
							(sxiI_jmp _ _ sxiB_nd0_3
								(sxiJ_1 ,(bkNat 0) (mpbir (ordLtCongR (bk_listLen (sxa_l2list _ _))) ,(bkLt 0 2)) (Teqcom (Teqtr (Taddeq1 mEqId) ,(bkAdd 0 0))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_regOf2 (ax_mp (sxa_l2n0 _ _) (sxa_nthAt _))) (Teqtr (sxiL_regOf ,(bkNat 1) ,(bkNat 1) sxa_i1 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 1 1)) ,(bkAdd 2 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k0) ,(bkAdd 0 3)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k0) ,(bkAdd 0 3)) ,(bkLt 1 3))) ,(bkAdd 5 1)))) (sxik_bk_eMovR1 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k0) ,(bkAdd 0 3))) ,(bkAdd 3 0))) ,(bkAdd 5 3))))))))))))
		(theorem F sxiS_4 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb0 (Tb1 mz))) = bk_eMovR (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs0 sxiB_no0_3 ,(bkAdd 3 1) ,(bkAdd 0 4))))
						(sxiL_EAt sx_src ,(bkNat 0) (mpbir (ordLtCongR sxv_nb) ,(bkLt 0 4)) ,(bkNat 3)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n0) ,(bkSuc 3))) ,(bkLt 3 4)) ,(bkNat 1)
							(mpbir (ordLtCongR sxiB_sz0_3) ,(bkLt 1 6))
							(sxiI_jmp _ _ sxiB_nd0_3
								(sxiJ_1 ,(bkNat 1) (mpbir (ordLtCongR (bk_listLen (sxa_l2list _ _))) ,(bkLt 1 2)) (Teqcom (Teqtr (Taddeq1 mEqId) ,(bkAdd 0 1))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_regOf2 (ax_mp (sxa_l2n1 _ _) (sxa_nthAt _))) (Teqtr (sxiL_regOf ,(bkNat 2) ,(bkNat 0) sxa_i2 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 0 2)) ,(bkAdd 2 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k0) ,(bkAdd 0 3)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k0) ,(bkAdd 0 3)) ,(bkLt 1 3))) ,(bkAdd 5 0)))) (sxik_bk_eMovR1 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k0) ,(bkAdd 0 3))) ,(bkAdd 3 1))) ,(bkAdd 5 4))))))))))))
		(theorem F sxiS_5 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb0 (Tb1 mz))) = bk_eMovR (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs0 sxiB_no0_3 ,(bkAdd 3 2) ,(bkAdd 0 5))))
						(sxiL_EAt sx_src ,(bkNat 0) (mpbir (ordLtCongR sxv_nb) ,(bkLt 0 4)) ,(bkNat 3)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n0) ,(bkSuc 3))) ,(bkLt 3 4)) ,(bkNat 2)
							(mpbir (ordLtCongR sxiB_sz0_3) ,(bkLt 2 6))
							(sxiI_jmp _ _ sxiB_nd0_3
								(sxiJ_2 ,(bkNat 0) (mpbir (ordLtCongR (bk_listLen (sxa_l2list _ _))) ,(bkLt 0 2)) (Teqcom (Teqtr (pAddEq mEqId (Teqtr (Taddeq1 (bk_listLen (sxa_l2list _ _))) ,(bkAdd 2 0))) ,(bkAdd 0 2))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k0) ,(bkAdd 0 3))) ,(bkAdd 3 0))) ,(bkAdd 5 3))) (sxik_bk_eMovR1 ,(bkAdd 5 0)))))))))))
		(theorem F sxiS_6 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb1 (Tb1 mz))) = bk_eMovR (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs0 sxiB_no0_3 ,(bkAdd 3 3) ,(bkAdd 0 6))))
						(sxiL_EAt sx_src ,(bkNat 0) (mpbir (ordLtCongR sxv_nb) ,(bkLt 0 4)) ,(bkNat 3)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n0) ,(bkSuc 3))) ,(bkLt 3 4)) ,(bkNat 3)
							(mpbir (ordLtCongR sxiB_sz0_3) ,(bkLt 3 6))
							(sxiI_jmp _ _ sxiB_nd0_3
								(sxiJ_2 ,(bkNat 1) (mpbir (ordLtCongR (bk_listLen (sxa_l2list _ _))) ,(bkLt 1 2)) (Teqcom (Teqtr (pAddEq mEqId (Teqtr (Taddeq1 (bk_listLen (sxa_l2list _ _))) ,(bkAdd 2 1))) ,(bkAdd 0 3))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k0) ,(bkAdd 0 3))) ,(bkAdd 3 1))) ,(bkAdd 5 4))) (sxik_bk_eMovR1 ,(bkAdd 5 1)))))))))))
		(theorem F sxiS_7 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb1 (Tb1 mz))) = bk_eMovI (Tb1 mz) (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs0 sxiB_no0_3 ,(bkAdd 3 4) ,(bkAdd 0 7))))
						(sxiL_EAt sx_src ,(bkNat 0) (mpbir (ordLtCongR sxv_nb) ,(bkLt 0 4)) ,(bkNat 3)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n0) ,(bkSuc 3))) ,(bkLt 3 4)) ,(bkNat 4)
							(mpbir (ordLtCongR sxiB_sz0_3) ,(bkLt 4 6))
							(sxiI_jmp _ _ sxiB_nd0_3
								(sxiJ_3 (Teqcom (Teqtr (pAddEq mEqId (Tb0eq (bk_listLen (sxa_l2list _ _)))) ,(bkAdd 0 4))) (Teqcom (sxik_bk_eMovI1 (Teqtr (sxik_bk_addr0 (Teqtr (sxik_bk_bs1 (sxiL_tgt (sxiL_addrOf ,(bkNat 0) ,(bkNat 2) sxa_i0 (Teqtr (Taddeq1 ,(bkAdd 2 0)) ,(bkAdd 2 1)) (sxiL_ne1 mEqId ,(bkLt 1 3)) _ _ _ sxiB_nd0_2) sxa_i1 ,(bkNat 1) ,(bkLt 1 4))) sxiB_bs1)) sxiA_addr1))))))))))
		(theorem F sxiS_8 () #"x_at (bk_E sx_L) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = bk_eJmp"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs0 sxiB_no0_3 ,(bkAdd 3 5) ,(bkAdd 0 8))))
						(sxiL_EAt sx_src ,(bkNat 0) (mpbir (ordLtCongR sxv_nb) ,(bkLt 0 4)) ,(bkNat 3)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n0) ,(bkSuc 3))) ,(bkLt 3 4)) ,(bkNat 5)
							(mpbir (ordLtCongR sxiB_sz0_3) ,(bkLt 5 6))
							(sxiI_jmp _ _ sxiB_nd0_3
								(sxiJ_4 (Teqcom (Teqtr (pAddEq mEqId (Teqtr (Taddeq1 (Tb0eq (bk_listLen (sxa_l2list _ _)))) ,(bkAdd 4 1))) ,(bkAdd 0 5))) mEqId)))))))
		(theorem F sxiS_9 () #"x_at (bk_E sx_L) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = bk_eMovI (Tb1 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_0 ,(bkAdd 0 0) ,(bkAdd 9 0))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 0)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 0 5)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz1_0) ,(bkLt 0 1))
							(sxiI_c64 _ _ _ ir_czIsSet sxiB_nd1_0 mEqId mEqId
								(Teqcom (Teqtr (sxik_bk_eMovI0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 0))) ,(bkAdd 5 2))) (sxik_bk_eMovI1 sxa_ecz)))))))))
		(theorem F sxiS_10 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = bk_eMovR (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_1 ,(bkAdd 1 0) ,(bkAdd 9 1))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 1)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 1 5)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz1_1) ,(bkLt 0 5))
							(sxiI_bin0 _ _ _ _ _ sxiB_nd1_1 mEqId (ax_mp mEqId orr) mEqId
								(Teqcom (sxik_bk_eMovR0 (Teqtr (sxiL_regOf ,(bkNat 1) ,(bkNat 1) sxa_i1 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 1 1)) ,(bkAdd 2 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 1)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 1)) ,(bkLt 1 3))) ,(bkAdd 5 1))))))))))
		(theorem F sxiS_11 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = bk_eSub (Tb1 (Tb1 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_1 ,(bkAdd 1 1) ,(bkAdd 9 2))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 1)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 1 5)) ,(bkNat 1)
							(mpbir (ordLtCongR sxiB_sz1_1) ,(bkLt 1 5))
							(sxiI_sub1 _ _ _ _ _ sxiB_nd1_1 mEqId (ax_mp mEqId orr) mEqId
								(Teqcom (sxik_bk_eSub0 (Teqtr (sxiL_regOf ,(bkNat 0) ,(bkNat 2) sxa_i0 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 2 0)) ,(bkAdd 2 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 1)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 1)) ,(bkLt 1 3))) ,(bkAdd 5 2))))))))))
		(theorem F sxiS_12 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = bk_eMovI (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz)"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_1 ,(bkAdd 1 2) ,(bkAdd 9 3))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 1)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 1 5)) ,(bkNat 2)
							(mpbir (ordLtCongR sxiB_sz1_1) ,(bkLt 2 5))
							(sxiI_eq2 _ _ _ sxiB_nd1_1 mEqId mEqId
								(Teqcom (sxik_bk_eMovI0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 1))) ,(bkAdd 5 3))))))))))
		(theorem F sxiS_13 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = bk_eJrcxz (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_1 ,(bkAdd 1 3) ,(bkAdd 9 4))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 1)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 1 5)) ,(bkNat 3)
							(mpbir (ordLtCongR sxiB_sz1_1) ,(bkLt 3 5))
							(sxiI_eq3 _ _ _ sxiB_nd1_1 mEqId mEqId mEqId))))))
		(theorem F sxiS_14 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) = bk_eMovI (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_1 ,(bkAdd 1 4) ,(bkAdd 9 5))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 1)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 1 5)) ,(bkNat 4)
							(mpbir (ordLtCongR sxiB_sz1_1) ,(bkLt 4 5))
							(sxiI_eq4 _ _ _ sxiB_nd1_1 mEqId mEqId
								(Teqcom (sxik_bk_eMovI0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 1))) ,(bkAdd 5 3))))))))))
		(theorem F sxiS_15 () #"x_at (bk_E sx_L) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) = bk_eNop"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_2 ,(bkAdd 6 0) ,(bkAdd 9 6))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 2)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 2 5)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz1_2) ,(bkLt 0 1))
							(sxiI_addr _ _ _ _ _ sxiB_nd1_2 mEqId mEqId mEqId))))))
		(theorem F sxiS_16 () #"x_at (bk_E sx_L) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = bk_eNop"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_3 ,(bkAdd 7 0) ,(bkAdd 9 7))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 3)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 3 5)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz1_3) ,(bkLt 0 1))
							(sxiI_addr _ _ _ _ _ sxiB_nd1_3 mEqId mEqId mEqId))))))
		(theorem F sxiS_17 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = bk_eMovR (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz)"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_4 ,(bkAdd 8 0) ,(bkAdd 9 8))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz1_4) ,(bkLt 0 12))
							(sxiI_br0 _ _ _ _ _ sxiB_nd1_4 mEqId
								(Teqcom (sxik_bk_eMovR0 (Teqtr (sxiL_regOf ,(bkNat 2) ,(bkNat 3) sxa_i2 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 3 2)) ,(bkAdd 5 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4)) ,(bkLt 1 6))) ,(bkAdd 5 3))))))))))
		(theorem F sxiS_18 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = bk_eJrcxz (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_4 ,(bkAdd 8 1) ,(bkAdd 9 9))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 1)
							(mpbir (ordLtCongR sxiB_sz1_4) ,(bkLt 1 12))
							(sxiI_br1 _ _ _ _ _ sxiB_nd1_4 mEqId
								(Teqcom (sxik_bk_eJrcxz0 (Teqtr (Taddeq1 (Teqtr (Tmuleq2 (bk_listLen (sxa_l1list _))) ,(bkMul 20 1))) ,(bkAdd 20 28))))))))))
		(theorem F sxiS_19 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = bk_eMovR (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_4 ,(bkAdd 8 2) ,(bkAdd 9 10))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 2)
							(mpbir (ordLtCongR sxiB_sz1_4) ,(bkLt 2 12))
							(sxiI_brJ1 _ _ _ _ _ sxiB_nd1_4
								(sxiJ_1 ,(bkNat 0) (mpbir (ordLtCongR (bk_listLen (sxa_l1list _))) ,(bkLt 0 1)) (Teqcom (Teqtr (Taddeq1 mEqId) ,(bkAdd 2 0))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_regOf2 (ax_mp (sxa_l1n0 _) (sxa_nthAt _))) (Teqtr (sxiL_regOf ,(bkNat 5) ,(bkNat 0) sxa_i5 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 0 5)) ,(bkAdd 5 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4)) ,(bkLt 1 6))) ,(bkAdd 5 0)))) (sxik_bk_eMovR1 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4))) ,(bkAdd 6 0))) ,(bkAdd 5 6))))))))))))
		(theorem F sxiS_20 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = bk_eMovR (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_4 ,(bkAdd 8 3) ,(bkAdd 9 11))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 3)
							(mpbir (ordLtCongR sxiB_sz1_4) ,(bkLt 3 12))
							(sxiI_brJ1 _ _ _ _ _ sxiB_nd1_4
								(sxiJ_2 ,(bkNat 0) (mpbir (ordLtCongR (bk_listLen (sxa_l1list _))) ,(bkLt 0 1)) (Teqcom (Teqtr (pAddEq mEqId (Teqtr (Taddeq1 (bk_listLen (sxa_l1list _))) ,(bkAdd 1 0))) ,(bkAdd 2 1))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4))) ,(bkAdd 6 0))) ,(bkAdd 5 6))) (sxik_bk_eMovR1 ,(bkAdd 5 0)))))))))))
		(theorem F sxiS_21 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = bk_eMovI (Tb1 mz) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_4 ,(bkAdd 8 4) ,(bkAdd 9 12))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 4)
							(mpbir (ordLtCongR sxiB_sz1_4) ,(bkLt 4 12))
							(sxiI_brJ1 _ _ _ _ _ sxiB_nd1_4
								(sxiJ_3 (Teqcom (Teqtr (pAddEq mEqId (Tb0eq (bk_listLen (sxa_l1list _)))) ,(bkAdd 2 2))) (Teqcom (sxik_bk_eMovI1 (Teqtr (sxik_bk_addr0 (Teqtr (sxik_bk_bs1 (sxiL_tgt (sxiL_addrOf ,(bkNat 1) ,(bkNat 2) sxa_i1 (Teqtr (Taddeq1 ,(bkAdd 2 1)) ,(bkAdd 3 1)) (sxiL_ne1 mEqId ,(bkLt 1 4)) _ _ _ sxiB_nd1_2) sxa_i3 ,(bkNat 3) ,(bkLt 3 4))) sxiB_bs3)) sxiA_addr3))))))))))
		(theorem F sxiS_22 () #"x_at (bk_E sx_L) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = bk_eJmp"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_4 ,(bkAdd 8 5) ,(bkAdd 9 13))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 5)
							(mpbir (ordLtCongR sxiB_sz1_4) ,(bkLt 5 12))
							(sxiI_brJ1 _ _ _ _ _ sxiB_nd1_4
								(sxiJ_4 (Teqcom (Teqtr (pAddEq mEqId (Teqtr (Taddeq1 (Tb0eq (bk_listLen (sxa_l1list _)))) ,(bkAdd 2 1))) ,(bkAdd 2 3))) mEqId)))))))
		(theorem F sxiS_23 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = bk_eMovR (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_4 ,(bkAdd 8 6) ,(bkAdd 9 14))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 6)
							(mpbir (ordLtCongR sxiB_sz1_4) ,(bkLt 6 12))
							(sxiI_brJ2 _ _ _ _ _ sxiB_nd1_4
								(sxiJ_1 ,(bkNat 0) (mpbir (ordLtCongR (bk_listLen (sxa_l2list _ _))) ,(bkLt 0 2)) (Teqcom (Teqtr (Taddeq1 (Teqtr (Taddeq2 (sxiL_jsz1 _)) ,(bkAdd 2 4))) ,(bkAdd 6 0))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_regOf2 (ax_mp (sxa_l2n0 _ _) (sxa_nthAt _))) (Teqtr (sxiL_regOf ,(bkNat 5) ,(bkNat 0) sxa_i5 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 0 5)) ,(bkAdd 5 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4)) ,(bkLt 1 6))) ,(bkAdd 5 0)))) (sxik_bk_eMovR1 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4))) ,(bkAdd 6 0))) ,(bkAdd 5 6))))))))))))
		(theorem F sxiS_24 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) = bk_eMovR (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_4 ,(bkAdd 8 7) ,(bkAdd 9 15))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 7)
							(mpbir (ordLtCongR sxiB_sz1_4) ,(bkLt 7 12))
							(sxiI_brJ2 _ _ _ _ _ sxiB_nd1_4
								(sxiJ_1 ,(bkNat 1) (mpbir (ordLtCongR (bk_listLen (sxa_l2list _ _))) ,(bkLt 1 2)) (Teqcom (Teqtr (Taddeq1 (Teqtr (Taddeq2 (sxiL_jsz1 _)) ,(bkAdd 2 4))) ,(bkAdd 6 1))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_regOf2 (ax_mp (sxa_l2n1 _ _) (sxa_nthAt _))) (Teqtr (sxiL_regOf ,(bkNat 4) ,(bkNat 1) sxa_i4 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 1 4)) ,(bkAdd 5 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4)) ,(bkLt 1 6))) ,(bkAdd 5 1)))) (sxik_bk_eMovR1 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4))) ,(bkAdd 6 1))) ,(bkAdd 5 7))))))))))))
		(theorem F sxiS_25 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) = bk_eMovR (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_4 ,(bkAdd 8 8) ,(bkAdd 9 16))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 8)
							(mpbir (ordLtCongR sxiB_sz1_4) ,(bkLt 8 12))
							(sxiI_brJ2 _ _ _ _ _ sxiB_nd1_4
								(sxiJ_2 ,(bkNat 0) (mpbir (ordLtCongR (bk_listLen (sxa_l2list _ _))) ,(bkLt 0 2)) (Teqcom (Teqtr (pAddEq (Teqtr (Taddeq2 (sxiL_jsz1 _)) ,(bkAdd 2 4)) (Teqtr (Taddeq1 (bk_listLen (sxa_l2list _ _))) ,(bkAdd 2 0))) ,(bkAdd 6 2))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4))) ,(bkAdd 6 0))) ,(bkAdd 5 6))) (sxik_bk_eMovR1 ,(bkAdd 5 0)))))))))))
		(theorem F sxiS_26 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) = bk_eMovR (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_4 ,(bkAdd 8 9) ,(bkAdd 9 17))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 9)
							(mpbir (ordLtCongR sxiB_sz1_4) ,(bkLt 9 12))
							(sxiI_brJ2 _ _ _ _ _ sxiB_nd1_4
								(sxiJ_2 ,(bkNat 1) (mpbir (ordLtCongR (bk_listLen (sxa_l2list _ _))) ,(bkLt 1 2)) (Teqcom (Teqtr (pAddEq (Teqtr (Taddeq2 (sxiL_jsz1 _)) ,(bkAdd 2 4)) (Teqtr (Taddeq1 (bk_listLen (sxa_l2list _ _))) ,(bkAdd 2 1))) ,(bkAdd 6 3))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k1) ,(bkAdd 2 4))) ,(bkAdd 6 1))) ,(bkAdd 5 7))) (sxik_bk_eMovR1 ,(bkAdd 5 1)))))))))))
		(theorem F sxiS_27 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) = bk_eMovI (Tb1 mz) (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_4 ,(bkAdd 8 10) ,(bkAdd 9 18))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 10)
							(mpbir (ordLtCongR sxiB_sz1_4) ,(bkLt 10 12))
							(sxiI_brJ2 _ _ _ _ _ sxiB_nd1_4
								(sxiJ_3 (Teqcom (Teqtr (pAddEq (Teqtr (Taddeq2 (sxiL_jsz1 _)) ,(bkAdd 2 4)) (Tb0eq (bk_listLen (sxa_l2list _ _)))) ,(bkAdd 6 4))) (Teqcom (sxik_bk_eMovI1 (Teqtr (sxik_bk_addr0 (Teqtr (sxik_bk_bs1 (sxiL_tgt (sxiL_addrOf ,(bkNat 0) ,(bkNat 3) sxa_i0 (Teqtr (Taddeq1 ,(bkAdd 3 0)) ,(bkAdd 3 1)) (sxiL_ne1 mEqId ,(bkLt 1 4)) _ _ _ sxiB_nd1_3) sxa_i2 ,(bkNat 2) ,(bkLt 2 4))) sxiB_bs2)) sxiA_addr2))))))))))
		(theorem F sxiS_28 () #"x_at (bk_E sx_L) (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))) = bk_eJmp"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs1 sxiB_no1_4 ,(bkAdd 8 11) ,(bkAdd 9 19))))
						(sxiL_EAt sx_src ,(bkNat 1) (mpbir (ordLtCongR sxv_nb) ,(bkLt 1 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n1) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 11)
							(mpbir (ordLtCongR sxiB_sz1_4) ,(bkLt 11 12))
							(sxiI_brJ2 _ _ _ _ _ sxiB_nd1_4
								(sxiJ_4 (Teqcom (Teqtr (pAddEq (Teqtr (Taddeq2 (sxiL_jsz1 _)) ,(bkAdd 2 4)) (Teqtr (Taddeq1 (Tb0eq (bk_listLen (sxa_l2list _ _)))) ,(bkAdd 4 1))) ,(bkAdd 6 5))) mEqId)))))))
		(theorem F sxiS_29 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))) = bk_eMovR (Tb1 (Tb0 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_0 ,(bkAdd 0 0) ,(bkAdd 29 0))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 0)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 0 5)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz2_0) ,(bkLt 0 3))
							(sxiI_bin0 _ _ _ _ _ sxiB_nd2_0 mEqId (ax_mp mEqId (Lsyl orl orl)) mEqId
								(Teqcom (sxik_bk_eMovR0 (Teqtr (sxiL_regOf ,(bkNat 1) ,(bkNat 0) sxa_i1 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 0 1)) ,(bkAdd 1 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 0)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 0)) ,(bkLt 1 2))) ,(bkAdd 5 0))))))))))
		(theorem F sxiS_30 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))) = bk_eAdd (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_0 ,(bkAdd 0 1) ,(bkAdd 29 1))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 0)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 0 5)) ,(bkNat 1)
							(mpbir (ordLtCongR sxiB_sz2_0) ,(bkLt 1 3))
							(sxiI_add1 _ _ _ _ _ sxiB_nd2_0 mEqId mEqId mEqId
								(Teqcom (sxik_bk_eAdd0 (Teqtr (sxiL_regOf ,(bkNat 0) ,(bkNat 1) sxa_i0 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 1 0)) ,(bkAdd 1 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 0)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 0)) ,(bkLt 1 2))) ,(bkAdd 5 1))))))))))
		(theorem F sxiS_31 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))) = bk_eMovR (Tb1 mz) (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_0 ,(bkAdd 0 2) ,(bkAdd 29 2))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 0)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 0 5)) ,(bkNat 2)
							(mpbir (ordLtCongR sxiB_sz2_0) ,(bkLt 2 3))
							(sxiI_bin2 _ _ _ _ _ sxiB_nd2_0 mEqId (ax_mp mEqId orl) mEqId
								(Teqcom (sxik_bk_eMovR1 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 0))) ,(bkAdd 5 2))))))))))
		(theorem F sxiS_32 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))) = bk_eMovI (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz)"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_1 ,(bkAdd 3 0) ,(bkAdd 29 3))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 1)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 1 5)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz2_1) ,(bkLt 0 1))
							(sxiI_c64 _ _ _ ir_c1IsSet sxiB_nd2_1 mEqId mEqId
								(Teqcom (Teqtr (sxik_bk_eMovI0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 1))) ,(bkAdd 5 3))) (sxik_bk_eMovI1 sxa_ec1)))))))))
		(theorem F sxiS_33 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))) = bk_eMovR (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_2 ,(bkAdd 4 0) ,(bkAdd 29 4))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 2)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 2 5)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz2_2) ,(bkLt 0 3))
							(sxiI_bin0 _ _ _ _ _ sxiB_nd2_2 mEqId (ax_mp mEqId (Lsyl orl orr)) mEqId
								(Teqcom (sxik_bk_eMovR0 (Teqtr (sxiL_regOf ,(bkNat 2) ,(bkNat 1) sxa_i2 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 1 2)) ,(bkAdd 3 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 2)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 2)) ,(bkLt 1 4))) ,(bkAdd 5 1))))))))))
		(theorem F sxiS_34 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))) = bk_eSub (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz)"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_2 ,(bkAdd 4 1) ,(bkAdd 29 5))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 2)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 2 5)) ,(bkNat 1)
							(mpbir (ordLtCongR sxiB_sz2_2) ,(bkLt 1 3))
							(sxiI_sub1 _ _ _ _ _ sxiB_nd2_2 mEqId (ax_mp mEqId orl) mEqId
								(Teqcom (sxik_bk_eSub0 (Teqtr (sxiL_regOf ,(bkNat 0) ,(bkNat 3) sxa_i0 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 3 0)) ,(bkAdd 3 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 2)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 2)) ,(bkLt 1 4))) ,(bkAdd 5 3))))))))))
		(theorem F sxiS_35 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))) = bk_eMovR (Tb1 mz) (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_2 ,(bkAdd 4 2) ,(bkAdd 29 6))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 2)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 2 5)) ,(bkNat 2)
							(mpbir (ordLtCongR sxiB_sz2_2) ,(bkLt 2 3))
							(sxiI_bin2 _ _ _ _ _ sxiB_nd2_2 mEqId (ax_mp mEqId orr) mEqId
								(Teqcom (sxik_bk_eMovR1 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 2))) ,(bkAdd 5 4))))))))))
		(theorem F sxiS_36 () #"x_at (bk_E sx_L) (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))) = bk_eNop"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_3 ,(bkAdd 7 0) ,(bkAdd 29 7))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 3)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 3 5)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz2_3) ,(bkLt 0 1))
							(sxiI_addr _ _ _ _ _ sxiB_nd2_3 mEqId mEqId mEqId))))))
		(theorem F sxiS_37 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))) = bk_eMovR (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_4 ,(bkAdd 8 0) ,(bkAdd 29 8))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz2_4) ,(bkLt 0 6))
							(sxiI_jmp _ _ sxiB_nd2_4
								(sxiJ_1 ,(bkNat 0) (mpbir (ordLtCongR (bk_listLen (sxa_l2list _ _))) ,(bkLt 0 2)) (Teqcom (Teqtr (Taddeq1 mEqId) ,(bkAdd 0 0))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_regOf2 (ax_mp (sxa_l2n0 _ _) (sxa_nthAt _))) (Teqtr (sxiL_regOf ,(bkNat 3) ,(bkNat 2) sxa_i3 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 2 3)) ,(bkAdd 5 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 4)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 4)) ,(bkLt 1 6))) ,(bkAdd 5 2)))) (sxik_bk_eMovR1 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 4))) ,(bkAdd 6 0))) ,(bkAdd 5 6))))))))))))
		(theorem F sxiS_38 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))) = bk_eMovR (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_4 ,(bkAdd 8 1) ,(bkAdd 29 9))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 1)
							(mpbir (ordLtCongR sxiB_sz2_4) ,(bkLt 1 6))
							(sxiI_jmp _ _ sxiB_nd2_4
								(sxiJ_1 ,(bkNat 1) (mpbir (ordLtCongR (bk_listLen (sxa_l2list _ _))) ,(bkLt 1 2)) (Teqcom (Teqtr (Taddeq1 mEqId) ,(bkAdd 0 1))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_regOf2 (ax_mp (sxa_l2n1 _ _) (sxa_nthAt _))) (Teqtr (sxiL_regOf ,(bkNat 1) ,(bkNat 4) sxa_i1 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 4 1)) ,(bkAdd 5 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 4)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 4)) ,(bkLt 1 6))) ,(bkAdd 5 4)))) (sxik_bk_eMovR1 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 4))) ,(bkAdd 6 1))) ,(bkAdd 5 7))))))))))))
		(theorem F sxiS_39 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))) = bk_eMovR (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz)))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_4 ,(bkAdd 8 2) ,(bkAdd 29 10))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 2)
							(mpbir (ordLtCongR sxiB_sz2_4) ,(bkLt 2 6))
							(sxiI_jmp _ _ sxiB_nd2_4
								(sxiJ_2 ,(bkNat 0) (mpbir (ordLtCongR (bk_listLen (sxa_l2list _ _))) ,(bkLt 0 2)) (Teqcom (Teqtr (pAddEq mEqId (Teqtr (Taddeq1 (bk_listLen (sxa_l2list _ _))) ,(bkAdd 2 0))) ,(bkAdd 0 2))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 4))) ,(bkAdd 6 0))) ,(bkAdd 5 6))) (sxik_bk_eMovR1 ,(bkAdd 5 0)))))))))))
		(theorem F sxiS_40 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) = bk_eMovR (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_4 ,(bkAdd 8 3) ,(bkAdd 29 11))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 3)
							(mpbir (ordLtCongR sxiB_sz2_4) ,(bkLt 3 6))
							(sxiI_jmp _ _ sxiB_nd2_4
								(sxiJ_2 ,(bkNat 1) (mpbir (ordLtCongR (bk_listLen (sxa_l2list _ _))) ,(bkLt 1 2)) (Teqcom (Teqtr (pAddEq mEqId (Teqtr (Taddeq1 (bk_listLen (sxa_l2list _ _))) ,(bkAdd 2 1))) ,(bkAdd 0 3))) (Teqcom (Teqtr (sxik_bk_eMovR0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 (Teqtr (Taddeq1 sxiB_k2) ,(bkAdd 2 4))) ,(bkAdd 6 1))) ,(bkAdd 5 7))) (sxik_bk_eMovR1 ,(bkAdd 5 1)))))))))))
		(theorem F sxiS_41 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) = bk_eMovI (Tb1 mz) (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_4 ,(bkAdd 8 4) ,(bkAdd 29 12))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 4)
							(mpbir (ordLtCongR sxiB_sz2_4) ,(bkLt 4 6))
							(sxiI_jmp _ _ sxiB_nd2_4
								(sxiJ_3 (Teqcom (Teqtr (pAddEq mEqId (Tb0eq (bk_listLen (sxa_l2list _ _)))) ,(bkAdd 0 4))) (Teqcom (sxik_bk_eMovI1 (Teqtr (sxik_bk_addr0 (Teqtr (sxik_bk_bs1 (sxiL_tgt (sxiL_addrOf ,(bkNat 0) ,(bkNat 3) sxa_i0 (Teqtr (Taddeq1 ,(bkAdd 3 0)) ,(bkAdd 3 1)) (sxiL_ne1 mEqId ,(bkLt 1 4)) _ _ _ sxiB_nd2_3) sxa_i1 ,(bkNat 1) ,(bkLt 1 4))) sxiB_bs1)) sxiA_addr1))))))))))
		(theorem F sxiS_42 () #"x_at (bk_E sx_L) (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) = bk_eJmp"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs2 sxiB_no2_4 ,(bkAdd 8 5) ,(bkAdd 29 13))))
						(sxiL_EAt sx_src ,(bkNat 2) (mpbir (ordLtCongR sxv_nb) ,(bkLt 2 4)) ,(bkNat 4)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n2) ,(bkSuc 4))) ,(bkLt 4 5)) ,(bkNat 5)
							(mpbir (ordLtCongR sxiB_sz2_4) ,(bkLt 5 6))
							(sxiI_jmp _ _ sxiB_nd2_4
								(sxiJ_4 (Teqcom (Teqtr (pAddEq mEqId (Teqtr (Taddeq1 (Tb0eq (bk_listLen (sxa_l2list _ _)))) ,(bkAdd 4 1))) ,(bkAdd 0 5))) mEqId)))))))
		(theorem F sxiS_43 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) = bk_eMovI (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs3 sxiB_no3_0 ,(bkAdd 0 0) ,(bkAdd 43 0))))
						(sxiL_EAt sx_src ,(bkNat 3) (mpbir (ordLtCongR sxv_nb) ,(bkLt 3 4)) ,(bkNat 0)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n3) ,(bkSuc 2))) ,(bkLt 0 3)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz3_0) ,(bkLt 0 1))
							(sxiI_c64 _ _ _ sxv_c6Set sxiB_nd3_0 mEqId mEqId
								(Teqcom (Teqtr (sxik_bk_eMovI0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 sxiB_k3) ,(bkAdd 1 0))) ,(bkAdd 5 1))) (sxik_bk_eMovI1 sxv_c6)))))))))
		(theorem F sxiS_44 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))) = bk_eMovR (Tb1 (Tb0 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs3 sxiB_no3_1 ,(bkAdd 1 0) ,(bkAdd 43 1))))
						(sxiL_EAt sx_src ,(bkNat 3) (mpbir (ordLtCongR sxv_nb) ,(bkLt 3 4)) ,(bkNat 1)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n3) ,(bkSuc 2))) ,(bkLt 1 3)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz3_1) ,(bkLt 0 5))
							(sxiI_bin0 _ _ _ _ _ sxiB_nd3_1 mEqId (ax_mp mEqId orr) mEqId
								(Teqcom (sxik_bk_eMovR0 (Teqtr (sxiL_regOf ,(bkNat 1) ,(bkNat 0) sxa_i1 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 0 1)) ,(bkAdd 1 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k3) ,(bkAdd 1 1)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k3) ,(bkAdd 1 1)) ,(bkLt 1 2))) ,(bkAdd 5 0))))))))))
		(theorem F sxiS_45 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))) = bk_eSub (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs3 sxiB_no3_1 ,(bkAdd 1 1) ,(bkAdd 43 2))))
						(sxiL_EAt sx_src ,(bkNat 3) (mpbir (ordLtCongR sxv_nb) ,(bkLt 3 4)) ,(bkNat 1)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n3) ,(bkSuc 2))) ,(bkLt 1 3)) ,(bkNat 1)
							(mpbir (ordLtCongR sxiB_sz3_1) ,(bkLt 1 5))
							(sxiI_sub1 _ _ _ _ _ sxiB_nd3_1 mEqId (ax_mp mEqId orr) mEqId
								(Teqcom (sxik_bk_eSub0 (Teqtr (sxiL_regOf ,(bkNat 0) ,(bkNat 1) sxa_i0 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 1 0)) ,(bkAdd 1 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k3) ,(bkAdd 1 1)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k3) ,(bkAdd 1 1)) ,(bkLt 1 2))) ,(bkAdd 5 1))))))))))
		(theorem F sxiS_46 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))) = bk_eMovI (Tb1 (Tb1 (Tb1 mz))) (Tb1 mz)"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs3 sxiB_no3_1 ,(bkAdd 1 2) ,(bkAdd 43 3))))
						(sxiL_EAt sx_src ,(bkNat 3) (mpbir (ordLtCongR sxv_nb) ,(bkLt 3 4)) ,(bkNat 1)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n3) ,(bkSuc 2))) ,(bkLt 1 3)) ,(bkNat 2)
							(mpbir (ordLtCongR sxiB_sz3_1) ,(bkLt 2 5))
							(sxiI_eq2 _ _ _ sxiB_nd3_1 mEqId mEqId
								(Teqcom (sxik_bk_eMovI0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 sxiB_k3) ,(bkAdd 1 1))) ,(bkAdd 5 2))))))))))
		(theorem F sxiS_47 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))) = bk_eJrcxz (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs3 sxiB_no3_1 ,(bkAdd 1 3) ,(bkAdd 43 4))))
						(sxiL_EAt sx_src ,(bkNat 3) (mpbir (ordLtCongR sxv_nb) ,(bkLt 3 4)) ,(bkNat 1)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n3) ,(bkSuc 2))) ,(bkLt 1 3)) ,(bkNat 3)
							(mpbir (ordLtCongR sxiB_sz3_1) ,(bkLt 3 5))
							(sxiI_eq3 _ _ _ sxiB_nd3_1 mEqId mEqId mEqId))))))
		(theorem F sxiS_48 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) = bk_eMovI (Tb1 (Tb1 (Tb1 mz))) mz"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs3 sxiB_no3_1 ,(bkAdd 1 4) ,(bkAdd 43 5))))
						(sxiL_EAt sx_src ,(bkNat 3) (mpbir (ordLtCongR sxv_nb) ,(bkLt 3 4)) ,(bkNat 1)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n3) ,(bkSuc 2))) ,(bkLt 1 3)) ,(bkNat 4)
							(mpbir (ordLtCongR sxiB_sz3_1) ,(bkLt 4 5))
							(sxiI_eq4 _ _ _ sxiB_nd3_1 mEqId mEqId
								(Teqcom (sxik_bk_eMovI0 (Teqtr (sxik_bk_reg0 (Teqtr (Taddeq1 sxiB_k3) ,(bkAdd 1 1))) ,(bkAdd 5 2))))))))))
		(theorem F sxiS_49 ()
			#"x_at (bk_E sx_L) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) = bk_eMovR (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz)))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs3 sxiB_no3_2 ,(bkAdd 6 0) ,(bkAdd 43 6))))
						(sxiL_EAt sx_src ,(bkNat 3) (mpbir (ordLtCongR sxv_nb) ,(bkLt 3 4)) ,(bkNat 2)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n3) ,(bkSuc 2))) ,(bkLt 2 3)) ,(bkNat 0)
							(mpbir (ordLtCongR sxiB_sz3_2) ,(bkLt 0 3))
							(sxiI_exit0 _ sxiB_nd3_2 mEqId
								(Teqcom (sxik_bk_eMovR0 (Teqtr (sxiL_regOf ,(bkNat 0) ,(bkNat 2) sxa_i0 (Teqtr (Teqtr (Taddeq1 ,(bkAdd 2 0)) ,(bkAdd 2 1)) (Teqcom (Teqtr (Taddeq1 sxiB_k3) ,(bkAdd 1 2)))) (sxiL_ne1 (Teqtr (Taddeq1 sxiB_k3) ,(bkAdd 1 2)) ,(bkLt 1 3))) ,(bkAdd 5 2))))))))))
		(theorem F sxiS_50 ()
			#"x_at (bk_E sx_L) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) = bk_eMovI mz (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs3 sxiB_no3_2 ,(bkAdd 6 1) ,(bkAdd 43 7))))
						(sxiL_EAt sx_src ,(bkNat 3) (mpbir (ordLtCongR sxv_nb) ,(bkLt 3 4)) ,(bkNat 2)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n3) ,(bkSuc 2))) ,(bkLt 2 3)) ,(bkNat 1)
							(mpbir (ordLtCongR sxiB_sz3_2) ,(bkLt 1 3)) (sxiI_exit1 _ sxiB_nd3_2 mEqId mEqId))))))
		(theorem F sxiS_51 () #"x_at (bk_E sx_L) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) = bk_eSys"
			(mm1-proof
				(sx-by
					`(Teqtr (x_atCong (Teqcom (sxiL_idx sxiB_bs3 sxiB_no3_2 ,(bkAdd 6 2) ,(bkAdd 43 8))))
						(sxiL_EAt sx_src ,(bkNat 3) (mpbir (ordLtCongR sxv_nb) ,(bkLt 3 4)) ,(bkNat 2)
							(mpbir (ordLtCongR (Teqtr (Tsuceq sxiB_n3) ,(bkSuc 2))) ,(bkLt 2 3)) ,(bkNat 2)
							(mpbir (ordLtCongR sxiB_sz3_2) ,(bkLt 2 3)) (sxiI_exit2 _ sxiB_nd3_2 mEqId mEqId))))))
		# Slot octets: registers, immediates, the literal slots
		(theorem F sxiR_hi0 () #"bk_hi mz = mz"
			`(ax_mp ,(bkLt 0 8) wr_iteT))
		(theorem F sxiR_lo0 () #"bk_lo mz = mz"
			`(ax_mp (iani ,(bkNat 0) (Teqtr (Taddeq1 (Teqtr (Tmuleq2 sxiR_hi0) ,(bkMul 8 0))) ,(bkAdd 0 0)))
				bkE_loEq))
		(theorem F sxiR_hi1 () #"bk_hi (Tb1 mz) = mz"
			`(ax_mp ,(bkLt 1 8) wr_iteT))
		(theorem F sxiR_lo1 () #"bk_lo (Tb1 mz) = (Tb1 mz)"
			`(ax_mp (iani ,(bkNat 1) (Teqtr (Taddeq1 (Teqtr (Tmuleq2 sxiR_hi1) ,(bkMul 8 0))) ,(bkAdd 0 1)))
				bkE_loEq))
		(theorem F sxiR_hi5 () #"bk_hi (Tb1 (Tb0 (Tb1 mz))) = mz"
			`(ax_mp ,(bkLt 5 8) wr_iteT))
		(theorem F sxiR_lo5 () #"bk_lo (Tb1 (Tb0 (Tb1 mz))) = (Tb1 (Tb0 (Tb1 mz)))"
			`(ax_mp (iani ,(bkNat 5) (Teqtr (Taddeq1 (Teqtr (Tmuleq2 sxiR_hi5) ,(bkMul 8 0))) ,(bkAdd 0 5)))
				bkE_loEq))
		(theorem F sxiR_hi6 () #"bk_hi (Tb0 (Tb1 (Tb1 mz))) = mz"
			`(ax_mp ,(bkLt 6 8) wr_iteT))
		(theorem F sxiR_lo6 () #"bk_lo (Tb0 (Tb1 (Tb1 mz))) = (Tb0 (Tb1 (Tb1 mz)))"
			`(ax_mp (iani ,(bkNat 6) (Teqtr (Taddeq1 (Teqtr (Tmuleq2 sxiR_hi6) ,(bkMul 8 0))) ,(bkAdd 0 6)))
				bkE_loEq))
		(theorem F sxiR_hi7 () #"bk_hi (Tb1 (Tb1 (Tb1 mz))) = mz"
			`(ax_mp ,(bkLt 7 8) wr_iteT))
		(theorem F sxiR_lo7 () #"bk_lo (Tb1 (Tb1 (Tb1 mz))) = (Tb1 (Tb1 (Tb1 mz)))"
			`(ax_mp (iani ,(bkNat 7) (Teqtr (Taddeq1 (Teqtr (Tmuleq2 sxiR_hi7) ,(bkMul 8 0))) ,(bkAdd 0 7)))
				bkE_loEq))
		(theorem F sxiR_hi8 () #"bk_hi (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			`(ax_mp (ordIrrefl ,(bkNat 8)) wr_iteF))
		(theorem F sxiR_lo8 () #"bk_lo (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = mz"
			`(ax_mp (iani ,(bkNat 0) (Teqtr (Taddeq1 (Teqtr (Tmuleq2 sxiR_hi8) ,(bkMul 8 1))) ,(bkAdd 8 0)))
				bkE_loEq))
		(theorem F sxiR_hi9 () #"bk_hi (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			`(ax_mp (sxa_nlt ,(bkNat 8) ,(bkLt 8 9)) wr_iteF))
		(theorem F sxiR_lo9 () #"bk_lo (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			`(ax_mp (iani ,(bkNat 1) (Teqtr (Taddeq1 (Teqtr (Tmuleq2 sxiR_hi9) ,(bkMul 8 1))) ,(bkAdd 8 1)))
				bkE_loEq))
		(theorem F sxiR_hi11 () #"bk_hi (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 mz)"
			`(ax_mp (sxa_nlt ,(bkNat 8) ,(bkLt 8 11)) wr_iteF))
		(theorem F sxiR_lo11 () #"bk_lo (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (Tb1 (Tb1 mz))"
			`(ax_mp (iani ,(bkNat 3) (Teqtr (Taddeq1 (Teqtr (Tmuleq2 sxiR_hi11) ,(bkMul 8 1))) ,(bkAdd 8 3)))
				bkE_loEq))
		(theorem F sxiR_hi12 () #"bk_hi (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (Tb1 mz)"
			`(ax_mp (sxa_nlt ,(bkNat 8) ,(bkLt 8 12)) wr_iteF))
		(theorem F sxiR_lo12 () #"bk_lo (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (Tb0 (Tb0 (Tb1 mz)))"
			`(ax_mp (iani ,(bkNat 4) (Teqtr (Taddeq1 (Teqtr (Tmuleq2 sxiR_hi12) ,(bkMul 8 1))) ,(bkAdd 8 4)))
				bkE_loEq))
		(theorem F sxiW_0 ()
			#"wr_le64 mz = (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))"
			`(Teqtr
				(sxik_bytes_cat0
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq)))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq)))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))
				(sxik_bytes_cat2
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))))
		(theorem F sxiW_1 ()
			#"wr_le64 (Tb1 mz) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 mz)) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))"
			`(Teqtr
				(sxik_bytes_cat0
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 1 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq)))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 1 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq)))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 1 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 1 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))
				(sxik_bytes_cat2
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 1 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 1 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 1 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 1 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))))
		(theorem F sxiW_3 ()
			#"wr_le64 (Tb1 (Tb1 mz)) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 mz))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))"
			`(Teqtr
				(sxik_bytes_cat0
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 3 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 3 256) (ax_mp ,(bkNat 3) wr_divmodEq)))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 3 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 3 256) (ax_mp ,(bkNat 3) wr_divmodEq)))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 3 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 3 256) (ax_mp ,(bkNat 3) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 3 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 3 256) (ax_mp ,(bkNat 3) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))
				(sxik_bytes_cat2
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 3 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 3 256) (ax_mp ,(bkNat 3) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 3 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 3 256) (ax_mp ,(bkNat 3) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 3 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 3 256) (ax_mp ,(bkNat 3) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 3 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 3 256) (ax_mp ,(bkNat 3) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))))
		(theorem F sxiW_6 ()
			#"wr_le64 (Tb0 (Tb1 (Tb1 mz))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))"
			`(Teqtr
				(sxik_bytes_cat0
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 6 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 6 256) (ax_mp ,(bkNat 6) wr_divmodEq)))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 6 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 6 256) (ax_mp ,(bkNat 6) wr_divmodEq)))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 6 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 6 256) (ax_mp ,(bkNat 6) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 6 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 6 256) (ax_mp ,(bkNat 6) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))
				(sxik_bytes_cat2
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 6 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 6 256) (ax_mp ,(bkNat 6) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 6 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 6 256) (ax_mp ,(bkNat 6) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 6 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 6 256) (ax_mp ,(bkNat 6) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 6 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 6 256) (ax_mp ,(bkNat 6) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))))
		(theorem F sxiW_60 ()
			#"wr_le64 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))"
			`(Teqtr
				(sxik_bytes_cat0
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 60 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 60 256) (ax_mp ,(bkNat 60) wr_divmodEq)))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 60 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 60 256) (ax_mp ,(bkNat 60) wr_divmodEq)))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 60 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 60 256) (ax_mp ,(bkNat 60) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 60 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 60 256) (ax_mp ,(bkNat 60) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))
				(sxik_bytes_cat2
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 60 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 60 256) (ax_mp ,(bkNat 60) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 60 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 60 256) (ax_mp ,(bkNat 60) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 60 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 60 256) (ax_mp ,(bkNat 60) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 60 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 60 256) (ax_mp ,(bkNat 60) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))))
		(theorem F sxiW_4194524 ()
			#"wr_le64 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))"
			`(Teqtr
				(sxik_bytes_cat0
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16384)) ,(bkAdd 220 4194304)) (ax_mp ,(bkNat 16384) (ax_mp ,(bkLt 220 256) (ax_mp ,(bkNat 220) wr_divmodEq)))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16384)) ,(bkAdd 220 4194304)) (ax_mp ,(bkNat 16384) (ax_mp ,(bkLt 220 256) (ax_mp ,(bkNat 220) wr_divmodEq)))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 0 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16384)) ,(bkAdd 220 4194304)) (ax_mp ,(bkNat 16384) (ax_mp ,(bkLt 220 256) (ax_mp ,(bkNat 220) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 0 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16384)) ,(bkAdd 220 4194304)) (ax_mp ,(bkNat 16384) (ax_mp ,(bkLt 220 256) (ax_mp ,(bkNat 220) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 0 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))
				(sxik_bytes_cat2
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16384)) ,(bkAdd 220 4194304)) (ax_mp ,(bkNat 16384) (ax_mp ,(bkLt 220 256) (ax_mp ,(bkNat 220) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 0 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16384)) ,(bkAdd 220 4194304)) (ax_mp ,(bkNat 16384) (ax_mp ,(bkLt 220 256) (ax_mp ,(bkNat 220) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 0 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16384)) ,(bkAdd 220 4194304)) (ax_mp ,(bkNat 16384) (ax_mp ,(bkLt 220 256) (ax_mp ,(bkNat 220) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 0 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16384)) ,(bkAdd 220 4194304)) (ax_mp ,(bkNat 16384) (ax_mp ,(bkLt 220 256) (ax_mp ,(bkNat 220) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 0 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))))
		(theorem F sxiW_4194724 ()
			#"wr_le64 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb1 mz))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))"
			`(Teqtr
				(sxik_bytes_cat0
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16385)) ,(bkAdd 164 4194560)) (ax_mp ,(bkNat 16385) (ax_mp ,(bkLt 164 256) (ax_mp ,(bkNat 164) wr_divmodEq)))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16385)) ,(bkAdd 164 4194560)) (ax_mp ,(bkNat 16385) (ax_mp ,(bkLt 164 256) (ax_mp ,(bkNat 164) wr_divmodEq)))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 1 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16385)) ,(bkAdd 164 4194560)) (ax_mp ,(bkNat 16385) (ax_mp ,(bkLt 164 256) (ax_mp ,(bkNat 164) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 1 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16385)) ,(bkAdd 164 4194560)) (ax_mp ,(bkNat 16385) (ax_mp ,(bkLt 164 256) (ax_mp ,(bkNat 164) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 1 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))
				(sxik_bytes_cat2
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16385)) ,(bkAdd 164 4194560)) (ax_mp ,(bkNat 16385) (ax_mp ,(bkLt 164 256) (ax_mp ,(bkNat 164) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 1 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16385)) ,(bkAdd 164 4194560)) (ax_mp ,(bkNat 16385) (ax_mp ,(bkLt 164 256) (ax_mp ,(bkNat 164) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 1 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16385)) ,(bkAdd 164 4194560)) (ax_mp ,(bkNat 16385) (ax_mp ,(bkLt 164 256) (ax_mp ,(bkNat 164) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 1 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16385)) ,(bkAdd 164 4194560)) (ax_mp ,(bkNat 16385) (ax_mp ,(bkLt 164 256) (ax_mp ,(bkNat 164) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 1 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 1 256) (ax_mp ,(bkNat 1) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))))
		(theorem F sxiW_4194864 ()
			#"wr_le64 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))"
			`(Teqtr
				(sxik_bytes_cat0
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16386)) ,(bkAdd 48 4194816)) (ax_mp ,(bkNat 16386) (ax_mp ,(bkLt 48 256) (ax_mp ,(bkNat 48) wr_divmodEq)))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16386)) ,(bkAdd 48 4194816)) (ax_mp ,(bkNat 16386) (ax_mp ,(bkLt 48 256) (ax_mp ,(bkNat 48) wr_divmodEq)))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 2 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16386)) ,(bkAdd 48 4194816)) (ax_mp ,(bkNat 16386) (ax_mp ,(bkLt 48 256) (ax_mp ,(bkNat 48) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 2 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16386)) ,(bkAdd 48 4194816)) (ax_mp ,(bkNat 16386) (ax_mp ,(bkLt 48 256) (ax_mp ,(bkNat 48) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 2 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))
				(sxik_bytes_cat2
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16386)) ,(bkAdd 48 4194816)) (ax_mp ,(bkNat 16386) (ax_mp ,(bkLt 48 256) (ax_mp ,(bkNat 48) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 2 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16386)) ,(bkAdd 48 4194816)) (ax_mp ,(bkNat 16386) (ax_mp ,(bkLt 48 256) (ax_mp ,(bkNat 48) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 2 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16386)) ,(bkAdd 48 4194816)) (ax_mp ,(bkNat 16386) (ax_mp ,(bkLt 48 256) (ax_mp ,(bkNat 48) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 2 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 16386)) ,(bkAdd 48 4194816)) (ax_mp ,(bkNat 16386) (ax_mp ,(bkLt 48 256) (ax_mp ,(bkNat 48) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 64)) ,(bkAdd 2 16384)) (ax_mp ,(bkNat 64) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 64 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 64 256) (ax_mp ,(bkNat 64) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))))
		(theorem F sxiBel_e3 ((B C D class))
			#"bkE_bel (bytes_cat (bytes_cat (bytes_cat (bytes_one B) (Tb1 mz) (bytes_one C)) (Tb0 (Tb1 mz)) (bytes_one D)) (Tb1 (Tb1 mz)) sx_pad7) bk_ten"
			`(bkE_belCat ,(bkNat 3) ,(bkNat 7) ,(bkAdd 3 7)
				(bkE_belCat ,(bkNat 2) ,(bkNat 1) ,(bkAdd 2 1)
					(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne) bkE_belOne)
				(bkE_belCat ,(bkNat 3) ,(bkNat 4) ,(bkAdd 3 4)
					(bkE_belCat ,(bkNat 1) ,(bkNat 2) ,(bkAdd 1 2) bkE_belOne
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne))
					(bkE_belCat ,(bkNat 2) ,(bkNat 2) ,(bkAdd 2 2)
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)))))
		(theorem F sxiBel_e2 ((B C class))
			#"bkE_bel (bytes_cat (bytes_cat (bytes_one B) (Tb1 mz) (bytes_one C)) (Tb0 (Tb1 mz)) sx_pad8) bk_ten"
			`(bkE_belCat ,(bkNat 2) ,(bkNat 8) ,(bkAdd 2 8)
				(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)
				(bkE_belCat ,(bkNat 4) ,(bkNat 4) ,(bkAdd 4 4)
					(bkE_belCat ,(bkNat 2) ,(bkNat 2) ,(bkAdd 2 2)
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne))
					(bkE_belCat ,(bkNat 2) ,(bkNat 2) ,(bkAdd 2 2)
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)))))
		(theorem F sxiBel_movI ((P Q B0 B1 B2 B3 B4 B5 B6 B7 class))
			#"bkE_bel (bytes_cat (bytes_cat (bytes_one P) (Tb1 mz) (bytes_one Q)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one B0) (Tb1 mz) (bytes_one B1)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one B2) (Tb1 mz) (bytes_one B3))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one B4) (Tb1 mz) (bytes_one B5)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one B6) (Tb1 mz) (bytes_one B7))))) bk_ten"
			`(bkE_belCat ,(bkNat 2) ,(bkNat 8) ,(bkAdd 2 8)
				(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)
				(bkE_belCat ,(bkNat 4) ,(bkNat 4) ,(bkAdd 4 4)
					(bkE_belCat ,(bkNat 2) ,(bkNat 2) ,(bkAdd 2 2)
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne))
					(bkE_belCat ,(bkNat 2) ,(bkNat 2) ,(bkAdd 2 2)
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)))))
		(theorem F sxiBel_nop () #"bkE_bel sx_pad10 bk_ten"
			`(bkE_belCat ,(bkNat 5) ,(bkNat 5) ,(bkAdd 5 5)
				(bkE_belCat ,(bkNat 2) ,(bkNat 3) ,(bkAdd 2 3)
					(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)
					(bkE_belCat ,(bkNat 1) ,(bkNat 2) ,(bkAdd 1 2) bkE_belOne
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)))
				(bkE_belCat ,(bkNat 2) ,(bkNat 3) ,(bkAdd 2 3)
					(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)
					(bkE_belCat ,(bkNat 1) ,(bkNat 2) ,(bkAdd 1 2) bkE_belOne
						(bkE_belCat ,(bkNat 1) ,(bkNat 1) ,(bkAdd 1 1) bkE_belOne bkE_belOne)))))
		(theorem F sxiE_0 ()
			#"bk_eMovI (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 mz)) = (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 mz))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			`(sxiE_movI (Teqtr (Taddeq2 (Teqtr (pAddEq ,(bkMul 4 0) sxiR_hi5) ,(bkAdd 0 0))) ,(bkAdd 72 0))
				(Teqtr (Taddeq2 sxiR_lo5) ,(bkAdd 184 5)) sxiW_3))
		(theorem F sxiE_1 ()
			#"bk_eMovI (Tb0 (Tb1 (Tb1 mz))) mz = (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			`(sxiE_movI (Teqtr (Taddeq2 (Teqtr (pAddEq ,(bkMul 4 0) sxiR_hi6) ,(bkAdd 0 0))) ,(bkAdd 72 0))
				(Teqtr (Taddeq2 sxiR_lo6) ,(bkAdd 184 6)) sxiW_0))
		(theorem F sxiE_2 () #"bk_eNop = sx_pad10"
			'sxiP_10)
		(theorem F sxiE_3 ()
			#"bk_eMovR (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi6) ,(bkMul 4 0)) sxiR_hi8) ,(bkAdd 0 1)))
					,(bkAdd 72 1))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo6) ,(bkMul 8 6)) sxiR_lo8) ,(bkAdd 48 0)))
					,(bkAdd 192 48))))
		(theorem F sxiE_4 ()
			#"bk_eMovR (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi5) ,(bkMul 4 0)) sxiR_hi9) ,(bkAdd 0 1)))
					,(bkAdd 72 1))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo5) ,(bkMul 8 5)) sxiR_lo9) ,(bkAdd 40 1)))
					,(bkAdd 192 41))))
		(theorem F sxiE_5 ()
			#"bk_eMovR (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi8) ,(bkMul 4 1)) sxiR_hi5) ,(bkAdd 4 0)))
					,(bkAdd 72 4))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo8) ,(bkMul 8 0)) sxiR_lo5) ,(bkAdd 0 5)))
					,(bkAdd 192 5))))
		(theorem F sxiE_6 ()
			#"bk_eMovR (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi9) ,(bkMul 4 1)) sxiR_hi6) ,(bkAdd 4 0)))
					,(bkAdd 72 4))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo9) ,(bkMul 8 1)) sxiR_lo6) ,(bkAdd 8 6)))
					,(bkAdd 192 14))))
		(theorem F sxiE_7 ()
			#"bk_eMovI (Tb1 mz) (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))) = (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			`(sxiE_movI (Teqtr (Taddeq2 (Teqtr (pAddEq ,(bkMul 4 0) sxiR_hi1) ,(bkAdd 0 0))) ,(bkAdd 72 0))
				(Teqtr (Taddeq2 sxiR_lo1) ,(bkAdd 184 1)) sxiW_4194524))
		(theorem F sxiE_8 ()
			#"bk_eJmp = (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) sx_pad8)"
			'sxiE_e2)
		(theorem F sxiE_9 ()
			#"bk_eMovI (Tb1 (Tb1 (Tb1 mz))) mz = (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			`(sxiE_movI (Teqtr (Taddeq2 (Teqtr (pAddEq ,(bkMul 4 0) sxiR_hi7) ,(bkAdd 0 0))) ,(bkAdd 72 0))
				(Teqtr (Taddeq2 sxiR_lo7) ,(bkAdd 184 7)) sxiW_0))
		(theorem F sxiE_10 ()
			#"bk_eMovR (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi6) ,(bkMul 4 0)) sxiR_hi1) ,(bkAdd 0 0)))
					,(bkAdd 72 0))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo6) ,(bkMul 8 6)) sxiR_lo1) ,(bkAdd 48 1)))
					,(bkAdd 192 49))))
		(theorem F sxiE_11 ()
			#"bk_eSub (Tb1 (Tb1 (Tb1 mz))) (Tb1 mz) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi7) ,(bkMul 4 0)) sxiR_hi1) ,(bkAdd 0 0)))
					,(bkAdd 72 0))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo7) ,(bkMul 8 7)) sxiR_lo1) ,(bkAdd 56 1)))
					,(bkAdd 192 57))))
		(theorem F sxiE_12 ()
			#"bk_eMovI (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) = (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 mz)) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			`(sxiE_movI (Teqtr (Taddeq2 (Teqtr (pAddEq ,(bkMul 4 0) sxiR_hi8) ,(bkAdd 0 1))) ,(bkAdd 72 1))
				(Teqtr (Taddeq2 sxiR_lo8) ,(bkAdd 184 0)) sxiW_1))
		(theorem F sxiE_13 ()
			#"bk_eJrcxz (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))) (Tb0 (Tb1 mz)) sx_pad8)"
			'sxiE_e2)
		(theorem F sxiE_14 ()
			#"bk_eMovI (Tb0 (Tb0 (Tb0 (Tb1 mz)))) mz = (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			`(sxiE_movI (Teqtr (Taddeq2 (Teqtr (pAddEq ,(bkMul 4 0) sxiR_hi8) ,(bkAdd 0 1))) ,(bkAdd 72 1))
				(Teqtr (Taddeq2 sxiR_lo8) ,(bkAdd 184 0)) sxiW_0))
		(theorem F sxiE_17 ()
			#"bk_eMovR (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi8) ,(bkMul 4 1)) sxiR_hi1) ,(bkAdd 4 0)))
					,(bkAdd 72 4))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo8) ,(bkMul 8 0)) sxiR_lo1) ,(bkAdd 0 1)))
					,(bkAdd 192 1))))
		(theorem F sxiE_18 ()
			#"bk_eJrcxz (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) = (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb0 (Tb1 mz)) sx_pad8)"
			'sxiE_e2)
		(theorem F sxiE_19 ()
			#"bk_eMovR (Tb1 (Tb0 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi5) ,(bkMul 4 0)) sxiR_hi11) ,(bkAdd 0 1)))
					,(bkAdd 72 1))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo5) ,(bkMul 8 5)) sxiR_lo11) ,(bkAdd 40 3)))
					,(bkAdd 192 43))))
		(theorem F sxiE_20 ()
			#"bk_eMovR (Tb1 (Tb1 (Tb0 (Tb1 mz)))) (Tb1 (Tb0 (Tb1 mz))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi11) ,(bkMul 4 1)) sxiR_hi5) ,(bkAdd 4 0)))
					,(bkAdd 72 4))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo11) ,(bkMul 8 3)) sxiR_lo5) ,(bkAdd 24 5)))
					,(bkAdd 192 29))))
		(theorem F sxiE_21 ()
			#"bk_eMovI (Tb1 mz) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))) = (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			`(sxiE_movI (Teqtr (Taddeq2 (Teqtr (pAddEq ,(bkMul 4 0) sxiR_hi1) ,(bkAdd 0 0))) ,(bkAdd 72 0))
				(Teqtr (Taddeq2 sxiR_lo1) ,(bkAdd 184 1)) sxiW_4194864))
		(theorem F sxiE_24 ()
			#"bk_eMovR (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi6) ,(bkMul 4 0)) sxiR_hi12) ,(bkAdd 0 1)))
					,(bkAdd 72 1))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo6) ,(bkMul 8 6)) sxiR_lo12) ,(bkAdd 48 4)))
					,(bkAdd 192 52))))
		(theorem F sxiE_26 ()
			#"bk_eMovR (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (Tb0 (Tb1 (Tb1 mz))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi12) ,(bkMul 4 1)) sxiR_hi6) ,(bkAdd 4 0)))
					,(bkAdd 72 4))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo12) ,(bkMul 8 4)) sxiR_lo6) ,(bkAdd 32 6)))
					,(bkAdd 192 38))))
		(theorem F sxiE_27 ()
			#"bk_eMovI (Tb1 mz) (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))) = (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb1 mz))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			`(sxiE_movI (Teqtr (Taddeq2 (Teqtr (pAddEq ,(bkMul 4 0) sxiR_hi1) ,(bkAdd 0 0))) ,(bkAdd 72 0))
				(Teqtr (Taddeq2 sxiR_lo1) ,(bkAdd 184 1)) sxiW_4194724))
		(theorem F sxiE_29 ()
			#"bk_eMovR (Tb1 (Tb0 (Tb1 mz))) (Tb1 mz) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi5) ,(bkMul 4 0)) sxiR_hi1) ,(bkAdd 0 0)))
					,(bkAdd 72 0))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo5) ,(bkMul 8 5)) sxiR_lo1) ,(bkAdd 40 1)))
					,(bkAdd 192 41))))
		(theorem F sxiE_30 ()
			#"bk_eAdd (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 mz))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi6) ,(bkMul 4 0)) sxiR_hi1) ,(bkAdd 0 0)))
					,(bkAdd 72 0))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo6) ,(bkMul 8 6)) sxiR_lo1) ,(bkAdd 48 1)))
					,(bkAdd 192 49))))
		(theorem F sxiE_31 ()
			#"bk_eMovR (Tb1 mz) (Tb1 (Tb1 (Tb1 mz))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi1) ,(bkMul 4 0)) sxiR_hi7) ,(bkAdd 0 0)))
					,(bkAdd 72 0))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo1) ,(bkMul 8 1)) sxiR_lo7) ,(bkAdd 8 7)))
					,(bkAdd 192 15))))
		(theorem F sxiE_34 ()
			#"bk_eSub (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb1 mz) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi8) ,(bkMul 4 1)) sxiR_hi1) ,(bkAdd 4 0)))
					,(bkAdd 72 4))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo8) ,(bkMul 8 0)) sxiR_lo1) ,(bkAdd 0 1)))
					,(bkAdd 192 1))))
		(theorem F sxiE_35 ()
			#"bk_eMovR (Tb1 mz) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi1) ,(bkMul 4 0)) sxiR_hi9) ,(bkAdd 0 1)))
					,(bkAdd 72 1))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo1) ,(bkMul 8 1)) sxiR_lo9) ,(bkAdd 8 1)))
					,(bkAdd 192 9))))
		(theorem F sxiE_37 ()
			#"bk_eMovR (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi7) ,(bkMul 4 0)) sxiR_hi11) ,(bkAdd 0 1)))
					,(bkAdd 72 1))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo7) ,(bkMul 8 7)) sxiR_lo11) ,(bkAdd 56 3)))
					,(bkAdd 192 59))))
		(theorem F sxiE_38 ()
			#"bk_eMovR (Tb1 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi9) ,(bkMul 4 1)) sxiR_hi12) ,(bkAdd 4 1)))
					,(bkAdd 72 5))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo9) ,(bkMul 8 1)) sxiR_lo12) ,(bkAdd 8 4)))
					,(bkAdd 192 12))))
		(theorem F sxiE_43 ()
			#"bk_eMovI (Tb0 (Tb1 (Tb1 mz))) (Tb0 (Tb1 (Tb1 mz))) = (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			`(sxiE_movI (Teqtr (Taddeq2 (Teqtr (pAddEq ,(bkMul 4 0) sxiR_hi6) ,(bkAdd 0 0))) ,(bkAdd 72 0))
				(Teqtr (Taddeq2 sxiR_lo6) ,(bkAdd 184 6)) sxiW_6))
		(theorem F sxiE_45 ()
			#"bk_eSub (Tb0 (Tb1 (Tb1 mz))) (Tb1 mz) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi6) ,(bkMul 4 0)) sxiR_hi1) ,(bkAdd 0 0)))
					,(bkAdd 72 0))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo6) ,(bkMul 8 6)) sxiR_lo1) ,(bkAdd 48 1)))
					,(bkAdd 192 49))))
		(theorem F sxiE_46 ()
			#"bk_eMovI (Tb1 (Tb1 (Tb1 mz))) (Tb1 mz) = (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 mz)) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			`(sxiE_movI (Teqtr (Taddeq2 (Teqtr (pAddEq ,(bkMul 4 0) sxiR_hi7) ,(bkAdd 0 0))) ,(bkAdd 72 0))
				(Teqtr (Taddeq2 sxiR_lo7) ,(bkAdd 184 7)) sxiW_1))
		(theorem F sxiE_49 ()
			#"bk_eMovR (Tb1 (Tb1 (Tb1 mz))) (Tb1 (Tb1 (Tb1 mz))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)"
			`(sxiE_e3
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_hi7) ,(bkMul 4 0)) sxiR_hi7) ,(bkAdd 0 0)))
					,(bkAdd 72 0))
				(Teqtr
					(Taddeq2 (Teqtr (pAddEq (Teqtr (Tmuleq2 sxiR_lo7) ,(bkMul 8 7)) sxiR_lo7) ,(bkAdd 56 7)))
					,(bkAdd 192 63))))
		(theorem F sxiE_50 ()
			#"bk_eMovI mz (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))) = (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			`(sxiE_movI (Teqtr (Taddeq2 (Teqtr (pAddEq ,(bkMul 4 0) sxiR_hi0) ,(bkAdd 0 0))) ,(bkAdd 72 0))
				(Teqtr (Taddeq2 sxiR_lo0) ,(bkAdd 184 0)) sxiW_60))
		(theorem F sxiE_51 ()
			#"bk_eSys = (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 mz))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb1 mz))))) (Tb0 (Tb1 mz)) sx_pad8)"
			'sxiE_e2)
		# The code, slot by slot
		(def F local sxiC_c0 () class #"bytes_empty")
		(theorem F sxiC_s0 () #"sxiC_pre (bk_E sx_L) mz = sxiC_c0"
			'sxiC_zero)
		(def F local sxiC_c1 () class
			#"bytes_cat sxiC_c0 mz (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 mz))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s1 () #"sxiC_pre (bk_E sx_L) (Tb1 mz) = sxiC_c1"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 0)))
				(Teqtr (sxiC_succ ,(bkNat 0) (mpbir (sxiC_belCong (Teqtr sxiS_0 sxiE_0)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s0)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 0)) (sxik_bytes_cat2 (Teqtr sxiS_0 sxiE_0)))))))
		(def F local sxiC_c2 () class
			#"bytes_cat sxiC_c1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s2 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 mz)) = sxiC_c2"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 1)))
				(Teqtr (sxiC_succ ,(bkNat 1) (mpbir (sxiC_belCong (Teqtr sxiS_1 sxiE_1)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s1)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 1)) (sxik_bytes_cat2 (Teqtr sxiS_1 sxiE_1)))))))
		(def F local sxiC_c3 () class #"bytes_cat sxiC_c2 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) sx_pad10")
		(theorem F sxiC_s3 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 mz)) = sxiC_c3"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 2)))
				(Teqtr (sxiC_succ ,(bkNat 2) (mpbir (sxiC_belCong (Teqtr sxiS_2 sxiE_2)) sxiBel_nop))
					(Teqtr (sxik_bytes_cat0 sxiC_s2)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 2)) (sxik_bytes_cat2 (Teqtr sxiS_2 sxiE_2)))))))
		(def F local sxiC_c4 () class
			#"bytes_cat sxiC_c3 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s4 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb1 mz))) = sxiC_c4"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 3)))
				(Teqtr (sxiC_succ ,(bkNat 3) (mpbir (sxiC_belCong (Teqtr sxiS_3 sxiE_3)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s3)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 3)) (sxik_bytes_cat2 (Teqtr sxiS_3 sxiE_3)))))))
		(def F local sxiC_c5 () class
			#"bytes_cat sxiC_c4 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s5 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb0 (Tb1 mz))) = sxiC_c5"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 4)))
				(Teqtr (sxiC_succ ,(bkNat 4) (mpbir (sxiC_belCong (Teqtr sxiS_4 sxiE_4)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s4)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 4)) (sxik_bytes_cat2 (Teqtr sxiS_4 sxiE_4)))))))
		(def F local sxiC_c6 () class
			#"bytes_cat sxiC_c5 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s6 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 (Tb1 mz))) = sxiC_c6"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 5)))
				(Teqtr (sxiC_succ ,(bkNat 5) (mpbir (sxiC_belCong (Teqtr sxiS_5 sxiE_5)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s5)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 5)) (sxik_bytes_cat2 (Teqtr sxiS_5 sxiE_5)))))))
		(def F local sxiC_c7 () class
			#"bytes_cat sxiC_c6 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s7 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 (Tb1 mz))) = sxiC_c7"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 6)))
				(Teqtr (sxiC_succ ,(bkNat 6) (mpbir (sxiC_belCong (Teqtr sxiS_6 sxiE_6)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s6)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 6)) (sxik_bytes_cat2 (Teqtr sxiS_6 sxiE_6)))))))
		(def F local sxiC_c8 () class
			#"bytes_cat sxiC_c7 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s8 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = sxiC_c8"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 7)))
				(Teqtr (sxiC_succ ,(bkNat 7) (mpbir (sxiC_belCong (Teqtr sxiS_7 sxiE_7)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s7)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 7)) (sxik_bytes_cat2 (Teqtr sxiS_7 sxiE_7)))))))
		(def F local sxiC_c9 () class
			#"bytes_cat sxiC_c8 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) sx_pad8)")
		(theorem F sxiC_s9 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb0 (Tb0 (Tb1 mz)))) = sxiC_c9"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 8)))
				(Teqtr (sxiC_succ ,(bkNat 8) (mpbir (sxiC_belCong (Teqtr sxiS_8 sxiE_8)) sxiBel_e2))
					(Teqtr (sxik_bytes_cat0 sxiC_s8)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 8)) (sxik_bytes_cat2 (Teqtr sxiS_8 sxiE_8)))))))
		(def F local sxiC_c10 () class
			#"bytes_cat sxiC_c9 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s10 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 (Tb0 (Tb1 mz)))) = sxiC_c10"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 9)))
				(Teqtr (sxiC_succ ,(bkNat 9) (mpbir (sxiC_belCong (Teqtr sxiS_9 sxiE_9)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s9)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 9)) (sxik_bytes_cat2 (Teqtr sxiS_9 sxiE_9)))))))
		(def F local sxiC_c11 () class
			#"bytes_cat sxiC_c10 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s11 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 (Tb0 (Tb1 mz)))) = sxiC_c11"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 10)))
				(Teqtr (sxiC_succ ,(bkNat 10) (mpbir (sxiC_belCong (Teqtr sxiS_10 sxiE_10)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s10)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 10)) (sxik_bytes_cat2 (Teqtr sxiS_10 sxiE_10)))))))
		(def F local sxiC_c12 () class
			#"bytes_cat sxiC_c11 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s12 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) = sxiC_c12"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 11)))
				(Teqtr (sxiC_succ ,(bkNat 11) (mpbir (sxiC_belCong (Teqtr sxiS_11 sxiE_11)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s11)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 11)) (sxik_bytes_cat2 (Teqtr sxiS_11 sxiE_11)))))))
		(def F local sxiC_c13 () class
			#"bytes_cat sxiC_c12 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 mz)) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s13 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb0 (Tb1 (Tb1 mz)))) = sxiC_c13"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 12)))
				(Teqtr (sxiC_succ ,(bkNat 12) (mpbir (sxiC_belCong (Teqtr sxiS_12 sxiE_12)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s12)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 12)) (sxik_bytes_cat2 (Teqtr sxiS_12 sxiE_12)))))))
		(def F local sxiC_c14 () class
			#"bytes_cat sxiC_c13 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))) (Tb0 (Tb1 mz)) sx_pad8)")
		(theorem F sxiC_s14 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 (Tb1 (Tb1 mz)))) = sxiC_c14"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 13)))
				(Teqtr (sxiC_succ ,(bkNat 13) (mpbir (sxiC_belCong (Teqtr sxiS_13 sxiE_13)) sxiBel_e2))
					(Teqtr (sxik_bytes_cat0 sxiC_s13)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 13)) (sxik_bytes_cat2 (Teqtr sxiS_13 sxiE_13)))))))
		(def F local sxiC_c15 () class
			#"bytes_cat sxiC_c14 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s15 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 (Tb1 (Tb1 mz)))) = sxiC_c15"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 14)))
				(Teqtr (sxiC_succ ,(bkNat 14) (mpbir (sxiC_belCong (Teqtr sxiS_14 sxiE_14)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s14)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 14)) (sxik_bytes_cat2 (Teqtr sxiS_14 sxiE_14)))))))
		(def F local sxiC_c16 () class
			#"bytes_cat sxiC_c15 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) sx_pad10")
		(theorem F sxiC_s16 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = sxiC_c16"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 15)))
				(Teqtr (sxiC_succ ,(bkNat 15) (mpbir (sxiC_belCong (Teqtr sxiS_15 sxiE_2)) sxiBel_nop))
					(Teqtr (sxik_bytes_cat0 sxiC_s15)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 15)) (sxik_bytes_cat2 (Teqtr sxiS_15 sxiE_2)))))))
		(def F local sxiC_c17 () class
			#"bytes_cat sxiC_c16 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) sx_pad10")
		(theorem F sxiC_s17 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = sxiC_c17"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 16)))
				(Teqtr (sxiC_succ ,(bkNat 16) (mpbir (sxiC_belCong (Teqtr sxiS_16 sxiE_2)) sxiBel_nop))
					(Teqtr (sxik_bytes_cat0 sxiC_s16)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 16)) (sxik_bytes_cat2 (Teqtr sxiS_16 sxiE_2)))))))
		(def F local sxiC_c18 () class
			#"bytes_cat sxiC_c17 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s18 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = sxiC_c18"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 17)))
				(Teqtr (sxiC_succ ,(bkNat 17) (mpbir (sxiC_belCong (Teqtr sxiS_17 sxiE_17)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s17)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 17)) (sxik_bytes_cat2 (Teqtr sxiS_17 sxiE_17)))))))
		(def F local sxiC_c19 () class
			#"bytes_cat sxiC_c18 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb0 (Tb1 mz)) sx_pad8)")
		(theorem F sxiC_s19 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))) = sxiC_c19"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 18)))
				(Teqtr (sxiC_succ ,(bkNat 18) (mpbir (sxiC_belCong (Teqtr sxiS_18 sxiE_18)) sxiBel_e2))
					(Teqtr (sxik_bytes_cat0 sxiC_s18)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 18)) (sxik_bytes_cat2 (Teqtr sxiS_18 sxiE_18)))))))
		(def F local sxiC_c20 () class
			#"bytes_cat sxiC_c19 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s20 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = sxiC_c20"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 19)))
				(Teqtr (sxiC_succ ,(bkNat 19) (mpbir (sxiC_belCong (Teqtr sxiS_19 sxiE_19)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s19)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 19)) (sxik_bytes_cat2 (Teqtr sxiS_19 sxiE_19)))))))
		(def F local sxiC_c21 () class
			#"bytes_cat sxiC_c20 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s21 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))) = sxiC_c21"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 20)))
				(Teqtr (sxiC_succ ,(bkNat 20) (mpbir (sxiC_belCong (Teqtr sxiS_20 sxiE_20)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s20)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 20)) (sxik_bytes_cat2 (Teqtr sxiS_20 sxiE_20)))))))
		(def F local sxiC_c22 () class
			#"bytes_cat sxiC_c21 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s22 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = sxiC_c22"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 21)))
				(Teqtr (sxiC_succ ,(bkNat 21) (mpbir (sxiC_belCong (Teqtr sxiS_21 sxiE_21)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s21)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 21)) (sxik_bytes_cat2 (Teqtr sxiS_21 sxiE_21)))))))
		(def F local sxiC_c23 () class
			#"bytes_cat sxiC_c22 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) sx_pad8)")
		(theorem F sxiC_s23 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))) = sxiC_c23"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 22)))
				(Teqtr (sxiC_succ ,(bkNat 22) (mpbir (sxiC_belCong (Teqtr sxiS_22 sxiE_8)) sxiBel_e2))
					(Teqtr (sxik_bytes_cat0 sxiC_s22)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 22)) (sxik_bytes_cat2 (Teqtr sxiS_22 sxiE_8)))))))
		(def F local sxiC_c24 () class
			#"bytes_cat sxiC_c23 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s24 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) = sxiC_c24"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 23)))
				(Teqtr (sxiC_succ ,(bkNat 23) (mpbir (sxiC_belCong (Teqtr sxiS_23 sxiE_19)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s23)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 23)) (sxik_bytes_cat2 (Teqtr sxiS_23 sxiE_19)))))))
		(def F local sxiC_c25 () class
			#"bytes_cat sxiC_c24 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s25 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) = sxiC_c25"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 24)))
				(Teqtr (sxiC_succ ,(bkNat 24) (mpbir (sxiC_belCong (Teqtr sxiS_24 sxiE_24)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s24)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 24)) (sxik_bytes_cat2 (Teqtr sxiS_24 sxiE_24)))))))
		(def F local sxiC_c26 () class
			#"bytes_cat sxiC_c25 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s26 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) = sxiC_c26"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 25)))
				(Teqtr (sxiC_succ ,(bkNat 25) (mpbir (sxiC_belCong (Teqtr sxiS_25 sxiE_20)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s25)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 25)) (sxik_bytes_cat2 (Teqtr sxiS_25 sxiE_20)))))))
		(def F local sxiC_c27 () class
			#"bytes_cat sxiC_c26 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s27 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))) = sxiC_c27"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 26)))
				(Teqtr (sxiC_succ ,(bkNat 26) (mpbir (sxiC_belCong (Teqtr sxiS_26 sxiE_26)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s26)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 26)) (sxik_bytes_cat2 (Teqtr sxiS_26 sxiE_26)))))))
		(def F local sxiC_c28 () class
			#"bytes_cat sxiC_c27 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb1 mz))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s28 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))) = sxiC_c28"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 27)))
				(Teqtr (sxiC_succ ,(bkNat 27) (mpbir (sxiC_belCong (Teqtr sxiS_27 sxiE_27)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s27)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 27)) (sxik_bytes_cat2 (Teqtr sxiS_27 sxiE_27)))))))
		(def F local sxiC_c29 () class
			#"bytes_cat sxiC_c28 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) sx_pad8)")
		(theorem F sxiC_s29 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))) = sxiC_c29"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 28)))
				(Teqtr (sxiC_succ ,(bkNat 28) (mpbir (sxiC_belCong (Teqtr sxiS_28 sxiE_8)) sxiBel_e2))
					(Teqtr (sxik_bytes_cat0 sxiC_s28)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 28)) (sxik_bytes_cat2 (Teqtr sxiS_28 sxiE_8)))))))
		(def F local sxiC_c30 () class
			#"bytes_cat sxiC_c29 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s30 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))) = sxiC_c30"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 29)))
				(Teqtr (sxiC_succ ,(bkNat 29) (mpbir (sxiC_belCong (Teqtr sxiS_29 sxiE_29)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s29)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 29)) (sxik_bytes_cat2 (Teqtr sxiS_29 sxiE_29)))))))
		(def F local sxiC_c31 () class
			#"bytes_cat sxiC_c30 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 mz))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s31 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))) = sxiC_c31"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 30)))
				(Teqtr (sxiC_succ ,(bkNat 30) (mpbir (sxiC_belCong (Teqtr sxiS_30 sxiE_30)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s30)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 30)) (sxik_bytes_cat2 (Teqtr sxiS_30 sxiE_30)))))))
		(def F local sxiC_c32 () class
			#"bytes_cat sxiC_c31 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s32 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))) = sxiC_c32"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 31)))
				(Teqtr (sxiC_succ ,(bkNat 31) (mpbir (sxiC_belCong (Teqtr sxiS_31 sxiE_31)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s31)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 31)) (sxik_bytes_cat2 (Teqtr sxiS_31 sxiE_31)))))))
		(def F local sxiC_c33 () class
			#"bytes_cat sxiC_c32 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 mz)) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s33 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))) = sxiC_c33"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 32)))
				(Teqtr (sxiC_succ ,(bkNat 32) (mpbir (sxiC_belCong (Teqtr sxiS_32 sxiE_12)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s32)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 32)) (sxik_bytes_cat2 (Teqtr sxiS_32 sxiE_12)))))))
		(def F local sxiC_c34 () class
			#"bytes_cat sxiC_c33 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s34 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))) = sxiC_c34"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 33)))
				(Teqtr (sxiC_succ ,(bkNat 33) (mpbir (sxiC_belCong (Teqtr sxiS_33 sxiE_10)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s33)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 33)) (sxik_bytes_cat2 (Teqtr sxiS_33 sxiE_10)))))))
		(def F local sxiC_c35 () class
			#"bytes_cat sxiC_c34 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s35 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))) = sxiC_c35"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 34)))
				(Teqtr (sxiC_succ ,(bkNat 34) (mpbir (sxiC_belCong (Teqtr sxiS_34 sxiE_34)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s34)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 34)) (sxik_bytes_cat2 (Teqtr sxiS_34 sxiE_34)))))))
		(def F local sxiC_c36 () class
			#"bytes_cat sxiC_c35 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s36 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))) = sxiC_c36"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 35)))
				(Teqtr (sxiC_succ ,(bkNat 35) (mpbir (sxiC_belCong (Teqtr sxiS_35 sxiE_35)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s35)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 35)) (sxik_bytes_cat2 (Teqtr sxiS_35 sxiE_35)))))))
		(def F local sxiC_c37 () class
			#"bytes_cat sxiC_c36 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))) sx_pad10")
		(theorem F sxiC_s37 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))) = sxiC_c37"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 36)))
				(Teqtr (sxiC_succ ,(bkNat 36) (mpbir (sxiC_belCong (Teqtr sxiS_36 sxiE_2)) sxiBel_nop))
					(Teqtr (sxik_bytes_cat0 sxiC_s36)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 36)) (sxik_bytes_cat2 (Teqtr sxiS_36 sxiE_2)))))))
		(def F local sxiC_c38 () class
			#"bytes_cat sxiC_c37 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s38 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))) = sxiC_c38"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 37)))
				(Teqtr (sxiC_succ ,(bkNat 37) (mpbir (sxiC_belCong (Teqtr sxiS_37 sxiE_37)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s37)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 37)) (sxik_bytes_cat2 (Teqtr sxiS_37 sxiE_37)))))))
		(def F local sxiC_c39 () class
			#"bytes_cat sxiC_c38 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s39 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))) = sxiC_c39"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 38)))
				(Teqtr (sxiC_succ ,(bkNat 38) (mpbir (sxiC_belCong (Teqtr sxiS_38 sxiE_38)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s38)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 38)) (sxik_bytes_cat2 (Teqtr sxiS_38 sxiE_38)))))))
		(def F local sxiC_c40 () class
			#"bytes_cat sxiC_c39 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s40 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) = sxiC_c40"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 39)))
				(Teqtr (sxiC_succ ,(bkNat 39) (mpbir (sxiC_belCong (Teqtr sxiS_39 sxiE_20)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s39)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 39)) (sxik_bytes_cat2 (Teqtr sxiS_39 sxiE_20)))))))
		(def F local sxiC_c41 () class
			#"bytes_cat sxiC_c40 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s41 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) = sxiC_c41"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 40)))
				(Teqtr (sxiC_succ ,(bkNat 40) (mpbir (sxiC_belCong (Teqtr sxiS_40 sxiE_26)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s40)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 40)) (sxik_bytes_cat2 (Teqtr sxiS_40 sxiE_26)))))))
		(def F local sxiC_c42 () class
			#"bytes_cat sxiC_c41 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s42 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) = sxiC_c42"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 41)))
				(Teqtr (sxiC_succ ,(bkNat 41) (mpbir (sxiC_belCong (Teqtr sxiS_41 sxiE_7)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s41)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 41)) (sxik_bytes_cat2 (Teqtr sxiS_41 sxiE_7)))))))
		(def F local sxiC_c43 () class
			#"bytes_cat sxiC_c42 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) sx_pad8)")
		(theorem F sxiC_s43 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))) = sxiC_c43"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 42)))
				(Teqtr (sxiC_succ ,(bkNat 42) (mpbir (sxiC_belCong (Teqtr sxiS_42 sxiE_8)) sxiBel_e2))
					(Teqtr (sxik_bytes_cat0 sxiC_s42)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 42)) (sxik_bytes_cat2 (Teqtr sxiS_42 sxiE_8)))))))
		(def F local sxiC_c44 () class
			#"bytes_cat sxiC_c43 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s44 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))) = sxiC_c44"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 43)))
				(Teqtr (sxiC_succ ,(bkNat 43) (mpbir (sxiC_belCong (Teqtr sxiS_43 sxiE_43)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s43)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 43)) (sxik_bytes_cat2 (Teqtr sxiS_43 sxiE_43)))))))
		(def F local sxiC_c45 () class
			#"bytes_cat sxiC_c44 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s45 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))) = sxiC_c45"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 44)))
				(Teqtr (sxiC_succ ,(bkNat 44) (mpbir (sxiC_belCong (Teqtr sxiS_44 sxiE_29)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s44)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 44)) (sxik_bytes_cat2 (Teqtr sxiS_44 sxiE_29)))))))
		(def F local sxiC_c46 () class
			#"bytes_cat sxiC_c45 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s46 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))) = sxiC_c46"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 45)))
				(Teqtr (sxiC_succ ,(bkNat 45) (mpbir (sxiC_belCong (Teqtr sxiS_45 sxiE_45)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s45)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 45)) (sxik_bytes_cat2 (Teqtr sxiS_45 sxiE_45)))))))
		(def F local sxiC_c47 () class
			#"bytes_cat sxiC_c46 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 mz)) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s47 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))) = sxiC_c47"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 46)))
				(Teqtr (sxiC_succ ,(bkNat 46) (mpbir (sxiC_belCong (Teqtr sxiS_46 sxiE_46)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s46)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 46)) (sxik_bytes_cat2 (Teqtr sxiS_46 sxiE_46)))))))
		(def F local sxiC_c48 () class
			#"bytes_cat sxiC_c47 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))) (Tb0 (Tb1 mz)) sx_pad8)")
		(theorem F sxiC_s48 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) = sxiC_c48"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 47)))
				(Teqtr (sxiC_succ ,(bkNat 47) (mpbir (sxiC_belCong (Teqtr sxiS_47 sxiE_13)) sxiBel_e2))
					(Teqtr (sxik_bytes_cat0 sxiC_s47)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 47)) (sxik_bytes_cat2 (Teqtr sxiS_47 sxiE_13)))))))
		(def F local sxiC_c49 () class
			#"bytes_cat sxiC_c48 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s49 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) = sxiC_c49"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 48)))
				(Teqtr (sxiC_succ ,(bkNat 48) (mpbir (sxiC_belCong (Teqtr sxiS_48 sxiE_9)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s48)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 48)) (sxik_bytes_cat2 (Teqtr sxiS_48 sxiE_9)))))))
		(def F local sxiC_c50 () class
			#"bytes_cat sxiC_c49 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7)")
		(theorem F sxiC_s50 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) = sxiC_c50"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 49)))
				(Teqtr (sxiC_succ ,(bkNat 49) (mpbir (sxiC_belCong (Teqtr sxiS_49 sxiE_49)) sxiBel_e3))
					(Teqtr (sxik_bytes_cat0 sxiC_s49)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 49)) (sxik_bytes_cat2 (Teqtr sxiS_49 sxiE_49)))))))
		(def F local sxiC_c51 () class
			#"bytes_cat sxiC_c50 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))")
		(theorem F sxiC_s51 () #"sxiC_pre (bk_E sx_L) (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) = sxiC_c51"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 50)))
				(Teqtr (sxiC_succ ,(bkNat 50) (mpbir (sxiC_belCong (Teqtr sxiS_50 sxiE_50)) sxiBel_movI))
					(Teqtr (sxik_bytes_cat0 sxiC_s50)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 50)) (sxik_bytes_cat2 (Teqtr sxiS_50 sxiE_50)))))))
		(def F local sxiC_c52 () class
			#"bytes_cat sxiC_c51 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))) (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 mz))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb1 mz))))) (Tb0 (Tb1 mz)) sx_pad8)")
		(theorem F sxiC_s52 () #"sxiC_pre (bk_E sx_L) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))) = sxiC_c52"
			`(Teqtr (sxiC_preCong (Teqcom ,(bkSuc 51)))
				(Teqtr (sxiC_succ ,(bkNat 51) (mpbir (sxiC_belCong (Teqtr sxiS_51 sxiE_51)) sxiBel_e2))
					(Teqtr (sxik_bytes_cat0 sxiC_s51)
						(Teqtr (sxik_bytes_cat1 ,(bkMul 10 51)) (sxik_bytes_cat2 (Teqtr sxiS_51 sxiE_51)))))))
		(theorem F sxiC_code () #"bk_code sx_L = sxiC_c52"
			'(Teqtr (sxiC_preCong sxiB_total) sxiC_s52))
		# The code is a sequence of 520 octets
		(theorem F sxiQe_0 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 mz))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_0)
				(bk_eMovISeq ,(bkNat 5) ,(bkLt 5 16) ,(bkNat 3) ,(bkLt 3 18446744073709551616))))
		(theorem F sxiQe_1 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_1)
				(bk_eMovISeq ,(bkNat 6) ,(bkLt 6 16) ,(bkNat 0) ,(bkLt 0 18446744073709551616))))
		(theorem F sxiQe_2 () #"bytes_seq sx_pad10 (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(mpbi (wrCode_seqCongL sxiE_2) bk_eNopSeq))
		(theorem F sxiQe_3 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_3) (bk_eMovRSeq ,(bkNat 6) ,(bkLt 6 16) ,(bkNat 8) ,(bkLt 8 16))))
		(theorem F sxiQe_4 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_4) (bk_eMovRSeq ,(bkNat 5) ,(bkLt 5 16) ,(bkNat 9) ,(bkLt 9 16))))
		(theorem F sxiQe_5 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_5) (bk_eMovRSeq ,(bkNat 8) ,(bkLt 8 16) ,(bkNat 5) ,(bkLt 5 16))))
		(theorem F sxiQe_6 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_6) (bk_eMovRSeq ,(bkNat 9) ,(bkLt 9 16) ,(bkNat 6) ,(bkLt 6 16))))
		(theorem F sxiQe_7 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_7)
				(bk_eMovISeq ,(bkNat 1) ,(bkLt 1 16) ,(bkNat 4194524) ,(bkLt 4194524 18446744073709551616))))
		(theorem F sxiQe_8 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) sx_pad8) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(mpbi (wrCode_seqCongL sxiE_8) bk_eJmpSeq))
		(theorem F sxiQe_9 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_9)
				(bk_eMovISeq ,(bkNat 7) ,(bkLt 7 16) ,(bkNat 0) ,(bkLt 0 18446744073709551616))))
		(theorem F sxiQe_10 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_10) (bk_eMovRSeq ,(bkNat 6) ,(bkLt 6 16) ,(bkNat 1) ,(bkLt 1 16))))
		(theorem F sxiQe_11 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_11) (bk_eSubSeq ,(bkNat 7) ,(bkLt 7 16) ,(bkNat 1) ,(bkLt 1 16))))
		(theorem F sxiQe_12 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 mz)) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_12)
				(bk_eMovISeq ,(bkNat 8) ,(bkLt 8 16) ,(bkNat 1) ,(bkLt 1 18446744073709551616))))
		(theorem F sxiQe_13 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))) (Tb0 (Tb1 mz)) sx_pad8) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_13) (bk_eJrcxzSeq ,(bkNat 18) ,(bkLt 18 256))))
		(theorem F sxiQe_14 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_14)
				(bk_eMovISeq ,(bkNat 8) ,(bkLt 8 16) ,(bkNat 0) ,(bkLt 0 18446744073709551616))))
		(theorem F sxiQe_17 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_17) (bk_eMovRSeq ,(bkNat 8) ,(bkLt 8 16) ,(bkNat 1) ,(bkLt 1 16))))
		(theorem F sxiQe_18 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))) (Tb0 (Tb1 mz)) sx_pad8) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_18) (bk_eJrcxzSeq ,(bkNat 48) ,(bkLt 48 256))))
		(theorem F sxiQe_19 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_19) (bk_eMovRSeq ,(bkNat 5) ,(bkLt 5 16) ,(bkNat 11) ,(bkLt 11 16))))
		(theorem F sxiQe_20 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_20) (bk_eMovRSeq ,(bkNat 11) ,(bkLt 11 16) ,(bkNat 5) ,(bkLt 5 16))))
		(theorem F sxiQe_21 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_21)
				(bk_eMovISeq ,(bkNat 1) ,(bkLt 1 16) ,(bkNat 4194864) ,(bkLt 4194864 18446744073709551616))))
		(theorem F sxiQe_24 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_24) (bk_eMovRSeq ,(bkNat 6) ,(bkLt 6 16) ,(bkNat 12) ,(bkLt 12 16))))
		(theorem F sxiQe_26 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_26) (bk_eMovRSeq ,(bkNat 12) ,(bkLt 12 16) ,(bkNat 6) ,(bkLt 6 16))))
		(theorem F sxiQe_27 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb1 mz))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_27)
				(bk_eMovISeq ,(bkNat 1) ,(bkLt 1 16) ,(bkNat 4194724) ,(bkLt 4194724 18446744073709551616))))
		(theorem F sxiQe_29 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_29) (bk_eMovRSeq ,(bkNat 5) ,(bkLt 5 16) ,(bkNat 1) ,(bkLt 1 16))))
		(theorem F sxiQe_30 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 mz))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_30) (bk_eAddSeq ,(bkNat 6) ,(bkLt 6 16) ,(bkNat 1) ,(bkLt 1 16))))
		(theorem F sxiQe_31 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_31) (bk_eMovRSeq ,(bkNat 1) ,(bkLt 1 16) ,(bkNat 7) ,(bkLt 7 16))))
		(theorem F sxiQe_34 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_34) (bk_eSubSeq ,(bkNat 8) ,(bkLt 8 16) ,(bkNat 1) ,(bkLt 1 16))))
		(theorem F sxiQe_35 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_35) (bk_eMovRSeq ,(bkNat 1) ,(bkLt 1 16) ,(bkNat 9) ,(bkLt 9 16))))
		(theorem F sxiQe_37 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_37) (bk_eMovRSeq ,(bkNat 7) ,(bkLt 7 16) ,(bkNat 11) ,(bkLt 11 16))))
		(theorem F sxiQe_38 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_38) (bk_eMovRSeq ,(bkNat 9) ,(bkLt 9 16) ,(bkNat 12) ,(bkLt 12 16))))
		(theorem F sxiQe_43 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb1 (Tb1 mz)))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_43)
				(bk_eMovISeq ,(bkNat 6) ,(bkLt 6 16) ,(bkNat 6) ,(bkLt 6 18446744073709551616))))
		(theorem F sxiQe_45 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_45) (bk_eSubSeq ,(bkNat 6) ,(bkLt 6 16) ,(bkNat 1) ,(bkLt 1 16))))
		(theorem F sxiQe_46 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 mz)) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_46)
				(bk_eMovISeq ,(bkNat 7) ,(bkLt 7 16) ,(bkNat 1) ,(bkLt 1 18446744073709551616))))
		(theorem F sxiQe_49 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) sx_pad7) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_49) (bk_eMovRSeq ,(bkNat 7) ,(bkLt 7 16) ,(bkNat 7) ,(bkLt 7 16))))
		(theorem F sxiQe_50 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (wrCode_seqCongL sxiE_50)
				(bk_eMovISeq ,(bkNat 0) ,(bkLt 0 16) ,(bkNat 60) ,(bkLt 60 18446744073709551616))))
		(theorem F sxiQe_51 ()
			#"bytes_seq (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 mz))))) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb1 mz))))) (Tb0 (Tb1 mz)) sx_pad8) (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(mpbi (wrCode_seqCongL sxiE_51) bk_eSysSeq))
		(theorem F sxiQ_0 () #"bytes_seq sxiC_c0 mz"
			'bytes_emptySeq)
		(theorem F sxiQ_1 () #"bytes_seq sxiC_c1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(mpbi (xSqCong ,(bkAdd 0 10)) (bytes_catSeq sxiQ_0 sxiQe_0)))
		(theorem F sxiQ_2 () #"bytes_seq sxiC_c2 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			`(mpbi (xSqCong ,(bkAdd 10 10)) (bytes_catSeq sxiQ_1 sxiQe_1)))
		(theorem F sxiQ_3 () #"bytes_seq sxiC_c3 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			`(mpbi (xSqCong ,(bkAdd 20 10)) (bytes_catSeq sxiQ_2 sxiQe_2)))
		(theorem F sxiQ_4 () #"bytes_seq sxiC_c4 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			`(mpbi (xSqCong ,(bkAdd 30 10)) (bytes_catSeq sxiQ_3 sxiQe_3)))
		(theorem F sxiQ_5 () #"bytes_seq sxiC_c5 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			`(mpbi (xSqCong ,(bkAdd 40 10)) (bytes_catSeq sxiQ_4 sxiQe_4)))
		(theorem F sxiQ_6 () #"bytes_seq sxiC_c6 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			`(mpbi (xSqCong ,(bkAdd 50 10)) (bytes_catSeq sxiQ_5 sxiQe_5)))
		(theorem F sxiQ_7 () #"bytes_seq sxiC_c7 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			`(mpbi (xSqCong ,(bkAdd 60 10)) (bytes_catSeq sxiQ_6 sxiQe_6)))
		(theorem F sxiQ_8 () #"bytes_seq sxiC_c8 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			`(mpbi (xSqCong ,(bkAdd 70 10)) (bytes_catSeq sxiQ_7 sxiQe_7)))
		(theorem F sxiQ_9 () #"bytes_seq sxiC_c9 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			`(mpbi (xSqCong ,(bkAdd 80 10)) (bytes_catSeq sxiQ_8 sxiQe_8)))
		(theorem F sxiQ_10 () #"bytes_seq sxiC_c10 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			`(mpbi (xSqCong ,(bkAdd 90 10)) (bytes_catSeq sxiQ_9 sxiQe_9)))
		(theorem F sxiQ_11 () #"bytes_seq sxiC_c11 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			`(mpbi (xSqCong ,(bkAdd 100 10)) (bytes_catSeq sxiQ_10 sxiQe_10)))
		(theorem F sxiQ_12 () #"bytes_seq sxiC_c12 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			`(mpbi (xSqCong ,(bkAdd 110 10)) (bytes_catSeq sxiQ_11 sxiQe_11)))
		(theorem F sxiQ_13 () #"bytes_seq sxiC_c13 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 120 10)) (bytes_catSeq sxiQ_12 sxiQe_12)))
		(theorem F sxiQ_14 () #"bytes_seq sxiC_c14 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 130 10)) (bytes_catSeq sxiQ_13 sxiQe_13)))
		(theorem F sxiQ_15 () #"bytes_seq sxiC_c15 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 140 10)) (bytes_catSeq sxiQ_14 sxiQe_14)))
		(theorem F sxiQ_16 () #"bytes_seq sxiC_c16 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 150 10)) (bytes_catSeq sxiQ_15 sxiQe_2)))
		(theorem F sxiQ_17 () #"bytes_seq sxiC_c17 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 160 10)) (bytes_catSeq sxiQ_16 sxiQe_2)))
		(theorem F sxiQ_18 () #"bytes_seq sxiC_c18 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 170 10)) (bytes_catSeq sxiQ_17 sxiQe_17)))
		(theorem F sxiQ_19 () #"bytes_seq sxiC_c19 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 180 10)) (bytes_catSeq sxiQ_18 sxiQe_18)))
		(theorem F sxiQ_20 () #"bytes_seq sxiC_c20 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 190 10)) (bytes_catSeq sxiQ_19 sxiQe_19)))
		(theorem F sxiQ_21 () #"bytes_seq sxiC_c21 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 200 10)) (bytes_catSeq sxiQ_20 sxiQe_20)))
		(theorem F sxiQ_22 () #"bytes_seq sxiC_c22 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 210 10)) (bytes_catSeq sxiQ_21 sxiQe_21)))
		(theorem F sxiQ_23 () #"bytes_seq sxiC_c23 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 220 10)) (bytes_catSeq sxiQ_22 sxiQe_8)))
		(theorem F sxiQ_24 () #"bytes_seq sxiC_c24 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 230 10)) (bytes_catSeq sxiQ_23 sxiQe_19)))
		(theorem F sxiQ_25 () #"bytes_seq sxiC_c25 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))"
			`(mpbi (xSqCong ,(bkAdd 240 10)) (bytes_catSeq sxiQ_24 sxiQe_24)))
		(theorem F sxiQ_26 () #"bytes_seq sxiC_c26 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 250 10)) (bytes_catSeq sxiQ_25 sxiQe_20)))
		(theorem F sxiQ_27 () #"bytes_seq sxiC_c27 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 260 10)) (bytes_catSeq sxiQ_26 sxiQe_26)))
		(theorem F sxiQ_28 () #"bytes_seq sxiC_c28 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 270 10)) (bytes_catSeq sxiQ_27 sxiQe_27)))
		(theorem F sxiQ_29 () #"bytes_seq sxiC_c29 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 280 10)) (bytes_catSeq sxiQ_28 sxiQe_8)))
		(theorem F sxiQ_30 () #"bytes_seq sxiC_c30 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 290 10)) (bytes_catSeq sxiQ_29 sxiQe_29)))
		(theorem F sxiQ_31 () #"bytes_seq sxiC_c31 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 300 10)) (bytes_catSeq sxiQ_30 sxiQe_30)))
		(theorem F sxiQ_32 () #"bytes_seq sxiC_c32 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 310 10)) (bytes_catSeq sxiQ_31 sxiQe_31)))
		(theorem F sxiQ_33 () #"bytes_seq sxiC_c33 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 320 10)) (bytes_catSeq sxiQ_32 sxiQe_12)))
		(theorem F sxiQ_34 () #"bytes_seq sxiC_c34 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 330 10)) (bytes_catSeq sxiQ_33 sxiQe_10)))
		(theorem F sxiQ_35 () #"bytes_seq sxiC_c35 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 340 10)) (bytes_catSeq sxiQ_34 sxiQe_34)))
		(theorem F sxiQ_36 () #"bytes_seq sxiC_c36 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 350 10)) (bytes_catSeq sxiQ_35 sxiQe_35)))
		(theorem F sxiQ_37 () #"bytes_seq sxiC_c37 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 360 10)) (bytes_catSeq sxiQ_36 sxiQe_2)))
		(theorem F sxiQ_38 () #"bytes_seq sxiC_c38 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 370 10)) (bytes_catSeq sxiQ_37 sxiQe_37)))
		(theorem F sxiQ_39 () #"bytes_seq sxiC_c39 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 380 10)) (bytes_catSeq sxiQ_38 sxiQe_38)))
		(theorem F sxiQ_40 () #"bytes_seq sxiC_c40 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 390 10)) (bytes_catSeq sxiQ_39 sxiQe_20)))
		(theorem F sxiQ_41 () #"bytes_seq sxiC_c41 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 400 10)) (bytes_catSeq sxiQ_40 sxiQe_26)))
		(theorem F sxiQ_42 () #"bytes_seq sxiC_c42 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 410 10)) (bytes_catSeq sxiQ_41 sxiQe_7)))
		(theorem F sxiQ_43 () #"bytes_seq sxiC_c43 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 420 10)) (bytes_catSeq sxiQ_42 sxiQe_8)))
		(theorem F sxiQ_44 () #"bytes_seq sxiC_c44 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 430 10)) (bytes_catSeq sxiQ_43 sxiQe_43)))
		(theorem F sxiQ_45 () #"bytes_seq sxiC_c45 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 440 10)) (bytes_catSeq sxiQ_44 sxiQe_29)))
		(theorem F sxiQ_46 () #"bytes_seq sxiC_c46 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 450 10)) (bytes_catSeq sxiQ_45 sxiQe_45)))
		(theorem F sxiQ_47 () #"bytes_seq sxiC_c47 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 460 10)) (bytes_catSeq sxiQ_46 sxiQe_46)))
		(theorem F sxiQ_48 () #"bytes_seq sxiC_c48 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 470 10)) (bytes_catSeq sxiQ_47 sxiQe_13)))
		(theorem F sxiQ_49 () #"bytes_seq sxiC_c49 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 480 10)) (bytes_catSeq sxiQ_48 sxiQe_9)))
		(theorem F sxiQ_50 () #"bytes_seq sxiC_c50 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 490 10)) (bytes_catSeq sxiQ_49 sxiQe_49)))
		(theorem F sxiQ_51 () #"bytes_seq sxiC_c51 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))"
			`(mpbi (xSqCong ,(bkAdd 500 10)) (bytes_catSeq sxiQ_50 sxiQe_50)))
		(theorem F sxiQ_52 ()
			#"bytes_seq sxiC_c52 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))"
			`(mpbi (xSqCong ,(bkAdd 510 10)) (bytes_catSeq sxiQ_51 sxiQe_51)))
		(theorem F sxiQ_code ()
			#"bytes_seq (bk_code sx_L) (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))"
			'(mpbir (wrCode_seqCongL sxiC_code) sxiQ_52))
		(theorem F sxiH_off () #"wr_off bk_T0 u1 = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			`(Teqtr (wrCode_offCong Tb10)
				(Teqtr (wr_offSucc pZeroNat)
					(Teqtr (pAddEq wr_offZero (wr_insLenMov bkE_notSys)) ,(bkAdd 0 10)))))
		(theorem F sxiH_size ()
			#"wr_size bk_T0 u1 (bk_code sx_L) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))))))"
			`(Teqtr (Taddeq2 (Teqtr (pAddEq sxiH_off (x_seqLength sxiQ_code)) ,(bkAdd 10 520)))
				,(bkAdd 120 530)))
		(theorem F sxiW_650 ()
			#"wr_le64 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))))) = (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))"
			`(Teqtr
				(sxik_bytes_cat0
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 2)) ,(bkAdd 138 512)) (ax_mp ,(bkNat 2) (ax_mp ,(bkLt 138 256) (ax_mp ,(bkNat 138) wr_divmodEq)))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 2)) ,(bkAdd 138 512)) (ax_mp ,(bkNat 2) (ax_mp ,(bkLt 138 256) (ax_mp ,(bkNat 138) wr_divmodEq)))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 2 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 2)) ,(bkAdd 138 512)) (ax_mp ,(bkNat 2) (ax_mp ,(bkLt 138 256) (ax_mp ,(bkNat 138) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 2 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 2)) ,(bkAdd 138 512)) (ax_mp ,(bkNat 2) (ax_mp ,(bkLt 138 256) (ax_mp ,(bkNat 138) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 2 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))
				(sxik_bytes_cat2
					(Teqtr
						(sxik_bytes_cat0
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 2)) ,(bkAdd 138 512)) (ax_mp ,(bkNat 2) (ax_mp ,(bkLt 138 256) (ax_mp ,(bkNat 138) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 2 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 2)) ,(bkAdd 138 512)) (ax_mp ,(bkNat 2) (ax_mp ,(bkLt 138 256) (ax_mp ,(bkNat 138) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 2 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))
						(sxik_bytes_cat2
							(Teqtr
								(sxik_bytes_cat0 (sxik_bytes_one0 (Teqtr (sxiW_loEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 2)) ,(bkAdd 138 512)) (ax_mp ,(bkNat 2) (ax_mp ,(bkLt 138 256) (ax_mp ,(bkNat 138) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 2 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anli (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))
								(sxik_bytes_cat2 (sxik_bytes_one0 (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (Teqtr (sxiW_hiEq (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 2)) ,(bkAdd 138 512)) (ax_mp ,(bkNat 2) (ax_mp ,(bkLt 138 256) (ax_mp ,(bkNat 138) wr_divmodEq)))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 2 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 2 256) (ax_mp ,(bkNat 2) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))) (anri (ax_mp (Teqtr (Taddeq2 ,(bkMul 256 0)) ,(bkAdd 0 0)) (ax_mp ,(bkNat 0) (ax_mp ,(bkLt 0 256) (ax_mp ,(bkNat 0) wr_divmodEq))))))))))))))
		(theorem F sxiH_header ()
			#"wr_header (wr_size bk_T0 u1 (bk_code sx_L)) = bytes_cat (bytes_cat wr_ehdr (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))) (bytes_cat (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))) (Tb1 mz) (bytes_one (Tb0 (Tb1 mz)))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) wr_align)"
			'(Teqtr (sxik_bytes_cat0 (sxik_bytes_cat2 (Teqtr (wrCode_le64Cong sxiH_size) sxiW_650)))
				(sxik_bytes_cat2 (sxik_bytes_cat0 (Teqtr (wrCode_le64Cong sxiH_size) sxiW_650)))))
		(theorem F sxiH_enc ()
			#"wr_enc bk_T0 bk_Z0 bk_Z0 u1 mz = (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			'(Teqtr (wr_encMovEq bkE_notSys)
				(Teqtr (ax_mp tru (wrCode_movCong (La1i bkE_T0) (La1i bkE_wimm))) (sxik_bytes_cat2 sxiW_0))))
		(theorem F sxiH_code ()
			#"wr_code bk_T0 bk_Z0 bk_Z0 u1 u1 = (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))"
			'(Teqtr (wrCode_codeCong Tb10)
				(Teqtr (wr_codeSucc pZeroNat)
					(Teqtr (sxik_bytes_cat0 wr_codeZero)
						(Teqtr (sxik_bytes_cat1 wr_offZero)
							(Teqtr (sxiH_catE (mpbir (wrCode_seqCongL (wr_encMovEq bkE_notSys)) (wrCode_movSeq (ax_mp bkE_T0 (Lsyl orl orl)) (mpbir (bNatCong bkE_wimm) pZeroNat) (mpbir (word_ltCongL bkE_wimm) sxa_mCz)))) sxiH_enc))))))
		# The writer accepts the code of `sum`, and its image is the literal `sx_elf`
		(theorem F pub sx_wrOk () #"wr_ok bk_T0 bk_Z0 bk_Z0 u1 (bk_code sx_L)"
			`(iani
				(iani
					(iani tu1
						(!! ax_gen k
							(mpbird (Lsyl wrCode_insOkCong (sylc sxa_lt1 (Lsyl indNatCv anl) anr)) (La1i (iani (iani (ax_mp bkE_T0 (Lsyl orl (Lsyl orl orl))) (ax_mp bkE_Z0 orl)) (iani (iani (mpbir (bNatCong bkE_Z0) pZeroNat) (mpbir (word_ltCongL bkE_wimm) sxa_mCz)) (La1i (iani bkE_Z0 bkE_Z0))))))))
					(mt Teqcom (bkT_neOf pZeroNat ,(bkLt 0 1))))
				(iani (x_seqView sxiQ_code)
					(mpbir (word_ltCongL sxiH_size)
						(mpbir (ordLtCongR ,(bkSuc 2147483648)) ,(bkLt 650 2147483649))))))
		(theorem F pub sx_image () #"bk_image sx_L = sx_elf"
			'(Teqtr (sxik_bytes_cat0 sxiH_header)
				(sxik_bytes_cat2
					(Teqtr (sxik_bytes_cat0 sxiH_code)
						(Teqtr (sxik_bytes_cat1 sxiH_off) (sxik_bytes_cat2 sxiC_code))))))))
