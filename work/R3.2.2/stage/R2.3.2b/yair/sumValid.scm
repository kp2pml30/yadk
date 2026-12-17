# Transpiled once from R3.2.2/stage/R2.3.2b/yair/sumValid.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R2.3.2b yair sumValid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.3.2b yair irTsem) F) R3.2.2/stage/R2.3.2b/yair/irTsem:)
		(prefix (only (R3.2.2 stage R2.3.2b yair irCat) F) R3.2.2/stage/R2.3.2b/yair/irCat:)
		(prefix (only (R3.2.2 stage R2.3.2b yair sumProg) F) R3.2.2/stage/R2.3.2b/yair/sumProg:))
	(export F sv-deref sv-find sv-solve sv-auto sv-by sv-lk sv-op sv-eff sv-arg sv-kop sv-jmp sv-kjmp sv-keff sv-c64 sv-cong2 sv-cong3 sv-addr sv-case sv-valid)
	(begin
		(define F (unit "R3.2.2/stage/R2.3.2b/yair/sumValid"))
		(import-unit F R3.2.2/stage/R2.3.2b/yair/irTsem:F)
		(import-unit F R3.2.2/stage/R2.3.2b/yair/irCat:F)
		(import-unit F R3.2.2/stage/R2.3.2b/yair/sumProg:F)
		# Type states of a code phase (empty argument list) and of an argument phase, given by class literals
		(def F sv_c ((B G class) (s set) (dummy b g p q set)) wff
			#"E. p E. b E. g E. q (ir_tstate p b g q s /\ zEmpty p /\ b = B /\ g = G /\ zEmpty q)")
		(def F sv_a ((B G Q class) (s set) (dummy b g p q set)) wff
			#"E. p E. b E. g E. q (ir_tstate p b g q s /\ yT1 p /\ b = B /\ g = G /\ q = Q)")
		(def F sv_pr ((P class) (d set) (dummy y set)) wff #"E. y ir_tstep P d y \/ ir_tdone d")
		# Every state reachable from `s` steps or is done
		(def F sv_gd ((P class) (s set) (dummy d set)) wff #"A. d (yReach (ir_tW P) s d -> sv_pr P d)")
		(def F sv_gc ((P B G class) (dummy s set)) wff #"A. s (sv_c B G s -> sv_gd P s)")
		(def F sv_ga ((P B G Q class) (dummy s set)) wff #"A. s (sv_a B G Q s -> sv_gd P s)")
		# Index `I` of the type environment `G` holds `T`
		(def F sv_lk ((G I T class) (dummy g i t set)) wff
			#"A. g A. i A. t (g = G -> i = I -> (ir_look g i t <-> t = T))")
		(def F sv_ty ((P F Q R class) (dummy f q r set)) wff
			#"A. f A. q A. r (f = F -> q = Q -> (ir_opTy P f q r <-> r = R))")
		(def F sv_ety ((F Q class) (dummy f q set)) wff #"A. f A. q (f = F -> q = Q -> ir_effTy f q)")
		(define (sv-deref e)
			(mm1-lazy
				(if (mm1-ref? e) (tac-bind (mm1-get! e) (lambda (%v2) (sv-deref %v2)))
					(if (pair? e) (mm1-map (mm1-efn sv-deref) e) (tac-return e)))))
		(define (sv-find t hs)
			(mm1-lazy
				(let ((%m6 hs))
					(cond ((null? %m6) (tac-return mm1-undef))
						((pair? %m6)
							(let* ((h (car %m6)) (r (cdr %m6)))
								(tac-bind (tac-bind (tac-bind (mm1-infer-type h) (lambda (%v8) (sv-deref %v8))) (lambda (%v9) (tac-return (equal? %v9 t)))) (lambda (%v10) (if %v10 (tac-return h) (sv-find t r))))))
						(else (mm1-error "match: no arm matches" %m6))))))
		# Setness of a literal: a hypothesis, `cz` (or `ir_w1`), `c1`, a set, or any other def unfolding to a pair
		(define (sv-solve t)
			(mm1-lazy
				(tac-bind (sv-deref t)
					(lambda (e)
						(tac-bind (tac-bind (mm1-local-ctx) (lambda (%v15) (sv-find e %v15)))
							(lambda (h)
								(if (mm1-def? h) (mm1-refine h) (let ((%m15 e)) (cond ((and (pair? %m15) (equal? (car %m15) 'ir_isSet) (pair? (cdr %m15)) (pair? (car (cdr %m15))) (equal? (car (car (cdr %m15))) 'cz) (null? (cdr (car (cdr %m15)))) (null? (cdr (cdr %m15)))) (mm1-refine 'ir_czIsSet)) ((and (pair? %m15) (equal? (car %m15) 'ir_isSet) (pair? (cdr %m15)) (pair? (car (cdr %m15))) (equal? (car (car (cdr %m15))) 'ir_w1) (null? (cdr (car (cdr %m15)))) (null? (cdr (cdr %m15)))) (mm1-refine 'ir_czIsSet)) ((and (pair? %m15) (equal? (car %m15) 'ir_isSet) (pair? (cdr %m15)) (pair? (car (cdr %m15))) (equal? (car (car (cdr %m15))) 'c1) (null? (cdr (car (cdr %m15)))) (null? (cdr (cdr %m15)))) (mm1-refine 'ir_c1IsSet)) ((and (pair? %m15) (equal? (car %m15) 'ir_isSet) (pair? (cdr %m15)) (pair? (car (cdr %m15))) (equal? (car (car (cdr %m15))) 'cv) (pair? (cdr (car (cdr %m15)))) (null? (cdr (cdr (car (cdr %m15))))) (null? (cdr (cdr %m15)))) (mm1-refine 'ir_setIsSet)) ((and (pair? %m15) (equal? (car %m15) 'ir_isSet) (pair? (cdr %m15)) (pair? (car (cdr %m15))) (equal? (car (car (cdr %m15))) 'mvar) (null? (cdr (cdr %m15)))) (mm1-error "sv-solve: setness of an unassigned metavariable")) ((and (pair? %m15) (equal? (car %m15) 'ir_isSet) (pair? (cdr %m15)) (pair? (car (cdr %m15))) (null? (cdr (cdr %m15)))) (mm1-refine '(ir_pairIsSet _ _))) (#true (tac-bind (tac-bind (mm1-pp e) (lambda (%v17) (tac-return (string-append "sv-solve: cannot solve " %v17)))) (lambda (%v18) (mm1-error %v18)))) (else (mm1-error "match: no arm matches" %m15)))))))))))
		# Close every remaining goal; only setness goals are expected
		(define (sv-auto)
			(mm1-lazy
				(tac-bind (mm1-get-goals)
					(lambda (%m22)
						(cond ((null? %m22) (tac-return mm1-undef))
							((pair? %m22)
								(let* ((g (car %m22)) (gs (cdr %m22))) (tac-bind (tac-bind (tac-bind (mm1-get! g) (lambda (%v24) (tac-return (mm1-goal? %v24)))) (lambda (%v26) (if %v26 (tac-bind (mm1-goal-type g) (lambda (%v25) (sv-solve %v25))) (mm1-apply (mm1-efn mm1-set-goals) gs)))) (lambda (%_) (sv-auto)))))
							(else (mm1-error "match: no arm matches" %m22)))))))
		# Refine, close the setness goals, then name the remaining bound metavariables as dummies
		(define (sv-by pf)
			(mm1-lazy
				(mm1-focus
					(tac-bind (tac-bind (mm1-refine pf) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (sv-auto) mm1-refine-value)
								(lambda (%_) (tac-bind (mm1-ref! 0) (lambda (n) (tac-bind (tac-bind (tac-bind (mm1-get-mvars) (lambda (%v44) (mm1-map (mm1-efn (lambda (v) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v36) (tac-return (+ %v36 1)))) (lambda (%v37) (mm1-set! n %v37))) (lambda (%_) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v38) (tac-return (mm1-string %v38)))) (lambda (%v39) (tac-return (string-append "aux" %v39)))) (lambda (%v40) (tac-return (string->symbol %v40)))) (lambda (%v42) (tac-return (mm1-dummy %v42 (let ((%m40 v)) (cond ((mm1-mvar? %m40) (let* ((s (mm1-mvar-sort %m40))) s)) (else (error "match: no arm matches" %m40)))))))) (lambda (%v43) (mm1-set! v %v43)))))))) %v44))) mm1-refine-value) (lambda (%_) (tac-return mm1-undef))))))))))))
		(theorem F sv_isE ((bound a set) (A class) (h #"ir_isSet A")) #"E. a a = A"
			'h)
		(theorem F sv_eqR ((A B C class)) #"A = B -> (C = A <-> C = B)"
			'(ibid (exp @ sylc ir_eqtr anr anl) (exp @ sylc ir_eqtr anr (Lsyl ir_eqcom anl))))
		(theorem F sv_tstCong ((p b g q s d set)) #"s =s d -> (ir_tstate p b g q s <-> ir_tstate p b g q d)"
			'(!! exeqd x @ !! exeqd y @ aneq2d opCongP))
		(theorem F sv_stepCong ((P class) (s d y set)) #"s =s d -> (ir_tstep P s y <-> ir_tstep P d y)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11) '(!! exeqd p @ !! exeqd b @ !! exeqd g @ !! exeqd q @ aneq1d sv_tstCong)))
		(theorem F sv_doneCong ((s d set)) #"s =s d -> (ir_tdone s <-> ir_tdone d)"
			(with-dummies (aux1 aux2) '(!! exeqd p @ !! exeqd b @ !! exeqd g @ !! exeqd q @ aneq1d sv_tstCong)))
		(theorem F sv_prCong ((P class) (s d set)) #"s =s d -> (sv_pr P s <-> sv_pr P d)"
			'(oreqd (!! exeqd y sv_stepCong) sv_doneCong))
		# A state that steps or is done, and whose successors are good, is good
		(theorem F sv_back
			((bound s w set) (P class) (A (wff s)) (hp #"A -> sv_pr P s")
				(hn #"A -> ir_tstep P s w -> sv_gd P w"))
			#"A -> sv_gd P s"
			'(!! iald d @ exp @ Lmpd (Lsyl ir_reachCases anr) @ eord
				(exp @ mpbid (Lsyl sv_prCong anr) (Lsyl hp anll))
				(Lcom12 @ !! eex w @ Lcom12 @ exp @ Lmpd anrr @ Lsyl eal @ sylc hn anll @ Lsyl
					(bi1i ir_tWStep) anrl)))
		# Lookups in a literal environment
		(theorem F sv_lk0 ((X H class) (hX #"ir_isSet X") (hH #"ir_isSet H")) #"sv_lk (ir_pair X H) cz X"
			'(!! ax_gen g @ !! ax_gen i @ !! ax_gen t @ exp @ Lmpd (Lsyl (ir_pairOpC hX hH) anl) @ Lcom12
				@ !! eex x @ !! eex h @ Lcom12 @ exp @ bitrd
				(sylc ir_lookZero (Lsyl (bi2i ir_emptyCz) anlr) anrr)
				(bitr3d (La1i mSetEq) (Lsyl sv_eqR (Lsyl anll anr)))))
		(theorem F sv_lkS
			((X H J T class) (hX #"ir_isSet X") (hH #"ir_isSet H") (hJ #"ir_isSet J") (hl #"sv_lk H J T"))
			#"sv_lk (ir_pair X H) (ir_s J) T"
			'(!! ax_gen g @ !! ax_gen i @ !! ax_gen t @ exp @ Lmpd (Lsyl (ir_pairOpC hX hH) anl) @ Lcom12
				@ !! eex x @ !! eex h @ Lcom12 @ exp @ mpi hJ @ Lcom12 @ !! eex j @ Lcom12 @ exp @ bitrd
				(sylc ir_lookSucc
					(sylc ir_eqtr (Lsyl anr anll) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr)))
					(Lsyl anr anlr)) (sylc (eal @ eal @ eal hl) (Lsyl anr (Lsyl anl anlr)) anr)))
		# Signatures of the catalog in the form used by the type states
		(theorem F sv_tyI
			((bound f q r set) (P F Q R class) (h #"f = F -> (ir_opTy P f q r <-> q = Q /\ r = R)"))
			#"sv_ty P F Q R"
			'(!! ax_gen f @ !! ax_gen q @ !! ax_gen r @ exp @ bitrd (Lsyl h anl) (Lsyl bian1 anr)))
		(theorem F sv_tyI3
			((bound f q r set) (P F Q R class) (M wff)
				(h #"f = F -> (ir_opTy P f q r <-> q = Q /\ r = R /\ M)") (hm #"M"))
			#"sv_ty P F Q R"
			'(!! ax_gen f @ !! ax_gen q @ !! ax_gen r @ exp @ bitrd (Lsyl h anl) @ bitrd (La1i (bian2 hm))
				(Lsyl bian1 anr)))
		(theorem F sv_etyI ((bound f q set) (F Q class) (h #"f = F -> (ir_effTy f q <-> q = Q)"))
			#"sv_ety F Q"
			'(!! ax_gen f @ !! ax_gen q @ exp @ mpbird (Lsyl h anl) anr))
		(theorem F sv_cE
			((bound p b g q set) (B G class) (s set) (X wff)
				(h #"ir_tstate p b g q s /\ zEmpty p /\ b = B /\ g = G /\ zEmpty q -> X"))
			#"sv_c B G s -> X"
			'(!! eex p @ !! eex b @ !! eex g @ !! eex q h))
		(theorem F sv_aE
			((bound p b g q set) (B G Q class) (s set) (X wff)
				(h #"ir_tstate p b g q s /\ yT1 p /\ b = B /\ g = G /\ q = Q -> X"))
			#"sv_a B G Q s -> X"
			'(!! eex p @ !! eex b @ !! eex g @ !! eex q h))
		(theorem F sv_gcI
			((bound s w set) (P B G class) (D (wff w)) (hp #"sv_c B G s -> sv_pr P s")
				(hn #"sv_c B G s -> ir_tstep P s w -> D") (hd #"D -> sv_gd P w"))
			#"sv_gc P B G"
			'(!! ax_gen s @ sv_back hp (syl6 hd hn)))
		(theorem F sv_gaI
			((bound s w set) (P B G Q class) (D (wff w)) (hp #"sv_a B G Q s -> sv_pr P s")
				(hn #"sv_a B G Q s -> ir_tstep P s w -> D") (hd #"D -> sv_gd P w"))
			#"sv_ga P B G Q"
			'(!! ax_gen s @ sv_back hp (syl6 hd hn)))
		# `op`: evaluate the argument list next
		(theorem F sv_opN
			((P F A K G class) (s w set) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"sv_c (ir_op F A K) G s -> ir_tstep P s w -> sv_a (ir_pair A (ir_kOp F K)) G cz w"
			'(!! sv_cE aux1 aux4 aux2 aux3 @ mpi hF @ Lcom12 @ !! eex f @ Lcom12 @ exp @ mpi hA @ Lcom12 @ !! eex a @ Lcom12 @
				exp @ mpi hK @ Lcom12 @ !! eex k @ Lcom12 @ exp @ exp @ Lmpd
				(mpbid
					(Lmpd
						(sylc ir_eqtr (Lsyl anllr an4l) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq
							(Lsyl ir_eqcom an3lr) @ sylc ir_pairEq (Lsyl ir_eqcom anllr)
							(Lsyl ir_eqcom anlr)) @ sylc ir_tstepOp (Lsyl an4l an4l) (Lsyl an3lr an4l))
					anr) @ !! eximd y @ !! eximd c @ syl6 iex @ !! eximd n @ exp @ iand
				(iand
					(iand (iand (Lsyl anr anr) (Lsyl an3l anr))
						(sylc ir_eqtr (Lsyl anlr anr) @ sylc ir_pairEq (Lsyl anllr anl) @ sylc ir_pairEq
							(La1i mEqId) @ sylc ir_pairEq (Lsyl an3lr anl) (Lsyl anlr anl)))
					(Lsyl anlr (Lsyl an4l anl))) (Lsyl (bi1i ir_emptyCz) (Lsyl anllr anr))))
		(theorem F sv_opP
			((bound e set) (P F A K G class) (s set) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"sv_c (ir_op F A K) G s -> E. e ir_tstep P s e"
			(mm1-proof
				(sv-by
					'(sv_cE
						(mpi hF
							(Lcom12
								(!! eex f (Lcom12 (exp (mpi hA (Lcom12 (!! eex a (Lcom12 (exp (mpi hK (Lcom12 (!! eex k (Lcom12 (exp (mpi existsTag (Lcom12 (!! eex y (Lcom12 (exp (mpi emptySet (Lcom12 (!! eex n (Lcom12 (exp (mpi (!! sv_isE c _) (Lcom12 (!! eex c (Lcom12 (exp (Lmpd (La1i ir_tstateExists) (!! eximd e (exp (mpbird (Lmpd (sylc ir_eqtr (Lsyl anllr (Lsyl an3l an4l)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anllr an4l)) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anlr an4l)) (Lsyl ir_eqcom (Lsyl anr an4l)))))) (sylc ir_tstepOp (Lsyl an4l (Lsyl an3l an4l)) (Lsyl an3lr (Lsyl an3l an4l)))) (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand an3lr anllr) anlr) anr))))))))))))))))))))))))))))))))))))))))))
		(theorem F sv_gOp
			((P F A K G class) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K")
				(h #"sv_ga P (ir_pair A (ir_kOp F K)) G cz"))
			#"sv_gc P (ir_op F A K) G"
			(mm1-proof (sv-by '(sv_gcI (Lsyl orl (sv_opP hF hA hK)) (sv_opN hF hA hK) (eal h)))))
		# `eff`: as `op`
		(theorem F sv_effN
			((P F A K G class) (s w set) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"sv_c (ir_eff F A K) G s -> ir_tstep P s w -> sv_a (ir_pair A (ir_kEff F K)) G cz w"
			'(!! sv_cE aux1 aux4 aux2 aux3 @ mpi hF @ Lcom12 @ !! eex f @ Lcom12 @ exp @ mpi hA @ Lcom12 @ !! eex a @ Lcom12 @
				exp @ mpi hK @ Lcom12 @ !! eex k @ Lcom12 @ exp @ exp @ Lmpd
				(mpbid
					(Lmpd
						(sylc ir_eqtr (Lsyl anllr an4l) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq
							(Lsyl ir_eqcom an3lr) @ sylc ir_pairEq (Lsyl ir_eqcom anllr)
							(Lsyl ir_eqcom anlr)) @ sylc ir_tstepEff (Lsyl an4l an4l) (Lsyl an3lr an4l))
					anr) @ !! eximd y @ !! eximd c @ syl6 iex @ !! eximd n @ exp @ iand
				(iand
					(iand (iand (Lsyl anr anr) (Lsyl an3l anr))
						(sylc ir_eqtr (Lsyl anlr anr) @ sylc ir_pairEq (Lsyl anllr anl) @ sylc ir_pairEq
							(La1i mEqId) @ sylc ir_pairEq (Lsyl an3lr anl) (Lsyl anlr anl)))
					(Lsyl anlr (Lsyl an4l anl))) (Lsyl (bi1i ir_emptyCz) (Lsyl anllr anr))))
		(theorem F sv_effP
			((bound e set) (P F A K G class) (s set) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"sv_c (ir_eff F A K) G s -> E. e ir_tstep P s e"
			(mm1-proof
				(sv-by
					'(sv_cE
						(mpi hF
							(Lcom12
								(!! eex f (Lcom12 (exp (mpi hA (Lcom12 (!! eex a (Lcom12 (exp (mpi hK (Lcom12 (!! eex k (Lcom12 (exp (mpi existsTag (Lcom12 (!! eex y (Lcom12 (exp (mpi emptySet (Lcom12 (!! eex n (Lcom12 (exp (mpi (!! sv_isE c _) (Lcom12 (!! eex c (Lcom12 (exp (Lmpd (La1i ir_tstateExists) (!! eximd e (exp (mpbird (Lmpd (sylc ir_eqtr (Lsyl anllr (Lsyl an3l an4l)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anllr an4l)) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anlr an4l)) (Lsyl ir_eqcom (Lsyl anr an4l)))))) (sylc ir_tstepEff (Lsyl an4l (Lsyl an3l an4l)) (Lsyl an3lr (Lsyl an3l an4l)))) (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand an3lr anllr) anlr) anr))))))))))))))))))))))))))))))))))))))))))
		(theorem F sv_gEff
			((P F A K G class) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K")
				(h #"sv_ga P (ir_pair A (ir_kEff F K)) G cz"))
			#"sv_gc P (ir_eff F A K) G"
			(mm1-proof (sv-by '(sv_gcI (Lsyl orl (sv_effP hF hA hK)) (sv_effN hF hA hK) (eal h)))))
		# `jump`: evaluate the argument list next
		(theorem F sv_jmpN ((P I A G class) (s w set) (hI #"ir_isSet I") (hA #"ir_isSet A"))
			#"sv_c (ir_jmp I A) G s -> ir_tstep P s w -> sv_a (ir_pair A (ir_kJmp I)) G cz w"
			'(!! sv_cE aux1 aux4 aux2 aux3 @ mpi hI @ Lcom12 @ !! eex i @ Lcom12 @ exp @ mpi hA @ Lcom12 @ !! eex a @ Lcom12 @
				exp @ exp @ Lmpd
				(mpbid
					(Lmpd
						(sylc ir_eqtr (Lsyl anllr an3l) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq
							(Lsyl ir_eqcom anllr) (Lsyl ir_eqcom anlr)) @ sylc ir_tstepJmp
						(Lsyl an4l an3l) (Lsyl an3lr an3l)) anr) @ !! eximd y @ !! eximd c @ syl6 iex @ !!
				eximd n @ exp @ iand
				(iand
					(iand (iand (Lsyl anr anr) (Lsyl an3l anr))
						(sylc ir_eqtr (Lsyl anlr anr) @ sylc ir_pairEq (Lsyl anlr anl) @ sylc ir_pairEq
							(La1i mEqId) (Lsyl anllr anl))) (Lsyl anlr (Lsyl an3l anl)))
				(Lsyl (bi1i ir_emptyCz) (Lsyl anllr anr))))
		(theorem F sv_jmpP ((bound e set) (P I A G class) (s set) (hI #"ir_isSet I") (hA #"ir_isSet A"))
			#"sv_c (ir_jmp I A) G s -> E. e ir_tstep P s e"
			(mm1-proof
				(sv-by
					'(sv_cE
						(mpi hI
							(Lcom12
								(!! eex i (Lcom12 (exp (mpi hA (Lcom12 (!! eex a (Lcom12 (exp (mpi existsTag (Lcom12 (!! eex y (Lcom12 (exp (mpi emptySet (Lcom12 (!! eex n (Lcom12 (exp (mpi (!! sv_isE c _) (Lcom12 (!! eex c (Lcom12 (exp (Lmpd (La1i ir_tstateExists) (!! eximd e (exp (mpbird (Lmpd (sylc ir_eqtr (Lsyl anllr (Lsyl anll an4l)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anlr an4l)) (Lsyl ir_eqcom (Lsyl anr an4l))))) (sylc ir_tstepJmp (Lsyl an4l (Lsyl anll an4l)) (Lsyl an3lr (Lsyl anll an4l)))) (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand an3lr anllr) anlr) anr)))))))))))))))))))))))))))))))))))))
		(theorem F sv_gJmp
			((P I A G class) (hI #"ir_isSet I") (hA #"ir_isSet A") (h #"sv_ga P (ir_pair A (ir_kJmp I)) G cz"))
			#"sv_gc P (ir_jmp I A) G"
			(mm1-proof (sv-by '(sv_gcI (Lsyl orl (sv_jmpP hI hA)) (sv_jmpN hI hA) (eal h)))))
		# An argument: look it up and push its type
		(theorem F sv_argN
			((P I A K G Q T class) (s w set) (hI #"ir_isSet I") (hA #"ir_isSet A") (hK #"ir_isSet K")
				(hl #"sv_lk G I T"))
			#"sv_a (ir_pair (ir_pair I A) K) G Q s -> ir_tstep P s w -> sv_a (ir_pair A K) G (ir_pair T Q) w"
			'(!! sv_aE aux1 aux4 aux2 aux3 @ mpi hI @ Lcom12 @ !! eex i @ Lcom12 @ exp @ mpi hA @ Lcom12 @ !! eex a @ Lcom12 @
				exp @ mpi hK @ Lcom12 @ !! eex k @ Lcom12 @ exp @ exp @ Lmpd
				(mpbid
					(Lmpd
						(sylc ir_eqtr (Lsyl anllr an4l) @ sylc ir_pairEq
							(sylc ir_pairEq (Lsyl ir_eqcom an3lr) (Lsyl ir_eqcom anllr))
							(Lsyl ir_eqcom anlr)) @ sylc ir_tstepArg (Lsyl an4l an4l) (Lsyl an3lr an4l))
					anr) @ Lcom12 @ !! eex t @ Lcom12 @ syl6 iex @ !! eximd c @ syl6 iex @ !! eximd n @
				exp @ iand
				(iand
					(iand (iand (Lsyl anr anr) (Lsyl an3lr (Lsyl an4l anl)))
						(sylc ir_eqtr (Lsyl anllr anr) @ sylc ir_pairEq (Lsyl anllr anl) (Lsyl anlr anl)))
					(Lsyl anlr (Lsyl an4l anl)))
				(sylc ir_eqtr (Lsyl (bi1i ir_pairOp) (Lsyl anlr anr)) @ sylc ir_pairEq
					(mpbid (sylc (eal @ eal @ eal hl) (Lsyl anlr (Lsyl an4l anl)) (Lsyl an3lr anl))
						(Lsyl an3l anr)) (Lsyl anr (Lsyl an4l anl)))))
		(theorem F sv_argP
			((bound e set) (P I A K G Q T class) (s set) (hI #"ir_isSet I") (hA #"ir_isSet A")
				(hK #"ir_isSet K") (hT #"ir_isSet T") (hl #"sv_lk G I T"))
			#"sv_a (ir_pair (ir_pair I A) K) G Q s -> E. e ir_tstep P s e"
			(mm1-proof
				(sv-by
					'(sv_aE
						(mpi hI
							(Lcom12
								(!! eex i (Lcom12 (exp (mpi hA (Lcom12 (!! eex a (Lcom12 (exp (mpi hK (Lcom12 (!! eex k (Lcom12 (exp (mpi (!! sv_isE t hT) (Lcom12 (!! eex t (Lcom12 (exp (mpi (!! sv_isE c _) (Lcom12 (!! eex c (Lcom12 (exp (mpi orderedPairExists (Lcom12 (!! eex n (Lcom12 (exp (Lmpd (La1i ir_tstateExists) (!! eximd e (exp (mpbird (Lmpd (sylc ir_eqtr (Lsyl anllr (Lsyl an3l an4l)) (sylc ir_pairEq (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anllr an4l)) (Lsyl ir_eqcom (Lsyl anlr an4l))) (Lsyl ir_eqcom (Lsyl anr an4l)))) (sylc ir_tstepArg (Lsyl an4l (Lsyl an3l an4l)) (Lsyl an3lr (Lsyl an3l an4l)))) (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand (mpbird (sylc (eal (eal (eal hl))) (Lsyl anlr (Lsyl an3l an4l)) (Lsyl anllr an4l)) an3lr) anllr) anlr) anr))))))))))))))))))))))))))))))))))))))))))
		(theorem F sv_gArg
			((P I A K G Q T class) (hI #"ir_isSet I") (hA #"ir_isSet A") (hK #"ir_isSet K") (hT #"ir_isSet T")
				(hl #"sv_lk G I T") (h #"sv_ga P (ir_pair A K) G (ir_pair T Q)"))
			#"sv_ga P (ir_pair (ir_pair I A) K) G Q"
			(mm1-proof (sv-by '(sv_gaI (Lsyl orl (sv_argP hI hA hK hT hl)) (sv_argN hI hA hK hl) (eal h)))))
		# The evaluated operation: its result type is pushed onto the environment
		(theorem F sv_kopN
			((P F K G Q R class) (s w set) (hF #"ir_isSet F") (hK #"ir_isSet K") (ht #"sv_ty P F Q R"))
			#"sv_a (ir_pair cz (ir_kOp F K)) G Q s -> ir_tstep P s w -> sv_c K (ir_pair R G) w"
			'(!! sv_aE aux1 aux4 aux2 aux3 @ mpi hF @ Lcom12 @ !! eex f @ Lcom12 @ exp @ mpi hK @ Lcom12 @ !! eex k @ Lcom12 @
				exp @ exp @ Lmpd
				(mpbid
					(Lmpd
						(sylc ir_eqtr (Lsyl anllr an3l) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq
							(La1i mEqId) @ sylc ir_pairEq (Lsyl ir_eqcom anllr) (Lsyl ir_eqcom anlr)) @
						sylc ir_tstepKOp (Lsyl an4l an3l) (Lsyl an3lr an3l)) anr) @ Lcom12 @ !! eex r @
				Lcom12 @ impd @ exp @ !! eximd z @ syl6 iex @ !! eximd h @ !! eximd n @ exp @ iand
				(iand (iand (iand (Lsyl anr anr) (Lsyl an3l anr)) (Lsyl anlr (Lsyl anl anl)))
					(sylc ir_eqtr (Lsyl (bi1i ir_pairOp) (Lsyl anllr anr)) @ sylc ir_pairEq
						(mpbid
							(sylc (eal @ eal @ eal ht) (Lsyl anllr (Lsyl anl anl)) (Lsyl anr (Lsyl an3l (Lsyl anl anl))))
							(Lsyl anr anl)) (Lsyl anlr (Lsyl an3l (Lsyl anl anl))))) (Lsyl anlr anr)))
		(theorem F sv_kopP
			((bound e set) (P F K G Q R class) (s set) (hF #"ir_isSet F") (hK #"ir_isSet K")
				(hR #"ir_isSet R") (ht #"sv_ty P F Q R"))
			#"sv_a (ir_pair cz (ir_kOp F K)) G Q s -> E. e ir_tstep P s e"
			(mm1-proof
				(sv-by
					'(sv_aE
						(mpi hF
							(Lcom12
								(!! eex f (Lcom12 (exp (mpi hK (Lcom12 (!! eex k (Lcom12 (exp (mpi (!! sv_isE r hR) (Lcom12 (!! eex r (Lcom12 (exp (mpi emptySet (Lcom12 (!! eex z (Lcom12 (exp (mpi orderedPairExists (Lcom12 (!! eex h (Lcom12 (exp (mpi emptySet (Lcom12 (!! eex n (Lcom12 (exp (Lmpd (La1i ir_tstateExists) (!! eximd e (exp (mpbird (Lmpd (sylc ir_eqtr (Lsyl anllr (Lsyl anll an5l)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anlr an5l)) (Lsyl ir_eqcom (Lsyl anr an5l)))))) (sylc ir_tstepKOp (Lsyl an4l (Lsyl anll an5l)) (Lsyl an3lr (Lsyl anll an5l)))) (Lsyl iex (iand (mpbird (sylc (eal (eal (eal ht))) (Lsyl anlr an5l) (Lsyl anr (Lsyl anll an5l))) an4lr) (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand an3lr anllr) anlr) anr))))))))))))))))))))))))))))))))))))))))))))
		(theorem F sv_gKOp
			((P F K G Q R class) (hF #"ir_isSet F") (hK #"ir_isSet K") (hR #"ir_isSet R")
				(ht #"sv_ty P F Q R") (h #"sv_gc P K (ir_pair R G)"))
			#"sv_ga P (ir_pair cz (ir_kOp F K)) G Q"
			(mm1-proof (sv-by '(sv_gaI (Lsyl orl (sv_kopP hF hK hR ht)) (sv_kopN hF hK ht) (eal h)))))
		# The evaluated effect: the environment is unchanged
		(theorem F sv_keffN ((P F K G Q class) (s w set) (hF #"ir_isSet F") (hK #"ir_isSet K"))
			#"sv_a (ir_pair cz (ir_kEff F K)) G Q s -> ir_tstep P s w -> sv_c K G w"
			'(!! sv_aE aux1 aux4 aux2 aux3 @ mpi hF @ Lcom12 @ !! eex f @ Lcom12 @ exp @ mpi hK @ Lcom12 @ !! eex k @ Lcom12 @
				exp @ exp @ Lmpd
				(Lsyl anr @ mpbid
					(Lmpd
						(sylc ir_eqtr (Lsyl anllr an3l) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq
							(La1i mEqId) @ sylc ir_pairEq (Lsyl ir_eqcom anllr) (Lsyl ir_eqcom anlr)) @
						sylc ir_tstepKEff (Lsyl an4l an3l) (Lsyl an3lr an3l)) anr) @ !! eximd z @ syl6 iex
				@ syl6 iex @ !! eximd n @ exp @ iand
				(iand (iand (iand (Lsyl anr anr) (Lsyl anll anr)) (Lsyl anlr anl))
					(Lsyl anlr (Lsyl an3l anl))) (Lsyl anlr anr)))
		(theorem F sv_keffP
			((bound e set) (P F K G Q class) (s set) (hF #"ir_isSet F") (hK #"ir_isSet K") (ht #"sv_ety F Q"))
			#"sv_a (ir_pair cz (ir_kEff F K)) G Q s -> E. e ir_tstep P s e"
			(mm1-proof
				(sv-by
					'(sv_aE
						(mpi hF
							(Lcom12
								(!! eex f (Lcom12 (exp (mpi hK (Lcom12 (!! eex k (Lcom12 (exp (mpi emptySet (Lcom12 (!! eex z (Lcom12 (exp (mpi emptySet (Lcom12 (!! eex n (Lcom12 (exp (Lmpd (La1i ir_tstateExists) (!! eximd e (exp (mpbird (Lmpd (sylc ir_eqtr (Lsyl anllr (Lsyl anll an3l)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anlr an3l)) (Lsyl ir_eqcom (Lsyl anr an3l)))))) (sylc ir_tstepKEff (Lsyl an4l (Lsyl anll an3l)) (Lsyl an3lr (Lsyl anll an3l)))) (iand (sylc (eal (eal ht)) (Lsyl anlr an3l) (Lsyl anr (Lsyl anll an3l))) (Lsyl iex (Lsyl iex (iand (iand anllr anlr) anr))))))))))))))))))))))))))))))))
		(theorem F sv_gKEff
			((P F K G Q class) (hF #"ir_isSet F") (hK #"ir_isSet K") (ht #"sv_ety F Q") (h #"sv_gc P K G"))
			#"sv_ga P (ir_pair cz (ir_kEff F K)) G Q"
			(mm1-proof (sv-by '(sv_gaI (Lsyl orl (sv_keffP hF hK ht)) (sv_keffN hF hK) (eal h)))))
		# A branch on a `(bv 1)` value continues in either arm with the same environment
		(theorem F sv_brN
			((P I K1 K2 G class) (s w set) (hI #"ir_isSet I") (hK1 #"ir_isSet K1") (hK2 #"ir_isSet K2"))
			#"sv_c (ir_br I K1 K2) G s -> ir_tstep P s w -> sv_c K1 G w \/ sv_c K2 G w"
			'(!! sv_cE aux1 aux5 aux2 aux3 @ mpi hI @ Lcom12 @ !! eex i @ Lcom12 @ exp @ mpi hK1 @ Lcom12 @ !! eex u @ Lcom12 @
				exp @ mpi hK2 @ Lcom12 @ !! eex v @ Lcom12 @ exp @ exp @ Lmpd
				(Lsyl anr @ mpbid
					(Lmpd
						(sylc ir_eqtr (Lsyl anllr an4l) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq
							(Lsyl ir_eqcom an3lr) @ sylc ir_pairEq (Lsyl ir_eqcom anllr)
							(Lsyl ir_eqcom anlr)) @ sylc (!! ir_tstepBr aux4) (Lsyl an4l an4l) (Lsyl an3lr an4l))
					anr) @ orimd
				(exp @ Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
					(iand (iand (iand anr (Lsyl an3lr (Lsyl an4l anl))) (Lsyl anllr anl))
						(Lsyl anlr (Lsyl an4l anl))) (Lsyl anr (Lsyl an4l anl)))
				(exp @ Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
					(iand (iand (iand anr (Lsyl an3lr (Lsyl an4l anl))) (Lsyl anlr anl))
						(Lsyl anlr (Lsyl an4l anl))) (Lsyl anr (Lsyl an4l anl)))))
		(theorem F sv_brS1
			((bound e set) (P I K1 K2 G class) (s set) (hI #"ir_isSet I") (hK1 #"ir_isSet K1")
				(hK2 #"ir_isSet K2") (hl #"sv_lk G I (ir_tWord ir_w1)"))
			#"sv_c (ir_br I K1 K2) G s -> E. e (ir_tstep P s e /\ sv_c K1 G e)"
			(mm1-proof
				(sv-by
					'(sv_cE
						(mpi hI
							(Lcom12
								(!! eex i (Lcom12 (exp (mpi hK1 (Lcom12 (!! eex u (Lcom12 (exp (mpi hK2 (Lcom12 (!! eex v (Lcom12 (exp (Lmpd (La1i ir_tstateExists) (!! eximd e (exp (iand (mpbird (Lmpd (sylc ir_eqtr (Lsyl anllr (Lsyl an3l anl)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anllr anl)) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anlr anl)) (Lsyl ir_eqcom (Lsyl anr anl)))))) (sylc ir_tstepBr (Lsyl an4l (Lsyl an3l anl)) (Lsyl an3lr (Lsyl an3l anl)))) (iand (Lmpd (La1i (!! sv_isE t _)) (!! eximd t (exp (iand anr (mpbird (sylc (eal (eal (eal hl))) (Lsyl anlr (Lsyl an3l (Lsyl anl anl))) (Lsyl anllr (Lsyl anl anl))) anr))))) (Lsyl orl anr))) (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand (iand anr (Lsyl an3lr (Lsyl an3l anl))) (Lsyl anlr anl)) (Lsyl anlr (Lsyl an3l anl))) (Lsyl anr (Lsyl an3l anl))))))))))))))))))))))))))))))
		(theorem F sv_brS2
			((bound e set) (P I K1 K2 G class) (s set) (hI #"ir_isSet I") (hK1 #"ir_isSet K1")
				(hK2 #"ir_isSet K2") (hl #"sv_lk G I (ir_tWord ir_w1)"))
			#"sv_c (ir_br I K1 K2) G s -> E. e (ir_tstep P s e /\ sv_c K2 G e)"
			(mm1-proof
				(sv-by
					'(sv_cE
						(mpi hI
							(Lcom12
								(!! eex i (Lcom12 (exp (mpi hK1 (Lcom12 (!! eex u (Lcom12 (exp (mpi hK2 (Lcom12 (!! eex v (Lcom12 (exp (Lmpd (La1i ir_tstateExists) (!! eximd e (exp (iand (mpbird (Lmpd (sylc ir_eqtr (Lsyl anllr (Lsyl an3l anl)) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anllr anl)) (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl anlr anl)) (Lsyl ir_eqcom (Lsyl anr anl)))))) (sylc ir_tstepBr (Lsyl an4l (Lsyl an3l anl)) (Lsyl an3lr (Lsyl an3l anl)))) (iand (Lmpd (La1i (!! sv_isE t _)) (!! eximd t (exp (iand anr (mpbird (sylc (eal (eal (eal hl))) (Lsyl anlr (Lsyl an3l (Lsyl anl anl))) (Lsyl anllr (Lsyl anl anl))) anr))))) (Lsyl orr anr))) (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand (iand anr (Lsyl an3lr (Lsyl an3l anl))) (Lsyl anr anl)) (Lsyl anlr (Lsyl an3l anl))) (Lsyl anr (Lsyl an3l anl))))))))))))))))))))))))))))))
		(theorem F sv_gBr
			((P I K1 K2 G class) (hI #"ir_isSet I") (hK1 #"ir_isSet K1") (hK2 #"ir_isSet K2")
				(hl #"sv_lk G I (ir_tWord ir_w1)") (h1 #"sv_gc P K1 G") (h2 #"sv_gc P K2 G"))
			#"sv_gc P (ir_br I K1 K2) G"
			(mm1-proof
				(sv-by
					'(sv_gcI (Lsyl orl (Lsyl (eximi anl) (sv_brS1 hI hK1 hK2 hl))) (sv_brN hI hK1 hK2)
						(eori (eal h1) (eal h2))))))
		# The evaluated jump is done when its argument types are the signature of the target
		(theorem F sv_kjmpD
			((I G Q class) (s set) (hI #"ir_isSet I") (hQ #"ir_isSet Q") (hl #"sv_lk G I (ir_tCode Q)"))
			#"sv_a (ir_pair cz (ir_kJmp I)) G Q s -> ir_tdone s"
			(mm1-proof
				(sv-by
					'(sv_aE
						(mpi hI
							(Lcom12
								(!! eex i (Lcom12 (exp (mpbird (Lmpd (sylc ir_eqtr (Lsyl anllr anl) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr)))) (sylc ir_tdoneKJmp (Lsyl an4l anl) (Lsyl an3lr anl))) (Lmpd (La1i (!! sv_isE t _)) (!! eximd t (exp (iand (sylc ir_eqtr anr (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom (Lsyl anr (Lsyl anl anl))))) (mpbird (sylc (eal (eal (eal hl))) (Lsyl anlr (Lsyl anl anl)) (Lsyl anr anl)) anr)))))))))))))))
		(theorem F sv_kjmpS ((P I G Q class) (s w set) (hI #"ir_isSet I"))
			#"sv_a (ir_pair cz (ir_kJmp I)) G Q s -> ~ ir_tstep P s w"
			'(!! sv_aE aux1 aux4 aux2 aux3 @ mpi hI @ Lcom12 @ !! eex i @ Lcom12 @ exp @ Lmpd
				(sylc ir_eqtr (Lsyl anllr anl) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq (La1i mEqId)
					(Lsyl ir_eqcom anr)) (sylc ir_tstepKJmp (Lsyl an4l anl) (Lsyl an3lr anl))))
		(theorem F sv_gKJmp
			((P I G Q class) (hI #"ir_isSet I") (hQ #"ir_isSet Q") (hl #"sv_lk G I (ir_tCode Q)"))
			#"sv_ga P (ir_pair cz (ir_kJmp I)) G Q"
			(mm1-proof (sv-by '(sv_gaI (Lsyl orr (sv_kjmpD hI hQ hl)) (Lsyl absurd (sv_kjmpS hI)) Lid))))
		# `exit` of a `(bv 1)` value is done
		(theorem F sv_exitD ((I G class) (s set) (hI #"ir_isSet I") (hl #"sv_lk G I (ir_tWord ir_w1)"))
			#"sv_c (ir_exit I) G s -> ir_tdone s"
			(mm1-proof
				(sv-by
					'(sv_cE
						(mpi hI
							(Lcom12
								(!! eex i (Lcom12 (exp (mpbird (Lmpd (sylc ir_eqtr (Lsyl anllr anl) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr))) (sylc ir_tdoneExit (Lsyl an4l anl) (Lsyl an3lr anl))) (Lmpd (La1i (!! sv_isE t _)) (!! eximd t (exp (iand anr (mpbird (sylc (eal (eal (eal hl))) (Lsyl anlr (Lsyl anl anl)) (Lsyl anr anl)) anr)))))))))))))))
		(theorem F sv_exitS ((P I G class) (s w set) (hI #"ir_isSet I"))
			#"sv_c (ir_exit I) G s -> ~ ir_tstep P s w"
			'(!! sv_cE aux1 aux4 aux2 aux3 @ mpi hI @ Lcom12 @ !! eex i @ Lcom12 @ exp @ Lmpd
				(sylc ir_eqtr (Lsyl anllr anl) @ sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr))
				(sylc ir_tstepExit (Lsyl an4l anl) (Lsyl an3lr anl))))
		(theorem F sv_gExit ((P I G class) (hI #"ir_isSet I") (hl #"sv_lk G I (ir_tWord ir_w1)"))
			#"sv_gc P (ir_exit I) G"
			(mm1-proof (sv-by '(sv_gcI (Lsyl orr (sv_exitD hI hl)) (Lsyl absurd (sv_exitS hI)) Lid))))
		# Programs as classes of blocks
		(theorem F sv_seteq ((a b set) (C class)) #"a =s b -> (a = C <-> b = C)"
			'(ibid (exp @ sylc ir_eqtr (Lsyl (bi2i mSetEq) (Lsyl eqcom anl)) anr)
				(exp @ sylc ir_eqtr (Lsyl (bi2i mSetEq) anl) anr)))
		(theorem F sv_elE ((bound x set) (A B class) (C wff) (h #"x = A -> x ec. B -> C")) #"A e. B -> C"
			'(!! eex x @ imp h))
		(theorem F sv_blkIn
			((bound b x set) (v S B P class) (hv #"ir_isSet v") (hS #"ir_isSet S") (hB #"ir_isSet B")
				(h #"x = ir_block v S B -> x ec. P"))
			#"E. b ir_block v S b e. P"
			(mm1-proof
				(sv-by
					'(eximi
						(mpi (!! sv_isE x _)
							(!! eximd x
								(exp (iand anr (Lsyl h (sylc ir_eqtr anr (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) anl))))))))
						hB))))
		(theorem F sv_inj
			((A B C D class) (hA #"ir_isSet A") (hB #"ir_isSet B") (hC #"ir_isSet C") (hD #"ir_isSet D"))
			#"ir_pair A B = ir_pair C D -> A = C /\ B = D"
			'(ax_mp hD @ ax_mp hC @ ax_mp hB @ ax_mp hA ir_pairInjC))
		# A block whose code and signature are the literals of a good start state passes the type machine
		(theorem F sv_case
			((bound v q b z n s d set) (P u S B class) (hu #"ir_isSet u") (hS #"ir_isSet S")
				(hB #"ir_isSet B") (hg #"sv_gc P B S"))
			#"ir_block v q b = ir_block u S B -> zEmpty z -> zEmpty n -> ir_tstate z b q n s -> yReach (ir_tW P) s d -> sv_pr P d"
			(mm1-proof
				(sv-by
					'(Lsyl
						(exp
							(exp
								(exp (Lsyl eal (Lsyl (eal hg) (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand (iand anr anllr) (Lsyl anl an3l)) (Lsyl anr an3l)) anlr))))))))))
						(Lsyl ancom (Lsyl (sv_inj _ _ hS hB) (Lsyl anr (sv_inj _ _ hu _))))))))
		# Lookup of index `n` in a literal environment
		(define (sv-lk n) (if (= n 0) '(sv_lk0 _ _) `(sv_lkS _ _ _ ,(sv-lk (- n 1)))))
		(define (sv-op x) `(sv_gOp _ _ _ ,x))
		(define (sv-eff x) `(sv_gEff _ _ _ ,x))
		(define (sv-arg n x) `(sv_gArg _ _ _ _ ,(sv-lk n) ,x))
		(define (sv-kop ty x) `(sv_gKOp _ _ _ ,ty ,x))
		(define (sv-jmp x) `(sv_gJmp _ _ ,x))
		(define (sv-kjmp n) `(sv_gKJmp _ _ ,(sv-lk n)))
		(define (sv-keff ty x) `(sv_gKEff _ _ ,ty ,x))
		(define sv-c64 '(sv_tyI (ax_mp _ ir_tyConst64)))
		# Membership congruences of programs of two and three blocks
		(define sv-cong2 '(oreqd sv_seteq sv_seteq))
		(define sv-cong3 '(oreqd (oreqd sv_seteq sv_seteq) sv_seteq))
		# `addr` of a block, given the congruence of the program and the injection of the block into its disjunction
		(define (sv-addr cong in) `(sv_tyI3 (ax_mp _ ir_tyAddr) (sv_blkIn _ _ _ (sylibr (clabE ,cong) ,in))))
		# Validation from the good start states of the blocks; `tree` splits the disjunction of the blocks
		(define (sv-case g) `(exp (Lsyl (sv_case _ _ _ ,g) (sylc ir_eqtr (Lsyl ir_eqcom anl) anr))))
		(define (sv-valid cong tree) `(ir_validI (sv_elE (syl5 (bi1i (clabE ,cong)) ,tree))))
		(theorem F sv_sumBody ((heap asum aret set))
			#"sv_gc (sum_prog heap asum aret) (sum_body heap asum) sum_sig"
			(mm1-proof
				(sv-by
					(sv-op
						(sv-kop sv-c64
							(sv-op
								(sv-arg 2 (sv-arg 0 (sv-kop '(sv_tyI ir_tyEq64) `(sv_gBr _ _ _ ,(sv-lk 0) ,(sv-jmp (sv-arg 4 (sv-kjmp 5))) ,(sv-op (sv-kop '(sv_tyI ir_tyMem) (sv-op (sv-arg 0 (sv-arg 3 (sv-kop '(sv_tyI ir_tyLoad8) (sv-op (sv-arg 0 (sv-kop '(sv_tyI ir_tyZext8) (sv-op (sv-arg 7 (sv-arg 0 (sv-kop '(sv_tyI ir_tyAdd64) (sv-op (sv-kop sv-c64 (sv-op (sv-arg 7 (sv-arg 0 (sv-kop '(sv_tyI ir_tyAdd64) (sv-op (sv-arg 9 (sv-arg 1 (sv-kop '(sv_tyI ir_tySub64) (sv-op (sv-kop (sv-addr sv-cong2 'orl) (sv-jmp (sv-arg 13 (sv-arg 4 (sv-arg 1 (sv-arg 2 (sv-kjmp 0)))))))))))))))))))))))))))))))))))))))))
		# The return block is good in any program
		(theorem F sv_sumRet ((P class)) #"sv_gc P sum_retBody sum_sigRet"
			(mm1-proof (sv-by (sv-op (sv-kop '(sv_tyI (ax_mp _ ir_tyConst1)) `(sv_gExit _ ,(sv-lk 0)))))))
		# Validation of the actual program term, by running the type machine; no word structure is involved
		(theorem F pub sum_valid ((heap asum aret set)) #"ir_valid (sum_prog heap asum aret)"
			(mm1-proof (sv-by (sv-valid sv-cong2 `(eord ,(sv-case 'sv_sumBody) ,(sv-case 'sv_sumRet))))))))
