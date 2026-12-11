# Transpiled once from R3.1.1/stage/R2.3.2b/yair/irNegative.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 stage R2.3.2b yair irNegative)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.3.2b yair irTsem) F) R3.2.2/stage/R2.3.2b/yair/irTsem:)
		(prefix (only (R3.2.2 stage R2.3.2b yair sumProg) F) R3.2.2/stage/R2.3.2b/yair/sumProg:)
		(prefix (only (R3.2.2 stage R2.3.2b yair sumValid) F) R3.2.2/stage/R2.3.2b/yair/sumValid:)
		(only (R3.2.2 stage R2.3.2b yair sumValid) sv-addr sv-by sv-c64 sv-cong2 sv-lk))
	(export F ng-chain ng-append ng-op ng-jmp ng-arg ng-kop ng-br ng-head)
	(begin
		(define F (unit "R3.1.1/stage/R2.3.2b/yair/irNegative"))
		(import-unit F R3.2.2/stage/R2.3.2b/yair/irTsem:F)
		(import-unit F R3.2.2/stage/R2.3.2b/yair/sumProg:F)
		(import-unit F R3.2.2/stage/R2.3.2b/yair/sumValid:F)
		# Some state of a code phase, or of an argument phase, reachable from `s`
		(def F ng_rc ((P B G class) (s set) (dummy d set)) wff #"E. d (yReach (ir_tW P) s d /\ sv_c B G d)")
		(def F ng_ra ((P B G Q class) (s set) (dummy d set)) wff
			#"E. d (yReach (ir_tW P) s d /\ sv_a B G Q d)")
		(theorem F ng_fwd
			((bound d y set) (P class) (s set) (A (wff d)) (B (wff y)) (hx #"A -> E. y (ir_tstep P d y /\ B)"))
			#"E. d (yReach (ir_tW P) s d /\ A) -> E. y (yReach (ir_tW P) s y /\ B)"
			'(!! eex d @ Lmpd (Lsyl hx anr) @ !! eximd y @ exp @ iand
				(sylc ir_reachSnoc (Lsyl anl anl) (Lsyl (bi2i ir_tWStep) (Lsyl anl anr))) (Lsyl anr anr)))
		(theorem F ng_fwd2
			((bound d y set) (P class) (s set) (A (wff d)) (B (wff y)) (hx #"A -> E. y ir_tstep P d y")
				(hn #"A -> ir_tstep P d y -> B"))
			#"E. d (yReach (ir_tW P) s d /\ A) -> E. y (yReach (ir_tW P) s y /\ B)"
			'(ng_fwd @ Lmpd hx @ !! eximd y @ exp @ iand anr @ sylc hn anl anr))
		# Forward type steps by the shape of the code
		(theorem F ng_fOp ((P F A K G class) (s set) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K"))
			#"ng_rc P (ir_op F A K) G s -> ng_ra P (ir_pair A (ir_kOp F K)) G cz s"
			(mm1-proof (sv-by '(ng_fwd2 (sv_opP hF hA hK) (sv_opN hF hA hK)))))
		(theorem F ng_fJmp ((P I A G class) (s set) (hI #"ir_isSet I") (hA #"ir_isSet A"))
			#"ng_rc P (ir_jmp I A) G s -> ng_ra P (ir_pair A (ir_kJmp I)) G cz s"
			(mm1-proof (sv-by '(ng_fwd2 (sv_jmpP hI hA) (sv_jmpN hI hA)))))
		(theorem F ng_fArg
			((P I A K G Q T class) (s set) (hI #"ir_isSet I") (hA #"ir_isSet A") (hK #"ir_isSet K")
				(hT #"ir_isSet T") (hl #"sv_lk G I T"))
			#"ng_ra P (ir_pair (ir_pair I A) K) G Q s -> ng_ra P (ir_pair A K) G (ir_pair T Q) s"
			(mm1-proof (sv-by '(ng_fwd2 (sv_argP hI hA hK hT hl) (sv_argN hI hA hK hl)))))
		(theorem F ng_fKOp
			((P F K G Q R class) (s set) (hF #"ir_isSet F") (hK #"ir_isSet K") (hR #"ir_isSet R")
				(ht #"sv_ty P F Q R"))
			#"ng_ra P (ir_pair cz (ir_kOp F K)) G Q s -> ng_rc P K (ir_pair R G) s"
			(mm1-proof (sv-by '(ng_fwd2 (sv_kopP hF hK hR ht) (sv_kopN hF hK ht)))))
		(theorem F ng_fBr1
			((P I K1 K2 G class) (s set) (hI #"ir_isSet I") (hK1 #"ir_isSet K1") (hK2 #"ir_isSet K2")
				(hl #"sv_lk G I (ir_tWord ir_w1)"))
			#"ng_rc P (ir_br I K1 K2) G s -> ng_rc P K1 G s"
			(mm1-proof (sv-by '(ng_fwd (sv_brS1 hI hK1 hK2 hl)))))
		(theorem F ng_fBr2
			((P I K1 K2 G class) (s set) (hI #"ir_isSet I") (hK1 #"ir_isSet K1") (hK2 #"ir_isSet K2")
				(hl #"sv_lk G I (ir_tWord ir_w1)"))
			#"ng_rc P (ir_br I K1 K2) G s -> ng_rc P K2 G s"
			(mm1-proof (sv-by '(ng_fwd (sv_brS2 hI hK1 hK2 hl)))))
		# An evaluated jump whose argument types are not the signature of its target is stuck
		(theorem F ng_notDone
			((I G Q T class) (d set) (hI #"ir_isSet I") (hl #"sv_lk G I T") (hne #"~ ir_tCode Q = T"))
			#"sv_a (ir_pair cz (ir_kJmp I)) G Q d -> ~ ir_tdone d"
			(mm1-proof
				(sv-by
					'(sv_aE
						(mpi hI
							(Lcom12
								(!! eex i (Lcom12 (exp (mtbird (Lmpd (sylc ir_eqtr (Lsyl anllr anl) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr)))) (sylc ir_tdoneKJmp (Lsyl an4l anl) (Lsyl an3lr anl))) (!! nexd t (mtd (La1i hne) (exp (sylc ir_eqtr (sylc ir_eqtr (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom (Lsyl anr (Lsyl anl anl)))) (Lsyl ir_eqcom (Lsyl anl anr))) (mpbid (sylc (eal (eal (eal hl))) (Lsyl anlr (Lsyl anl anl)) (Lsyl anr anl)) (Lsyl anr anr))))))))))))))))
		(theorem F ng_stuck
			((P I G Q class) (d set) (hI #"ir_isSet I")
				(hnd #"sv_a (ir_pair cz (ir_kJmp I)) G Q d -> ~ ir_tdone d"))
			#"sv_a (ir_pair cz (ir_kJmp I)) G Q d -> ~ sv_pr P d"
			(mm1-proof (sv-by '(sylibr notor (iand (!! nexd y (sv_kjmpS hI)) hnd)))))
		# Distinct literals
		(theorem F ng_neL
			((A B C D class) (hA #"ir_isSet A") (hB #"ir_isSet B") (hC #"ir_isSet C") (hD #"ir_isSet D")
				(h #"~ A = C"))
			#"~ ir_pair A B = ir_pair C D"
			'(mt (Lsyl anl (sv_inj hA hB hC hD)) h))
		(theorem F ng_neR
			((A B C D class) (hA #"ir_isSet A") (hB #"ir_isSet B") (hC #"ir_isSet C") (hD #"ir_isSet D")
				(h #"~ B = D"))
			#"~ ir_pair A B = ir_pair C D"
			'(mt (Lsyl anr (sv_inj hA hB hC hD)) h))
		(theorem F ng_neCz ((A B class) (hA #"ir_isSet A")) #"~ ir_pair A B = cz"
			'(ax_mp hA ir_pairNeCz))
		# Membership of a block given by sets equal to its literals
		(theorem F ng_blkMem
			((bound x set) (v set) (S B P class) (q b set) (hm #"x = ir_block v S B -> x ec. P"))
			#"q = S -> b = B -> ir_block v q b e. P"
			(mm1-proof
				(sv-by
					'(exp
						(mpi (!! sv_isE x _)
							(!! eximd x
								(exp (iand anr (Lsyl hm (sylc ir_eqtr anr (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl anl anl) (Lsyl anr anl)))))))))))))
		# A program is rejected when a state reachable from the start of one of its blocks is stuck
		(theorem F ng_reject
			((bound s d x set) (P S B Bf Gf Qf class) (v set) (hS #"ir_isSet S") (hB #"ir_isSet B")
				(hm #"x = ir_block v S B -> x ec. P") (hc #"ng_rc P B S s -> ng_ra P Bf Gf Qf s")
				(hs #"sv_a Bf Gf Qf d -> ~ sv_pr P d"))
			#"~ ir_valid P"
			(fresh
				'(mt
					(mpi hS @ Lcom12 @ !! eex q @ Lcom12 @ exp @ mpi hB @ Lcom12 @ !! eex b @ Lcom12 @ exp @
						mpi emptySet @ Lcom12 @ !! eex z @ Lcom12 @ exp @ mpi emptySet @ Lcom12 @ !! eex n @
						Lcom12 @ exp @ mpi ir_tstateExists @ Lcom12 @ !! eex s @ Lcom12 @ exp @ Lmpd
						(Lsyl hc @ Lmpd (La1i ax_6) @ !! eximd w @ exp @ iand
							(mpbid (Lsyl reachCongR (Lsyl eqcom anr)) (La1i reachRefl))
							(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
								(iand (iand (iand (mpbid (Lsyl sv_tstCong (Lsyl eqcom anr)) (Lsyl anr anl)) (Lsyl anllr anl)) (Lsyl an3lr anl)) (Lsyl an4lr anl))
								(Lsyl anlr anl))) @ Lcom12 @ !! eex d @ Lcom12 @ exp @ sylc absurd
						(Lsyl hs (Lsyl anr anr))
						(Lmpd (Lsyl anl anr) @ Lmpd anlr @ Lmpd anllr @ Lmpd an3lr @ Lmpd
							(sylc (ng_blkMem hm) an5lr an4lr) @ Lsyl ir_validE an6l)) (notnot1 tru))))
		# Forward steps composed in order, so that each step is elaborated after the state it starts from
		(define (ng-chain l)
			(let ((%m0 l))
				(cond ((and (mm1-pair? %m0) (mm1-null? (cdr %m0))) (let* ((x (car %m0))) x))
					((mm1-pair? %m0) (let* ((x (car %m0)) (r (cdr %m0))) `(rsyl ,x ,(ng-chain r))))
					(else (error "match: no arm matches" %m0)))))
		(define (ng-append a b)
			(let ((%m1 a))
				(cond ((mm1-null? %m1) b)
					((mm1-pair? %m1) (let* ((x (car %m1)) (r (cdr %m1))) (cons x (ng-append r b))))
					(else (error "match: no arm matches" %m1)))))
		(define ng-op '(ng_fOp _ _ _))
		(define ng-jmp '(ng_fJmp _ _))
		(define (ng-arg n) `(ng_fArg _ _ _ _ ,(sv-lk n)))
		(define (ng-kop ty) `(ng_fKOp _ _ _ ,ty))
		(define (ng-br f n) `(,f _ _ _ ,(sv-lk n)))
		# The entry of `sum` up to its branch
		(define ng-head (list ng-op (ng-kop sv-c64) ng-op (ng-arg 2) (ng-arg 0) (ng-kop '(sv_tyI ir_tyEq64))))
		# The recursive jump with three of four arguments fails validation
		(theorem F pub sum_arityRejected ((heap asum aret set)) #"~ ir_valid (sum_progArity heap asum aret)"
			(mm1-proof
				(sv-by
					`(ng_reject _ _ (sylibr (clabE ,sv-cong2) orl)
						,(ng-chain
							(ng-append ng-head
								(list (ng-br 'ng_fBr2 0) ng-op (ng-kop '(sv_tyI ir_tyMem)) ng-op (ng-arg 0) (ng-arg 3) (ng-kop '(sv_tyI ir_tyLoad8)) ng-op (ng-arg 0) (ng-kop '(sv_tyI ir_tyZext8)) ng-op (ng-arg 7) (ng-arg 0) (ng-kop '(sv_tyI ir_tyAdd64)) ng-op (ng-kop sv-c64) ng-op (ng-arg 7) (ng-arg 0) (ng-kop '(sv_tyI ir_tyAdd64)) ng-op (ng-arg 9) (ng-arg 1) (ng-kop '(sv_tyI ir_tySub64)) ng-op (ng-kop (sv-addr sv-cong2 'orl)) ng-jmp (ng-arg 13) (ng-arg 4) (ng-arg 1))))
						(ng_stuck _
							(ng_notDone _ ,(sv-lk 0)
								(ng_neR _ _ _ _ (ng_neR _ _ _ _ (ng_neR _ _ _ _ (ng_neL _ _ _ _ (ng_neL _ _ _ _ (ng_neCz _))))))))))))
		# The return jump passing a code value where `(bv 64)` is declared fails validation
		(theorem F pub sum_typeRejected ((heap asum aret set)) #"~ ir_valid (sum_progType heap asum aret)"
			(mm1-proof
				(sv-by
					`(ng_reject _ _ (sylibr (clabE ,sv-cong2) orl)
						,(ng-chain (ng-append ng-head (list (ng-br 'ng_fBr1 0) ng-jmp (ng-arg 5))))
						(ng_stuck _
							(ng_notDone _ ,(sv-lk 5)
								(ng_neR _ _ _ _ (ng_neL _ _ _ _ (ng_neL _ _ _ _ (ng_neCz _))))))))))))
