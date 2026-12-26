# The contract of `compare`: the comparison that waits, of the names Y and Yz, each of which may be a label, as `bl_cmp`
(define-library (backend baseline proof compares)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (bootstrap sx lib context) tr sym)
		(only (backend baseline proof common) field leads-goal ok-goal)
		(only (backend baseline proof ways) way way-go way-steps)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof regions) region-far region-far-word)
		(only (backend baseline proof links) args-text name-at passing)
		(only (backend baseline proof fetches) reg-nat)
		(only (backend baseline proof labelled) fetch-any alu-any)
		(only (backend baseline proof chains) via-way returned retext has)
		(only (backend baseline proof anychains) add-any via-any settled finish-any)
		(prefix (only (backend baseline proof labelled) F) backend/baseline/proof/labelled:))
	(export F compare-any)
	(begin
		(define F (unit "backend/baseline/proof/compares"))
		(import-unit F backend/baseline/proof/labelled:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))

		# --The ways
		(define frame '(load A "compare-frame" W))
		(define within '(span A "head-frame" "compare-frame"))
		(define compare-in
			(list "blw_compareIn" "compare" `((below Y 4096) (load A "held-y" Y) ,frame) '((at A 0)) '() within `((load A "fetch-frame" (word "compare+18")) ,frame) (ok-goal "fetch" '("A" "Y" "mz"))))
		(define compare-alu
			(list "blw_compareAlu" "compare+18" `((below Rv 16) (below Y 4096) (load A "held-z" Y) ,frame) '((at A 0) Rv) '() within `((load A "alu-frame" (word "compare+13")) ,frame)
				(ok-goal "alu" (list "A" "Rv" "Y" (number-text 7)))))
		(define compare-out (list "blw_compareOut" "compare+13" (list frame) '((at A 0)) '() within '() (leads-goal '("A"))))
		(define F (fold (λ (F w) (apply way (cons F w))) F (list compare-in compare-alu compare-out)))
		(define F (fold (λ (F w) (apply way-go (cons F w))) F (list compare-alu compare-out)))

		# --The register of a name
		(theorem F blr_numC ((A B class)) "A = B -> (abl_num A <-> abl_num B)" (proof (by congr)))
		(theorem F blr_regNum ((M A G U D Y R class) (bound y x v w g r t n set)) #"(bls_places M A G U D /\ blr_named U Y) /\ abl_num R -> abl_num (bl_reg U Y R)"
			(let* ((some (λ (names p) (foldr (λ (x p) `(!! eex ,x ,p)) `(exp ,p) names)))
					(to (λ (lemma place num) `(mpbird (Lsyl blr_numC (Lsyl ,lemma ,place)) ,num))) (own (on 'anr 'anl 'anl 'anl 'anr)))
				(named `(Lmpd (Lsyl (!! blr_kindsAny y x v w g r t n) anl) (eord
					(exp (Lmpd anr (eord
						(exp (Lmpd anr (eord
							(exp (Lmpd anr (Lcom12 ,(some '(v w) (to 'blr_regReg (on 'anl 'anr 'anr) (on 'anl 'anr 'anl))))))
							(exp (Lmpd anr (Lcom12 ,(some '(v w) (to 'blr_regCell (on 'anl 'anr) own))))))))
						(exp (Lmpd anr (eord
							(exp (Lmpd anr (Lcom12 ,(some '(v w) (to 'blr_regConst (on 'anl 'anr 'anr) own)))))
							(exp (Lmpd anr (Lcom12 ,(some '(v w x) (to 'blr_regCell (on 'anl 'anr 'anl) own)))))))))))
					(exp (Lmpd anr (Lcom12 ,(some '(v w) (to 'blr_regLabel (on 'anl 'anr 'anr) (on 'anr 'anl 'anr)))))))))))

		# --The operation: 7, with the opcode 59
		(define seven "(sx_B1 (sx_B1 (sx_B1 sx_Z)))")
		(define opcode "(sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B1 sx_Z))))))")
		(define (is k) `(La1i ,(sxb-isnat k)))
		(theorem F blr_cmpSum () (str (number-text 59) " = pAdd (Tb1 u1) (pMul u8 " (number-text 7) ")") (proof (by lia)))
		(theorem F blr_cmpOp () (str #"T. -> (sx_isNat " opcode #" /\ natv " opcode " = pAdd (Tb1 u1) (pMul u8 (natv " seven #"))) /\ (abl_num " seven #" /\ nat_lt " seven " (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) = sx_True)")
			`(iand (iand ,(is 59) ,(tr (sxb-natv 59) (tr '(La1i blr_cmpSum) (sym `(Lsyl Taddeq2 (Lsyl Tmuleq2 ,(sxb-natv 7)))))))
				(iand (iand ,(is 7) (mpbird (Lsyl word_ltCongL ,(sxb-natv 7)) (La1i ,(bkM-lt 7 16))))
					(mpbird (sylc sxa_ltV ,(is 7) ,(is 8)) (mpbird (sylc abs_oxLtCg ,(sxb-natv 7) ,(sxb-natv 8)) (La1i ,(bkM-lt 7 8)))))))
		(theorem F blr_cmpText ((U Y Yz X class)) (str "bl_cmp U Y Yz X = bl_load U Y sx_Z (bl_alu U " opcode " " seven " (bl_reg U Y sx_Z) Yz X)") 'mEqId)

		# --compare
		(define compare-pre #"(blr_named U Y /\ blr_named U Yz) /\ (mem_raw_loadRel M (pAdd A blf_held_y) u8 (natv Y) /\ mem_raw_loadRel M (pAdd A blf_held_z) u8 (natv Yz))")
		(define compare-most
			(fold (λ (n x) (+ n (if (number? x) x (apply way-steps x)))) 0 (list compare-in (list-ref fetch-any 3) compare-alu (list-ref alu-any 3) compare-out)))
		(define compare-used 48)
		(define compare-any (list 'blr_compareAny "compare" 23 compare-most compare-used))
		(define (name-of p) `(Lsyl anr (Lsyl anl ,p)))
		(define zero '(La1i (ax_mp abl_numLit anl)))
		(define (first-of st) (pth (has st 'pre) 'anl 'anl))
		(define (second-of st) (pth (has st 'pre) 'anl 'anr))
		(define (reg-num st) `(Lsyl (!! blr_regNum ,@(map (λ (i) (name-at st i)) (iota 0 1 8))) (iand (iand ,(core-of (has st 'core) 'places) ,(first-of st)) ,zero)))
		# the word of the 2nd name, behind the call of `fetch`
		(define words '(("held-z" "order")))
		(define (held-z st)
			(let ((ord (core-of (has st 'core) 'order)) (past (cdr (settled st (map (λ (i) (name-at st i)) (iota 8 1 12))))))
				`(Lmpd ,(pth (has st 'pre) 'anr 'anr) (Lsyl (!! blr_wordStays ,(name-at st 12) blm_addSet) (iand ,(pth past 'anl 'anl)
					(iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,ord) (La1i ,(bkM-nat (field "held-z")))))
						,(region-far-word ord "held-z" (region-far ord '(("arena" B) ("pos" "out-end") ("head-frame" "compare-frame") (O End)) words) words)))))))
		(define F
			(add-any F "blr_compareAny" '(Y Yz) "compare" '("A") 23 "(bl_cmp U Y Yz X)" '("A") compare-pre compare-most compare-used '() '(#false)
				(retext (λ (st) '(La1i blr_cmpText))
					(via-way compare-in (λ (st) (list (cons '(below Y) (name-of (first-of st))) (cons '(load A "held-y") (pth (has st 'pre) 'anr 'anl))))
						(passing (list #false #false (λ (st) '(La1i (Teqcom natv_Z))))
							(via-any fetch-any (λ (st) `(iand ,(first-of st) ,zero))
								(returned compare-alu (via-way compare-alu
									(λ (st) (list (cons '(below Rv) `(iand ,(reg-nat (reg-num st)) (Lsyl anr ,(reg-num st)))) (cons '(below Y) (name-of (second-of st))) (cons '(load A "held-z") (held-z st))))
									(passing (list #false #false #false (λ (st) (sym (sxb-natv 7))))
										(via-any alu-any (λ (st) `(iand (iand ,(second-of st) ,(reg-num st)) (La1i (ax_mp tru blr_cmpOp))))
											(returned compare-out (via-way compare-out (λ (st) '()) (finish-any (list #false))))))))))))))
))
