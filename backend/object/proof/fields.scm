# Octets and slots of the objects of the program, from the lowering of their ops
(define-library (backend object proof fields)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(backend object proof simtac)
		(only (backend object proof text) numeral)
		(only (backend object proof eval) equation)
		(prefix (only (backend object proof sims) F) backend/object/proof/sims:)
		(prefix (only (backend object proof octs) F) backend/object/proof/octs:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/fields"))
		(import-unit F backend/object/proof/sims:F)
		(import-unit F backend/object/proof/octs:F)
		(define word (pS (num 0) (num 64)))
		(define n64 (numeral 64))
		(define bounds '(o3 k3 r3 b3 s3 d3 p3 c3))
		(define (exs names t) (foldr (λ (x t) `(ex ,x ,t)) t names))
		(generate F (λ (env mutation) (list (equation env '(obq_resultOLoad (N Y I) () (ol_result (sx_oLoad N Y I)))))))

		# --The index 0
		(define (head-ne eq sym) `(sylc absurd (La1i ,(sx-sym-ne 'Z sym)) (mEqTrd (opsSym anlr) ,eq)))
		(theorem F obl_headZ ((C class)) #"sx_isNat C /\ sx_head C = sym_Z -> C = sx_Z"
			`(Lmpd (Lsyl sx_isNatInv anl) (eord (eord (exp anr) (exp ,(head-ne 'anrl 'B0))) (exp ,(head-ne 'anrl 'B1)))))
		(theorem F obl_numZero ((K class)) #"sx_isOKnown K /\ (sx_head K = sym_kNum /\ sx_head (sx_arg1 K) = sym_Z) -> K = sx_kNum sx_Z"
			`(Lmpd (Lsyl (!! obl_numForm c1) (iand anl anrl)) ,(elim '(c1)
				`(mEqTrd anrr (Lsyl sx_kNum_eq (Lsyl obl_headZ (iand anrl
					(mEqTrd (opsSym (Lsyl sx_headEq (mEqTrd (Lsyl sxx_arg1Eq anrr) (La1i sx_arg1Node)))) (Lsyl anrr anl)))))))))
		(define known0 '(and (= (sx_head (ol_known i e0)) (sym_kNum)) (= (sx_head (sx_arg1 (ol_known i e0))) (sym_Z))))
		# at depth D, with the type I-TY of the name of the index, that is AT-I: what is known of it, and that it is C if that is so
		(define (known-is d i-ty at-i) (mps `(obl_knownIs ,word ,V) `(iand ,(known d) ,i-ty) at-i))
		(define (index d i-ty at-i c-ty eq) (mps 'obl_knownNum (known-is d i-ty at-i) `(iand ,c-ty ,eq)))
		(define (known-ty d i-ty) `(sylc ol_knownTy ,i-ty ,(binds d)))
		(define (part name facts) (cdr (assq name facts)))
		(define (zero-is d i-ty) `(Lsyl obl_numZero (iand ,(known-ty d i-ty) ,(at d d))))
		(define (is-zero d i-ty at-i) `(mEqTrd ,(index d i-ty at-i `(La1i ,(sxb-isnat 0)) (zero-is d i-ty)) ,(sxb-natv 0)))

		# --Octets: 2 cases, by whether the index is known to be 0, each 1 fact more. ENDS gives the proof for one, with its lemma,
		# text, code of the output and further facts
		(define (tmp f k) `(sx_bLet (sx_Z) ,f ,k))
		(define (at-octet k) (tmp `(sx_bAdd ,n64 (ol_x y) (ol_x i)) k))
		(theorem F pub obl_simLoad ((P D Q L class) (x j y i k set)) #"yb_layout P D -> obl_sims P D Q L (sx_oLet x (sx_oLoad j y i) k)"
			(let* ((facts (named-parts (let-parts 'obl_formLoad) '(j y i))) (i-ty (λ (d) (part 'i (facts d))))
					(at-i (λ (d) (pth (at d 3) 'anr 'anl))) (load (λ (d) (pth (at d 3) 'anr 'anr 'anl)))
					(facts-of '(and (and (yb_at g y1 T O) HAS) (and (yb_at g i1 N p3) (mem_raw_loadRel d3 p3 j1 c3))))
					(facts-is (λ (d) `(iand ,(fst (at d 3)) (iand ,(at-i d) ,(load d)))))
					(ends (λ (lemma lowered body code form is)
						(let-goes guard 5 (pS (num 0) V) V (let-body 5 '(sx_oLoad j y i) lowered (facts 5) body)
							`(iand (mEqTrd ,(pth (at 5 3) 'anr 'anr 'anr) (sylc xPairEq (sylc xPairEq ,same (opsSym ,(snd (at 5 4)))) ,same)) ,(at 5 2))
							`(iand (sylc obl_knownOther (La1i obq_resultOLoad) (La1i (obl_bvNotAny ,V)))
								(Lsyl (obl_fitsBits ,V ,V) (mpbird ,(congr 'congr_yb_bits (snd (at 5 4)) same) ,(pth (load 5) 'anr 'anl))))
							`((y1 ,nat) (i1 ,nat) (j1 ,nat)) code
							(λ (k lf a-is sides next good) (mps `(!! ,lemma ,@bounds sxd_trSet ,V ,V) a-is (sides #t) (lf form (is k)) good))
							(λ (eq down) `(sylc xPairEq (sylc xPairEq ,same (mEqTrd ,(congr 'congr_pMul same (eq 'j1 #f)) (opsSym ,(down (snd (at 6 4)))))) ,same))))))
				(sim-let (pS (num 10) (num 8) nat nat nat) '(La1i yod_opLoad)
					(split `(Lsyl ,(of-names `((j1 ,nat) (a1 ,nat) (i1 ,nat))
							`(imp (yo_op Q (yo_readOctets j1 a1 i1) H M G V H2 M2 E) (and ,(exs bounds '(and (and (yb_at G a1 T O) HAS)
								(and (yb_at G i1 N p3) (and (mem_raw_loadRel d3 p3 j1 c3) (= V (pr (yb_bv (pMul EIGHT j1)) c3)))))) END))
							`(!! . ,(cons 'obp_opReadOctetsE bounds))) ,(let-op 1))
						(elim bounds `(!! opsUseNat n3 (Lsyl obl_bitsNat ,(pth (load 3) 'anl 'anl)) (casesd
							(exp ,(ends 'obl_goesLoad0 `(Lsyl obq_letLoad0 ,(zero-is 5 (i-ty 5))) (λ (rest) `(sx_bLet (ol_x x) (sx_bLoad (ol_x y) j) ,rest))
								'(yb_let (ms (ms x1)) (mem_raw_load (ms (ms y1)) j1) K) `(and ,facts-of ZERO)
								(λ (k) `(iand ,(facts-is k) (Lsyl ,(is-zero 5 (i-ty 5) (at-i 5)) anl)))))
							(exp ,(ends 'obl_goesLoad '(Lsyl obq_letLoad anr) (λ (rest) (at-octet `(sx_bLet (ol_x x) (sx_bLoad (sx_Z) j) ,rest)))
								'(yb_let ZERO (yb_add (ms (ms y1)) (ms (ms i1))) (yb_let (ms (ms x1)) (mem_raw_load ZERO j1) K)) facts-of facts-is)))))))))

		(define (heap-set obj) `(abp_setSet ,V (xSetP ,V ,obj)))
		(theorem F pub obl_simStore ((P D Q L class) (j y i z k set)) #"yb_layout P D -> obl_sims P D Q L (sx_oDo (sx_oStore j y i z) k)"
			(let* ((facts (named-parts (do-parts 'obl_formStore) '(j y i z))) (i-ty (λ (d) (part 'i (facts d)))) (names (append bounds '(e3)))
					(at-i (λ (d) (pth (at d 3) 'anr 'anl))) (stored (λ (d) (pth (at d 3) 'anr 'anr 'anl)))
					(facts-of '(and (and (yb_at g y1 T O) HAS) (and (yb_at g i1 N p3) (and (yb_at g z1 (yb_bv (pMul EIGHT j1)) c3) (mem_raw_storeRel d3 p3 j1 c3 e3)))))
					(facts-is (λ (d) `(iand ,(fst (at d 3)) (iand ,(at-i d) ,(stored d)))))
					(ends (λ (lemma lowered body code form is)
						(do-goes guard 4 (heap-set (pS V V V V V)) (do-body 4 lowered (facts 4) body)
							`(iand ,(pth (at 4 3) 'anr 'anr 'anr) ,(snd (at 4 2)))
							`((y1 ,nat) (i1 ,nat) (j1 ,nat) (z1 ,nat)) code
							(λ (k lf a-is sides good) (mps `(!! ,lemma ,@bounds sxd_trSet ,V ,V) a-is sides (lf form (is k)) good))))))
				(sim-do (pS (num 10) (num 9) nat nat nat nat) '(La1i yod_opStore)
					(split `(Lsyl ,(of-names `((j1 ,nat) (a1 ,nat) (i1 ,nat) (z1 ,nat))
							`(imp (yo_op Q (yo_writeOctets j1 a1 i1 z1) H M G V H2 M2 E) (and ,(exs names '(and (and (yb_at G a1 T O) HAS)
								(and (yb_at G i1 N p3) (and (and (yb_at G z1 (yb_bv (pMul EIGHT j1)) c3) (mem_raw_storeRel d3 p3 j1 c3 e3)) H2IS)))) END))
							`(!! . ,(cons 'obp_opWriteOctetsE names))) ,(let-op 1))
						(elim names `(casesd
							(exp ,(ends 'obl_goesStore0 `(Lsyl obq_doStore0 ,(zero-is 4 (i-ty 4))) (λ (rest) `(sx_bDo (sx_bStore (ol_x y) j (ol_x z)) ,rest))
								'(yb_do (mem_raw_store (ms (ms y1)) j1 (ms (ms z1))) K) `(and ,facts-of ZERO)
								(λ (k) `(iand ,(facts-is k) (Lsyl ,(is-zero 4 (i-ty 4) (at-i 4)) anl)))))
							(exp ,(ends 'obl_goesStore '(Lsyl obq_doStore anr) (λ (rest) (at-octet `(sx_bDo (sx_bStore (sx_Z) j (ol_x z)) ,rest)))
								'(yb_let ZERO (yb_add (ms (ms y1)) (ms (ms i1))) (yb_do (mem_raw_store ZERO j1 (ms (ms z1))) K)) facts-of facts-is))))))))

		# --A slot, its index known or not
		(theorem F pub obl_simSet ((P D Q L class) (y i z k set)) #"yb_layout P D -> obl_sims P D Q L (sx_oDo (sx_oSet y i z) k)"
			(let* ((facts (named-parts (do-parts 'obl_formSet) '(y i z))) (i-ty (λ (d) (part 'i (facts d)))) (at-i (λ (d) (pth (at d 3) 'anr 'anl)))
					(facts-of '(and (and (yb_at g y1 T O) HAS) (and (yb_at g i1 N p3) (and LESS (yb_at g z1 T c3)))))
					(facts-is (λ (d) `(iand ,(fst (at d 3)) (iand ,(at-i d) ,(pth (at d 3) 'anr 'anr 'anl)))))
					(sub-store (λ (rest) (tmp `(sx_bSub ,n64 (ol_x y) (sx_Z)) `(sx_bDo (sx_bStore (sx_Z) ,(numeral 8) (ol_x z)) ,rest))))
					(sub-code '(yb_let ZERO (yb_sub (ms (ms y1)) ZERO) (yb_do (mem_raw_store ZERO EIGHT (ms (ms z1))) K)))
					(ends (λ (d lemma more lowered c-ty body code form is)
						(do-goes guard d (heap-set (pS V V V (heap-set V) V)) (do-body d lowered (append c-ty (facts d)) body)
							`(iand ,(pth (at d 3) 'anr 'anr 'anr) ,(snd (at d 2)))
							`((y1 ,nat) (i1 ,nat) (z1 ,nat)) code
							(λ (k lf a-is sides good) (mps `(!! ,lemma ,@bounds sxd_trSet ,V ,V ,@more) a-is sides (lf form (is k)) good))))))
				(sim-do (pS (num 10) (num 7) nat nat nat) '(La1i yod_opSetSlot)
					(split `(Lsyl ,(of-names `((a1 ,nat) (i1 ,nat) (z1 ,nat))
							`(imp (yo_op Q (yo_writeSlot a1 i1 z1) H M G V H2 M2 E) (and ,(exs bounds '(and (and (yb_at G a1 T O) HAS)
								(and (yb_at G i1 N p3) (and (and LESS (yb_at G z1 T c3)) H2IS)))) END))
							`(!! . ,(cons 'obp_opWriteSlotE bounds))) ,(let-op 1))
						(elim bounds `(casesd
							(exp (Lmpd (Lsyl (!! obl_numForm c4) (iand ,(known-ty 4 (i-ty 4)) anr)) ,(elim '(c4)
								(ends 5 'obl_goesSetK '(sxd_natvSet) '(mEqTrd (La1i obq_doSetSlot) (Lsyl obq_slotKnown anrr)) '((c4 . anrl))
									(λ (rest) (tmp `(sx_bConst ,n64 (nat_dbl (nat_dbl (nat_dbl (ol_x c4))))) (sub-store rest)))
									`(yb_let ZERO C1 ,sub-code) `(and ,facts-of CEQ)
									(λ (k) `(iand ,(facts-is k) (Lsyl (mEqTrd (Lsyl obl_eights anrl) ,(congr 'congr_pAdd
										(congr 'congr_pMul same `(opsSym ,(index 5 (i-ty 5) (at-i 5) 'anrl 'anrr))) same)) anl)))))))
							(exp ,(ends 4 'obl_goesSet '() '(mEqTrd (La1i obq_doSetSlot) (Lsyl obq_slot anr)) '()
								(λ (rest) (tmp `(sx_bConst ,n64 ,(numeral 2)) (tmp `(sx_bAdd ,n64 (ol_x i) (sx_Z)) (tmp `(sx_bShl ,n64 ,(numeral 3) (sx_Z)) (sub-store rest)))))
								`(yb_let ZERO TWO (yb_let ZERO (yb_add (ms (ms i1)) ZERO) (yb_let ZERO SHL ,sub-code))) facts-of facts-is))))))))
		))
