# The ops of the program that only make a value
(define-library (backend object proof values)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(backend object proof simtac)
		(backend object proof met)
		(only (backend object proof text) numeral)
		(only (backend object proof eval) equation)
		(prefix (only (backend object proof sims) F) backend/object/proof/sims:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/values"))
		(import-unit F backend/object/proof/sims:F)
		(define any-ty (pS (num 2) (num 0)))
		(define word (pS (num 0) (num 64)))
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		(define n64 (numeral 64))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r))
				'((obq_resultEmpty () () (ol_result (sx_oEmpty))) (obq_resultToAny (Y) () (ol_result (sx_oToAny Y)))
					(obq_resultCast (S Y) () (ol_result (sx_oCast S Y))) (obq_resultSame (Y Z) () (ol_result (sx_oSame Y Z)))
					(obq_resultOAddr (L) () (ol_result (sx_oAddr L)))))))

		(theorem F obl_storeHeap ((N M H L A P Q class) (bound w k set)) #"obl_store N M H L A P Q -> E. w E. k obl_heap w L A H P k"
			(named '(!! eximi w (!! eximi k anrl))))
		(theorem F obl_anyHead ((K W class)) #"obl_knownAt K yo_any W -> sx_head K = sym_kAny" (named `(mpbird anl ,same)))
		(theorem F obl_notAnyHead ((K T W class)) #"obl_knownAt K T W -> ~ T = yo_any -> ~ sx_head K = sym_kAny" (named '(exp (mpbird (noteqd anll) anr))))
		(define (any-known result set) `(iand (La1i (ax_mp ,result obl_knownAny)) (La1i (obl_fitsAny ,set))))
		# the proof by LEMMA, with the fact FACT of it
		(define (goes lemma fact) (λ (k lf a-is sides next good) (mps lemma a-is (sides #f) (fact k lf) next)))

		(theorem F obl_addrsHere ((N M H L A P Q class)) #"obl_store N M H L A P Q -> obl_addrs H A"
			`(Lmpd (!! obl_storeHeap w1 k1) ,(elim '(w1 k1) '(Lsyl obl_addrsOf anr))))
		(met-let F obl_simEmpty obl_letEmpty ((P D Q L class) (x k set)) "yb_layout P D" "x sx_oEmpty k"
			(let ((zero (pS (num 1) (num 0))))
				(sim-let (pS (num 11) (num 0)) '(La1i yod_opEmpty) `(Lmpd (Lsyl obp_opEmptyE ,(let-op 1)) (exp
					,(let-goes guard 2 any-ty zero ((text-let '(La1i obq_letEmpty) `(sx_bConst ,n64 (sx_Z)) (λ (d) '())) 2)
						'anr (any-known 'obq_resultEmpty zero) '() '(yb_let (ms (ms x1)) CONST K)
						(goes `(obl_goesEmpty sxd_trSet ,V ,V) (λ (k lf) (lf '(obl_addrs h v) `(Lsyl obl_addrsHere ,(store k)))))))))))

		(met-let F obl_simToAny obl_letToAny ((P D Q L class) (x y k set)) "yb_layout P D" "x (sx_oToAny y) k"
			(let* ((facts (named-parts (let-parts 'obl_formToAny) '(y))) (at-y (fst (at 3 3))) (value `(iand ,(snd (at 3 3)) ,(at 3 2)))
					(known-y (λ (ty) (mps `(obl_knownIs ,ty ,V) `(iand ,(known 3) ,(cdr (car (facts 3)))) at-y)))
					(end (λ (lowered b set code lemma ty)
						(let-goes guard 3 any-ty set ((text-let lowered b facts) 3) value (any-known 'obq_resultToAny set)
							`((y1 ,nat)) `(yb_let (ms (ms x1)) ,code K) (goes lemma (λ (k lf) (lf `(yb_at g y1 ,ty X) `(Lsyl ,at-y anl))))))))
				(sim-let (pS (num 10) (num 0) nat) '(La1i yod_opToAny)
					(split `(Lsyl ,(of-names `((a1 ,nat))
							'(imp (yo_op Q (yo_toAny a1) H M G V H2 M2 E)
								(and (or (ex x3 (and (yb_at G a1 T x3) VX)) (ex s3 (ex b3 (and (yb_at G a1 S b3) VB)))) END))
							'(!! obp_opToAnyE x3 s3 b3)) ,(let-op 1))
						`(eord
							,(elim '(x3) (end `(Lsyl obq_letToAny (Lsyl obl_anyHead ,(known-y any-ty))) `(sx_bZext ,n64 (ol_x y)) V
								'(yb_zext N (ms (ms y1))) `(obl_goesAny sxd_trSet ,V ,V ,V) 'T))
							,(elim '(s3 b3) (end `(Lsyl obq_letOfCode (sylc obl_notAnyHead ,(known-y (pS (num 1) V)) (La1i (obl_codeNotAny ,V))))
								'(sx_bWord (ol_x y)) (pS (num 0) V V) '(code_ptr_word (ms (ms y1))) `(obl_goesOfCode sxd_trSet ,V ,V ,V ,V) 'T)))))))

		(met-let F obl_simCast obl_letCast ((P D Q L class) (x s y k set)) "yb_layout P D /\\ obl_codes L P D" "x (sx_oCast s y) k"
			(let* ((part (λ (d) ((let-parts 'obl_formCast) d))) (s-ty (λ (d) `(Lsyl sx_isList__OTyMem ,(fst (part d))))) (y-ty (λ (d) (snd (part d))))
					(ty (pS (num 1) from-set)))
				(sim-let (pS (num 10) (num 1) from-set nat) '(La1i yod_opCast)
					(split `(Lsyl ,(of-names `((a1 ,nat) (s1 ,from-set))
							'(imp (yo_op Q (yo_cast s1 a1) H M G V H2 M2 E) (and (ex b3 (and (yb_at G a1 T (yo_ofCode s1 b3)) (= V (pr (yb_code s1) b3)))) END))
							'(!! obp_opCastE b3)) ,(let-op 1))
						(elim'(b3)
							(let-goes (λ (d) (fst (guard d))) 3 ty V
								(text-is 3 '(La1i obq_letCast)
									(cons (mps 'sx_isBOp_bCode `(Lsyl sx_isList__BTyInst (Lsyl obl_sigTy ,(s-ty 3))) `(Lsyl ol_xTy ,(y-ty 3)))
										`(mEqTrd (La1i sxd_opCode) (sylc xPairEq ,same (sylc xPairEq ,same (sylc xPairEq ,same (Lsyl obl_xVal ,(y-ty 3))))))))
								`(iand ,(snd (at 3 3)) ,(at 3 2))
								`(iand (sylc obl_knownOther (La1i obq_resultCast) (La1i (obl_codeNotAny ,from-set))) (La1i (obl_fitsCode ,from-set ,V)))
								`((y1 ,nat)) '(yb_let (ms (ms x1)) (code_ptr_code S (ms (ms y1))) K)
								(goes `(obl_goesCast sxd_trSet ,V ,V ,V) (λ (k lf)
									(lf '(and CODES (yb_at g y1 T X)) `(iand (iand ,(snd (guard k)) ,(s-ty k)) ,(fst (at k 3))))))))))))

		(met-let F obl_simSame obl_letSame ((P D Q L class) (x y z k set)) "yb_layout P D" "x (sx_oSame y z) k"
			(let ((facts (named-parts (let-parts 'obl_formSame) '(y z))) (ty (pS (num 0) (num 1))))
				(sim-let (pS (num 10) (num 3) nat nat) '(La1i yod_opSame)
					(split `(Lsyl ,(of-names `((a1 ,nat) (c1 ,nat))
							'(imp (yo_op Q (yo_eq a1 c1) H M G V H2 M2 E)
								(and (ex x3 (ex y3 (ex z3 (and (and (yb_at G a1 T x3) (yb_at G c1 T y3)) REST)))) END))
							'(!! obp_opEqE x3 y3 z3)) ,(let-op 1))
						(elim'(x3 y3 z3)
							`(Lmpd (Lsyl (!! obl_storeHeap w3 k3) ,(store 3)) ,(elim '(w3 k3)
								(let-goes guard 4 ty V ((text-let '(La1i obq_letSame) '(sx_bEq (ol_x y) (ol_x z)) facts) 4)
									`(iand ,(pth (at 4 3) 'anr 'anr 'anl) ,(at 4 2))
									`(iand (sylc obl_knownOther (La1i obq_resultSame) (La1i (obl_bvNotAny ,(num 1))))
										(Lsyl (obl_fitsBits ,(num 1) ,V) (Lsyl obl_bitOf ,(pth (at 4 3) 'anr 'anr 'anr))))
									`((y1 ,nat) (z1 ,nat)) '(yb_let (ms (ms x1)) (yb_eq (ms (ms y1)) (ms (ms z1))) K)
									(goes `(obl_goesEq sxd_trSet ,V ,V ,V) (λ (k lf)
										(lf '(and (and HEAP (and (yb_at g y1 T X) (yb_at g z1 T Y))) REST)
											`(iand (iand ,(at k 4) ,(fst (at k 3))) (iand ,(pth (at k 3) 'anr 'anl) ,(pth (at k 3) 'anr 'anr 'anr))))))))))))))

		# --The address of a block
		(def F obl_compiled ((X U P D Q L class)) wff
			#"((obl_matched X /\ P = sxd_cons U (sxd_prog (ol_blocks X))) /\ (yb_layout P D /\ Q = yod_prog X)) /\ L = obl_words X D")
		# What a let and a do take of the output: its layout, the words of code, and the lowered block for each block of the program
		(def F local obl_ready ((P D Q L class) (dummy b s k r w j set)) wff
			#"(yb_layout P D /\ obl_codes L P D) /\ A. b A. s A. k (pr b (pr s k) e. Q -> E. r E. w E. j (((sx_isList__OTy r /\ s = sxd_from1 (yod_ty r)) /\ obl_entry L (pr s b) w) /\ (pr (ms b) (pr (sxd_from1 (sxd_ty (obl_sig r))) j) e. P /\ pr (ms b) w e. D)))")
		(define F (congr-lemmas F '((obl_ready 4 #t))))
		(theorem F obl_readyAt ((P D Q L class) (bound b s k r w j set))
			#"obl_ready P D Q L -> pr b (pr s k) e. Q -> E. r E. w E. j (((sx_isList__OTy r /\ s = sxd_from1 (yod_ty r)) /\ obl_entry L (pr s b) w) /\ (pr (ms b) (pr (sxd_from1 (sxd_ty (obl_sig r))) j) e. P /\ pr (ms b) w e. D))"
			'(Lsyl (!! eal k) (Lsyl (!! eal s) (Lsyl (!! eal b) anr))))
		(theorem F obl_readyCodes ((P D Q L class)) #"obl_ready P D Q L -> yb_layout P D /\ obl_codes L P D" (named 'anl))
		(theorem F obl_readyLayout ((P D Q L class)) #"obl_ready P D Q L -> yb_layout P D" '(Lsyl anl obl_readyCodes))
		(theorem F obl_readyOf ((X U P D Q L class)) #"obl_compiled X U P D Q L -> obl_ready P D Q L"
			(let ((blocks (pth 'Lid 'anl 'anl)) (layout (pth 'Lid 'anl 'anr 'anl)))
				(named `(mpbird ,(congr 'congr_obl_ready same same (pth 'Lid 'anl 'anr 'anr) 'anr)
					(iand (iand ,layout (Lsyl obl_wordsAre ,blocks)) (!! iald b1 (!! iald s1 (!! iald k1 (Lsyl (!! obl_addrIs r1 w1 j1) (iand ,blocks ,layout))))))))))
		(theorem F obl_funAddr ((a set)) #"T. -> abp_ybFunOp (yb_addr a)"
			(named (dis 1 14 (put-names '() `((c ,V)) (λ (lf eq) (lf '(= (yb_addr a) (yb_addr c)) same))))))
		(theorem F obl_doesAddr ((P D G M B S K class) (w set) (hB #"xSet B") (hS #"xSet S") (hK #"xSet K"))
			#"pr B (pr S K) e. P /\ pr B w e. D -> pNat w -> obl_does P D (yb_addr B) G M (yb_code S) w"
			`(exp (iand (La1i ,(of-names '((a hB)) '(abp_ybFunOp (yb_addr a)) '(ax_mp tru obl_funAddr)))
				(iand (Lsyl ,(of-names '((b hB) (s hS) (k hK)) '(imp (and (wcel (pr b (pr s k)) P) (wcel (pr b w) D)) (yb_op P D (yb_addr b) G M (pr (yb_code s) w) M (mz))) 'abp_opAddr) anl) anr))))
		(define (inc p) `(((nat_inc l) . (Lsyl sxa_incV ,p))))
		(define (sim-addr lowered b facts yod result)
			(let ((block (λ path (apply pth (cons (at 4 4) path)))) (ty (pS (num 1) from-set)))
				(define of-type `(mEqTrd ,(snd (at 4 3)) (sylc xPairEq (sylc xPairEq ,same ,(block 'anl 'anl 'anr)) ,same)))
				(sim-let (pS (num 0) (num 1) nat) yod
					(split `(Lsyl ,(of-names `((b1 ,nat))
							'(imp (yo_op Q (yb_addr b1) H M G V H2 M2 E) (and (ex s3 (ex k3 (and (wcel (pr b1 (pr s3 k3)) Q) (= V (pr (yb_code s3) b1))))) END))
							'(!! obp_opAddrE s3 k3)) ,(let-op 1))
						(elim'(s3 k3)
							`(Lmpd ,(mps (of-names `((b1 ,nat))
									'(imp SIDES (imp (wcel (pr b1 (pr s3 k3)) Q) (ex r3 (ex w3 (ex j3 (and (and R (and N (wcel (pr (pr s3 b1) w3) L))) (and (wcel (pr (ms b1) (pr T j3)) Z) (wcel (pr (ms b1) w3) D))))))))
									'(!! obl_readyAt b1 s3 k3 r3 w3 j3))
								(guard 3) (fst (at 3 3))) ,(elim '(r3 w3 j3)
								(let-to (λ (d) `(Lsyl obl_readyLayout ,(guard d))) 4 (list (pS (num 0) (num 1) `(obl_msSetC ,nat)) ty nat ty V)
									((text-let lowered b facts (inc (cdr (car (facts 4))))) 4)
									`(iand ,of-type ,(at 4 2))
									`(iand (sylc obl_knownOther (La1i ,result) (La1i (obl_codeNotAny ,from-set))) (La1i (obl_fitsCode ,from-set ,nat)))
									`(iand ,(mps `(obl_doesAddr (obl_msSetC ,nat) ,from-set ,V) (block 'anr) (block 'anl 'anr 'anl 'anr 'anl))
										(Lsyl (obl_valCodeI ,nat ,V) (iand ,(block 'anl 'anl 'anl)
											(iand ,(block 'anl 'anr 'anl) (sylc xElL (Lsyl xEq1 (Lsyl xEq1 ,(block 'anl 'anl 'anr))) ,(block 'anl 'anr 'anr))))))))))))))
		(define addr-ty (named-parts (let-parts 'obl_formAddr) '(l)))
		(define baddr-ty (named-parts (let-parts 'obl_formB 'obl_formBAddr) '(l)))
		(theorem F obl_letAddr ((P D Q L class) (x l k set)) #"obl_ready P D Q L -> obl_lets P D Q L x (sx_oAddr l) k"
			(sim-addr '(La1i obq_letAddr) '(sx_bAddr (nat_inc l)) addr-ty '(La1i yod_opAddr) 'obq_resultOAddr))
		(theorem F obl_letBAddr ((P D Q L class) (x l k set)) #"obl_ready P D Q L -> obl_lets P D Q L x (sx_oB (sx_bAddr l)) k"
			(sim-addr (lower-b 'obq_bottomAddr) '(sx_bAddr (nat_inc l)) baddr-ty '(La1i (Teqtr yod_opB sxd_opAddr)) 'obq_resultAddr))
		(theorem F pub obl_simAddr ((X U P D Q L class) (x l k set)) #"obl_compiled X U P D Q L -> obl_sims P D Q L (sx_oLet x (sx_oAddr l) k)"
			'(Lsyl obl_letsSims (Lsyl obl_letAddr obl_readyOf)))
		(theorem F pub obl_simBAddr ((X U P D Q L class) (x l k set)) #"obl_compiled X U P D Q L -> obl_sims P D Q L (sx_oLet x (sx_oB (sx_bAddr l)) k)"
			'(Lsyl obl_letsSims (Lsyl obl_letBAddr obl_readyOf)))
		))
