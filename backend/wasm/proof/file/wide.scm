# The low K bits of a number and the rest make the number, for K from 33 to 35
(define-library (backend wasm proof file wide)
	(import (owl toplevel)
		(core file)
		(mm0 env)
		(bootstrap sx lib context)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (bootstrap sx-compiler decode nat arith) ind1)
		(backend amd64-bootstrap proof sx lits)
		(only (backend object proof tac) same)
		(prefix (only (backend amd64-bootstrap proof sx head) F) backend/amd64-bootstrap/proof/sx/head:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/file/wide"))
		(import-unit F backend/amd64-bootstrap/proof/sx/head:F)
		(define (sym-of s k) (string->symbol (string-append s (number->string k))))

		# from the J bits of A to the K = J + 1 bits of sx_B0 A or sx_B1 A, D = 2^J, at NX: sx_isNat A and OLD
		(define (step b0 nx nzx old)
			(lets ((k '(La1i hk)) (z '(La1i kz)) (d '(La1i hd)) (s '(La1i (ax_mp hk sx_indSet)))
					(l `(sylc nat_lowTy ,nx (La1i hj))) (pl `(Lsyl natvNat ,l)) (q `(Lsyl natvNat (sylc nat_shrTy ,nx (La1i hj))))
					(shr (tr (if b0 (mp* 'sxa_shrS0 nx nzx k z) (mp* 'sxa_shrS1 nx k z)) `(sylc nat_shrEq ,same (La1i kp))))
					(low (tr (if b0 (mp* 'abs_lowB0 nx nzx '(La1i kh) s) (mp* 'abs_lowB1 nx '(La1i kh) s))
						`(Lsyl ,(if b0 'nat_dblEq 'sx_B1_eq) (sylc nat_lowEq ,same (La1i kp)))))
					(lowV `(mEqTrd (Lsyl natvEq ,low) (Lsyl ,(if b0 'sxa_dblV 'natv_B1) ,l))))
				`(iand
					,(tr `(sylc pAddEq (sylc pMulEq (Lsyl natvEq ,shr) ,same) ,lowV)
						`(sylc pAddEq (Dmuladd ,q ,d ,d) ,same)
						`(,(if b0 'Daddb00 'Daddb01) (sylc pMulNat ,q ,d) ,pl)
						`(Lsyl ,(if b0 'Tb0eq 'Tb1eq) (Lsyl anl ,old))
						(sym (if b0 `(sylc natv_B0 ,nx ,nzx) `(Lsyl natv_B1 ,nx))))
					(mpbird (Lsyl word_ltCongL ,lowV) ,(if b0 (mp* 'sxa_lt00 pl d `(Lsyl anr ,old)) (mp* 'sxa_lt10 d pl `(Lsyl anr ,old)))))))
		(theorem F bwl_step0 ((A K J D class) (hj #"sx_isNat J") (hk #"sx_isNat K") (kz #"~ K = sx_Z") (kh #"~ sx_head K = sym_Z") (kp #"nat_pred K = J") (hd #"pNat D"))
			#"(sx_isNat A /\ ~ A = sx_Z) /\ (pAdd (pMul (natv (nat_shr A J)) D) (natv (nat_low A J)) = natv A /\ paLT (natv (nat_low A J)) D) -> pAdd (pMul (natv (nat_shr (sx_B0 A) K)) (Tb0 D)) (natv (nat_low (sx_B0 A) K)) = natv (sx_B0 A) /\ paLT (natv (nat_low (sx_B0 A) K)) (Tb0 D)"
			(step #t '(Lsyl anl anl) '(Lsyl anr anl) 'anr))
		(theorem F bwl_step1 ((A K J D class) (hj #"sx_isNat J") (hk #"sx_isNat K") (kz #"~ K = sx_Z") (kh #"~ sx_head K = sym_Z") (kp #"nat_pred K = J") (hd #"pNat D"))
			#"sx_isNat A /\ (pAdd (pMul (natv (nat_shr A J)) D) (natv (nat_low A J)) = natv A /\ paLT (natv (nat_low A J)) D) -> pAdd (pMul (natv (nat_shr (sx_B1 A) K)) (Tb0 D)) (natv (nat_low (sx_B1 A) K)) = natv (sx_B1 A) /\ paLT (natv (nat_low (sx_B1 A) K)) (Tb0 D)"
			(step #f 'anl #f 'anr))
		(theorem F bwl_zero ((K D class) (hk #"sx_isNat K") (kh #"~ sx_head K = sym_Z") (hd #"pNat D") (lt #"paLT mz D"))
			#"T. -> pAdd (pMul (natv (nat_shr sx_Z K)) D) (natv (nat_low sx_Z K)) = natv sx_Z /\ paLT (natv (nat_low sx_Z K)) D"
			(lets ((low (tr '(La1i (ax_mp (ax_mp hk sx_indSet) (ax_mp sx_isNat_Z abs_lowStep))) '(Lsyl ws_ifF (La1i kh)) '(Lsyl ws_ifT (La1i sx_headNode))))
					(lowV `(mEqTrd (Lsyl natvEq ,low) (La1i natv_Z))))
				`(iand
					,(tr `(sylc pAddEq (sylc pMulEq (mEqTrd (Lsyl natvEq (La1i (ax_mp hk sxa_shrZ))) (La1i natv_Z)) ,same) ,lowV)
						'(sylc pAddEq (Dmul01 (La1i hd)) (La1i mEqId)) '(Dadd02 (La1i pZeroNat)) (sym '(La1i natv_Z)))
					(mpbird (Lsyl word_ltCongL ,lowV) (La1i lt)))))

		# nat_dbl and nat_pred of a literal
		(define (nz n) (if (odd? n) 'sxb_b1nz 'sxb_b0nz))
		(define (dbl n) (if (= n 0) 'sxa_dblZ (let ((h (quotient n 2))) (if (odd? n) `(ax_mp ,(sxb-isnat h) sxa_dbl1) `(ax_mp ,(nz h) (ax_mp ,(sxb-isnat h) sxa_dbl0))))))
		(define (pred n)
			(let ((h (quotient n 2)))
				(if (odd? n) `(mEqTr (ax_mp ,(sxb-isnat h) sxa_pred1) ,(dbl h))
					`(mEqTr (ax_mp ,(nz h) (ax_mp ,(sxb-isnat h) sxa_pred0)) (ax_mp ,(pred h) sx_B1_eq)))))
		(define (both k x)
			(lets ((low `(natv (nat_low ,x ,(lit k)))) (d (num (expt 2 k))))
				`(wa (wceq (pAdd (pMul (natv (nat_shr ,x ,(lit k))) ,d) ,low) (natv ,x)) (paLT ,low ,d))))
		(generate F
			(λ (env mutation)
				(map
					(λ (k)
						(lets ((j (- k 1)) (ik (sxb-isnat k)) (d (nat (expt 2 j))) (kh `(mtbir (ax_mp sx_headNode Teqeq1) ,(sx-sym-ne (if (odd? k) 'B1 'B0) 'Z)))
								(facts (list (sxb-isnat j) ik (nz k) kh (pred k) d)) (old (λ (n) (if (= k 33) `(iand (Lsyl abs_lowP32 ,n) (Lsyl abs_lowLt32 ,n)) `(Lsyl ,(sym-of "bwl_low" j) ,n)))))
							(list 'local (list 'theorem (sym-of "bwl_low" k) '((reg X class ())) '() (list 'wi '(sx_isNat X) (both k 'X)))
								`(ax_mp tru ,(ind1 '(wtru) (both k '(cv w)) 'X
									`(bwl_zero ,ik ,kh (gd0 ,d) ,(lt 0 (expt 2 k)))
									`(Lsyl (bwl_step0 ,@facts) (iand (iand anllr anr) ,(old 'anllr)))
									`(Lsyl (bwl_step1 ,@facts) (iand anlr ,(old 'anlr))))))))
					'(33 34 35))))))
