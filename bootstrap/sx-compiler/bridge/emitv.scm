# The emitters' Nat premises discharged by the Nat library (`sxa_addV`, `sxa_mulV`, `sxa_hiV`, `sxa_loV`); the
# octets of `c-wr-le64` stay premises until `sxa_wrLoV`, `sxa_wrHiV` land
(define-library (bootstrap sx-compiler bridge emitv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (bootstrap sx-compiler decode bytes) sxb-proj sxb-exps)
		(prefix (only (bootstrap sx-compiler bridge emit) F) bootstrap/sx-compiler/bridge/emit:)
		(prefix (only (bootstrap sx-compiler decode nat demo) F) bootstrap/sx-compiler/decode/nat/demo:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/emitv"))
		(import-unit F bootstrap/sx-compiler/bridge/emit:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/demo:F)
		(define refl '(La1i mEqId))
		# T applied to the proofs PS of its premises, in their context
		(define (app t ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,t) ps))
		# `natv (nat_add K (nat_add (nat_mul L A) B)) = pAdd (natv K) (pAdd (pMul (natv L) (natv A)) (natv B))`
		(define (lin kt kv l a b)
			(lets ((lt `(La1i ,(sxb-isnat l))) (mt `(sylc nat_mulTy ,lt ,a)))
				`(mEqTrd (sylc sxa_addV ,kt (sylc nat_addTy ,mt ,b))
					(sylc pAddEq ,kv (mEqTrd (sylc sxa_addV ,mt ,b)
						(sylc pAddEq (mEqTrd (sylc sxa_mulV ,lt ,a) (sylc pMulEq ,(sxb-natv l) ,refl)) ,refl))))))
		(theorem F pub sxc_rexV ((A B class)) #"sx_isNat A -> sx_isNat B -> natv (c_a64_rex A B) = a64_rex (natv A) (natv B)"
			`(exp ,(lin '(La1i c_x_rexWTy) '(La1i sxc_x_rexW) 4 'anl 'anr)))
		(theorem F pub sxc_modrmV ((A B class)) #"sx_isNat A -> sx_isNat B -> natv (c_a64_modrm A B) = a64_modrm (natv A) (natv B)"
			`(exp ,(lin `(La1i ,(sxb-isnat 192)) (sxb-natv 192) 8 'anl 'anr)))
		(theorem F pub sxc_digitV ((B H class)) #"sx_isNat B -> sx_isNat H -> natv (c_x_digit B H) = x_digit (natv B) (natv H)"
			(lets ((lt `(La1i ,(sxb-isnat 256))))
				`(exp @ mEqTrd (sylc sxa_addV anl (sylc nat_mulTy ,lt anr))
					(sylc pAddEq ,refl (mEqTrd (sylc sxa_mulV ,lt anr) (sylc pMulEq ,(sxb-natv 256) ,refl))))))
		(theorem F pub sxc_addrV ((I class)) #"sx_isNat I -> natv (c_x_addr I) = x_addr (natv I)"
			`(mEqTrd (sylc sxa_addV (La1i ,(sxb-isnat #x400000)) Lid) (sylc pAddEq ,(sxb-natv #x400000) ,refl)))
		(define (two-reg t)
			`(exp ,(app t (list 'anl 'anr '(Lsyl sxa_hiV anl) '(Lsyl sxa_hiV anr) '(Lsyl sxa_loV anl) '(Lsyl sxa_loV anr)
				'(sylc sxc_rexV (Lsyl c_bk_hiTy anl) (Lsyl c_bk_hiTy anr)) '(sylc sxc_modrmV (Lsyl c_bk_loTy anl) (Lsyl c_bk_loTy anr))))))
		(theorem F pub sxc_bk_eAdd ((S D class)) #"sx_isNat S -> sx_isNat D -> sxb_bytes (c_bk_eAdd S D) = bk_eAdd (natv S) (natv D)"
			(two-reg 'sxc_bk_eAddS))
		(theorem F pub sxc_bk_eSub ((S D class)) #"sx_isNat S -> sx_isNat D -> sxb_bytes (c_bk_eSub S D) = bk_eSub (natv S) (natv D)"
			(two-reg 'sxc_bk_eSubS))
		(theorem F pub sxc_bk_eMovR ((S D class)) #"sx_isNat S -> sx_isNat D -> sxb_bytes (c_bk_eMovR S D) = bk_eMovR (natv S) (natv D)"
			(two-reg 'sxc_bk_eMovRS))
		(define (octs from n k) (let loop ((j 0)) (if (= j k) '() (cons (sxb-proj (+ from j) n) (loop (+ j 1))))))
		(theorem F pub sxc_bk_eMovIW ((G X class))
			#"sx_isNat G -> sx_isNat X -> sxc_wrOct X -> sxc_wrOct (c_wr_hi X) -> sxc_wrOct (c_wr_hi (c_wr_hi X)) -> sxc_wrOct (c_wr_hi (c_wr_hi (c_wr_hi X))) -> sxc_wrOct (c_wr_hi (c_wr_hi (c_wr_hi (c_wr_hi X)))) -> sxc_wrOct (c_wr_hi (c_wr_hi (c_wr_hi (c_wr_hi (c_wr_hi X))))) -> sxc_wrOct (c_wr_hi (c_wr_hi (c_wr_hi (c_wr_hi (c_wr_hi (c_wr_hi X)))))) -> sxb_bytes (c_bk_eMovI G X) = bk_eMovI (natv G) (natv X)"
			(lets ((g (sxb-proj 1 9)))
				(sxb-exps 8 (app 'sxc_bk_eMovIS
					(append (list g (sxb-proj 2 9) `(Lsyl sxa_hiV ,g) `(Lsyl sxa_loV ,g)
							`(sylc sxc_rexV (La1i sx_isNat_Z) (Lsyl c_bk_hiTy ,g))
							`(sylc sxa_addV (La1i c_x_movRaxTy) (Lsyl c_bk_loTy ,g)))
						(octs 3 9 7))))))
		# the displacement octet `8 G + 4` of G, the K-th of N premises
		(define (disp k n)
			(lets ((g (sxb-proj k n)) (mt `(sylc nat_mulTy (La1i ,(sxb-isnat 8)) ,g)))
				(list `(sylc sxa_mulV (La1i ,(sxb-isnat 8)) ,g) `(sylc sxa_addV ,mt (La1i ,(sxb-isnat 4))))))
		(theorem F pub sxc_bk_eAbsW ((O G A class))
			#"sx_isNat O -> sx_isNat G -> sx_isNat A -> sxc_wrOct A -> sxc_wrOct (c_wr_hi A) -> sxc_wrOct (c_wr_hi (c_wr_hi A)) -> sxc_wrOct (c_wr_hi (c_wr_hi (c_wr_hi A))) -> sxb_bytes (c_bk_eAbs O G A) = bk_eAbs (natv O) (natv G) (natv A)"
			(sxb-exps 6 (app 'sxc_bk_eAbsS (append (list (sxb-proj 1 7) (sxb-proj 2 7) (sxb-proj 3 7)) (disp 2 7) (octs 4 7 4)))))
		(define (abs-at t)
			(sxb-exps 5 (app t (append (list (sxb-proj 1 6) (sxb-proj 2 6)) (disp 1 6) (octs 3 6 4)))))
		(theorem F pub sxc_bk_eLdW ((G A class))
			#"sx_isNat G -> sx_isNat A -> sxc_wrOct A -> sxc_wrOct (c_wr_hi A) -> sxc_wrOct (c_wr_hi (c_wr_hi A)) -> sxc_wrOct (c_wr_hi (c_wr_hi (c_wr_hi A))) -> sxb_bytes (c_bk_eLd G A) = bk_eLd (natv G) (natv A)"
			(abs-at 'sxc_bk_eLdS))
		(theorem F pub sxc_bk_eStW ((G A class))
			#"sx_isNat G -> sx_isNat A -> sxc_wrOct A -> sxc_wrOct (c_wr_hi A) -> sxc_wrOct (c_wr_hi (c_wr_hi A)) -> sxc_wrOct (c_wr_hi (c_wr_hi (c_wr_hi A))) -> sxb_bytes (c_bk_eSt G A) = bk_eSt (natv G) (natv A)"
			(abs-at 'sxc_bk_eStS))))
