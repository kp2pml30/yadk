# c-bk-hi and c-bk-lo against bk_hi and bk_lo, through the Nat homomorphisms
(define-library (bootstrap sx-compiler decode nat demo)
	(import (owl toplevel)
		(core file)
		(bootstrap sx lib context)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv sxb-pnat)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (bootstrap sx-compiler export bk emit) F) bootstrap/sx-compiler/export/bk/emit:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/decode/nat/demo"))
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(import-unit F bootstrap/sx-compiler/export/bk/emit:F)
		(define n8 `(La1i ,(sxb-isnat 8)))
		(define u8n `(La1i ,(sxb-pnat 8)))
		(define (lt8 p) `(bitrd (sylc sxa_ltV ,p ,n8) (Lsyl ordLtCongR ,(sxb-natv 8))))
		(theorem F pub sxa_hiV ((G class)) #"sx_isNat G -> natv (c_bk_hi G) = bk_hi (natv G)"
			`(casesd
				(exp ,(tr `(Lsyl natvEq (Lsyl ws_ifT (mpbird ,(lt8 'anl) anr))) '(La1i natv_Z) (sym '(Lsyl wr_iteT anr))))
				(exp ,(tr `(Lsyl natvEq (Lsyl ws_ifF (mtbird ,(lt8 'anl) anr))) (sxb-natv 1) (sym '(Lsyl wr_iteF anr))))))
		(theorem F pub sxa_hiLe ((G class)) #"pNat G -> ~ paLT G (pMul u8 (bk_hi G))"
			`(casesd
				(exp @ mtbird (Lsyl ordLtCongR ,(tr '(sylc pMulEq (La1i mEqId) (Lsyl wr_iteT anr)) `(Lsyl pMul0 ,u8n)))
					(Lsyl ordZeroLeast anl))
				(exp @ mtbird (Lsyl ordLtCongR ,(tr '(sylc pMulEq (La1i mEqId) (Lsyl wr_iteF anr))
						'(sylc pMulEq (La1i mEqId) (La1i (ax_mp Tb00 Tsuceq))) `(Dmul12 ,u8n)))
					anr)))
		(theorem F pub sxa_loV ((G class)) #"sx_isNat G -> natv (c_bk_lo G) = bk_lo (natv G)"
			(lets ((nhi '(Lsyl c_bk_hiTy Lid))
					(nM `(sylc nat_mulTy ,n8 ,nhi))
					(vM (tr `(sylc sxa_mulV ,n8 ,nhi) `(sylc pMulEq ,(sxb-natv 8) (Lsyl sxa_hiV Lid))))
					(nlt `(mtbird (Lsyl ordLtCongR ,vM) (Lsyl sxa_hiLe (Lsyl natvNat Lid)))))
				(sym `(Lsyl (!! sxb_bkLo l y) (iand (Lsyl natvNat (Lsyl c_bk_loTy Lid))
					,(tr `(sylc pAddEq ,(sym vM) (La1i mEqId)) (mp* 'sxa_subV 'Lid nM nlt)))))))))
