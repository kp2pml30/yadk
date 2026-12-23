# What the checks of the lowering say about a ref_new
(define-library (backend object proof newfits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(prefix (only (backend object proof rel) F) backend/object/proof/rel:)
		(prefix (only (backend object proof sizes) F) backend/object/proof/sizes:)
		(prefix (only (backend object proof targets) F) backend/object/proof/targets:)
		(prefix (only (backend amd64-bootstrap proof valshift) F) backend/amd64-bootstrap/proof/valshift:)
		(prefix (only (bootstrap sx-compiler decode nat shift) F) bootstrap/sx-compiler/decode/nat/shift:)
		(prefix (only (bootstrap sx-compiler decode nat pow) F) bootstrap/sx-compiler/decode/nat/pow:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/newfits"))
		(import-unit F backend/object/proof/rel:F)
		(import-unit F backend/object/proof/sizes:F)
		(import-unit F backend/object/proof/targets:F)
		(import-unit F backend/amd64-bootstrap/proof/valshift:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/shift:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/pow:F)
		(define V 'xSetS)
		(define str string-append)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define n-4093 "(natv (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z)))))))))))))")

		(theorem F pub obl_andTrue ((X Y class)) #"sx_isBool X /\ bool_and X Y = sx_True -> X = sx_True /\ Y = sx_True"
			`(Lmpd (Lsyl obl_ifThen anr) (exp (iand
				(Lmpd (Lsyl sx_isBoolInv anll) (eord (exp anr)
					(exp (sylc absurd (La1i (mt Teqcom sym_True_ne_False)) (mEqTrd (opsSym (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))) (Lsyl anrl anl))))))
				anrr))))

		# --The names
		(generate F (λ (env mutation) (list (equation env '(obq_belowCons (X R) ((sx_isList (sxt_Nat) (sx_Cons X R))) (ol_below (sx_Cons X R)))))))
		(theorem F obl_ltNe ((A K class)) #"pNat A /\ paLT A K -> ~ A = K"
			'(mtd (Lsyl ordIrrefl anl) (exp (mpbird (Lsyl ordLtCongR anr) anlr))))
		(theorem F pub obl_belowStep ((X L class)) (str "(sx_isNat X /\\ sx_isList sxt_Nat L) /\\ ol_below (sx_Cons X L) = sx_True -> ~ natv X = " n-4093 " /\\ ol_below L = sx_True")
			`(Lmpd (Lsyl obl_ifThen (mEqTrd (opsSym (Lsyl obq_belowCons (Lsyl (sylc sx_isList_Cons (Lsyl sx_isNat_el anl) anr) anl))) anr)) (exp (iand
				(Lsyl obl_ltNe (iand (Lsyl natvNat ,(pth 'anl 'anl 'anl)) (mpbid (sylc sxa_ltV ,(pth 'anl 'anl 'anl) (La1i ,(sxb-isnat 4093))) anrl)))
				anrr))))
		(theorem F congr_ol_below ((A1 B1 class)) #"A1 = B1 -> ol_below A1 = ol_below B1" 'ol_belowEq)
		(def F local obl_belowOk ((X class)) wff (str "ol_below X = sx_True -> obl_avoid (sxd_nats X) " n-4093))
		(define F (congr-lemmas F '((obl_belowOk 1 #t))))
		(theorem F obl_belowNil () #"obl_belowOk sx_Nil"
			(named '(La1i (ax_mp tru (!! iald i1 (!! iald x1 (exp (Lsyl xNone (iand (La1i sxd_natsNil) anr)))))))))
		(theorem F obl_belowCons ((a l set)) #"(sx_isNat a /\ sx_isList sxt_Nat l) /\ obl_belowOk l -> obl_belowOk (sx_Cons a l)"
			(let ((step '(Lsyl obl_belowStep (iand anll anr))))
				(named `(exp (!! iald i1 (!! iald x1 (exp (Lmpd
					(Lsyl (bi1i (!! sxd_consAt j1)) (mpbid (Lsyl obl_elR (Lsyl (sylc sxd_natsCons anl anr) ,(pth 'anl 'anl 'anl))) anr))
					(eord
						(exp (mpbird (noteqd (Lsyl Teqeq1 anrr)) (Lsyl (Lsyl anl ,step) anll)))
						(!! opsElim j1 (exp (sylc (!! obl_avoidAt j1 x1) (Lsyl (Lmpd (Lsyl anr ,step) anlr) anll) anrr))))))))))))
		(theorem F pub obl_belowAvoid ((X class)) (str "sx_isList sxt_Nat X /\\ ol_below X = sx_True -> obl_avoid (sxd_nats X) " n-4093)
			'(imp (Lsyl (!! sx_abE w v congr_obl_belowOk) (!! sx_isListInd x l
				(ax_mp obl_belowNil (ax_mp sx_Nil_set (!! sx_abI w v congr_obl_belowOk)))
				(exp (exp (sylc (!! sx_abI w v congr_obl_belowOk) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
					(Lsyl obl_belowCons (iand (iand (Lsyl sx_isNat_elE (Lsyl sx_elOf anll)) anlr) (Lsyl (!! sx_abE w v congr_obl_belowOk) (Lsyl sx_elOf anr)))))))))))

		# --The counts
		(theorem F pub obl_sizedOf ((I J class))
			#"(sx_isNat I /\ sx_isNat J) /\ ol_sized I J = sx_True -> (paLT (natv I) u100000000 /\ paLT (natv J) u100000000) /\ ~ (natv I = mz /\ natv J = mz)"
			(let* ((two (expt 2 32)) (i-ty 'anll) (j-ty 'anlr)
					(lt (λ (ty) `(sylc nat_ltTy ,ty (La1i ,(sxb-isnat two))))) (below (λ (ty p) `(mpbid (Lsyl ordLtCongR ,(sxb-natv two)) (mpbid (sylc sxa_ltV ,ty (La1i ,(sxb-isnat two))) ,p))))
					(all `(Lsyl obl_andTrue (iand (sylc bool_andTy ,(lt i-ty) ,(lt j-ty)) anr))) (lts `(Lsyl obl_andTrue (iand ,(lt i-ty) (Lsyl anl ,all)))))
				`(iand (iand ,(below i-ty (fst lts)) ,(below j-ty (snd lts)))
					(mtd (La1i obq_neFT) (exp (mEqTrd (opsSym (mEqTrd
						(Lsyl ws_ifT ,(mps 'obl_headZero '(Lsyl anll anl) 'anrl)) (Lsyl ws_ifT ,(mps 'obl_headZero '(Lsyl anlr anl) 'anrr))))
						(Lsyl (Lsyl anr ,all) anl)))))))
		(define (nat n) `(La1i ,(bkM-nat n)))
		(define (isnat n) `(La1i ,(sxb-isnat n)))
		# natv (nat_pow2 K + 1) from that of K, by INC, that `nat_inc K` is the literal
		(define (twice k inc p) `(mEqTrd (Lsyl natvEq (Lsyl nat_pow2Eq (opsSym ,inc))) (mEqTrd (Lsyl sxa_p2S ,(isnat k)) (Lsyl Tb0eq ,p))))
		(theorem F obl_pow2of3 () #"T. -> natv (nat_pow2 (sx_B1 (sx_B1 sx_Z))) = u8"
			(let ((inc1 '(mEqTrd (La1i (ax_mp sx_isNat_Z sxa_inc1)) (Lsyl sx_B0_eq (La1i sxa_incZ)))))
				(twice 2 `(La1i (ax_mp sxb_b1nz (ax_mp ,(sxb-isnat 1) sxa_inc0))) (twice 1 inc1 (twice 0 '(La1i sxa_incZ) '(La1i sxa_p2Z))))))
		(theorem F obl_quoText ((J Y U Q E class))
			#"(sx_isNat J /\ Y = natv J) /\ (pAdd Y (Tb1 (Tb1 (Tb1 u1))) = U /\ ((pNat Q /\ (pNat E /\ paLT E u8)) /\ pAdd (pMul u8 Q) E = U)) -> Q = natv (nat_shr (nat_add J (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z))))) (sx_B1 (sx_B1 sx_Z)))"
			(let* ((sum-ty `(sylc nat_addTy anll ,(isnat 15))) (q-nat (pth 'anrr 'anl 'anl))
					(u-is `(mEqTrd (sylc sxa_addV anll ,(isnat 15)) (mEqTrd (sylc pAddEq (opsSym anlr) ,(sxb-natv 15)) anrl))))
				(mps '(!! abp_divUniq r1 s1) (nat 8) q-nat `(Lsyl natvNat (sylc nat_shrTy ,sum-ty ,(isnat 3)))
					(mps '(!! abp_divI r1) (pth 'anrr 'anl 'anr 'anl) (pth 'anrr 'anl 'anr 'anr) `(mEqTrd (Lsyl Taddeq1 (Dmulcom ,q-nat ,(nat 8))) (Lsyl anr anrr)))
					`(mpbid ,(mps 'sxa_divEq u-is '(La1i (ax_mp tru obl_pow2of3)) same) (sylc sxa_shrV ,sum-ty ,(isnat 3))))))
		(theorem F obl_eightsOf ((X Q N G class)) #"(pNat X /\ pNat Q) /\ (pAdd X Q = N /\ pMul u8 N = G) -> G = Tb0 (Tb0 (Tb0 (pAdd X Q)))"
			(proof (by lia :cert ((0 -8) (1 -1)))))
		(theorem F obl_plusOne ((X class)) #"pNat X -> pAdd X u1 = ms X" (proof (by lia)))
		(theorem F obl_eightsText ((X C class)) #"sx_isNat C /\ X = natv C -> Tb0 (Tb0 (Tb0 X)) = natv (ol_8 C)"
			(let* ((d1 '(Lsyl nat_dblTy anl)) (d2 `(Lsyl nat_dblTy ,d1)))
				`(opsSym (mEqTrd (Lsyl sxa_dblV ,d2) (Lsyl Tb0eq (mEqTrd (Lsyl sxa_dblV ,d1) (Lsyl Tb0eq (mEqTrd (Lsyl sxa_dblV anl) (Lsyl Tb0eq (opsSym anr))))))))))
		(theorem F pub obl_sizesText ((I J P X Y U Q E N G W K H V class))
			#"(sx_isNat I /\ sx_isNat J) /\ (X = natv I /\ Y = natv J) -> obl_sizes P X Y U Q E N G W K H V -> G = natv (ol_8 (nat_add I (nat_shr (nat_add J (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z))))) (sx_B1 (sx_B1 sx_Z))))) /\ H = natv (ol_8 (nat_inc I))"
			(let* ((i-ty (pth 'anll 'anl)) (j-ty (pth 'anll 'anr)) (x-is (pth 'anlr 'anl)) (size (pth 'anr 'anl)) (quo (pth size 'anl 'anr)) (sum (pth size 'anr)) (front (pth 'anr 'anr 'anl))
					(x-nat `(mpbird (Lsyl bNatCong ,x-is) (Lsyl natvNat ,i-ty))) (q-nat (pth quo 'anr 'anr 'anl))
					(q-is `(Lsyl obl_quoText (iand (iand ,j-ty ,(pth 'anlr 'anr)) (iand ,(pth size 'anl 'anl 'anl) (iand (iand ,q-nat ,(pth quo 'anl 'anl)) ,(pth quo 'anl 'anr))))))
					(shr-ty `(sylc nat_shrTy (sylc nat_addTy ,j-ty ,(isnat 15)) ,(isnat 3))))
				`(exp (iand
					(mEqTrd (Lsyl obl_eightsOf (iand (iand ,x-nat ,q-nat) (iand ,(pth sum 'anl 'anl) ,(pth sum 'anr 'anl))))
						(Lsyl obl_eightsText (iand (sylc nat_addTy ,i-ty ,shr-ty) (mEqTrd (sylc pAddEq ,x-is ,q-is) (opsSym (sylc sxa_addV ,i-ty ,shr-ty))))))
					(mEqTrd (Lsyl obl_eightsOf (iand (iand ,x-nat ,(nat 1)) (iand ,(pth front 'anl 'anl) ,(pth front 'anr 'anl))))
						(Lsyl obl_eightsText (iand (Lsyl nat_incTy ,i-ty) (mEqTrd (Lsyl obl_plusOne ,x-nat) (mEqTrd (Lsyl Tsuceq ,x-is) (opsSym (Lsyl sxa_incV ,i-ty)))))))))))
		))
