# The pilot's types as predicates: least classes closed under their constructors (SX enc ind)
(define-library (SX enc types)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX enc ind) F) SX/enc/ind:))
	(export F)
	(begin
		(define F (unit "SX/enc/types"))
		(import-unit F SX/enc/ind:F)
		(theorem F sx_elSet ((A B class)) #"A e. B -> ws_isSet A"
			'(!! eximi x anl))
		# `Nat = (or 'Z ('B0 Nat) ('B1 Nat))`, no `('B0 'Z)`
		(def F sxr_Nat ((dummy i y a set)) class
			#"relationClass i y ((y = sx_Z \/ E. a (a es. i /\ (~ a = sx_Z /\ y = sx_B0 a))) \/ E. a (a es. i /\ y = sx_B1 a))")
		(theorem F sxr_NatAt ((i y set) (bound a set))
			#"iterEdge i y sxr_Nat <-> (y = sx_Z \/ E. a (a es. i /\ (~ a = sx_Z /\ y = sx_B0 a))) \/ E. a (a es. i /\ y = sx_B1 a)"
			'(!! relationAt p q @ exp @ oreqd
				(oreqd (Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)
					(!! exeqd a @ aneqd (Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl) (aneq2d (Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr))))
				(!! exeqd a @ aneqd (Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl) (Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr))))
		(def F sx_isNat ((X class)) wff #"sx_ind sxr_Nat X")
		(def F sxt_Nat ((dummy x set)) class #"{x | sx_isNat x}")
		(theorem F pub sx_isNat_Z () #"sx_isNat sx_Z"
			'(ax_mp sx_Z_set (ax_mp sx_Z_set
				(!! sx_indI0c y (La1i (!! iald i @ Lsyl (bi2i (!! sxr_NatAt a)) @ Lsyl orl @ Lsyl orl Lid))))))
		(theorem F pub sx_isNat_B0 ((X class)) #"sx_isNat X -> ~ X = sx_Z -> sx_isNat (sx_B0 X)"
			'(exp @ sxn_syl3
				(!! sx_indI1c x y
					(exp @ exp @ !! iald i @ exp @ Lsyl (bi2i (!! sxr_NatAt x)) @ Lsyl orl @ Lsyl orr @ Lsyl (!! iex x) @
						iand anr @ iand (mtbird (Lsyl Teqeq1 anllr) an3l) (mEqTrd anlr (Lsyl sx_B0_eq (Lsyl Teqcom anllr)))))
				anr anl (Lsyl sx_B0_set (Lsyl sx_indSet anl))))
		(theorem F pub sx_isNat_B1 ((X class)) #"sx_isNat X -> sx_isNat (sx_B1 X)"
			'(sxn_syl3
				(!! sx_indI1c x y
					(exp @ exp @ !! iald i @ exp @ Lsyl (bi2i (!! sxr_NatAt x)) @ Lsyl orr @ Lsyl (!! iex x) @
						iand anr (mEqTrd anlr (Lsyl sx_B1_eq (Lsyl Teqcom anllr)))))
				Lid Lid (Lsyl sx_B1_set sx_indSet)))
		(theorem F sxt_NatPAt ((P class) (t set) (bound w set)) #"t ec. {w | sx_isNat w /\ w ec. P} <-> sx_isNat t /\ t ec. P"
			'(!! mBeta w @ aneqd (Lsyl sx_indCong (bi2i mSetEq)) ws_elCong))
		(define nat-ind-step
			(lets ((xp '(Lsyl (bi1i (!! sxt_NatPAt w)) (sylc sx_hypAt (Lsyl anl anl) (Lsyl anl anr))))
					(case (λ (yeq isn yep) `(Lcom12 @ !! eex x @ Lcom12 @ exp @ iand (mpbird (Lsyl sx_indCong ,yeq) ,isn) (sylc sx_elEq ,yeq ,yep)))))
				`(exp @ Lsyl (bi2i (!! sxt_NatPAt w)) @ Lmpd (Lsyl (bi1i (!! sxr_NatAt x)) anr) @ eord
					(eord (exp @ iand (mpbird (Lsyl sx_indCong anr) (La1i sx_isNat_Z)) (sylc sx_elEq anr (La1i hz)))
						,(case '(Lsyl anrr anr) `(sylc sx_isNat_B0 (Lsyl anl ,xp) (Lsyl anrl anr))
							`(sxn_syl3 h0 (Lsyl anl ,xp) (Lsyl anr ,xp) (Lsyl anrl anr))))
					,(case '(Lsyl anr anr) `(Lsyl sx_isNat_B1 (Lsyl anl ,xp)) `(sylc h1 (Lsyl anl ,xp) (Lsyl anr ,xp))))))
		(theorem F pub sx_isNatInd
			((P X class) (bound x set) (hz #"sx_Z e. P") (h0 #"sx_isNat x -> x ec. P -> ~ x = sx_Z -> sx_B0 x e. P")
				(h1 #"sx_isNat x -> x ec. P -> sx_B1 x e. P"))
			#"sx_isNat X -> X e. P"
			`(Lsyl (!! eximi v @ iand anl @ Lsyl anr @ Lsyl (bi1i (!! sxt_NatPAt w)) anr) @ !! sx_indInd2 i y z ,nat-ind-step))
		# `(Option t) = (or ('Some t) 'None)`, `T` the class of values of `t`
		(def F sxr_Option ((T class) (dummy i y a set)) class #"relationClass i y (y = sx_None \/ E. a (a ec. T /\ y = sx_Some a))")
		(theorem F sxr_OptionAt ((T class) (i y set) (bound a set))
			#"iterEdge i y (sxr_Option T) <-> y = sx_None \/ E. a (a ec. T /\ y = sx_Some a)"
			'(!! relationAt p q @ exp @ oreqd (Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)
				(!! exeqd a @ aneq2d (Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr))))
		(def F sx_isOption ((T X class)) wff #"sx_ind (sxr_Option T) X")
		(theorem F pub sx_isOption_None ((T class)) #"sx_isOption T sx_None"
			'(ax_mp sx_None_set (ax_mp sx_None_set
				(!! sx_indI0c y (La1i (!! iald i @ Lsyl (bi2i (!! sxr_OptionAt a)) @ Lsyl orl Lid))))))
		(theorem F pub sx_isOption_Some ((T X class)) #"X e. T -> sx_isOption T (sx_Some X)"
			'(sylc
				(!! sx_indI0c y
					(exp @ !! iald i @ Lsyl (bi2i (!! sxr_OptionAt a)) @ Lsyl orr @ Lmpd (Lsyl (bi1i (!! df_clel a)) anl) @ !! eximd a @ exp @
						iand (Lsyl anr anr) (mEqTrd (Lsyl anr anl) (Lsyl sx_Some_eq (Lsyl Teqcom (Lsyl anl anr))))))
				Lid (Lsyl sx_Some_set sx_elSet)))
		# `(List t) = (or ('Cons t (List t)) 'Nil)`
		(def F sxr_List ((T class) (dummy i y a b set)) class
			#"relationClass i y (y = sx_Nil \/ E. a E. b (a ec. T /\ (b es. i /\ y = sx_Cons a b)))")
		(theorem F sxr_ListAt ((T class) (i y set) (bound a b set))
			#"iterEdge i y (sxr_List T) <-> y = sx_Nil \/ E. a E. b (a ec. T /\ (b es. i /\ y = sx_Cons a b))"
			'(!! relationAt p q @ exp @ oreqd (Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)
				(!! exeqd a @ !! exeqd b @ aneq2d @ aneqd (Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl)
					(Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr))))
		(def F sx_isList ((T X class)) wff #"sx_ind (sxr_List T) X")
		(theorem F pub sx_isList_Nil ((T class)) #"sx_isList T sx_Nil"
			'(ax_mp sx_Nil_set (ax_mp sx_Nil_set
				(!! sx_indI0c y (La1i (!! iald i @ Lsyl (bi2i (!! sxr_ListAt a b)) @ Lsyl orl Lid))))))
		(theorem F pub sx_isList_Cons ((T X L class)) #"X e. T -> sx_isList T L -> sx_isList T (sx_Cons X L)"
			'(exp @ sxn_syl3
				(!! sx_indI1c l y
					(exp @ exp @ !! iald i @ exp @ Lsyl (bi2i (!! sxr_ListAt a l)) @ Lsyl orr @ Lmpd (Lsyl (bi1i (!! df_clel a)) an3l) @ !! eximd a @ exp @
						Lsyl (!! iex l) @ iand (Lsyl anr anr) @ iand (Lsyl anr anl)
							(mEqTrd (Lsyl anlr anl)
								(sylc sx_Cons_eq (Lsyl Teqcom (Lsyl anl anr)) (Lsyl Teqcom (Lsyl anllr anl))))))
				anl anr (sylc sx_Cons_set (Lsyl sx_elSet anl) (Lsyl sx_indSet anr))))))
