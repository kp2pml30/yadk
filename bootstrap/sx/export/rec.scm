# What exported recursive functions and typing theorems stand on: base, the recursion (bootstrap sx rec sx), sizes
# (bootstrap sx rec size) and the encoding (bootstrap sx enc enc)
(define-library (bootstrap sx export rec)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx export base) F) bootstrap/sx/export/base:)
		(prefix (only (bootstrap sx rec sx) F) bootstrap/sx/rec/sx:)
		(prefix (only (bootstrap sx rec size) F) bootstrap/sx/rec/size:)
		(bootstrap sx lang sx)
		(only (bootstrap sx export export) sx-export))
	(export F sx-enc-types)
	(begin
		(define F (unit "bootstrap/sx/export/rec"))
		(import-unit F bootstrap/sx/export/base:F)
		(import-unit F bootstrap/sx/rec/sx:F)
		(import-unit F bootstrap/sx/rec/size:F)
		(theorem F pub sxx_ltTr ((A B C class)) #"pNat A /\ paLT A B -> pNat B /\ paLT B C -> pNat A /\ paLT A C"
			'(exp (iand (Lsyl anl anl) (Lmpd (Lsyl anr anr) (Lmpd (Lsyl anr anl) (Lsyl ordTrans (Lsyl anl anl)))))))
		# the values of Nat+
		(def F sxx_natP ((dummy x set)) class #"{x | sx_isNat x /\ ~ x = sx_Z}")
		(theorem F pub sxx_natPI ((X class)) #"sx_isNat X -> ~ X = sx_Z -> X e. sxx_natP"
			'(exp (sylc (!! sx_abI x v (aneqd sx_indCong (noteqd Teqeq1))) (Lsyl sx_indSet anl) Lid)))
		(theorem F pub sxx_natPE1 ((X class)) #"X e. sxx_natP -> sx_isNat X"
			'(Lsyl anl (!! sx_abE x v (aneqd sx_indCong (noteqd Teqeq1)))))
		(theorem F pub sxx_natPE2 ((X class)) #"X e. sxx_natP -> ~ X = sx_Z"
			'(Lsyl anr (!! sx_abE x v (aneqd sx_indCong (noteqd Teqeq1)))))
		# the argument of a Nat with a B0 or B1 head is a Nat
		(theorem F pub sxx_natArg0 ((X class) (bound a set)) #"sx_isNat X -> sx_head X = sym_B0 -> sx_isNat (sx_arg1 X)"
			(proof
				(cz #"(sx_isNat X /\ sx_head X = sym_B0) /\ X = sx_Z -> sx_isNat (sx_arg1 X)"
					(sylc absurd (La1i sym_Z_ne_B0) (mEqTrd (Lsyl Teqcom (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))) anlr)))
				(c0 #"(sx_isNat X /\ sx_head X = sym_B0) /\ (sx_isNat a /\ (~ a = sx_Z /\ X = sx_B0 a)) -> sx_isNat (sx_arg1 X)"
					(mpbird (Lsyl sx_indCong (mEqTrd (Lsyl rec_arg1Eq (Lsyl anr (Lsyl anr anr))) (La1i sx_arg1Node))) anrl))
				(c1 #"(sx_isNat X /\ sx_head X = sym_B0) /\ (sx_isNat a /\ X = sx_B1 a) -> sx_isNat (sx_arg1 X)"
					(sylc absurd (La1i (sxn_necom sym_B0_ne_B1)) (mEqTrd (Lsyl Teqcom (mEqTrd (Lsyl sx_headEq anrr) (La1i sx_headNode))) anlr)))
				(exp (Lmpd (Lsyl (!! sx_isNatCases a) anl) (eord (eord (exp cz) (!! opsElim a (exp c0))) (!! opsElim a (exp c1)))))))
		(theorem F pub sxx_natArg1 ((X class) (bound a set)) #"sx_isNat X -> sx_head X = sym_B1 -> sx_isNat (sx_arg1 X)"
			(proof
				(cz #"(sx_isNat X /\ sx_head X = sym_B1) /\ X = sx_Z -> sx_isNat (sx_arg1 X)"
					(sylc absurd (La1i sym_Z_ne_B1) (mEqTrd (Lsyl Teqcom (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))) anlr)))
				(c0 #"(sx_isNat X /\ sx_head X = sym_B1) /\ (sx_isNat a /\ (~ a = sx_Z /\ X = sx_B0 a)) -> sx_isNat (sx_arg1 X)"
					(sylc absurd (La1i sym_B0_ne_B1) (mEqTrd (Lsyl Teqcom (mEqTrd (Lsyl sx_headEq (Lsyl anr (Lsyl anr anr))) (La1i sx_headNode))) anlr)))
				(c1 #"(sx_isNat X /\ sx_head X = sym_B1) /\ (sx_isNat a /\ X = sx_B1 a) -> sx_isNat (sx_arg1 X)"
					(mpbird (Lsyl sx_indCong (mEqTrd (Lsyl rec_arg1Eq anrr) (La1i sx_arg1Node))) anrl))
				(exp (Lmpd (Lsyl (!! sx_isNatCases a) anl) (eord (eord (exp cz) (!! opsElim a (exp c0))) (!! opsElim a (exp c1)))))))
		# the induction hypothesis at a call t of x
		(theorem F pub sxx_ihAt ((bound z w set) (G (wff z)) (L P t class) (x set)
				(h1 #"G -> A. z (iterEdge z x L -> z ec. P)") (h2 #"G -> w = t -> iterEdge w x L") (h3 #"G -> ws_isSet t"))
			#"G -> t e. P"
			'(Lmpd h3 (!! eximd w (exp (iand anr
				(Lmpd (sylc h2 anl anr) (Lsyl (! get z w _ _ (bi1d (imeqd edgeL ws_elCong))) (Lsyl h1 anl))))))))
		# every value of T is sized
		(def F sxx_allSized ((T class) (dummy x set)) wff #"A. x (x ec. T -> sx_sized x)")
		(theorem F pub sxx_inT ((a set) (T class) (bound x set)) #"sxx_allSized T -> a ec. T -> sx_sized a"
			'(!! get x @ exp @ exp @ mpbid (Lsyl sx_sizedEq (Lsyl (bi2i mSetEq) (Lsyl anl anl))) (Lmpd (sylc ax_8b (Lsyl eqcom (Lsyl anl anl)) anr) (Lsyl anr anl))))
		# the encoding's types: what an export makes for them (Mono, Inv, Sized, ..) is made here once
		(define-sx sx-enc-types ()
			(define-type Bool (or 'True 'False))
			(define-type Nat (or 'Z ('B0 Nat) ('B1 Nat)))
			(define-type (Option t) (or ('Some t) 'None))
			(define-type (List t) (or ('Cons t (List t)) 'Nil)))
		(generate F (sx-export sx-enc-types))))
