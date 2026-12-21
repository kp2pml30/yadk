# Transpiled once from R2.3.4/yair/irAny.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any irAny)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair any irCat) F) model/yair/any/irCat:)
		(prefix (only (model yair any irWalk) F) model/yair/any/irWalk:)
		(only (model yair any irCat) psS))
	(export F)
	(begin
		(define F (unit "model/yair/any/irAny"))
		(import-unit F model/yair/any/irCat:F)
		(import-unit F model/yair/any/irWalk:F)
		(theorem F ia_valEx ((bound t set) (V P T class) (r x set))
			#"ir_isSet T /\ r = T -> (ir_val V P r x <-> E. t (t = T /\ ir_val V P t x))"
			'(bicomd @ ir_catExd anl (exp @ Lsyl anl anr) @ bitrd (Lsyl bian1 anr) @ sylc ir_valCong
				(Lsyl (bi1i mSetEq) @ sylc ir_eqtr anr (Lsyl ir_eqcom anlr)) (La1i eqid)))
		# Run-time result typing of `cast`: the payload has the type operand
		(theorem F pub ir_gateCast ((bound t set) (V P T class) (f x set))
			#"ir_isSet T -> f = ir_fCast T -> (ir_gate V P f x <-> (ir_opq T -> E. t (t = T /\ ir_val V P t x)))"
			`(exp @ !! ir_catGateC aux1 aux2 (La1i ,(psS (psS 'ir_catS4 'ir_czIsSet) 'ir_czIsSet)) anl (imp ir_tyCast)
				(Lsyl ia_valEx @ iand (Lsyl anl anl) anr)))
		(theorem F ia_valK ((bound s b set) (V P class) (t y set))
			#"A. s (t = ir_tCode s -> E. b ir_block y s b e. P) <-> A. s (t = ir_tCode s -> ir_val V P t y)"
			'(bicom @ aleqi @ ax_mp (ax_mp ir_setIsSet ir_valCode) imeq2a))
		(theorem F ia_opqVal ((bound s set) (V P class) (t y set))
			#"ir_opq t -> (ir_val V P t y <-> A. s (t = ir_tCode s -> ir_val V P t y))"
			'(ibid (La1i @ iald ax_1) @ eori
				(eori (Lcom12 @ syl6 (bi1i exbi) exim) (a1d @ !! eex aux2 @ ax_mp ir_setIsSet ir_valMem))
				(a1d @ eex @ !! eex aux1 @ ax_mp ir_setIsSet @ ax_mp ir_setIsSet ir_valTable)))
		(theorem F ia_anyV ((bound e w set) (V P class) (x set))
			#"ir_anyVal P x <-> E. e E. w (x = ir_pair e w /\ ir_opq e /\ ir_val V P e w)"
			'(exeqi @ exeqi @ aneq2a @ Lsyl (syl5bb (!! ia_valK aux2 aux1) (bicomd ia_opqVal)) anr))
		(theorem F ia_anyE ((bound e w set) (V P class) (t x y set))
			#"x = ir_pair t y -> (E. e E. w (x = ir_pair e w /\ ir_opq e /\ ir_val V P e w) <-> ir_opq t /\ ir_val V P t y)"
			'(ibid
				(Lcom12 @ eex @ eex @ exp @ iand
					(mpbid
						(Lsyl ir_opqCong @ Lsyl (bi2i mSetEq) @ Lsyl anl @ Lsyl ir_pairInj @ sylc ir_eqtr
							(Lsyl ir_eqcom @ Lsyl anll anl) anr) (Lsyl anlr anl))
					(mpbid
						(sylc ir_valCong
							(Lsyl anl @ Lsyl ir_pairInj @ sylc ir_eqtr (Lsyl ir_eqcom @ Lsyl anll anl) anr)
							(Lsyl anr @ Lsyl ir_pairInj @ sylc ir_eqtr (Lsyl ir_eqcom @ Lsyl anll anl) anr))
						(Lsyl anr anl)))
				(exp @ put @ exp @ put @ exp @ iand
					(iand
						(sylc ir_eqtr (Lsyl anl anrr)
							(sylc ir_pairEq (Lsyl (bi2i mSetEq) @ Lsyl eqcom anrl) (Lsyl (bi2i mSetEq) @ Lsyl eqcom anl)))
						(mpbird (Lsyl ir_opqCong @ Lsyl (bi2i mSetEq) anrl) (Lsyl anl @ Lsyl anr anrr)))
					(mpbird (sylc ir_valCong anrl anl) (Lsyl anr @ Lsyl anr anrr)))))
		(theorem F pub ir_valAnyPair ((V P class) (t x y set))
			#"x = ir_pair t y -> (ir_anyVal P x <-> ir_opq t /\ ir_val V P t y)"
			'(bitrd (La1i (!! ia_anyV aux1 aux2)) ia_anyE))
		(theorem F ia_isR ((bound b set) (V T class) (f q a w x set))
			#"ir_isSet T /\ f = ir_fIs T /\ q = ir_l2 a w -> (ir_opR V f q x <-> E. b a = ir_pair T b /\ wNum V c1 c1 x \/ ~ E. b a = ir_pair T b /\ wNum V c1 cz x)"
			'(Lsyl anr @ imp @ imp ir_semIs))
		(theorem F pub ir_isOne ((bound x b set) (V T class) (f q a w set) (hb #"wLawBool V"))
			#"ir_isSet T -> f = ir_fIs T -> q = ir_l2 a w -> ir_opR V f q x -> (wNum V c1 c1 x <-> E. b a = ir_pair T b)"
			'(exp @ exp @ syl6
				(eori (ibida (Lsyl anl anl) (Lsyl anr anl))
					(ibida (sylc absurd (La1i @ eal hb) (iand anr (Lsyl anr anl)))
						(sylc absurd (Lsyl anl anl) anr))) (bi1d ia_isR)))
		(theorem F pub ir_isWord
			((bound x set) (V T class) (f q a w set) (h1 #"wLawNum V c1 c1") (h0 #"wLawNum V c1 cz"))
			#"ir_isSet T -> f = ir_fIs T -> q = ir_l2 a w -> ir_opR V f q x -> wW V c1 x"
			'(exp @ exp @ syl6 (eori (Lsyl (eal @ anr h1) anr) (Lsyl (eal @ anr h0) anr)) (bi1d (!! ia_isR aux1))))
		(theorem F pub ir_isTotal
			((bound x set) (V T class) (f q a w set) (h1 #"wLawNum V c1 c1") (h0 #"wLawNum V c1 cz"))
			#"ir_isSet T -> f = ir_fIs T -> q = ir_l2 a w -> E. x ir_opR V f q x"
			'(exp @ exp @ mpbird (exeqd (!! ia_isR aux1)) @ La1i @ cases (mpi (anl h1) @ eximd @ exp @ orld Lid)
				(mpi (anl h0) @ eximd @ exp @ orrd Lid)))
		# Checked cast: where `is T` gave 1, the guard of `cast T` on the same `any` holds
		(theorem F pub ir_isCast ((bound x set) (V T class) (f g q r a w u set) (hb #"wLawBool V"))
			#"ir_isSet T -> f = ir_fIs T -> q = ir_l2 a w -> ir_opR V f q x -> wNum V c1 c1 x -> g = ir_fCast T -> r = ir_l2 a u -> ir_opG V g r"
			'(exp @ exp @ exp @ exp @ exp @ exp @ mpbird
				(Lsyl (Lsyl anl @ imp @ imp (! ir_semCast _ _ _ _ _ _ _ aux1)) (iand (iand an6l anlr) anr))
				(mpbid (Lsyl (imp @ imp @ imp @ !! ir_isOne _ aux2 hb) an3l) anllr)))
		(theorem F ia_pairR ((T class) (a v x set))
			#"ir_isSet T -> a = ir_pair T v -> (a = ir_pair T x <-> x =s v)"
			'(exp @ ibid
				(exp @ Lsyl (bi1i mSetEq) @ Lsyl anr @ Lmpd (sylc ir_eqtr (Lsyl ir_eqcom anr) anlr) @ Lmpd
					(La1i ir_setIsSet) @ Lmpd anll @ Lmpd (La1i ir_setIsSet) @ Lmpd anll @ La1i ir_pairInjC)
				(exp @ sylc ir_eqtr anlr (sylc ir_pairEq (La1i mEqId) (Lsyl (bi2i mSetEq) @ Lsyl eqcom anr)))))
		# `cast T (to-any v) = v` for an opaque `T`, and the cast guard holds
		(theorem F pub ir_castToAny ((V T class) (f g q r v w a u x set))
			#"ir_isSet T -> ir_opq T -> f = ir_fToAny T -> q = ir_l2 v w -> ir_opR V f q a -> g = ir_fCast T -> r = ir_l2 a u -> ir_opG V g r /\ (ir_opR V g r x <-> x =s v)"
			'(exp @ exp @ exp @ exp @ exp @ exp @ iand
				(mpbird (Lsyl anl @ Lsyl (imp @ imp (! ir_semCast _ _ _ _ _ _ _ aux1)) (iand (iand an6l anlr) anr)) @ Lsyl
					(!! put aux2 @ exp @ sylc ir_eqtr anr
						(sylc ir_pairEq (La1i mEqId) (Lsyl (bi2i mSetEq) @ Lsyl eqcom anl)))
					(mpbid
						(Lsyl anr @ Lsyl (imp @ imp @ imp ir_semToAnyOpq)
							(iand (iand (iand an6l an5lr) an4lr) an3lr)) anllr))
				(bitrd (Lsyl anr @ Lsyl (imp @ imp (!! ir_semCast aux3)) (iand (iand an6l anlr) anr))
					(sylc ia_pairR an6l
						(mpbid
							(Lsyl anr @ Lsyl (imp @ imp @ imp ir_semToAnyOpq) (iand (iand (iand an6l an5lr) an4lr) an3lr))
							anllr)))))
		(theorem F ia_tagEq ((bound b set) (T U class) (a v set))
			#"ir_isSet T -> ir_isSet U -> a = ir_pair U v -> (E. b a = ir_pair T b <-> T = U)"
			'(exp @ exp @ ibid
				(Lcom12 @ eex @ Lcom12 @ exp @ Lsyl ir_eqcom @ Lsyl anl @ Lmpd
					(sylc ir_eqtr (Lsyl ir_eqcom anlr) anr) @ Lmpd (La1i ir_setIsSet) @ Lmpd
					(Lsyl anl anll) @ Lmpd (La1i ir_setIsSet) @ Lmpd (Lsyl anr anll) @ La1i ir_pairInjC)
				(exp @ put @ exp @ sylc ir_eqtr (Lsyl anlr anr)
					(sylc ir_pairEq (Lsyl ir_eqcom @ Lsyl anr anr) (Lsyl (bi2i mSetEq) @ Lsyl eqcom anl)))))
		# `is T (to-any v)` is 1 iff `T` is the opaque type `v` was given to `to-any` with
		(theorem F pub ir_isToAny ((bound x set) (V T U class) (f g q r v w a u set) (hb #"wLawBool V"))
			#"ir_isSet T -> ir_isSet U -> ir_opq U -> f = ir_fToAny U -> q = ir_l2 v w -> ir_opR V f q a -> g = ir_fIs T -> r = ir_l2 a u -> ir_opR V g r x -> (wNum V c1 c1 x <-> T = U)"
			'(exp @ exp @ exp @ exp @ exp @ exp @ exp @ exp @ bitrd
				(Lsyl (imp @ imp @ imp @ !! ir_isOne _ aux1 hb)
					(iand (iand (iand (Lsyl anl (anwl an6l)) anllr) anlr) anr))
				(Lsyl (imp @ imp ia_tagEq)
					(iand (iand (Lsyl anl (anwl an6l)) (Lsyl anr (anwl an6l)))
						(mpbid
							(Lsyl anr @ Lsyl (imp @ imp @ imp ir_semToAnyOpq) (iand (iand (iand (Lsyl anr (anwl an6l)) an6lr) an5lr) an4lr))
							an3lr)))))
		# A cast of an `any` value passes its result gate
		(theorem F pub ir_castTyped ((V P T class) (f q a w x set))
			#"ir_isSet T -> f = ir_fCast T -> q = ir_l2 a w -> ir_anyVal P a -> ir_opR V f q x -> ir_gate V P f x"
			'(exp @ exp @ exp @ exp @ mpbird (sylc ir_gateCast an4l an3lr) @ a1d @ Lmpd an4l @ !! eximd aux1 @ exp
				@ iand anr @ Lsyl anr @ mpbid
				(Lsyl ir_valAnyPair @ sylc ir_eqtr
					(Lsyl
						(mpbid (Lsyl anr @ Lsyl (imp @ imp (!! ir_semCast aux2)) (iand (iand an4l an3lr) anllr)) anr)
						anl) (sylc ir_pairEq (Lsyl ir_eqcom anr) (La1i mEqId))) (Lsyl anlr anl)))
		(theorem F ia_toAnyH ((bound t set) (V P T class) (a v set))
			#"a = ir_pair T v -> E. t (t = T /\ ir_val V P t v) -> ir_opq T -> ir_anyVal P a"
			'(Lcom12 @ eex @ Lcom12 @ exp @ exp @ mpbird
				(Lsyl ir_valAnyPair @ sylc ir_eqtr anll
					(sylc ir_pairEq (Lsyl ir_eqcom @ Lsyl anl anlr) (La1i mEqId)))
				(iand (mpbird (Lsyl ir_opqCong @ Lsyl anl anlr) anr) (Lsyl anr anlr))))
		(theorem F ia_anyCong ((P class) (x x2 set)) #"x =s x2 -> (ir_anyVal P x <-> ir_anyVal P x2)"
			(with-dummies (aux1 aux2 aux3 aux4) '(exeqd @ exeqd @ aneq1d @ aneq1d @ Lsyl ir_eqeq1 (bi2i mSetEq))))
		(theorem F ia_toAnyA ((bound t set) (V P T class) (a v set))
			#"ir_wrap T v a -> E. t (t = T /\ ir_val V P t v) -> T = ir_tAny -> ir_anyVal P a"
			'(Lcom12 @ eex @ Lcom12 @ exp @ exp @ mpbird
				(Lsyl ia_anyCong @ Lsyl (bi1i mSetEq) @ mpbid (Lsyl ir_wrapAny anr) anll)
				(mpbid (Lsyl ir_valAny @ sylc ir_eqtr (Lsyl anl anlr) anr) (Lsyl anr anlr))))
		# `to-any` of a value of its type operand passes its result gate
		(theorem F pub ir_toAnyTyped ((bound t set) (V P T class) (f q v w a set))
			#"ir_isSet T -> f = ir_fToAny T -> q = ir_l2 v w -> E. t (t = T /\ ir_val V P t v) -> ir_opR V f q a -> ir_gate V P f a"
			'(exp @ exp @ exp @ exp @ mpbird (sylc ir_gateToAny an4l an3lr) @ eord
				(exp @ Lmpd anr @ sylc ia_toAnyH
					(mpbid
						(Lsyl anr @ Lsyl (imp @ imp @ imp ir_semToAnyOpq)
							(iand (iand (iand (Lsyl an4l anl) anr) (Lsyl an3lr anl)) (Lsyl anllr anl)))
						(Lsyl anr anl)) (Lsyl anlr anl))
				(sylc ia_toAnyA
					(mpbid (Lsyl anr @ Lsyl (imp @ imp ir_semToAny) (iand (iand an4l an3lr) anllr)) anr) anlr)))
		# `to-any` of an `any` value is that value, so it stays a valid `any`
		(theorem F pub ir_toAnyAny ((V P class) (f q a w x set))
			#"f = ir_fToAny ir_tAny -> q = ir_l2 a w -> ir_anyVal P a -> ir_opG V f q /\ (ir_opR V f q x <-> x =s a) /\ (ir_opR V f q x -> ir_anyVal P x)"
			'(exp @ exp @ iand (Lsyl (imp ir_semToAnyAny) anl) @ exp @ mpbird
				(Lsyl ia_anyCong @ mpbid (Lsyl anr @ Lsyl (Lsyl (imp ir_semToAnyAny) anl) anl) anr)
				(Lsyl anr anl)))))
