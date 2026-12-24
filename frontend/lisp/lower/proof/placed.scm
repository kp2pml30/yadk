# Where the program has the blocks of the dialect and the constants
(define-library (frontend lisp lower proof placed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push letters) mp*)
		(prefix (only (frontend lisp lower proof saved) F) frontend/lisp/lower/proof/saved:)
		(prefix (only (frontend lisp lower proof from) F) frontend/lisp/lower/proof/from:)
		(prefix (only (frontend lisp push dec) F) frontend/lisp/push/dec:)
		(prefix (only (frontend lisp lower export lower) F) frontend/lisp/lower/export/lower:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/placed"))
		(import-unit F frontend/lisp/lower/proof/saved:F)
		(import-unit F frontend/lisp/lower/proof/from:F)
		(import-unit F frontend/lisp/push/dec:F)
		(import-unit F frontend/lisp/lower/export/lower:F)
		(define block #"E. e ((lz_hasBody W (natv b) -> pr (lz_ofBody (natv b)) (natv q) e. C) /\ lz_frameCode P C W (natv b) (natv q) e)")
		(def F lz_placed ((P C W R class) (dummy b q e set)) wff (str "A. b A. q (sx_isNat b /\\ s_lz_place b R = sx_Some q -> " block ")"))
		(define slot #"yb_bits u40 (natv i) /\ pr (natv i) (lpd_const v) e. L")
		(def F lz_given ((L D class) (dummy v i set)) wff (str "A. v A. i (sx_isLConst v /\\ s_lz_index v D sx_Z = sx_Some i -> " slot ")"))

		(def F local lziBlock ((P C W B Q class) (dummy e set)) wff
			#"E. e ((lz_hasBody W (natv B) -> pr (lz_ofBody (natv B)) (natv Q) e. C) /\ lz_frameCode P C W (natv B) (natv Q) e)")
		(theorem F lziPlacedE ((P C W R class) (bound b q set)) #"lz_placed P C W R -> A. b A. q (sx_isNat b /\ s_lz_place b R = sx_Some q -> lziBlock P C W b q)" 'Lid)
		(theorem F lziPlacedC ((P C W R B Q B2 Q2 class)) (flat #"B = B2 /\ Q = Q2 -> ((sx_isNat B /\ s_lz_place B R = sx_Some Q -> lziBlock P C W B Q) <->
			(sx_isNat B2 /\ s_lz_place B2 R = sx_Some Q2 -> lziBlock P C W B2 Q2))") (proof (by congr)))
		(theorem F lziGivenC ((L D V I V2 I2 class)) (flat #"V = V2 /\ I = I2 -> ((sx_isLConst V /\ s_lz_index V D sx_Z = sx_Some I -> yb_bits u40 (natv I) /\ pr (natv I) (lpd_const V) e. L) <->
			(sx_isLConst V2 /\ s_lz_index V2 D sx_Z = sx_Some I2 -> yb_bits u40 (natv I2) /\ pr (natv I2) (lpd_const V2) e. L))") (proof (by congr)))
		# a result is a set, as the option over it is one
		(theorem F lziSomeArg ((Q class)) #"ws_fst (ws_snd (sx_Some Q)) = Q" '(sx_arg1Node))
		(theorem F lziSetC ((X Y class)) #"X = Y -> (ws_isSet X <-> ws_isSet Y)" (proof (by congr)))
		(theorem F lziFstC ((X Y class)) #"X = Y -> ws_fst (ws_snd X) = ws_fst (ws_snd Y)" (proof (by congr)))
		(theorem F lziSomeSet ((O Q class)) #"ws_isSet O /\ O = sx_Some Q -> ws_isSet Q"
			'(mpbid (Lsyl lziSetC (mEqTrd (Lsyl lziFstC anr) (La1i lziSomeArg))) (Lsyl sxx_fstSet (Lsyl sxx_sndSet anl))))
		(define (at-both b q set-b set-q all law eq-b eq-q)
			`(!! opsUse ,b ,set-b (!! opsUse ,q (Lsyl ,set-q anl) (mpbid (Lsyl ,law (iand ,eq-b ,eq-q)) (Lsyl (!! eal ,q) (Lsyl (!! eal ,b) ,all))))))
		(theorem F lziPlacedAt ((P C W R B Q class)) #"(lz_placed P C W R /\ ws_isSet (s_lz_place B R)) /\ (sx_isNat B /\ s_lz_place B R = sx_Some Q) -> lziBlock P C W B Q"
			`(Lmpd anr ,(at-both 'b 'q '(Lsyl sx_indSet (Lsyl anl anr)) '(Lsyl lziSomeSet (iand (Lsyl anr anl) (Lsyl anr anr)))
				'(Lsyl (!! lziPlacedE b q) (Lsyl anl (Lsyl anl (Lsyl anl anl)))) 'lziPlacedC '(Lsyl anr anl) 'anr)))
		(theorem F pub lz_placedAt ((P C W R B Q class) (bound e set)) (flat #"(lz_placed P C W R /\ sx_isList sxt_s_LzPlace R) /\ (sx_isNat B /\ s_lz_place B R = sx_Some Q) ->
			E. e ((lz_hasBody W (natv B) -> pr (lz_ofBody (natv B)) (natv Q) e. C) /\ lz_frameCode P C W (natv B) (natv Q) e)")
			`(Lsyl lziPlacedAt (iand (iand (Lsyl anl anl) (Lsyl sx_indSet ,(mp* 's_lz_placeTy '(Lsyl anl anr) '(Lsyl anr anl)))) anr)))
		(theorem F lziGivenE ((L D class) (bound v i set)) #"lz_given L D -> A. v A. i (sx_isLConst v /\ s_lz_index v D sx_Z = sx_Some i -> yb_bits u40 (natv i) /\ pr (natv i) (lpd_const v) e. L)" 'Lid)
		(theorem F pub lz_givenAt ((L D V I class)) (flat #"(lz_given L D /\ sx_isList sxt_LConst D) /\ (sx_isLConst V /\ s_lz_index V D sx_Z = sx_Some I) ->
			yb_bits u40 (natv I) /\ pr (natv I) (lpd_const V) e. L")
			`(Lmpd anr ,(at-both 'v 'i '(Lsyl sx_indSet (Lsyl anl anr))
				`(Lsyl lziSomeSet (iand (Lsyl sx_indSet ,(mp* 's_lz_indexTy '(Lsyl sx_isLConst_el (Lsyl anl anr)) '(Lsyl anr anl) '(La1i sx_isNat_Z) '(La1i sxt_LConstSized))) (Lsyl anr anr)))
				'(Lsyl (!! lziGivenE v i) (Lsyl anl (Lsyl anl (Lsyl anl anl)))) 'lziGivenC '(Lsyl anr anl) 'anr)))
		(def F lz_around ((U I T A O W P Y C L R D class)) wff (flat #"((lz_follows I T (ll_step A O W) /\ lz_stopsAll U I T P Y C L (ll_step A O W)) /\ lz_hasRuntime P) /\
			(((lz_noBits W /\ lz_placed P C W R) /\ (lz_given L D /\ lz_oneName Y)) /\ (sx_isList sxt_s_LzPlace R /\ sx_isList sxt_LConst D))"))
		(def F lz_codeRuns ((U I T P Y C L X N S K Z class)) wff (flat #"sx_head Z = sym_zCode /\ lz_blocksFrom P (natv K) (sx_arg2 Z) ->
			lz_runs U I T P (lz_sim U P Y C L) Y C L (natv N) (yod_ty S) (lpd_term X) (yod_term (sx_arg1 Z))"))
		))
