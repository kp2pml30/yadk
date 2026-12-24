# The relation of the output and the program between collections
(define-library (backend collector proof state)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend collector proof copy) F) backend/collector/proof/copy:)
		(prefix (only (backend collector proof forget) F) backend/collector/proof/forget:)
		(prefix (only (backend collector proof export lower) F) backend/collector/proof/export/lower:)
		(prefix (only (backend object proof correct) F) backend/object/proof/correct:)
		(prefix (only (model yair bottom low) F) model/yair/bottom/low:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/state"))
		(import-unit F backend/collector/proof/copy:F)
		(import-unit F backend/collector/proof/forget:F)
		(import-unit F backend/collector/proof/export/lower:F)
		(import-unit F backend/object/proof/correct:F)
		(import-unit F model/yair/bottom/low:F)
		(define str string-append)
		(def F cgm_halves ((C S B O P Q T class) (dummy j set)) wff (str
			#"(((pNat B /\ pNat S) /\ (~ paLT B C /\ ~ paLT u800000000000 (pAdd B (pAdd u10000 (pMul u2 S))))) /\ "
				#"((O = pAdd B u10000 /\ T = pAdd O S) \/ (T = pAdd B u10000 /\ O = pAdd T S))) /\ "
			#"(E. j (pNat j /\ pAdd O (pMul u8 j) = P) /\ ~ paLT (pAdd O S) (pAdd Q u8))"))
		(def F cgm_used ((I class) (x set) (dummy v r b s d q n set)) wff
			#"E. v E. r E. b E. s E. d E. q E. n ((cgc_obj I v r b s d /\ obl_region v r b q n) /\ seq_win q n x)")
		(def F cgm_counts ((E I O P class) (dummy v r b s d h i set)) wff (str
			#"A. v A. r A. b A. s A. d (cgc_obj I v r b s d -> E. h (cgc_headAt E v h /\ cgc_head r b h)) /\ "
			#"A. i (pNat i /\ (~ paLT i O /\ paLT i P) -> mem_raw_readable E i u1 \/ cgm_used I i)"))
		(def F cgm_page ((E S B O Q T class) (dummy n set)) wff (str
			#"(mem_raw_readable E B u10000 /\ (cgc_word E B O /\ cgc_word E Q B)) /\ "
			#"(E. n (obl_space E (pAdd Q u8) n /\ pAdd (pAdd Q u8) n = pAdd O S) /\ obl_space E T S)"))
		(def F cgm_extra ((E L C S A I P Q class) (dummy b o t set)) wff (str
			#"((cgc_low L I C /\ (cgc_addrs I A /\ cgc_sound I)) /\ obl_under E) /\ (((P = mz /\ Q = mz) /\ cgc_apart I mz mz) \/ "
				#"E. b E. o E. t ((cgm_halves C S b o P Q t /\ cgm_page E S b o Q t) /\ (cgm_counts E I o P /\ cgc_apart I o P)))"))
		(def F cgm_states ((R Y L E class) (a z set) (dummy e s m t i n g v p q set)) wff (str
			#"a = mz /\ z = mz \/ E. e E. s E. m E. t E. i E. n E. g E. v E. p E. q ("
				#"((obl_inBody s e g /\ cg_fits (sx_arg2 Y) s = sx_True) /\ "
					#"((obl_store m n i L v p q /\ obl_env L v g t p q) /\ cgm_extra E L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q)) /\ "
				#"(a = yb_state m t (sxd_term (cg_term Y s e)) /\ z = yo_state i n g (yod_term s)))"))
		(def F cgm_rel ((R Y L class) (dummy a b o w z set)) class
			#"relationClass a b (E. o E. w E. z (cgf_states o w b z /\ cgm_states R Y L w a z))")
		(def F cgm_lowered ((Y S T class)) class #"pr (sxd_from1 (sxd_ty (obl_sig S))) (sxd_term (cg_term Y T (ol_params S (sx_B1 sx_Z))))")
		(def F cgm_matched ((X Y Z class) (dummy i w s t set)) wff (str #"A. i A. w (pr i w e. yod_prog X -> E. s E. t ("
			#"(obl_typedBlock s t /\ cg_fits (sx_arg2 Y) t = sx_True) /\ (w = obl_blockOf s t /\ pr (ms i) (cgm_lowered Y s t) e. Z)))"))
		(def F cgm_typed ((X Y class) (dummy n s k set)) wff (str #"A. n A. s A. k (sx_isNat n /\ sx_isList__OTy s -> "
			"pr (natv n) (pr (sxd_from1 (yod_ty s)) k) e. yod_prog X -> cg_types (sx_arg2 Y) n = s)"))
		(def F cgm_blocksAt ((Z N B class) (dummy i h set)) wff #"A. i A. h (pr i h e. sxd_elems B -> pr (pAdd N i) (sxd_block h) e. Z)")
		(def F cgm_compiled ((X Y Z R N class)) wff (str #"(cgm_matched X Y Z /\ pr mz (sxd_block (cg_start R)) e. Z) /\ "
			#"((sx_isProgram Y /\ sx_isNat N) /\ (cgm_blocksAt Z (natv (nat_inc (sx_arg1 Y))) (cg_triples (sx_arg3 Y) (nat_inc (sx_arg1 Y)) N) /\ "
				"cgm_blocksAt Z (natv N) (cg_collector R N)))"))
		(def F cgm_roomed ((R class)) wff #"sx_isRoom R /\ cg_sane R = sx_True")
		))
