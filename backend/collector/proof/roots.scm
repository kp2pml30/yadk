# From the end of a collection to the words that the block `cg_reload` loads
(define-library (backend collector proof roots)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V nat mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof both) F) backend/collector/proof/both:)
		(prefix (only (backend collector proof envs) F) backend/collector/proof/envs:)
		(prefix (only (backend collector proof loads) F) backend/collector/proof/loads:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/roots"))
		(import-unit F backend/collector/proof/both:F)
		(import-unit F backend/collector/proof/envs:F)
		(import-unit F backend/collector/proof/loads:F)
		(def F cgr_shown ((L A E H class) (dummy j v w set)) wff
			#"A. j A. v (pr j v e. E -> E. w (obl_val L A v w /\ pr j w e. H)) /\ A. j A. w (pr j w e. H -> E. v (obl_val L A v w /\ pr j v e. E))")
		(def F cgr_others ((L A E H class) (dummy j v x w set)) wff #"A. j A. v (pr j v e. E /\ ~ E. x v = pr yo_any x -> E. w (obl_val L A v w /\ pr j w e. H))")
		(def F cgr_rooted ((Z J F E class) (dummy j x k set)) wff #"A. j A. x A. k (pr j (pr yo_any x) e. E /\ pr j k e. F -> pr (pAdd J k) x e. Z)")
		(def F cgr_covers ((T F class) (dummy j t k set)) wff #"A. j A. t (pr j t e. T -> E. k pr j k e. F)")
		(def F cgr_inside((O T K Q Y class) (dummy j t x set)) wff
			#"A. j A. t A. x ((pr j t e. T /\ t e. cgr_notAny) /\ pr j x e. K -> obl_within (pAdd O (pMul u8 x)) u8 Q Y)")
		(define str string-append)
		(define todo 'tru)

		# --The contents by their new names
		(theorem F pub cgr_rootsNew ((W L F I V A X Z R class) (bound z set))
			#"(cgc_sent W L F X Z R /\ cgc_fills Z R) /\ (cgf_heap F I V /\ cgc_addrs V A) -> E. z (cgf_slots F Z z /\ (cgc_sent W L A X z R /\ cgc_fills z R))" todo)
		(theorem F pub cgr_rootedNew ((F I V Z Y J K E G class))
			#"(cgf_heap F I V /\ cgf_slots F Z Y) /\ (cgf_env F E G /\ cgr_rooted Z J K E) -> cgr_rooted Y J K G" todo)
		(theorem F pub cgr_othersNew ((L A F B E G H class)) #"cgr_shown L A E H /\ cgf_env F E G -> cgr_others L B G H" todo)

		# --The new object
		(theorem F pub cgr_rootsMade ((W U L A B X Z R N class))
			(str #"(cgc_sent W L A X Z R /\ (cgc_fills Z R /\ paLT mz R)) /\ ((pNat X /\ obl_more A B) /\ (obl_entry B N N /\ mem_raw_storeRel W X u8 N U)) -> "
				#"cgc_sent U L B X (yb_set Z mz (yo_ofObj N)) R /\ cgc_fills (yb_set Z mz (yo_ofObj N)) R") todo)
		(theorem F pub cgr_rootedMade ((Z F E N class) (bound j k set))
			(str #"abp_ybMap F /\ (pr mz mz e. F /\ cgr_rooted Z mz F E) -> A. j A. k (pr j k e. F /\ ~ j = mz -> ~ k = mz) -> "
				"cgr_rooted (yb_set Z mz (yo_ofObj N)) mz F (yb_set E mz (pr yo_any (yo_ofObj N)))") todo)

		# --The words of the others
		(theorem F pub cgr_othersKept ((M W B O P T E D N X S K H Q Y class) (u w set))
			(str #"(cgm_both M W O P T E D N u w /\ cgm_sides B O P T E) /\ ((cgr_inside X S K Q Y /\ (pNat Q /\ pNat Y)) /\ (obl_within Q Y B u10000 /\ obl_clear Q Y D N)) -> "
				"cgr_filed W X cgr_notAny S K H -> cgr_filed w X cgr_notAny S K H") todo)
		(theorem F pub cgr_othersStore ((W U X S K H Q Y A V class))
			(str #"(cgr_inside X S K Q Y /\ (pNat Q /\ pNat Y)) /\ ((pNat A /\ obl_clear Q Y A u8) /\ mem_raw_storeRel W A u8 V U) -> "
				"cgr_filed W X cgr_notAny S K H -> cgr_filed U X cgr_notAny S K H") todo)

		# --All values
		(theorem F pub cgr_rootsStored ((P L M N W A X J R O T F K Z E H class) (bound h set))
			(str #"((obl_split N M W /\ cgr_values P L T H) /\ ((cgr_rank cgr_isAny T F /\ cgr_rank cgr_notAny T K) /\ (abp_ybMap E /\ yb_types E = T))) /\ "
				#"(((cgc_sent W L A X Z R /\ cgc_fills Z R) /\ ((pNat X /\ pNat J) /\ ((cgr_spots (pAdd X (pMul u8 J)) F /\ cgr_covers T F) /\ cgr_rooted Z J F E))) /\ "
				#"((cgr_spots O K /\ cgr_filed W O cgr_notAny T K H) /\ cgr_others L A E H)) -> "
				#"E. h (cgr_stored P L N (pAdd X (pMul u8 J)) O T F K h /\ cgr_shown L A E h)") todo)
		))
