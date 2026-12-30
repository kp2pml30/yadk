(define-library (model memory lower lower)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model memory object imm) F) model/memory/object/imm:)
		(prefix (only (model memory raw raw) F) model/memory/raw/raw:))
	(export F)
	(begin
		(define F (unit "model/memory/lower/lower"))
		(import-unit F model/memory/object/imm:F)
		(import-unit F model/memory/raw/raw:F)
		(def F keep ((K R class)) class #"compose (identity_on K) (compose R (identity_on K))")
		(def F lowers_events ((H G class) (dummy x set)) wff
			#"ex_E G ⊆ ex_E H ∧ wf_labels G ∧ ∀ x (x ∈ ex_E G → ¬ x ∈ ex_init H ∧ (ex_tid G x = ex_tid H x ∧ ex_ord G x = ex_ord H x ∧ ex_excl G x = ex_excl H x) ∧ (ex_kind G x = ex_kind H x ∨ (ex_kind G x = kind_new ∧ x ∈ ex_F H)))")
		(def F lowers_relations ((H G class)) wff
			#"(ex_po G = keep (ex_E G) (ex_po H) ∧ ex_rmw G = keep (ex_E G) (ex_rmw H) ∧ ex_rf G = keep (ex_E G) (ex_rf H) ∧ ex_mo G = inter_class (keep (ex_E G) (ex_mo H)) (ex_same_loc G)) ∧ (imm_data G = keep (ex_E G) (imm_data H) ∧ imm_addr G = keep (ex_E G) (imm_addr H) ∧ imm_ctrl G = keep (ex_E G) (imm_ctrl H) ∧ imm_casdep G = keep (ex_E G) (imm_casdep H)) ∧ imm_Wstrong G = inter_class (imm_Wstrong H) (ex_E G)")
		(def F lowers_placed ((H G class) (dummy x y set)) wff
			#"∀ x ∀ y (x ∈ ex_access G ∧ y ∈ ex_access G ∧ ex_loc G x = ex_loc G y → ex_loc H x = ex_loc H y)")
		(def F lowers_reads ((H G class) (dummy x y set)) wff
			#"∀ x ∀ y (related (ex_rf H) x y ∧ y ∈ ex_E G → x ∈ ex_E G ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y))")
		(def F lowers_updates ((H G class) (dummy x y set)) wff
			#"∀ x ∀ y (related (ex_rmw H) x y → (x ∈ ex_E G ↔ y ∈ ex_E G) ∧ (x ∈ ex_E G → ex_loc G x = ex_loc G y))")
		(def F lowers ((H G class)) wff
			#"(lowers_events H G ∧ lowers_relations H G) ∧ (lowers_placed H G ∧ lowers_reads H G ∧ lowers_updates H G)")
		# The operators of relations keep `⊆`
		(theorem F pub compose_mono ((R S T U class)) #"R ⊆ T ∧ S ⊆ U → compose R S ⊆ compose T U"
			(proof
				(r #"R ⊆ T → related R x z → related T x z" related_sub)
				(s #"S ⊆ U → related S z y → related U z y" related_sub)
				(c #"related (compose T U) x y ↔ ∃ w (related T x w ∧ related U w y)" (!! related_compose w))
				(h #"related T x z ∧ related U z y → related T x z ∧ related U z y" Lid)
				(e #"related T x z ∧ related U z y → ∃ w (related T x w ∧ related U w y)" (by exi h z))
				(k #"R ⊆ T ∧ S ⊆ U → (related R x z ∧ related S z y → related (compose T U) x y)" (by taut r s c e))
				(g #"(R ⊆ T ∧ S ⊆ U) ∧ ∃ z (related R x z ∧ related S z y) → related (compose T U) x y" (imp (!! opsElim z k)))
				(!! relation_sub x y g)))
		(theorem F pub union_mono ((R S T U class)) #"R ⊆ T ∧ S ⊆ U → union_class R S ⊆ union_class T U"
			(proof
				(l #"T ⊆ union_class T U" sub_union_left)
				(r #"U ⊆ union_class T U" sub_union_right)
				(t1 #"R ⊆ T ∧ T ⊆ union_class T U → R ⊆ union_class T U" sub_trans)
				(t2 #"S ⊆ U ∧ U ⊆ union_class T U → S ⊆ union_class T U" sub_trans)
				(u #"R ⊆ union_class T U ∧ S ⊆ union_class T U → union_class R S ⊆ union_class T U" union_sub)
				(by taut l r t1 t2 u)))
		(theorem F pub inter_mono ((R S T U class)) #"R ⊆ T ∧ S ⊆ U → inter_class R S ⊆ inter_class T U"
			(proof
				(l #"inter_class R S ⊆ R" inter_sub_left)
				(r #"inter_class R S ⊆ S" inter_sub_right)
				(t1 #"inter_class R S ⊆ R ∧ R ⊆ T → inter_class R S ⊆ T" sub_trans)
				(t2 #"inter_class R S ⊆ S ∧ S ⊆ U → inter_class R S ⊆ U" sub_trans)
				(u #"inter_class R S ⊆ T ∧ inter_class R S ⊆ U → inter_class R S ⊆ inter_class T U" sub_inter)
				(by taut l r t1 t2 u)))
		(theorem F pub identity_mono ((C D class)) #"C ⊆ D → identity_on C ⊆ identity_on D"
			(proof
				(m #"C ⊆ D → x ∈ C → x ∈ D" sub_mem)
				(i #"related (identity_on D) x y ↔ x ∈ D ∧ x = y" related_identity_on)
				(h #"C ⊆ D ∧ (x ∈ C ∧ x = y) → related (identity_on D) x y" (by taut m i))
				(!! relation_sub x y h)))
		(theorem F pub optional_mono ((R S class)) #"R ⊆ S → optional R ⊆ optional S"
			(proof
				(r #"R ⊆ S → related R x y → related S x y" related_sub)
				(o #"related (optional S) x y ↔ x = y ∨ related S x y" related_optional)
				(h #"R ⊆ S ∧ (x = y ∨ related R x y) → related (optional S) x y" (by taut r o))
				(!! relation_sub x y h)))
		(theorem F lw_reaches ((R S class) (a b set)) #"R ⊆ S → reaches R a b → reaches S a b"
			(proof
				(ma #"a ∈ {v | reaches S a v} ↔ reaches S a a" (!! in_abs v (by subst)))
				(mx #"x ∈ {v | reaches S a v} ↔ reaches S a x" (!! in_abs v (by subst)))
				(my #"y ∈ {v | reaches S a v} ↔ reaches S a y" (!! in_abs v (by subst)))
				(mb #"b ∈ {v | reaches S a v} ↔ reaches S a b" (!! in_abs v (by subst)))
				(r0 #"reaches S a a" reaches_refl)
				(rs #"R ⊆ S → related R x y → related S x y" related_sub)
				(st #"reaches S a x ∧ related S x y → reaches S a y" reaches_step)
				(k #"R ⊆ S → (x ∈ {v | reaches S a v} ∧ related R x y → y ∈ {v | reaches S a v})" (by taut mx my rs st))
				(al #"R ⊆ S → ∀ x ∀ y (x ∈ {v | reaches S a v} ∧ related R x y → y ∈ {v | reaches S a v})" (!! iald x (!! iald y k)))
				(i #"a ∈ {v | reaches S a v} → ∀ x ∀ y (x ∈ {v | reaches S a v} ∧ related R x y → y ∈ {v | reaches S a v}) → reaches R a b → b ∈ {v | reaches S a v}"
					(!! reaches_induction x y))
				(by taut ma r0 al i mb)))
		(theorem F pub star_mono ((R S class)) #"R ⊆ S → star R ⊆ star S"
			(proof
				(m #"R ⊆ S → reaches R x y → reaches S x y" lw_reaches)
				(s #"related (star S) x y ↔ reaches S x y" related_star)
				(h #"R ⊆ S ∧ reaches R x y → related (star S) x y" (by taut m s))
				(!! relation_sub x y h)))
		# The same as rules, for a chain of operators
		(theorem F lw_c ((P wff) (R S T U class) (h #"P → R ⊆ T") (k #"P → S ⊆ U")) #"P → compose R S ⊆ compose T U"
			(proof (m #"R ⊆ T ∧ S ⊆ U → compose R S ⊆ compose T U" compose_mono) (by taut h k m)))
		(theorem F lw_u ((P wff) (R S T U class) (h #"P → R ⊆ T") (k #"P → S ⊆ U")) #"P → union_class R S ⊆ union_class T U"
			(proof (m #"R ⊆ T ∧ S ⊆ U → union_class R S ⊆ union_class T U" union_mono) (by taut h k m)))
		(theorem F lw_n ((P wff) (R S T U class) (h #"P → R ⊆ T") (k #"P → S ⊆ U")) #"P → inter_class R S ⊆ inter_class T U"
			(proof (m #"R ⊆ T ∧ S ⊆ U → inter_class R S ⊆ inter_class T U" inter_mono) (by taut h k m)))
		(theorem F lw_i ((P wff) (C D class) (h #"P → C ⊆ D")) #"P → identity_on C ⊆ identity_on D"
			(proof (m #"C ⊆ D → identity_on C ⊆ identity_on D" identity_mono) (by taut h m)))
		(theorem F lw_o ((P wff) (R S class) (h #"P → R ⊆ S")) #"P → optional R ⊆ optional S"
			(proof (m #"R ⊆ S → optional R ⊆ optional S" optional_mono) (by taut h m)))
		(theorem F lw_s ((P wff) (R S class) (h #"P → R ⊆ S")) #"P → star R ⊆ star S"
			(proof (m #"R ⊆ S → star R ⊆ star S" star_mono) (by taut h m)))
		(theorem F lw_cl ((P wff) (R S class) (h #"P → R ⊆ S")) #"P → closure R ⊆ closure S"
			(proof (m #"R ⊆ S → closure R ⊆ closure S" closure_mono) (by taut h m)))
		(theorem F pub related_keep ((K R class) (a b set)) #"related (keep K R) a b ↔ (a ∈ K ∧ b ∈ K) ∧ related R a b"
			(proof
				(p #"related (keep K R) a b ↔ a ∈ K ∧ related (compose R (identity_on K)) a b" related_identity_compose)
				(q #"related (compose R (identity_on K)) a b ↔ related R a b ∧ b ∈ K" related_compose_identity)
				(by taut p q)))
		(theorem F lw_keep_sub ((K R class)) #"keep K R ⊆ R"
			(proof
				(p #"related (keep K R) x y ↔ (x ∈ K ∧ y ∈ K) ∧ related R x y" related_keep)
				(k #"related (keep K R) x y → related R x y" (by taut p))
				(al #"∀ x ∀ y (related (keep K R) x y → related R x y)" (!! ax_gen x (!! ax_gen y k)))
				(o #"∀ x ∀ y (related (keep K R) x y → related R x y) → keep K R ⊆ R" compose_sub)
				(by taut al o)))
		(theorem F lw_keep_on ((K R class)) #"relation_on K (keep K R)"
			(proof
				(p #"related (keep K R) x y ↔ (x ∈ K ∧ y ∈ K) ∧ related R x y" related_keep)
				(k #"related (keep K R) x y → x ∈ K ∧ y ∈ K" (by taut p))
				(al #"∀ x ∀ y (related (keep K R) x y → x ∈ K ∧ y ∈ K)" (!! ax_gen x (!! ax_gen y k)))
				(o #"∀ x ∀ y (related (keep K R) x y → x ∈ K ∧ y ∈ K) → relation_on K (keep K R)" compose_on)
				(by taut al o)))
		# A relation that is the part of `S` between members of `K`
		(theorem F lw_kept_at ((K R S class) (a b set)) #"R = keep K S → (related R a b ↔ (a ∈ K ∧ b ∈ K) ∧ related S a b)"
			(proof
				(c #"R = keep K S → (related R a b ↔ related (keep K S) a b)" (by congr))
				(p #"related (keep K S) a b ↔ (a ∈ K ∧ b ∈ K) ∧ related S a b" related_keep)
				(by taut c p)))
		(theorem F lw_kept_sub ((K R S class)) #"R = keep K S → R ⊆ S"
			(proof
				(e #"R = keep K S → R ⊆ keep K S" sub_of_eq)
				(k #"keep K S ⊆ S" lw_keep_sub)
				(t #"R ⊆ keep K S ∧ keep K S ⊆ S → R ⊆ S" sub_trans)
				(by taut e k t)))
		(theorem F lw_kept_on ((K R S class)) #"R = keep K S → relation_on K R"
			(proof
				(e #"R = keep K S → R ⊆ keep K S" sub_of_eq)
				(k #"relation_on K (keep K S)" lw_keep_on)
				(o #"relation_on K (keep K S) → R ⊆ keep K S → relation_on K R" relation_on_sub)
				(by taut e k o)))
		# What `lowers` says of 1 event, a fact a lemma
		(theorem F lw_events ((H G class)) #"lowers H G → ex_E G ⊆ ex_E H ∧ wf_labels G"
			(proof
				(u #"lowers_events H G ↔ ex_E G ⊆ ex_E H ∧ wf_labels G ∧ ∀ x (x ∈ ex_E G → ¬ x ∈ ex_init H ∧ (ex_tid G x = ex_tid H x ∧ ex_ord G x = ex_ord H x ∧ ex_excl G x = ex_excl H x) ∧ (ex_kind G x = ex_kind H x ∨ (ex_kind G x = kind_new ∧ x ∈ ex_F H)))" Lbiid)
				(by taut u (lowers H G))))
		(theorem F lw_event ((H G class) (a set))
			#"lowers H G → a ∈ ex_E G → ¬ a ∈ ex_init H ∧ (ex_tid G a = ex_tid H a ∧ ex_ord G a = ex_ord H a ∧ ex_excl G a = ex_excl H a) ∧ (ex_kind G a = ex_kind H a ∨ (ex_kind G a = kind_new ∧ a ∈ ex_F H))"
			(proof
				(u #"lowers_events H G ↔ ex_E G ⊆ ex_E H ∧ wf_labels G ∧ ∀ x (x ∈ ex_E G → ¬ x ∈ ex_init H ∧ (ex_tid G x = ex_tid H x ∧ ex_ord G x = ex_ord H x ∧ ex_excl G x = ex_excl H x) ∧ (ex_kind G x = ex_kind H x ∨ (ex_kind G x = kind_new ∧ x ∈ ex_F H)))" Lbiid)
				(h #"lowers H G → ∀ x (x ∈ ex_E G → ¬ x ∈ ex_init H ∧ (ex_tid G x = ex_tid H x ∧ ex_ord G x = ex_ord H x ∧ ex_excl G x = ex_excl H x) ∧ (ex_kind G x = ex_kind H x ∨ (ex_kind G x = kind_new ∧ x ∈ ex_F H)))" (by taut u (lowers H G)))
				(by inst h a)))
		(theorem F lw_in ((H G class) (a set)) #"lowers H G → a ∈ ex_E G → a ∈ ex_E H"
			(proof
				(e #"lowers H G → ex_E G ⊆ ex_E H ∧ wf_labels G" lw_events)
				(m #"ex_E G ⊆ ex_E H → a ∈ ex_E G → a ∈ ex_E H" sub_mem)
				(by taut e m)))
		(theorem F lw_not_init ((H G class) (a set)) #"lowers H G → a ∈ ex_E G → ¬ a ∈ ex_init H"
			(proof
				(e #"lowers H G → a ∈ ex_E G → ¬ a ∈ ex_init H ∧ (ex_tid G a = ex_tid H a ∧ ex_ord G a = ex_ord H a ∧ ex_excl G a = ex_excl H a) ∧ (ex_kind G a = ex_kind H a ∨ (ex_kind G a = kind_new ∧ a ∈ ex_F H))" lw_event)
				(by taut e)))
		(theorem F lw_tid_eq ((H G class) (a set)) #"lowers H G → a ∈ ex_E G → ex_tid G a = ex_tid H a"
			(proof
				(e #"lowers H G → a ∈ ex_E G → ¬ a ∈ ex_init H ∧ (ex_tid G a = ex_tid H a ∧ ex_ord G a = ex_ord H a ∧ ex_excl G a = ex_excl H a) ∧ (ex_kind G a = ex_kind H a ∨ (ex_kind G a = kind_new ∧ a ∈ ex_F H))" lw_event)
				(by taut e)))
		(theorem F lw_ord_eq ((H G class) (a set)) #"lowers H G → a ∈ ex_E G → ex_ord G a = ex_ord H a"
			(proof
				(e #"lowers H G → a ∈ ex_E G → ¬ a ∈ ex_init H ∧ (ex_tid G a = ex_tid H a ∧ ex_ord G a = ex_ord H a ∧ ex_excl G a = ex_excl H a) ∧ (ex_kind G a = ex_kind H a ∨ (ex_kind G a = kind_new ∧ a ∈ ex_F H))" lw_event)
				(by taut e)))
		(theorem F lw_excl_eq ((H G class) (a set)) #"lowers H G → a ∈ ex_E G → ex_excl G a = ex_excl H a"
			(proof
				(e #"lowers H G → a ∈ ex_E G → ¬ a ∈ ex_init H ∧ (ex_tid G a = ex_tid H a ∧ ex_ord G a = ex_ord H a ∧ ex_excl G a = ex_excl H a) ∧ (ex_kind G a = ex_kind H a ∨ (ex_kind G a = kind_new ∧ a ∈ ex_F H))" lw_event)
				(by taut e)))
		(theorem F lw_kind_eq ((H G class) (a set)) #"lowers H G → a ∈ ex_E G → ex_kind G a = ex_kind H a ∨ (ex_kind G a = kind_new ∧ a ∈ ex_F H)"
			(proof
				(e #"lowers H G → a ∈ ex_E G → ¬ a ∈ ex_init H ∧ (ex_tid G a = ex_tid H a ∧ ex_ord G a = ex_ord H a ∧ ex_excl G a = ex_excl H a) ∧ (ex_kind G a = ex_kind H a ∨ (ex_kind G a = kind_new ∧ a ∈ ex_F H))" lw_event)
				(by taut e)))
		# An event of `G` that is a read or a write in one of the graphs is that in the other, and a fence of `G` is one of `H`
		(theorem F lw_R_at ((H G class) (a set)) #"lowers H G → (a ∈ ex_R G → a ∈ ex_R H) ∧ (a ∈ ex_E G → a ∈ ex_R H → a ∈ ex_R G)"
			(proof
				(i #"lowers H G → a ∈ ex_E G → a ∈ ex_E H" lw_in)
				(ko #"lowers H G → a ∈ ex_E G → ex_kind G a = ex_kind H a ∨ (ex_kind G a = kind_new ∧ a ∈ ex_F H)" lw_kind_eq)
				(rg #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(rh #"a ∈ ex_R H ↔ a ∈ ex_E H ∧ ex_kind H a = kind_read" in_ex_R)
				(c1 #"ex_kind G a = ex_kind H a → (ex_kind G a = kind_read ↔ ex_kind H a = kind_read)" (by congr))
				(n1 #"ex_kind G a = kind_new → (ex_kind G a = kind_read ↔ kind_new = kind_read)" (by congr))
				(d #"¬ kind_read = kind_new ∧ ¬ kind_write = kind_new ∧ ¬ kind_fence = kind_new" kind_new_differs)
				(s1 #"kind_new = kind_read → kind_read = kind_new" Teqcom)
				(x1 #"a ∈ ex_R H → ¬ a ∈ ex_F H" ex_R_not_F)
				(by taut i ko rg rh c1 n1 d s1 x1)))
		(theorem F lw_W_at ((H G class) (a set)) #"lowers H G → (a ∈ ex_W G → a ∈ ex_W H) ∧ (a ∈ ex_E G → a ∈ ex_W H → a ∈ ex_W G)"
			(proof
				(i #"lowers H G → a ∈ ex_E G → a ∈ ex_E H" lw_in)
				(ko #"lowers H G → a ∈ ex_E G → ex_kind G a = ex_kind H a ∨ (ex_kind G a = kind_new ∧ a ∈ ex_F H)" lw_kind_eq)
				(wg #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(wh #"a ∈ ex_W H ↔ a ∈ ex_E H ∧ ex_kind H a = kind_write" in_ex_W)
				(c2 #"ex_kind G a = ex_kind H a → (ex_kind G a = kind_write ↔ ex_kind H a = kind_write)" (by congr))
				(n2 #"ex_kind G a = kind_new → (ex_kind G a = kind_write ↔ kind_new = kind_write)" (by congr))
				(d #"¬ kind_read = kind_new ∧ ¬ kind_write = kind_new ∧ ¬ kind_fence = kind_new" kind_new_differs)
				(s2 #"kind_new = kind_write → kind_write = kind_new" Teqcom)
				(x2 #"a ∈ ex_W H → ¬ a ∈ ex_F H" ex_W_not_F)
				(by taut i ko wg wh c2 n2 d s2 x2)))
		(theorem F lw_F_at ((H G class) (a set)) #"lowers H G → a ∈ ex_F G → a ∈ ex_F H"
			(proof
				(i #"lowers H G → a ∈ ex_E G → a ∈ ex_E H" lw_in)
				(ko #"lowers H G → a ∈ ex_E G → ex_kind G a = ex_kind H a ∨ (ex_kind G a = kind_new ∧ a ∈ ex_F H)" lw_kind_eq)
				(fg #"a ∈ ex_F G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_fence" in_ex_F)
				(fh #"a ∈ ex_F H ↔ a ∈ ex_E H ∧ ex_kind H a = kind_fence" in_ex_F)
				(c3 #"ex_kind G a = ex_kind H a → (ex_kind G a = kind_fence ↔ ex_kind H a = kind_fence)" (by congr))
				(by taut i ko fg fh c3)))
		(theorem F lw_access ((H G class) (a set))
			#"lowers H G → (a ∈ ex_access G → a ∈ ex_access H) ∧ (a ∈ ex_E G → a ∈ ex_access H → a ∈ ex_access G)"
			(proof
				(r #"lowers H G → (a ∈ ex_R G → a ∈ ex_R H) ∧ (a ∈ ex_E G → a ∈ ex_R H → a ∈ ex_R G)" lw_R_at)
				(w #"lowers H G → (a ∈ ex_W G → a ∈ ex_W H) ∧ (a ∈ ex_E G → a ∈ ex_W H → a ∈ ex_W G)" lw_W_at)
				(ag #"a ∈ ex_access G ↔ a ∈ ex_R G ∨ a ∈ ex_W G" in_ex_access)
				(ah #"a ∈ ex_access H ↔ a ∈ ex_R H ∨ a ∈ ex_W H" in_ex_access)
				(by taut r w ag ah)))
		(theorem F lw_in_access ((G class) (a set)) #"a ∈ ex_access G → a ∈ ex_E G"
			(proof
				(s #"ex_access G ⊆ ex_E G" ex_access_sub)
				(m #"ex_access G ⊆ ex_E G → a ∈ ex_access G → a ∈ ex_E G" sub_mem)
				(by taut s m)))
		(theorem F pub lowers_access ((H G class) (a set)) #"lowers H G → (a ∈ ex_R G → a ∈ ex_R H) ∧ (a ∈ ex_W G → a ∈ ex_W H)"
			(proof
				(r #"lowers H G → (a ∈ ex_R G → a ∈ ex_R H) ∧ (a ∈ ex_E G → a ∈ ex_R H → a ∈ ex_R G)" lw_R_at)
				(w #"lowers H G → (a ∈ ex_W G → a ∈ ex_W H) ∧ (a ∈ ex_E G → a ∈ ex_W H → a ∈ ex_W G)" lw_W_at)
				(by taut r w)))
		(theorem F pub lowers_no_init ((H G class) (a set)) #"lowers H G → ¬ a ∈ ex_init G"
			(proof
				(i #"lowers H G → a ∈ ex_E G → a ∈ ex_E H" lw_in)
				(n #"lowers H G → a ∈ ex_E G → ¬ a ∈ ex_init H" lw_not_init)
				(t #"lowers H G → a ∈ ex_E G → ex_tid G a = ex_tid H a" lw_tid_eq)
				(ig #"a ∈ ex_init G ↔ a ∈ ex_E G ∧ ex_tid G a = tid_init" in_ex_init)
				(ih #"a ∈ ex_init H ↔ a ∈ ex_E H ∧ ex_tid H a = tid_init" in_ex_init)
				(c #"ex_tid G a = ex_tid H a → (ex_tid G a = tid_init ↔ ex_tid H a = tid_init)" (by congr))
				(by taut i n t ig ih c)))
		(theorem F lw_Rex_at ((H G class) (a set)) #"lowers H G → (a ∈ ex_Rex G → a ∈ ex_Rex H) ∧ (a ∈ ex_E G → a ∈ ex_Rex H → a ∈ ex_Rex G)"
			(proof
				(r #"lowers H G → (a ∈ ex_R G → a ∈ ex_R H) ∧ (a ∈ ex_E G → a ∈ ex_R H → a ∈ ex_R G)" lw_R_at)
				(x #"lowers H G → a ∈ ex_E G → ex_excl G a = ex_excl H a" lw_excl_eq)
				(rg #"a ∈ ex_R G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_read" in_ex_R)
				(c #"ex_excl G a = ex_excl H a → (ex_excl G a = excl_yes ↔ ex_excl H a = excl_yes)" (by congr))
				(g1 #"a ∈ ex_Rex G ↔ a ∈ ex_R G ∧ ex_excl G a = excl_yes" in_ex_Rex)
				(h1 #"a ∈ ex_Rex H ↔ a ∈ ex_R H ∧ ex_excl H a = excl_yes" in_ex_Rex)
				(by taut r x rg c g1 h1)))
		(theorem F lw_Wex_at ((H G class) (a set)) #"lowers H G → (a ∈ ex_Wex G → a ∈ ex_Wex H) ∧ (a ∈ ex_E G → a ∈ ex_Wex H → a ∈ ex_Wex G)"
			(proof
				(w #"lowers H G → (a ∈ ex_W G → a ∈ ex_W H) ∧ (a ∈ ex_E G → a ∈ ex_W H → a ∈ ex_W G)" lw_W_at)
				(x #"lowers H G → a ∈ ex_E G → ex_excl G a = ex_excl H a" lw_excl_eq)
				(wg #"a ∈ ex_W G ↔ a ∈ ex_E G ∧ ex_kind G a = kind_write" in_ex_W)
				(c #"ex_excl G a = ex_excl H a → (ex_excl G a = excl_yes ↔ ex_excl H a = excl_yes)" (by congr))
				(g2 #"a ∈ ex_Wex G ↔ a ∈ ex_W G ∧ ex_excl G a = excl_yes" in_ex_Wex)
				(h2 #"a ∈ ex_Wex H ↔ a ∈ ex_W H ∧ ex_excl H a = excl_yes" in_ex_Wex)
				(by taut w x wg c g2 h2)))
		(theorem F lw_tid ((H G class) (a b set))
			#"lowers H G → a ∈ ex_E G ∧ b ∈ ex_E G → (ex_tid G a = ex_tid G b ↔ ex_tid H a = ex_tid H b)"
			(proof
				(ta #"lowers H G → a ∈ ex_E G → ex_tid G a = ex_tid H a" lw_tid_eq)
				(tb #"lowers H G → b ∈ ex_E G → ex_tid G b = ex_tid H b" lw_tid_eq)
				(c #"ex_tid G a = ex_tid H a ∧ ex_tid G b = ex_tid H b → (ex_tid G a = ex_tid G b ↔ ex_tid H a = ex_tid H b)" (by congr))
				(by taut ta tb c)))
		# The classes of events of `G` are in those of `H`
		(theorem F lw_R ((H G class)) #"lowers H G → ex_R G ⊆ ex_R H"
			(proof
				(k #"lowers H G → (x ∈ ex_R G → x ∈ ex_R H) ∧ (x ∈ ex_E G → x ∈ ex_R H → x ∈ ex_R G)" lw_R_at)
				(j #"lowers H G → (x ∈ ex_R G → x ∈ ex_R H)" (by taut k))
				(!! iald x j)))
		(theorem F lw_W ((H G class)) #"lowers H G → ex_W G ⊆ ex_W H"
			(proof
				(k #"lowers H G → (x ∈ ex_W G → x ∈ ex_W H) ∧ (x ∈ ex_E G → x ∈ ex_W H → x ∈ ex_W G)" lw_W_at)
				(j #"lowers H G → (x ∈ ex_W G → x ∈ ex_W H)" (by taut k))
				(!! iald x j)))
		(theorem F lw_F ((H G class)) #"lowers H G → ex_F G ⊆ ex_F H"
			(proof
				(j #"lowers H G → x ∈ ex_F G → x ∈ ex_F H" lw_F_at)
				(!! iald x j)))
		(theorem F lw_Rex ((H G class)) #"lowers H G → ex_Rex G ⊆ ex_Rex H"
			(proof
				(k #"lowers H G → (x ∈ ex_Rex G → x ∈ ex_Rex H) ∧ (x ∈ ex_E G → x ∈ ex_Rex H → x ∈ ex_Rex G)" lw_Rex_at)
				(j #"lowers H G → (x ∈ ex_Rex G → x ∈ ex_Rex H)" (by taut k))
				(!! iald x j)))
		(theorem F lw_Wrel ((H G class)) #"lowers H G → imm_Wrel G ⊆ imm_Wrel H"
			(proof
				(w #"lowers H G → (x ∈ ex_W G → x ∈ ex_W H) ∧ (x ∈ ex_E G → x ∈ ex_W H → x ∈ ex_W G)" lw_W_at)
				(o #"lowers H G → x ∈ ex_E G → ex_ord G x = ex_ord H x" lw_ord_eq)
				(wg #"x ∈ ex_W G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_write" in_ex_W)
				(c #"ex_ord G x = ex_ord H x → (at_least_rel (ex_ord G x) ↔ at_least_rel (ex_ord H x))" (by congr))
				(g #"x ∈ imm_Wrel G ↔ x ∈ ex_W G ∧ at_least_rel (ex_ord G x)" in_imm_Wrel)
				(h #"x ∈ imm_Wrel H ↔ x ∈ ex_W H ∧ at_least_rel (ex_ord H x)" in_imm_Wrel)
				(j #"lowers H G → (x ∈ imm_Wrel G → x ∈ imm_Wrel H)" (by taut w o wg c g h))
				(!! iald x j)))
		(theorem F lw_Racq ((H G class)) #"lowers H G → imm_Racq G ⊆ imm_Racq H"
			(proof
				(r #"lowers H G → (x ∈ ex_R G → x ∈ ex_R H) ∧ (x ∈ ex_E G → x ∈ ex_R H → x ∈ ex_R G)" lw_R_at)
				(o #"lowers H G → x ∈ ex_E G → ex_ord G x = ex_ord H x" lw_ord_eq)
				(rg #"x ∈ ex_R G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_read" in_ex_R)
				(c #"ex_ord G x = ex_ord H x → (at_least_acq (ex_ord G x) ↔ at_least_acq (ex_ord H x))" (by congr))
				(g #"x ∈ imm_Racq G ↔ x ∈ ex_R G ∧ at_least_acq (ex_ord G x)" in_imm_Racq)
				(h #"x ∈ imm_Racq H ↔ x ∈ ex_R H ∧ at_least_acq (ex_ord H x)" in_imm_Racq)
				(j #"lowers H G → (x ∈ imm_Racq G → x ∈ imm_Racq H)" (by taut r o rg c g h))
				(!! iald x j)))
		(theorem F lw_Frel ((H G class)) #"lowers H G → imm_Frel G ⊆ imm_Frel H"
			(proof
				(f #"lowers H G → x ∈ ex_F G → x ∈ ex_F H" lw_F_at)
				(o #"lowers H G → x ∈ ex_E G → ex_ord G x = ex_ord H x" lw_ord_eq)
				(fg #"x ∈ ex_F G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_fence" in_ex_F)
				(c #"ex_ord G x = ex_ord H x → (at_least_rel (ex_ord G x) ↔ at_least_rel (ex_ord H x))" (by congr))
				(g #"x ∈ imm_Frel G ↔ x ∈ ex_F G ∧ at_least_rel (ex_ord G x)" in_imm_Frel)
				(h #"x ∈ imm_Frel H ↔ x ∈ ex_F H ∧ at_least_rel (ex_ord H x)" in_imm_Frel)
				(j #"lowers H G → (x ∈ imm_Frel G → x ∈ imm_Frel H)" (by taut f o fg c g h))
				(!! iald x j)))
		(theorem F lw_Facq ((H G class)) #"lowers H G → imm_Facq G ⊆ imm_Facq H"
			(proof
				(f #"lowers H G → x ∈ ex_F G → x ∈ ex_F H" lw_F_at)
				(o #"lowers H G → x ∈ ex_E G → ex_ord G x = ex_ord H x" lw_ord_eq)
				(fg #"x ∈ ex_F G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_fence" in_ex_F)
				(c #"ex_ord G x = ex_ord H x → (at_least_acq (ex_ord G x) ↔ at_least_acq (ex_ord H x))" (by congr))
				(g #"x ∈ imm_Facq G ↔ x ∈ ex_F G ∧ at_least_acq (ex_ord G x)" in_imm_Facq)
				(h #"x ∈ imm_Facq H ↔ x ∈ ex_F H ∧ at_least_acq (ex_ord H x)" in_imm_Facq)
				(j #"lowers H G → (x ∈ imm_Facq G → x ∈ imm_Facq H)" (by taut f o fg c g h))
				(!! iald x j)))
		(theorem F lw_Fsc ((H G class)) #"lowers H G → imm_Fsc G ⊆ imm_Fsc H"
			(proof
				(f #"lowers H G → x ∈ ex_F G → x ∈ ex_F H" lw_F_at)
				(o #"lowers H G → x ∈ ex_E G → ex_ord G x = ex_ord H x" lw_ord_eq)
				(fg #"x ∈ ex_F G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_fence" in_ex_F)
				(c #"ex_ord G x = ex_ord H x → (ex_ord G x = ord_sc ↔ ex_ord H x = ord_sc)" (by congr))
				(g #"x ∈ imm_Fsc G ↔ x ∈ ex_F G ∧ ex_ord G x = ord_sc" in_imm_Fsc)
				(h #"x ∈ imm_Fsc H ↔ x ∈ ex_F H ∧ ex_ord H x = ord_sc" in_imm_Fsc)
				(j #"lowers H G → (x ∈ imm_Fsc G → x ∈ imm_Fsc H)" (by taut f o fg c g h))
				(!! iald x j)))
		(theorem F lw_Wstrong ((H G class)) #"lowers H G → imm_Wstrong G ⊆ imm_Wstrong H"
			(proof
				(e #"imm_Wstrong G = inter_class (imm_Wstrong H) (ex_E G) → imm_Wstrong G ⊆ inter_class (imm_Wstrong H) (ex_E G)" sub_of_eq)
				(l #"inter_class (imm_Wstrong H) (ex_E G) ⊆ imm_Wstrong H" inter_sub_left)
				(t #"imm_Wstrong G ⊆ inter_class (imm_Wstrong H) (ex_E G) ∧ inter_class (imm_Wstrong H) (ex_E G) ⊆ imm_Wstrong H → imm_Wstrong G ⊆ imm_Wstrong H" sub_trans)
				(by taut e l t (lowers H G) (lowers_relations H G))))
		# What `lowers` says of 2 events
		(theorem F lw_po_at ((H G class) (a b set)) #"lowers H G → (related (ex_po G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (ex_po H) a b)"
			(proof
				(k #"ex_po G = keep (ex_E G) (ex_po H) → (related (ex_po G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (ex_po H) a b)" lw_kept_at)
				(by taut k (lowers H G) (lowers_relations H G))))
		(theorem F lw_rf_at ((H G class) (a b set)) #"lowers H G → (related (ex_rf G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (ex_rf H) a b)"
			(proof
				(k #"ex_rf G = keep (ex_E G) (ex_rf H) → (related (ex_rf G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (ex_rf H) a b)" lw_kept_at)
				(by taut k (lowers H G) (lowers_relations H G))))
		(theorem F lw_rmw_at ((H G class) (a b set)) #"lowers H G → (related (ex_rmw G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (ex_rmw H) a b)"
			(proof
				(k #"ex_rmw G = keep (ex_E G) (ex_rmw H) → (related (ex_rmw G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (ex_rmw H) a b)" lw_kept_at)
				(by taut k (lowers H G) (lowers_relations H G))))
		(theorem F lw_data_at ((H G class) (a b set)) #"lowers H G → (related (imm_data G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (imm_data H) a b)"
			(proof
				(k #"imm_data G = keep (ex_E G) (imm_data H) → (related (imm_data G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (imm_data H) a b)" lw_kept_at)
				(by taut k (lowers H G) (lowers_relations H G))))
		(theorem F lw_addr_at ((H G class) (a b set)) #"lowers H G → (related (imm_addr G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (imm_addr H) a b)"
			(proof
				(k #"imm_addr G = keep (ex_E G) (imm_addr H) → (related (imm_addr G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (imm_addr H) a b)" lw_kept_at)
				(by taut k (lowers H G) (lowers_relations H G))))
		(theorem F lw_ctrl_at ((H G class) (a b set)) #"lowers H G → (related (imm_ctrl G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (imm_ctrl H) a b)"
			(proof
				(k #"imm_ctrl G = keep (ex_E G) (imm_ctrl H) → (related (imm_ctrl G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (imm_ctrl H) a b)" lw_kept_at)
				(by taut k (lowers H G) (lowers_relations H G))))
		(theorem F lw_casdep_at ((H G class) (a b set)) #"lowers H G → (related (imm_casdep G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (imm_casdep H) a b)"
			(proof
				(k #"imm_casdep G = keep (ex_E G) (imm_casdep H) → (related (imm_casdep G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (imm_casdep H) a b)" lw_kept_at)
				(by taut k (lowers H G) (lowers_relations H G))))
		(theorem F lw_mo_at ((H G class) (a b set))
			#"lowers H G → (related (ex_mo G) a b ↔ ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (ex_mo H) a b) ∧ ((a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ex_loc G a = ex_loc G b))"
			(proof
				(c #"ex_mo G = inter_class (keep (ex_E G) (ex_mo H)) (ex_same_loc G) → (related (ex_mo G) a b ↔ related (inter_class (keep (ex_E G) (ex_mo H)) (ex_same_loc G)) a b)" (by congr))
				(i #"related (inter_class (keep (ex_E G) (ex_mo H)) (ex_same_loc G)) a b ↔ related (keep (ex_E G) (ex_mo H)) a b ∧ related (ex_same_loc G) a b" related_inter)
				(p #"related (keep (ex_E G) (ex_mo H)) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (ex_mo H) a b" related_keep)
				(s #"related (ex_same_loc G) a b ↔ (a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ex_loc G a = ex_loc G b" related_ex_same_loc)
				(by taut c i p s (lowers H G) (lowers_relations H G))))
		(theorem F lw_placed ((H G class) (a b set))
			#"lowers H G → a ∈ ex_access G ∧ b ∈ ex_access G ∧ ex_loc G a = ex_loc G b → ex_loc H a = ex_loc H b"
			(proof
				(i #"lowers_placed H G → (a ∈ ex_access G ∧ b ∈ ex_access G ∧ ex_loc G a = ex_loc G b → ex_loc H a = ex_loc H b)" (by inst (lowers_placed H G) a b))
				(by taut i (lowers H G))))
		(theorem F lw_reads ((H G class) (a b set))
			#"lowers H G → related (ex_rf H) a b ∧ b ∈ ex_E G → a ∈ ex_E G ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)"
			(proof
				(i #"lowers_reads H G → (related (ex_rf H) a b ∧ b ∈ ex_E G → a ∈ ex_E G ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b))" (by inst (lowers_reads H G) a b))
				(by taut i (lowers H G))))
		(theorem F lw_updates ((H G class) (a b set))
			#"lowers H G → related (ex_rmw H) a b → (a ∈ ex_E G ↔ b ∈ ex_E G) ∧ (a ∈ ex_E G → ex_loc G a = ex_loc G b)"
			(proof
				(i #"lowers_updates H G → (related (ex_rmw H) a b → (a ∈ ex_E G ↔ b ∈ ex_E G) ∧ (a ∈ ex_E G → ex_loc G a = ex_loc G b))" (by inst (lowers_updates H G) a b))
				(by taut i (lowers H G))))
		# An update of `H` into an event of `G`, and `rf` of `H` into one, are of `G`
		(theorem F lw_rmw_in ((H G class) (a b set)) #"lowers H G ∧ b ∈ ex_E G → related (ex_rmw H) a b → related (ex_rmw G) a b"
			(proof
				(u #"lowers H G → related (ex_rmw H) a b → (a ∈ ex_E G ↔ b ∈ ex_E G) ∧ (a ∈ ex_E G → ex_loc G a = ex_loc G b)" lw_updates)
				(r #"lowers H G → (related (ex_rmw G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (ex_rmw H) a b)" lw_rmw_at)
				(by taut u r)))
		(theorem F lw_rf_in ((H G class) (a b set)) #"lowers H G ∧ b ∈ ex_E G → related (ex_rf H) a b → related (ex_rf G) a b"
			(proof
				(d #"lowers H G → related (ex_rf H) a b ∧ b ∈ ex_E G → a ∈ ex_E G ∧ (ex_loc G a = ex_loc G b ∧ ex_val G a = ex_val G b)" lw_reads)
				(r #"lowers H G → (related (ex_rf G) a b ↔ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (ex_rf H) a b)" lw_rf_at)
				(by taut d r)))
		# The relations of `G` are in those of `H`
		(theorem F lw_po ((H G class)) #"lowers H G → ex_po G ⊆ ex_po H"
			(proof (s #"ex_po G = keep (ex_E G) (ex_po H) → ex_po G ⊆ ex_po H" lw_kept_sub) (by taut s (lowers H G) (lowers_relations H G))))
		(theorem F lw_rf ((H G class)) #"lowers H G → ex_rf G ⊆ ex_rf H"
			(proof (s #"ex_rf G = keep (ex_E G) (ex_rf H) → ex_rf G ⊆ ex_rf H" lw_kept_sub) (by taut s (lowers H G) (lowers_relations H G))))
		(theorem F lw_rmw ((H G class)) #"lowers H G → ex_rmw G ⊆ ex_rmw H"
			(proof (s #"ex_rmw G = keep (ex_E G) (ex_rmw H) → ex_rmw G ⊆ ex_rmw H" lw_kept_sub) (by taut s (lowers H G) (lowers_relations H G))))
		(theorem F lw_data ((H G class)) #"lowers H G → imm_data G ⊆ imm_data H"
			(proof (s #"imm_data G = keep (ex_E G) (imm_data H) → imm_data G ⊆ imm_data H" lw_kept_sub) (by taut s (lowers H G) (lowers_relations H G))))
		(theorem F lw_addr ((H G class)) #"lowers H G → imm_addr G ⊆ imm_addr H"
			(proof (s #"imm_addr G = keep (ex_E G) (imm_addr H) → imm_addr G ⊆ imm_addr H" lw_kept_sub) (by taut s (lowers H G) (lowers_relations H G))))
		(theorem F lw_ctrl ((H G class)) #"lowers H G → imm_ctrl G ⊆ imm_ctrl H"
			(proof (s #"imm_ctrl G = keep (ex_E G) (imm_ctrl H) → imm_ctrl G ⊆ imm_ctrl H" lw_kept_sub) (by taut s (lowers H G) (lowers_relations H G))))
		(theorem F lw_casdep ((H G class)) #"lowers H G → imm_casdep G ⊆ imm_casdep H"
			(proof (s #"imm_casdep G = keep (ex_E G) (imm_casdep H) → imm_casdep G ⊆ imm_casdep H" lw_kept_sub) (by taut s (lowers H G) (lowers_relations H G))))
		(theorem F lw_mo_kept ((H G class)) #"lowers H G → ex_mo G ⊆ keep (ex_E G) (ex_mo H)"
			(proof
				(e #"ex_mo G = inter_class (keep (ex_E G) (ex_mo H)) (ex_same_loc G) → ex_mo G ⊆ inter_class (keep (ex_E G) (ex_mo H)) (ex_same_loc G)" sub_of_eq)
				(l #"inter_class (keep (ex_E G) (ex_mo H)) (ex_same_loc G) ⊆ keep (ex_E G) (ex_mo H)" inter_sub_left)
				(t #"ex_mo G ⊆ inter_class (keep (ex_E G) (ex_mo H)) (ex_same_loc G) ∧ inter_class (keep (ex_E G) (ex_mo H)) (ex_same_loc G) ⊆ keep (ex_E G) (ex_mo H) → ex_mo G ⊆ keep (ex_E G) (ex_mo H)" sub_trans)
				(by taut e l t (lowers H G) (lowers_relations H G))))
		(theorem F lw_mo ((H G class)) #"lowers H G → ex_mo G ⊆ ex_mo H"
			(proof
				(m #"lowers H G → ex_mo G ⊆ keep (ex_E G) (ex_mo H)" lw_mo_kept)
				(k #"keep (ex_E G) (ex_mo H) ⊆ ex_mo H" lw_keep_sub)
				(t #"ex_mo G ⊆ keep (ex_E G) (ex_mo H) ∧ keep (ex_E G) (ex_mo H) ⊆ ex_mo H → ex_mo G ⊆ ex_mo H" sub_trans)
				(by taut m k t)))
		# 2 accesses of 1 location of `G` are 2 accesses of 1 location of `H`
		(theorem F lw_same_loc ((H G class)) #"lowers H G → ex_same_loc G ⊆ ex_same_loc H"
			(proof
				(a1 #"lowers H G → (x ∈ ex_access G → x ∈ ex_access H) ∧ (x ∈ ex_E G → x ∈ ex_access H → x ∈ ex_access G)" lw_access)
				(a2 #"lowers H G → (y ∈ ex_access G → y ∈ ex_access H) ∧ (y ∈ ex_E G → y ∈ ex_access H → y ∈ ex_access G)" lw_access)
				(p #"lowers H G → x ∈ ex_access G ∧ y ∈ ex_access G ∧ ex_loc G x = ex_loc G y → ex_loc H x = ex_loc H y" lw_placed)
				(s #"related (ex_same_loc H) x y ↔ (x ∈ ex_access H ∧ y ∈ ex_access H) ∧ ex_loc H x = ex_loc H y" related_ex_same_loc)
				(h #"lowers H G ∧ ((x ∈ ex_access G ∧ y ∈ ex_access G) ∧ ex_loc G x = ex_loc G y) → related (ex_same_loc H) x y" (by taut a1 a2 p s))
				(!! relation_sub x y h)))
		(theorem F lw_po_loc ((H G class)) #"lowers H G → ex_po_loc G ⊆ ex_po_loc H" (proof (lw_n lw_po lw_same_loc)))
		# A pair of events of `G` that `po` of `G` does not order, `po` of `H` does not order
		(theorem F lw_external ((H G R S class)) #"lowers H G → R ⊆ keep (ex_E G) S → imm_external G R ⊆ imm_external H S"
			(proof
				(rs #"R ⊆ keep (ex_E G) S → related R x y → related (keep (ex_E G) S) x y" related_sub)
				(kp #"related (keep (ex_E G) S) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related S x y" related_keep)
				(po #"lowers H G → (related (ex_po G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_po H) x y)" lw_po_at)
				(eg #"related (imm_external G R) x y ↔ related R x y ∧ ¬ related (ex_po G) x y" related_imm_external)
				(eh #"related (imm_external H S) x y ↔ related S x y ∧ ¬ related (ex_po H) x y" related_imm_external)
				(k #"lowers H G ∧ R ⊆ keep (ex_E G) S → (related (imm_external G R) x y → related (imm_external H S) x y)" (by taut rs kp po eg eh))
				(al #"lowers H G ∧ R ⊆ keep (ex_E G) S → ∀ x ∀ y (related (imm_external G R) x y → related (imm_external H S) x y)" (!! iald x (!! iald y k)))
				(on #"relation_on (ex_E G) (keep (ex_E G) S)" lw_keep_on)
				(o1 #"relation_on (ex_E G) (keep (ex_E G) S) → R ⊆ keep (ex_E G) S → relation_on (ex_E G) R" relation_on_sub)
				(ms #"imm_external G R ⊆ R" imm_external_sub)
				(o2 #"relation_on (ex_E G) R → imm_external G R ⊆ R → relation_on (ex_E G) (imm_external G R)" relation_on_sub)
				(ss #"relation_on (ex_E G) (imm_external G R) → ∀ x ∀ y (related (imm_external G R) x y → related (imm_external H S) x y) → imm_external G R ⊆ imm_external H S" sub_of_related)
				(by taut al on o1 ms o2 ss)))
		(theorem F lw_rfe ((H G class)) #"lowers H G → imm_rfe G ⊆ imm_rfe H"
			(proof
				(e #"ex_rf G = keep (ex_E G) (ex_rf H) → ex_rf G ⊆ keep (ex_E G) (ex_rf H)" sub_of_eq)
				(x #"lowers H G → ex_rf G ⊆ keep (ex_E G) (ex_rf H) → imm_rfe G ⊆ imm_rfe H" lw_external)
				(by taut e x (lowers H G) (lowers_relations H G))))
		(theorem F lw_moe ((H G class)) #"lowers H G → imm_moe G ⊆ imm_moe H"
			(proof
				(m #"lowers H G → ex_mo G ⊆ keep (ex_E G) (ex_mo H)" lw_mo_kept)
				(x #"lowers H G → ex_mo G ⊆ keep (ex_E G) (ex_mo H) → imm_moe G ⊆ imm_moe H" lw_external)
				(by taut m x)))
		(theorem F lw_fr_kept ((H G class)) #"lowers H G → ex_fr G ⊆ keep (ex_E G) (ex_fr H)"
			(proof
				(fg #"related (ex_fr G) x y ↔ ∃ z (related (ex_rf G) z x ∧ related (ex_mo G) z y)" (!! related_ex_fr z))
				(fh #"related (ex_fr H) x y ↔ ∃ w (related (ex_rf H) w x ∧ related (ex_mo H) w y)" (!! related_ex_fr w))
				(rf #"lowers H G → (related (ex_rf G) z x ↔ (z ∈ ex_E G ∧ x ∈ ex_E G) ∧ related (ex_rf H) z x)" lw_rf_at)
				(mo #"lowers H G → (related (ex_mo G) z y ↔ ((z ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_mo H) z y) ∧ ((z ∈ ex_access G ∧ y ∈ ex_access G) ∧ ex_loc G z = ex_loc G y))" lw_mo_at)
				(h #"related (ex_rf H) z x ∧ related (ex_mo H) z y → related (ex_rf H) z x ∧ related (ex_mo H) z y" Lid)
				(e #"related (ex_rf H) z x ∧ related (ex_mo H) z y → ∃ w (related (ex_rf H) w x ∧ related (ex_mo H) w y)" (by exi h z))
				(kp #"related (keep (ex_E G) (ex_fr H)) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_fr H) x y" related_keep)
				(k #"lowers H G → (related (ex_rf G) z x ∧ related (ex_mo G) z y → related (keep (ex_E G) (ex_fr H)) x y)" (by taut fh rf mo e kp))
				(l #"lowers H G → (∃ z (related (ex_rf G) z x ∧ related (ex_mo G) z y) → related (keep (ex_E G) (ex_fr H)) x y)" (!! opsElim z k))
				(j #"lowers H G → (related (ex_fr G) x y → related (keep (ex_E G) (ex_fr H)) x y)" (by taut fg l))
				(al #"lowers H G → ∀ x ∀ y (related (ex_fr G) x y → related (keep (ex_E G) (ex_fr H)) x y)" (!! iald x (!! iald y j)))
				(o #"∀ x ∀ y (related (ex_fr G) x y → related (keep (ex_E G) (ex_fr H)) x y) → ex_fr G ⊆ keep (ex_E G) (ex_fr H)" compose_sub)
				(by taut al o)))
		(theorem F lw_fr ((H G class)) #"lowers H G → ex_fr G ⊆ ex_fr H"
			(proof
				(m #"lowers H G → ex_fr G ⊆ keep (ex_E G) (ex_fr H)" lw_fr_kept)
				(k #"keep (ex_E G) (ex_fr H) ⊆ ex_fr H" lw_keep_sub)
				(t #"ex_fr G ⊆ keep (ex_E G) (ex_fr H) ∧ keep (ex_E G) (ex_fr H) ⊆ ex_fr H → ex_fr G ⊆ ex_fr H" sub_trans)
				(by taut m k t)))
		(theorem F lw_fre ((H G class)) #"lowers H G → imm_fre G ⊆ imm_fre H"
			(proof
				(m #"lowers H G → ex_fr G ⊆ keep (ex_E G) (ex_fr H)" lw_fr_kept)
				(x #"lowers H G → ex_fr G ⊆ keep (ex_E G) (ex_fr H) → imm_fre G ⊆ imm_fre H" lw_external)
				(by taut m x)))
		# The relations of IMM, by their operators
		(theorem F lw_rfi ((H G class)) #"lowers H G → imm_rfi G ⊆ imm_rfi H" (proof (lw_n lw_rf lw_po)))
		(theorem F lw_rs ((H G class)) #"lowers H G → imm_rs G ⊆ imm_rs H"
			(proof (lw_u (lw_c (lw_i lw_W) (lw_c lw_po_loc (lw_i lw_W))) (lw_c (lw_i lw_W) (lw_s (lw_c (lw_o lw_po_loc) (lw_c lw_rf lw_rmw)))))))
		(theorem F lw_release ((H G class)) #"lowers H G → imm_release G ⊆ imm_release H"
			(proof (lw_c (lw_u (lw_i lw_Wrel) (lw_c (lw_i lw_Frel) lw_po)) lw_rs)))
		(theorem F lw_sw ((H G class)) #"lowers H G → imm_sw G ⊆ imm_sw H"
			(proof (lw_c lw_release (lw_c (lw_u lw_rfi (lw_c (lw_o lw_po_loc) lw_rfe)) (lw_u (lw_i lw_Racq) (lw_c lw_po (lw_i lw_Facq)))))))
		(theorem F pub lowers_hb ((H G class)) #"lowers H G → imm_hb G ⊆ imm_hb H" (proof (lw_cl (lw_u lw_po lw_sw))))
		(theorem F pub lowers_eco ((H G class)) #"lowers H G → imm_eco G ⊆ imm_eco H"
			(proof (lw_u (lw_u lw_rf (lw_c lw_mo (lw_o lw_rf))) (lw_c lw_fr (lw_o lw_rf)))))
		(theorem F lw_bob ((H G class)) #"lowers H G → imm_bob G ⊆ imm_bob H"
			(proof (lw_u (lw_u (lw_u (lw_u (lw_c lw_po (lw_i lw_Wrel)) (lw_c (lw_i lw_Racq) lw_po)) (lw_c lw_po (lw_i lw_F))) (lw_c (lw_i lw_F) lw_po)) (lw_c (lw_i lw_Wrel) (lw_c lw_po_loc (lw_i lw_W))))))
		(theorem F lw_deps ((H G class)) #"lowers H G → imm_deps G ⊆ imm_deps H"
			(proof (lw_u (lw_u (lw_u (lw_u lw_data lw_ctrl) (lw_c lw_addr (lw_o lw_po))) lw_casdep) (lw_c (lw_i lw_Rex) lw_po))))
		(theorem F lw_ppo ((H G class)) #"lowers H G → imm_ppo G ⊆ imm_ppo H"
			(proof (lw_c (lw_i lw_R) (lw_c (lw_cl (lw_u lw_deps lw_rfi)) (lw_i lw_W)))))
		(theorem F lw_detour ((H G class)) #"lowers H G → imm_detour G ⊆ imm_detour H" (proof (lw_n (lw_c lw_moe lw_rfe) lw_po)))
		(theorem F lw_psc ((H G class)) #"lowers H G → imm_psc G ⊆ imm_psc H"
			(proof (lw_c (lw_i lw_Fsc) (lw_c lowers_hb (lw_c lowers_eco (lw_c lowers_hb (lw_i lw_Fsc)))))))
		(theorem F pub lowers_ar ((H G class)) #"lowers H G → imm_ar G ⊆ imm_ar H"
			(proof (lw_u (lw_u (lw_u (lw_u (lw_u lw_rfe lw_bob) lw_ppo) lw_detour) lw_psc) (lw_c (lw_i lw_Wstrong) (lw_c lw_po (lw_i lw_W))))))
		# `G` is well formed: `po`
		(theorem F lw_wf_po ((H G class)) #"lowers H G ∧ ex_wf H → wf_po G"
			(proof
				(oh #"ex_wf H → strict_order (ex_E H) (ex_po H)" ex_po_order)
				(ih #"ex_wf H → irreflexive (ex_po H)" ex_po_irreflexive)
				(on #"ex_po G = keep (ex_E G) (ex_po H) → relation_on (ex_E G) (ex_po G)" lw_kept_on)
				(o1 #"lowers H G → relation_on (ex_E G) (ex_po G)" (by taut on (lowers H G) (lowers_relations H G)))
				(sp #"lowers H G → ex_po G ⊆ ex_po H" lw_po)
				(is #"ex_po G ⊆ ex_po H → irreflexive (ex_po H) → irreflexive (ex_po G)" irreflexive_sub)
				(tr #"strict_order (ex_E H) (ex_po H) → related (ex_po H) x y ∧ related (ex_po H) y z → related (ex_po H) x z" strict_order_trans)
				(pxy #"lowers H G → (related (ex_po G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_po H) x y)" lw_po_at)
				(pyx #"lowers H G → (related (ex_po G) y x ↔ (y ∈ ex_E G ∧ x ∈ ex_E G) ∧ related (ex_po H) y x)" lw_po_at)
				(pyz #"lowers H G → (related (ex_po G) y z ↔ (y ∈ ex_E G ∧ z ∈ ex_E G) ∧ related (ex_po H) y z)" lw_po_at)
				(pxz #"lowers H G → (related (ex_po G) x z ↔ (x ∈ ex_E G ∧ z ∈ ex_E G) ∧ related (ex_po H) x z)" lw_po_at)
				(k1 #"lowers H G ∧ ex_wf H → (related (ex_po G) x y ∧ related (ex_po G) y z → related (ex_po G) x z)" (by taut oh tr pxy pyz pxz))
				(tv #"lowers H G ∧ ex_wf H → transitive (ex_po G)" (!! iald x (!! iald y (!! iald z k1))))
				(p1 #"lowers H G ∧ ex_wf H → strict_order (ex_E G) (ex_po G)" (by taut ih o1 sp is tv (strict_order (ex_E G) (ex_po G))))
				(tg1 #"x ∈ ex_thread G t ↔ x ∈ ex_E G ∧ ex_tid G x = t" in_ex_thread)
				(tg2 #"y ∈ ex_thread G t ↔ y ∈ ex_E G ∧ ex_tid G y = t" in_ex_thread)
				(th1 #"x ∈ ex_thread H t ↔ x ∈ ex_E H ∧ ex_tid H x = t" in_ex_thread)
				(th2 #"y ∈ ex_thread H t ↔ y ∈ ex_E H ∧ ex_tid H y = t" in_ex_thread)
				(ix #"lowers H G → x ∈ ex_E G → x ∈ ex_E H" lw_in)
				(iy #"lowers H G → y ∈ ex_E G → y ∈ ex_E H" lw_in)
				(tx #"lowers H G → x ∈ ex_E G → ex_tid G x = ex_tid H x" lw_tid_eq)
				(ty #"lowers H G → y ∈ ex_E G → ex_tid G y = ex_tid H y" lw_tid_eq)
				(q1 #"ex_tid G x = ex_tid H x → ex_tid G x = t → ex_tid H x = t" Teqtr3)
				(q2 #"ex_tid G y = ex_tid H y → ex_tid G y = t → ex_tid H y = t" Teqtr3)
				(m1 #"lowers H G → x ∈ ex_thread G t → x ∈ ex_E G ∧ x ∈ ex_thread H t" (by taut tg1 th1 ix tx q1))
				(m2 #"lowers H G → y ∈ ex_thread G t → y ∈ ex_E G ∧ y ∈ ex_thread H t" (by taut tg2 th2 iy ty q2))
				(tt #"ex_wf H → ¬ t = tid_init → total_on (ex_thread H t) (ex_po H)" ex_po_total)
				(to #"total_on (ex_thread H t) (ex_po H) → x ∈ ex_thread H t ∧ y ∈ ex_thread H t ∧ ¬ x = y → related (ex_po H) x y ∨ related (ex_po H) y x" total_on_at)
				(k2 #"(lowers H G ∧ ex_wf H) ∧ ¬ t = tid_init → (x ∈ ex_thread G t ∧ y ∈ ex_thread G t ∧ ¬ x = y → related (ex_po G) x y ∨ related (ex_po G) y x)" (by taut m1 m2 tt to pxy pyx))
				(g2 #"(lowers H G ∧ ex_wf H) ∧ ¬ t = tid_init → total_on (ex_thread G t) (ex_po G)" (!! iald x (!! iald y k2)))
				(j2 #"lowers H G ∧ ex_wf H → (¬ t = tid_init → total_on (ex_thread G t) (ex_po G))" (by taut g2))
				(p2 #"lowers H G ∧ ex_wf H → ∀ t (¬ t = tid_init → total_on (ex_thread G t) (ex_po G))" (!! iald t j2))
				(ni #"lowers H G → ¬ x ∈ ex_init G" lowers_no_init)
				(k3 #"lowers H G ∧ ex_wf H → (x ∈ ex_init G ∧ y ∈ ex_E G ∧ ¬ y ∈ ex_init G → related (ex_po G) x y)" (by taut ni))
				(p3 #"lowers H G ∧ ex_wf H → ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_E G ∧ ¬ y ∈ ex_init G → related (ex_po G) x y)" (!! iald x (!! iald y k3)))
				(pt #"ex_wf H → related (ex_po H) x y → (x ∈ ex_init H ∧ ¬ y ∈ ex_init H) ∨ ex_tid H x = ex_tid H y" ex_po_tid)
				(nh #"lowers H G → x ∈ ex_E G → ¬ x ∈ ex_init H" lw_not_init)
				(ti #"lowers H G → x ∈ ex_E G ∧ y ∈ ex_E G → (ex_tid G x = ex_tid G y ↔ ex_tid H x = ex_tid H y)" lw_tid)
				(k4 #"lowers H G ∧ ex_wf H → (related (ex_po G) x y → (x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y)" (by taut pxy pt nh ti))
				(p4 #"lowers H G ∧ ex_wf H → ∀ x ∀ y (related (ex_po G) x y → (x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y)" (!! iald x (!! iald y k4)))
				(v #"wf_po G ↔ strict_order (ex_E G) (ex_po G) ∧ ∀ t (¬ t = tid_init → total_on (ex_thread G t) (ex_po G)) ∧ ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_E G ∧ ¬ y ∈ ex_init G → related (ex_po G) x y) ∧ ∀ x ∀ y (related (ex_po G) x y → (x ∈ ex_init G ∧ ¬ y ∈ ex_init G) ∨ ex_tid G x = ex_tid G y)" Lbiid)
				(by taut p1 p2 p3 p4 v)))
		# `G` has no init events
		(theorem F lw_wf_init ((H G class)) #"lowers H G → wf_init G"
			(proof
				(nx #"lowers H G → ¬ x ∈ ex_init G" lowers_no_init)
				(k1 #"lowers H G → (x ∈ ex_init G → x ∈ ex_W G)" (by taut nx))
				(p1 #"lowers H G → ex_init G ⊆ ex_W G" (!! iald x k1))
				(k2 #"lowers H G → (x ∈ ex_init G ∧ y ∈ ex_init G ∧ ex_loc G x = ex_loc G y → x = y)" (by taut nx))
				(p2 #"lowers H G → ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_init G ∧ ex_loc G x = ex_loc G y → x = y)" (!! iald x (!! iald y k2)))
				(v #"wf_init G ↔ ex_init G ⊆ ex_W G ∧ ∀ x ∀ y (x ∈ ex_init G ∧ y ∈ ex_init G ∧ ex_loc G x = ex_loc G y → x = y)" Lbiid)
				(by taut p1 p2 v)))
		# `rf`: the location and the value are those of `lowers_reads`
		(theorem F lw_wf_rf ((H G class)) #"lowers H G ∧ ex_wf H → wf_rf G"
			(proof
				(on #"ex_rf G = keep (ex_E G) (ex_rf H) → relation_on (ex_E G) (ex_rf G)" lw_kept_on)
				(p1 #"lowers H G ∧ ex_wf H → relation_on (ex_E G) (ex_rf G)" (by taut on (lowers H G) (lowers_relations H G)))
				(rxy #"lowers H G → (related (ex_rf G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_rf H) x y)" lw_rf_at)
				(rxz #"lowers H G → (related (ex_rf G) x z ↔ (x ∈ ex_E G ∧ z ∈ ex_E G) ∧ related (ex_rf H) x z)" lw_rf_at)
				(ryz #"lowers H G → (related (ex_rf G) y z ↔ (y ∈ ex_E G ∧ z ∈ ex_E G) ∧ related (ex_rf H) y z)" lw_rf_at)
				(ra #"ex_wf H → related (ex_rf H) x y → (x ∈ ex_W H ∧ y ∈ ex_R H) ∧ (ex_loc H x = ex_loc H y ∧ ex_val H x = ex_val H y)" ex_rf_at)
				(wx #"lowers H G → (x ∈ ex_W G → x ∈ ex_W H) ∧ (x ∈ ex_E G → x ∈ ex_W H → x ∈ ex_W G)" lw_W_at)
				(ry #"lowers H G → (y ∈ ex_R G → y ∈ ex_R H) ∧ (y ∈ ex_E G → y ∈ ex_R H → y ∈ ex_R G)" lw_R_at)
				(rd #"lowers H G → related (ex_rf H) x y ∧ y ∈ ex_E G → x ∈ ex_E G ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y)" lw_reads)
				(k2 #"lowers H G ∧ ex_wf H → (related (ex_rf G) x y → (x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y))" (by taut rxy ra wx ry rd))
				(p2 #"lowers H G ∧ ex_wf H → ∀ x ∀ y (related (ex_rf G) x y → (x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y))" (!! iald x (!! iald y k2)))
				(un #"ex_wf H → related (ex_rf H) x z ∧ related (ex_rf H) y z → x = y" ex_rf_unique)
				(k3 #"lowers H G ∧ ex_wf H → (related (ex_rf G) x z ∧ related (ex_rf G) y z → x = y)" (by taut rxz ryz un))
				(p3 #"lowers H G ∧ ex_wf H → ∀ x ∀ y ∀ z (related (ex_rf G) x z ∧ related (ex_rf G) y z → x = y)" (!! iald x (!! iald y (!! iald z k3))))
				(ti #"lowers H G → x ∈ ex_E G ∧ y ∈ ex_E G → (ex_tid G x = ex_tid G y ↔ ex_tid H x = ex_tid H y)" lw_tid)
				(rp #"ex_wf H → related (ex_rf H) x y ∧ ex_tid H x = ex_tid H y → related (ex_po H) x y" ex_rf_po)
				(pxy #"lowers H G → (related (ex_po G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_po H) x y)" lw_po_at)
				(k4 #"lowers H G ∧ ex_wf H → (related (ex_rf G) x y ∧ ex_tid G x = ex_tid G y → related (ex_po G) x y)" (by taut rxy ti rp pxy))
				(p4 #"lowers H G ∧ ex_wf H → ∀ x ∀ y (related (ex_rf G) x y ∧ ex_tid G x = ex_tid G y → related (ex_po G) x y)" (!! iald x (!! iald y k4)))
				(v #"wf_rf G ↔ relation_on (ex_E G) (ex_rf G) ∧ ∀ x ∀ y (related (ex_rf G) x y → (x ∈ ex_W G ∧ y ∈ ex_R G) ∧ (ex_loc G x = ex_loc G y ∧ ex_val G x = ex_val G y)) ∧ ∀ x ∀ y ∀ z (related (ex_rf G) x z ∧ related (ex_rf G) y z → x = y) ∧ ∀ x ∀ y (related (ex_rf G) x y ∧ ex_tid G x = ex_tid G y → related (ex_po G) x y)" Lbiid)
				(by taut p1 p2 p3 p4 v)))
		# `mo` of `G` is between writes of `G`
		(theorem F lw_mo_writes ((H G class) (a b set)) #"lowers H G ∧ ex_wf H → related (ex_mo G) a b → a ∈ ex_W G ∧ b ∈ ex_W G"
			(proof
				(m #"lowers H G → (related (ex_mo G) a b ↔ ((a ∈ ex_E G ∧ b ∈ ex_E G) ∧ related (ex_mo H) a b) ∧ ((a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ex_loc G a = ex_loc G b))" lw_mo_at)
				(oh #"ex_wf H → strict_order (ex_W H) (ex_mo H)" ex_mo_order)
				(so #"strict_order (ex_W H) (ex_mo H) → related (ex_mo H) a b → a ∈ ex_W H ∧ b ∈ ex_W H" strict_order_on)
				(wta #"lowers H G → (a ∈ ex_W G → a ∈ ex_W H) ∧ (a ∈ ex_E G → a ∈ ex_W H → a ∈ ex_W G)" lw_W_at)
				(wtb #"lowers H G → (b ∈ ex_W G → b ∈ ex_W H) ∧ (b ∈ ex_E G → b ∈ ex_W H → b ∈ ex_W G)" lw_W_at)
				(by taut m oh so wta wtb)))
		# `mo`: total, as 2 writes of 1 location of `G` are of 1 location of `H`
		(theorem F lw_wf_mo ((H G class)) #"lowers H G ∧ ex_wf H → wf_mo G"
			(proof
				(mk #"lowers H G → ex_mo G ⊆ keep (ex_E G) (ex_mo H)" lw_mo_kept)
				(ko #"relation_on (ex_E G) (keep (ex_E G) (ex_mo H))" lw_keep_on)
				(o1 #"relation_on (ex_E G) (keep (ex_E G) (ex_mo H)) → ex_mo G ⊆ keep (ex_E G) (ex_mo H) → relation_on (ex_E G) (ex_mo G)" relation_on_sub)
				(mw #"lowers H G ∧ ex_wf H → related (ex_mo G) x y → x ∈ ex_W G ∧ y ∈ ex_W G" lw_mo_writes)
				(rr #"related (restrict (ex_mo G) (ex_W G)) x y ↔ related (ex_mo G) x y ∧ x ∈ ex_W G ∧ y ∈ ex_W G" related_restrict)
				(k0 #"lowers H G ∧ ex_wf H → (related (ex_mo G) x y → related (restrict (ex_mo G) (ex_W G)) x y)" (by taut mw rr))
				(a0 #"lowers H G ∧ ex_wf H → ∀ x ∀ y (related (ex_mo G) x y → related (restrict (ex_mo G) (ex_W G)) x y)" (!! iald x (!! iald y k0)))
				(ss #"relation_on (ex_E G) (ex_mo G) → ∀ x ∀ y (related (ex_mo G) x y → related (restrict (ex_mo G) (ex_W G)) x y) → ex_mo G ⊆ restrict (ex_mo G) (ex_W G)" sub_of_related)
				(ro #"relation_on (ex_W G) (restrict (ex_mo G) (ex_W G))" relation_on_restrict)
				(o2 #"relation_on (ex_W G) (restrict (ex_mo G) (ex_W G)) → ex_mo G ⊆ restrict (ex_mo G) (ex_W G) → relation_on (ex_W G) (ex_mo G)" relation_on_sub)
				(on #"lowers H G ∧ ex_wf H → relation_on (ex_W G) (ex_mo G)" (by taut mk ko o1 a0 ss ro o2))
				(oh #"ex_wf H → strict_order (ex_W H) (ex_mo H)" ex_mo_order)
				(sm #"lowers H G → ex_mo G ⊆ ex_mo H" lw_mo)
				(is #"ex_mo G ⊆ ex_mo H → irreflexive (ex_mo H) → irreflexive (ex_mo G)" irreflexive_sub)
				(ir #"lowers H G ∧ ex_wf H → irreflexive (ex_mo G)" (by taut oh sm is (strict_order (ex_W H) (ex_mo H))))
				(tr #"strict_order (ex_W H) (ex_mo H) → related (ex_mo H) x y ∧ related (ex_mo H) y z → related (ex_mo H) x z" strict_order_trans)
				(mxy #"lowers H G → (related (ex_mo G) x y ↔ ((x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_mo H) x y) ∧ ((x ∈ ex_access G ∧ y ∈ ex_access G) ∧ ex_loc G x = ex_loc G y))" lw_mo_at)
				(myx #"lowers H G → (related (ex_mo G) y x ↔ ((y ∈ ex_E G ∧ x ∈ ex_E G) ∧ related (ex_mo H) y x) ∧ ((y ∈ ex_access G ∧ x ∈ ex_access G) ∧ ex_loc G y = ex_loc G x))" lw_mo_at)
				(myz #"lowers H G → (related (ex_mo G) y z ↔ ((y ∈ ex_E G ∧ z ∈ ex_E G) ∧ related (ex_mo H) y z) ∧ ((y ∈ ex_access G ∧ z ∈ ex_access G) ∧ ex_loc G y = ex_loc G z))" lw_mo_at)
				(mxz #"lowers H G → (related (ex_mo G) x z ↔ ((x ∈ ex_E G ∧ z ∈ ex_E G) ∧ related (ex_mo H) x z) ∧ ((x ∈ ex_access G ∧ z ∈ ex_access G) ∧ ex_loc G x = ex_loc G z))" lw_mo_at)
				(q1 #"ex_loc G x = ex_loc G y → ex_loc G y = ex_loc G z → ex_loc G x = ex_loc G z" Teqtr)
				(k1 #"lowers H G ∧ ex_wf H → (related (ex_mo G) x y ∧ related (ex_mo G) y z → related (ex_mo G) x z)" (by taut oh tr mxy myz mxz q1))
				(tv #"lowers H G ∧ ex_wf H → transitive (ex_mo G)" (!! iald x (!! iald y (!! iald z k1))))
				(p1 #"lowers H G ∧ ex_wf H → strict_order (ex_W G) (ex_mo G)" (by taut on ir tv (strict_order (ex_W G) (ex_mo G))))
				(k2 #"lowers H G ∧ ex_wf H → (related (ex_mo G) x y → ex_loc G x = ex_loc G y)" (by taut mxy))
				(p2 #"lowers H G ∧ ex_wf H → ∀ x ∀ y (related (ex_mo G) x y → ex_loc G x = ex_loc G y)" (!! iald x (!! iald y k2)))
				(wtx #"lowers H G → (x ∈ ex_W G → x ∈ ex_W H) ∧ (x ∈ ex_E G → x ∈ ex_W H → x ∈ ex_W G)" lw_W_at)
				(wty #"lowers H G → (y ∈ ex_W G → y ∈ ex_W H) ∧ (y ∈ ex_E G → y ∈ ex_W H → y ∈ ex_W G)" lw_W_at)
				(ax #"x ∈ ex_access G ↔ x ∈ ex_R G ∨ x ∈ ex_W G" in_ex_access)
				(ay #"y ∈ ex_access G ↔ y ∈ ex_R G ∨ y ∈ ex_W G" in_ex_access)
				(wx #"x ∈ ex_W G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_write" in_ex_W)
				(wy #"y ∈ ex_W G ↔ y ∈ ex_E G ∧ ex_kind G y = kind_write" in_ex_W)
				(pl #"lowers H G → x ∈ ex_access G ∧ y ∈ ex_access G ∧ ex_loc G x = ex_loc G y → ex_loc H x = ex_loc H y" lw_placed)
				(tot #"ex_wf H → x ∈ ex_W H ∧ y ∈ ex_W H ∧ ex_loc H x = ex_loc H y ∧ ¬ x = y → related (ex_mo H) x y ∨ related (ex_mo H) y x" ex_mo_total)
				(j3 #"lowers H G ∧ ex_wf H → (x ∈ ex_W G ∧ y ∈ ex_W G ∧ ex_loc G x = ex_loc G y ∧ ¬ x = y → related (ex_mo H) x y ∨ related (ex_mo H) y x)" (by taut wtx wty ax ay pl tot))
				(q2 #"ex_loc G x = ex_loc G y → ex_loc G y = ex_loc G x" Teqcom)
				(k3 #"lowers H G ∧ ex_wf H → (x ∈ ex_W G ∧ y ∈ ex_W G ∧ ex_loc G x = ex_loc G y ∧ ¬ x = y → related (ex_mo G) x y ∨ related (ex_mo G) y x)" (by taut j3 ax ay wx wy q2 mxy myx))
				(p3 #"lowers H G ∧ ex_wf H → ∀ x ∀ y (x ∈ ex_W G ∧ y ∈ ex_W G ∧ ex_loc G x = ex_loc G y ∧ ¬ x = y → related (ex_mo G) x y ∨ related (ex_mo G) y x)" (!! iald x (!! iald y k3)))
				(v #"wf_mo G ↔ strict_order (ex_W G) (ex_mo G) ∧ ∀ x ∀ y (related (ex_mo G) x y → ex_loc G x = ex_loc G y) ∧ ∀ x ∀ y (x ∈ ex_W G ∧ y ∈ ex_W G ∧ ex_loc G x = ex_loc G y ∧ ¬ x = y → related (ex_mo G) x y ∨ related (ex_mo G) y x)" Lbiid)
				(by taut p1 p2 p3 v)))
		# `rmw`: an update of `G` is one of `H`, with nothing of `G` between
		(theorem F lw_wf_rmw ((H G class)) #"lowers H G ∧ ex_wf H → wf_rmw G"
			(proof
				(on #"ex_rmw G = keep (ex_E G) (ex_rmw H) → relation_on (ex_E G) (ex_rmw G)" lw_kept_on)
				(p1 #"lowers H G ∧ ex_wf H → relation_on (ex_E G) (ex_rmw G)" (by taut on (lowers H G) (lowers_relations H G)))
				(uxy #"lowers H G → (related (ex_rmw G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_rmw H) x y)" lw_rmw_at)
				(ra #"ex_wf H → related (ex_rmw H) x y → (x ∈ ex_Rex H ∧ y ∈ ex_Wex H) ∧ (related (immediate (ex_po H)) x y ∧ ex_loc H x = ex_loc H y)" ex_rmw_at)
				(xx #"lowers H G → (x ∈ ex_Rex G → x ∈ ex_Rex H) ∧ (x ∈ ex_E G → x ∈ ex_Rex H → x ∈ ex_Rex G)" lw_Rex_at)
				(xy #"lowers H G → (y ∈ ex_Wex G → y ∈ ex_Wex H) ∧ (y ∈ ex_E G → y ∈ ex_Wex H → y ∈ ex_Wex G)" lw_Wex_at)
				(ig #"related (immediate (ex_po G)) x y ↔ related (ex_po G) x y ∧ ¬ ∃ z (related (ex_po G) x z ∧ related (ex_po G) z y)" (!! related_immediate z))
				(ih #"related (immediate (ex_po H)) x y ↔ related (ex_po H) x y ∧ ¬ ∃ z (related (ex_po H) x z ∧ related (ex_po H) z y)" (!! related_immediate z))
				(pxy #"lowers H G → (related (ex_po G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_po H) x y)" lw_po_at)
				(pxz #"lowers H G → (related (ex_po G) x z ↔ (x ∈ ex_E G ∧ z ∈ ex_E G) ∧ related (ex_po H) x z)" lw_po_at)
				(pzy #"lowers H G → (related (ex_po G) z y ↔ (z ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_po H) z y)" lw_po_at)
				(bz #"lowers H G ∧ ex_wf H → (related (ex_po G) x z ∧ related (ex_po G) z y → related (ex_po H) x z ∧ related (ex_po H) z y)" (by taut pxz pzy))
				(bt #"lowers H G ∧ ex_wf H → (∃ z (related (ex_po G) x z ∧ related (ex_po G) z y) → ∃ z (related (ex_po H) x z ∧ related (ex_po H) z y))" (!! eximd z bz))
				(mi #"lowers H G ∧ ex_wf H → (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (immediate (ex_po H)) x y → related (immediate (ex_po G)) x y" (by taut ig ih pxy bt))
				(up #"lowers H G → related (ex_rmw H) x y → (x ∈ ex_E G ↔ y ∈ ex_E G) ∧ (x ∈ ex_E G → ex_loc G x = ex_loc G y)" lw_updates)
				(k2 #"lowers H G ∧ ex_wf H → (related (ex_rmw G) x y → (x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x y ∧ ex_loc G x = ex_loc G y))" (by taut uxy ra xx xy mi up))
				(p2 #"lowers H G ∧ ex_wf H → ∀ x ∀ y (related (ex_rmw G) x y → (x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x y ∧ ex_loc G x = ex_loc G y))" (!! iald x (!! iald y k2)))
				(ew #"ex_wf H → y ∈ ex_Wex H → ∃ x related (ex_rmw H) x y" ex_Wex_rmw)
				(wy #"y ∈ ex_Wex G ↔ y ∈ ex_W G ∧ ex_excl G y = excl_yes" in_ex_Wex)
				(wk #"y ∈ ex_W G ↔ y ∈ ex_E G ∧ ex_kind G y = kind_write" in_ex_W)
				(ri #"lowers H G ∧ y ∈ ex_E G → related (ex_rmw H) x y → related (ex_rmw G) x y" lw_rmw_in)
				(rx #"lowers H G ∧ y ∈ ex_E G → (∃ x related (ex_rmw H) x y → ∃ x related (ex_rmw G) x y)" (!! eximd x ri))
				(k3 #"lowers H G ∧ ex_wf H → (y ∈ ex_Wex G → ∃ x related (ex_rmw G) x y)" (by taut ew wy wk xy rx))
				(p3 #"lowers H G ∧ ex_wf H → ∀ y (y ∈ ex_Wex G → ∃ x related (ex_rmw G) x y)" (!! iald y k3))
				(ea #"ex_wf H → x ∈ ex_E H → ex_excl H x = excl_no ∨ (ex_excl H x = excl_yes ∧ x ∈ ex_access H)" ex_excl_at)
				(ix #"lowers H G → x ∈ ex_E G → x ∈ ex_E H" lw_in)
				(ex #"lowers H G → x ∈ ex_E G → ex_excl G x = ex_excl H x" lw_excl_eq)
				(c1 #"ex_excl G x = ex_excl H x → (ex_excl G x = excl_no ↔ ex_excl H x = excl_no)" (by congr))
				(c2 #"ex_excl G x = ex_excl H x → (ex_excl G x = excl_yes ↔ ex_excl H x = excl_yes)" (by congr))
				(ac #"lowers H G → (x ∈ ex_access G → x ∈ ex_access H) ∧ (x ∈ ex_E G → x ∈ ex_access H → x ∈ ex_access G)" lw_access)
				(k4 #"lowers H G ∧ ex_wf H → (x ∈ ex_E G → ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G))" (by taut ea ix ex c1 c2 ac))
				(p4 #"lowers H G ∧ ex_wf H → ∀ x (x ∈ ex_E G → ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G))" (!! iald x k4))
				(v #"wf_rmw G ↔ relation_on (ex_E G) (ex_rmw G) ∧ ∀ x ∀ y (related (ex_rmw G) x y → (x ∈ ex_Rex G ∧ y ∈ ex_Wex G) ∧ (related (immediate (ex_po G)) x y ∧ ex_loc G x = ex_loc G y)) ∧ ∀ y (y ∈ ex_Wex G → ∃ x related (ex_rmw G) x y) ∧ ∀ x (x ∈ ex_E G → ex_excl G x = excl_no ∨ (ex_excl G x = excl_yes ∧ x ∈ ex_access G))" Lbiid)
				(by taut p1 p2 p3 p4 v)))
		(theorem F lw_wf_orders ((H G class)) #"lowers H G ∧ ex_wf H → wf_orders G"
			(proof
				(ol #"ex_wf H → x ∈ ex_E H → is_order (ex_ord H x)" ex_ord_listed)
				(ns #"ex_wf H → x ∈ ex_access H → ¬ ex_ord H x = ord_sc" access_not_sc)
				(ix #"lowers H G → x ∈ ex_E G → x ∈ ex_E H" lw_in)
				(ox #"lowers H G → x ∈ ex_E G → ex_ord G x = ex_ord H x" lw_ord_eq)
				(c1 #"ex_ord G x = ex_ord H x → (is_order (ex_ord G x) ↔ is_order (ex_ord H x))" (by congr))
				(c2 #"ex_ord G x = ex_ord H x → (ex_ord G x = ord_sc ↔ ex_ord H x = ord_sc)" (by congr))
				(ac #"lowers H G → (x ∈ ex_access G → x ∈ ex_access H) ∧ (x ∈ ex_E G → x ∈ ex_access H → x ∈ ex_access G)" lw_access)
				(k #"lowers H G ∧ ex_wf H → (x ∈ ex_E G → is_order (ex_ord G x) ∧ (x ∈ ex_access G → ¬ ex_ord G x = ord_sc))" (by taut ol ns ix ox c1 c2 ac))
				(!! iald x k)))
		(theorem F lw_ex_wf ((H G class)) #"lowers H G ∧ ex_wf H → ex_wf G"
			(proof
				(ev #"lowers H G → ex_E G ⊆ ex_E H ∧ wf_labels G" lw_events)
				(fh #"ex_wf H → finite (ex_E H)" ex_finite)
				(fs #"finite (ex_E H) → ex_E G ⊆ ex_E H → finite (ex_E G)" finite_sub)
				(w1 #"lowers H G ∧ ex_wf H → wf_po G" lw_wf_po)
				(w2 #"lowers H G → wf_init G" lw_wf_init)
				(w3 #"lowers H G ∧ ex_wf H → wf_rf G" lw_wf_rf)
				(w4 #"lowers H G ∧ ex_wf H → wf_mo G" lw_wf_mo)
				(w5 #"lowers H G ∧ ex_wf H → wf_rmw G" lw_wf_rmw)
				(w6 #"lowers H G ∧ ex_wf H → wf_orders G" lw_wf_orders)
				(by taut ev fh fs w1 w2 w3 w4 w5 w6 (ex_wf G))))
		# What IMM asks of the dependencies
		(theorem F lw_wf_data ((H G class))
			#"lowers H G ∧ imm_wf H → imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))"
			(proof
				(d #"lowers H G → (related (imm_data G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (imm_data H) x y)" lw_data_at)
				(da #"imm_wf H → related (imm_data H) x y → x ∈ ex_R H ∧ (related (ex_po H) x y ∧ y ∈ ex_W H)" imm_data_at)
				(rx #"lowers H G → (x ∈ ex_R G → x ∈ ex_R H) ∧ (x ∈ ex_E G → x ∈ ex_R H → x ∈ ex_R G)" lw_R_at)
				(wy #"lowers H G → (y ∈ ex_W G → y ∈ ex_W H) ∧ (y ∈ ex_E G → y ∈ ex_W H → y ∈ ex_W G)" lw_W_at)
				(pxy #"lowers H G → (related (ex_po G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_po H) x y)" lw_po_at)
				(t1 #"related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))) x y ↔ x ∈ ex_R G ∧ related (compose (ex_po G) (identity_on (ex_W G))) x y" related_identity_compose)
				(t2 #"related (compose (ex_po G) (identity_on (ex_W G))) x y ↔ related (ex_po G) x y ∧ y ∈ ex_W G" related_compose_identity)
				(k #"lowers H G ∧ imm_wf H → (related (imm_data G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))) x y)" (by taut d da rx wy pxy t1 t2))
				(al #"lowers H G ∧ imm_wf H → ∀ x ∀ y (related (imm_data G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))) x y)" (!! iald x (!! iald y k)))
				(on #"imm_data G = keep (ex_E G) (imm_data H) → relation_on (ex_E G) (imm_data G)" lw_kept_on)
				(ss #"relation_on (ex_E G) (imm_data G) → ∀ x ∀ y (related (imm_data G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))) x y) → imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))" sub_of_related)
				(by taut al on ss (lowers H G) (lowers_relations H G))))
		(theorem F lw_wf_addr ((H G class))
			#"lowers H G ∧ imm_wf H → imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))"
			(proof
				(d #"lowers H G → (related (imm_addr G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (imm_addr H) x y)" lw_addr_at)
				(da #"imm_wf H → related (imm_addr H) x y → x ∈ ex_R H ∧ (related (ex_po H) x y ∧ y ∈ ex_access H)" imm_addr_at)
				(rx #"lowers H G → (x ∈ ex_R G → x ∈ ex_R H) ∧ (x ∈ ex_E G → x ∈ ex_R H → x ∈ ex_R G)" lw_R_at)
				(ay #"lowers H G → (y ∈ ex_access G → y ∈ ex_access H) ∧ (y ∈ ex_E G → y ∈ ex_access H → y ∈ ex_access G)" lw_access)
				(pxy #"lowers H G → (related (ex_po G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_po H) x y)" lw_po_at)
				(t1 #"related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))) x y ↔ x ∈ ex_R G ∧ related (compose (ex_po G) (identity_on (ex_access G))) x y" related_identity_compose)
				(t2 #"related (compose (ex_po G) (identity_on (ex_access G))) x y ↔ related (ex_po G) x y ∧ y ∈ ex_access G" related_compose_identity)
				(k #"lowers H G ∧ imm_wf H → (related (imm_addr G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))) x y)" (by taut d da rx ay pxy t1 t2))
				(al #"lowers H G ∧ imm_wf H → ∀ x ∀ y (related (imm_addr G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))) x y)" (!! iald x (!! iald y k)))
				(on #"imm_addr G = keep (ex_E G) (imm_addr H) → relation_on (ex_E G) (imm_addr G)" lw_kept_on)
				(ss #"relation_on (ex_E G) (imm_addr G) → ∀ x ∀ y (related (imm_addr G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))) x y) → imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))" sub_of_related)
				(by taut al on ss (lowers H G) (lowers_relations H G))))
		(theorem F lw_wf_ctrl ((H G class))
			#"lowers H G ∧ imm_wf H → imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G) ∧ compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G"
			(proof
				(d #"lowers H G → (related (imm_ctrl G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (imm_ctrl H) x y)" lw_ctrl_at)
				(dz #"lowers H G → (related (imm_ctrl G) x z ↔ (x ∈ ex_E G ∧ z ∈ ex_E G) ∧ related (imm_ctrl H) x z)" lw_ctrl_at)
				(da #"imm_wf H → related (imm_ctrl H) x y → x ∈ ex_R H ∧ related (ex_po H) x y" imm_ctrl_at)
				(rx #"lowers H G → (x ∈ ex_R G → x ∈ ex_R H) ∧ (x ∈ ex_E G → x ∈ ex_R H → x ∈ ex_R G)" lw_R_at)
				(pxy #"lowers H G → (related (ex_po G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_po H) x y)" lw_po_at)
				(pzy #"lowers H G → (related (ex_po G) z y ↔ (z ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_po H) z y)" lw_po_at)
				(t1 #"related (compose (identity_on (ex_R G)) (ex_po G)) x y ↔ x ∈ ex_R G ∧ related (ex_po G) x y" related_identity_compose)
				(k #"lowers H G ∧ imm_wf H → (related (imm_ctrl G) x y → related (compose (identity_on (ex_R G)) (ex_po G)) x y)" (by taut d da rx pxy t1))
				(al #"lowers H G ∧ imm_wf H → ∀ x ∀ y (related (imm_ctrl G) x y → related (compose (identity_on (ex_R G)) (ex_po G)) x y)" (!! iald x (!! iald y k)))
				(on #"imm_ctrl G = keep (ex_E G) (imm_ctrl H) → relation_on (ex_E G) (imm_ctrl G)" lw_kept_on)
				(ss #"relation_on (ex_E G) (imm_ctrl G) → ∀ x ∀ y (related (imm_ctrl G) x y → related (compose (identity_on (ex_R G)) (ex_po G)) x y) → imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G)" sub_of_related)
				(cp #"imm_wf H → related (imm_ctrl H) x z ∧ related (ex_po H) z y → related (imm_ctrl H) x y" imm_ctrl_po)
				(j #"lowers H G ∧ imm_wf H → (related (imm_ctrl G) x z ∧ related (ex_po G) z y → related (imm_ctrl G) x y)" (by taut d dz pzy cp))
				(g #"(lowers H G ∧ imm_wf H) ∧ ∃ z (related (imm_ctrl G) x z ∧ related (ex_po G) z y) → related (imm_ctrl G) x y" (imp (!! opsElim z j)))
				(s2 #"lowers H G ∧ imm_wf H → compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G" (!! relation_sub x y g))
				(by taut al on ss s2 (lowers H G) (lowers_relations H G))))
		(theorem F lw_wf_casdep ((H G class))
			#"lowers H G ∧ imm_wf H → imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))"
			(proof
				(d #"lowers H G → (related (imm_casdep G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (imm_casdep H) x y)" lw_casdep_at)
				(da #"imm_wf H → related (imm_casdep H) x y → x ∈ ex_R H ∧ (related (ex_po H) x y ∧ y ∈ ex_Rex H)" imm_casdep_at)
				(rx #"lowers H G → (x ∈ ex_R G → x ∈ ex_R H) ∧ (x ∈ ex_E G → x ∈ ex_R H → x ∈ ex_R G)" lw_R_at)
				(xy #"lowers H G → (y ∈ ex_Rex G → y ∈ ex_Rex H) ∧ (y ∈ ex_E G → y ∈ ex_Rex H → y ∈ ex_Rex G)" lw_Rex_at)
				(pxy #"lowers H G → (related (ex_po G) x y ↔ (x ∈ ex_E G ∧ y ∈ ex_E G) ∧ related (ex_po H) x y)" lw_po_at)
				(t1 #"related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))) x y ↔ x ∈ ex_R G ∧ related (compose (ex_po G) (identity_on (ex_Rex G))) x y" related_identity_compose)
				(t2 #"related (compose (ex_po G) (identity_on (ex_Rex G))) x y ↔ related (ex_po G) x y ∧ y ∈ ex_Rex G" related_compose_identity)
				(k #"lowers H G ∧ imm_wf H → (related (imm_casdep G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))) x y)" (by taut d da rx xy pxy t1 t2))
				(al #"lowers H G ∧ imm_wf H → ∀ x ∀ y (related (imm_casdep G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))) x y)" (!! iald x (!! iald y k)))
				(on #"imm_casdep G = keep (ex_E G) (imm_casdep H) → relation_on (ex_E G) (imm_casdep G)" lw_kept_on)
				(ss #"relation_on (ex_E G) (imm_casdep G) → ∀ x ∀ y (related (imm_casdep G) x y → related (compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))) x y) → imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))" sub_of_related)
				(by taut al on ss (lowers H G) (lowers_relations H G))))
		# A strong write of `G` has its read in `G`
		(theorem F lw_wf_strong ((H G class)) #"lowers H G ∧ imm_wf H → imm_wf_strong G"
			(proof
				(c #"imm_Wstrong G = inter_class (imm_Wstrong H) (ex_E G) → (x ∈ imm_Wstrong G ↔ x ∈ inter_class (imm_Wstrong H) (ex_E G))" (by congr))
				(i #"x ∈ inter_class (imm_Wstrong H) (ex_E G) ↔ x ∈ imm_Wstrong H ∧ x ∈ ex_E G" in_inter)
				(m #"lowers H G → (x ∈ imm_Wstrong G ↔ x ∈ imm_Wstrong H ∧ x ∈ ex_E G)" (by taut c i (lowers H G) (lowers_relations H G)))
				(sr #"imm_wf H → x ∈ imm_Wstrong H → ∃ y related (ex_rmw H) y x" imm_Wstrong_rmw)
				(ri #"lowers H G ∧ x ∈ ex_E G → related (ex_rmw H) y x → related (ex_rmw G) y x" lw_rmw_in)
				(rx #"lowers H G ∧ x ∈ ex_E G → (∃ y related (ex_rmw H) y x → ∃ y related (ex_rmw G) y x)" (!! eximd y ri))
				(k #"lowers H G ∧ imm_wf H → (x ∈ imm_Wstrong G → ∃ y related (ex_rmw G) y x)" (by taut m sr rx))
				(!! iald x k)))
		(theorem F lw_wf_modes ((H G class)) #"lowers H G ∧ imm_wf H → imm_wf_modes G"
			(proof
				(ni #"lowers H G → ¬ x ∈ ex_init G" lowers_no_init)
				(k1 #"lowers H G ∧ imm_wf H → (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx)" (by taut ni))
				(p1 #"lowers H G ∧ imm_wf H → ∀ x (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx)" (!! iald x k1))
				(fx #"lowers H G → x ∈ ex_F G → x ∈ ex_F H" lw_F_at)
				(fo #"imm_wf H → x ∈ ex_F H → at_least_acq (ex_ord H x) ∨ at_least_rel (ex_ord H x)" imm_fence_ord)
				(fg #"x ∈ ex_F G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_fence" in_ex_F)
				(ox #"lowers H G → x ∈ ex_E G → ex_ord G x = ex_ord H x" lw_ord_eq)
				(c1 #"ex_ord G x = ex_ord H x → (at_least_acq (ex_ord G x) ↔ at_least_acq (ex_ord H x))" (by congr))
				(c2 #"ex_ord G x = ex_ord H x → (at_least_rel (ex_ord G x) ↔ at_least_rel (ex_ord H x))" (by congr))
				(k2 #"lowers H G ∧ imm_wf H → (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x))" (by taut fx fo fg ox c1 c2))
				(p2 #"lowers H G ∧ imm_wf H → ∀ x (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x))" (!! iald x k2))
				(v #"imm_wf_modes G ↔ ∀ x (x ∈ ex_init G → ex_ord G x = ord_na ∨ ex_ord G x = ord_rlx) ∧ ∀ x (x ∈ ex_F G → at_least_acq (ex_ord G x) ∨ at_least_rel (ex_ord G x))" Lbiid)
				(by taut p1 p2 v)))
		(theorem F pub lowers_wf ((H G class)) #"lowers H G ∧ imm_wf H → imm_wf G"
			(proof
				(we #"imm_wf H → ex_wf H" imm_wf_ex)
				(w #"lowers H G ∧ ex_wf H → ex_wf G" lw_ex_wf)
				(d1 #"lowers H G ∧ imm_wf H → imm_data G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_W G)))" lw_wf_data)
				(d2 #"lowers H G ∧ imm_wf H → imm_addr G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_access G)))" lw_wf_addr)
				(d3 #"lowers H G ∧ imm_wf H → imm_ctrl G ⊆ compose (identity_on (ex_R G)) (ex_po G) ∧ compose (imm_ctrl G) (ex_po G) ⊆ imm_ctrl G" lw_wf_ctrl)
				(d4 #"lowers H G ∧ imm_wf H → imm_casdep G ⊆ compose (identity_on (ex_R G)) (compose (ex_po G) (identity_on (ex_Rex G)))" lw_wf_casdep)
				(s #"lowers H G ∧ imm_wf H → imm_wf_strong G" lw_wf_strong)
				(m #"lowers H G ∧ imm_wf H → imm_wf_modes G" lw_wf_modes)
				(by taut we w d1 d2 d3 d4 s m (imm_wf_deps G) (imm_wf G))))
		# A read of `G` reads from an event of `G`
		(theorem F lw_complete ((H G class)) #"lowers H G ∧ ex_complete H → ex_complete G"
			(proof
				(rx #"lowers H G → (x ∈ ex_R G → x ∈ ex_R H) ∧ (x ∈ ex_E G → x ∈ ex_R H → x ∈ ex_R G)" lw_R_at)
				(rg #"x ∈ ex_R G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_read" in_ex_R)
				(ca #"ex_complete H → x ∈ ex_R H → ∃ y related (ex_rf H) y x" ex_complete_at)
				(ri #"lowers H G ∧ x ∈ ex_E G → related (ex_rf H) y x → related (ex_rf G) y x" lw_rf_in)
				(ex #"lowers H G ∧ x ∈ ex_E G → (∃ y related (ex_rf H) y x → ∃ y related (ex_rf G) y x)" (!! eximd y ri))
				(k #"lowers H G ∧ ex_complete H → (x ∈ ex_R G → ∃ y related (ex_rf G) y x)" (by taut rx rg ca ex))
				(!! iald x k)))
		(theorem F lw_coherent ((H G class)) #"lowers H G ∧ imm_coherent H → imm_coherent G"
			(proof
				(s #"lowers H G → compose (imm_hb G) (optional (imm_eco G)) ⊆ compose (imm_hb H) (optional (imm_eco H))" (lw_c lowers_hb (lw_o lowers_eco)))
				(i #"compose (imm_hb G) (optional (imm_eco G)) ⊆ compose (imm_hb H) (optional (imm_eco H)) → irreflexive (compose (imm_hb H) (optional (imm_eco H))) → irreflexive (compose (imm_hb G) (optional (imm_eco G)))" irreflexive_sub)
				(by taut s i (imm_coherent G) (imm_coherent H))))
		(theorem F lw_atomic ((H G class)) #"lowers H G ∧ imm_atomic H → imm_atomic G"
			(proof
				(s #"lowers H G → inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ inter_class (ex_rmw H) (compose (imm_fre H) (imm_moe H))" (lw_n lw_rmw (lw_c lw_fre lw_moe)))
				(e #"inter_class (ex_rmw H) (compose (imm_fre H) (imm_moe H)) = empty_class → inter_class (ex_rmw H) (compose (imm_fre H) (imm_moe H)) ⊆ empty_class" sub_of_eq)
				(t #"inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ inter_class (ex_rmw H) (compose (imm_fre H) (imm_moe H)) ∧ inter_class (ex_rmw H) (compose (imm_fre H) (imm_moe H)) ⊆ empty_class → inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ empty_class" sub_trans)
				(z #"inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) ⊆ empty_class → inter_class (ex_rmw G) (compose (imm_fre G) (imm_moe G)) = empty_class" sub_empty)
				(by taut s e t z (imm_atomic G) (imm_atomic H))))
		(theorem F pub lowers_consistent ((H G class)) #"lowers H G ∧ imm_consistent H → imm_consistent G"
			(proof
				(w #"lowers H G ∧ imm_wf H → imm_wf G" lowers_wf)
				(c #"lowers H G ∧ ex_complete H → ex_complete G" lw_complete)
				(h #"lowers H G ∧ imm_coherent H → imm_coherent G" lw_coherent)
				(a #"lowers H G ∧ imm_atomic H → imm_atomic G" lw_atomic)
				(r #"lowers H G → imm_ar G ⊆ imm_ar H" lowers_ar)
				(y #"imm_ar G ⊆ imm_ar H → acyclic (imm_ar H) → acyclic (imm_ar G)" acyclic_sub)
				(by taut w c h a r y (imm_consistent G) (imm_consistent H))))
		(theorem F pub lowers_object ((H G class)) #"lowers H G ∧ raw_consistent H → wf_new G ∧ typed G ∧ fresh G → object_imm G"
			(proof
				(i #"raw_consistent H → imm_consistent H" raw_consistent_imm)
				(c #"lowers H G ∧ imm_consistent H → imm_consistent G" lowers_consistent)
				(by taut i c (object_imm G))))
		# An access of `H` that is an event of `G` is no fence of `H`, so it is the same access in `G`
		(theorem F pub lowers_race ((H G class) (a b set))
			#"lowers H G → ex_race H (imm_hb H) a b ∧ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ex_loc G a = ex_loc G b → ex_race G (imm_hb G) a b"
			(proof
				(r1 #"ex_race H (imm_hb H) a b ↔ (a ∈ ex_access H ∧ b ∈ ex_access H) ∧ ¬ a = b ∧ ex_loc H a = ex_loc H b ∧ (a ∈ ex_W H ∨ b ∈ ex_W H) ∧ (ex_ord H a = ord_na ∨ ex_ord H b = ord_na) ∧ ¬ related (imm_hb H) a b ∧ ¬ related (imm_hb H) b a" Lbiid)
				(r2 #"ex_race G (imm_hb G) a b ↔ (a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ¬ a = b ∧ ex_loc G a = ex_loc G b ∧ (a ∈ ex_W G ∨ b ∈ ex_W G) ∧ (ex_ord G a = ord_na ∨ ex_ord G b = ord_na) ∧ ¬ related (imm_hb G) a b ∧ ¬ related (imm_hb G) b a" Lbiid)
				(aa #"lowers H G → (a ∈ ex_access G → a ∈ ex_access H) ∧ (a ∈ ex_E G → a ∈ ex_access H → a ∈ ex_access G)" lw_access)
				(ab #"lowers H G → (b ∈ ex_access G → b ∈ ex_access H) ∧ (b ∈ ex_E G → b ∈ ex_access H → b ∈ ex_access G)" lw_access)
				(f1 #"lowers H G → ex_race H (imm_hb H) a b ∧ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ex_loc G a = ex_loc G b → (a ∈ ex_access G ∧ b ∈ ex_access G) ∧ ¬ a = b" (by taut r1 aa ab))
				(wta #"lowers H G → (a ∈ ex_W G → a ∈ ex_W H) ∧ (a ∈ ex_E G → a ∈ ex_W H → a ∈ ex_W G)" lw_W_at)
				(wtb #"lowers H G → (b ∈ ex_W G → b ∈ ex_W H) ∧ (b ∈ ex_E G → b ∈ ex_W H → b ∈ ex_W G)" lw_W_at)
				(f2 #"lowers H G → ex_race H (imm_hb H) a b ∧ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ex_loc G a = ex_loc G b → a ∈ ex_W G ∨ b ∈ ex_W G" (by taut r1 wta wtb))
				(oa #"lowers H G → a ∈ ex_E G → ex_ord G a = ex_ord H a" lw_ord_eq)
				(ob #"lowers H G → b ∈ ex_E G → ex_ord G b = ex_ord H b" lw_ord_eq)
				(ca #"ex_ord G a = ex_ord H a → (ex_ord G a = ord_na ↔ ex_ord H a = ord_na)" (by congr))
				(cb #"ex_ord G b = ex_ord H b → (ex_ord G b = ord_na ↔ ex_ord H b = ord_na)" (by congr))
				(f3 #"lowers H G → ex_race H (imm_hb H) a b ∧ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ex_loc G a = ex_loc G b → ex_ord G a = ord_na ∨ ex_ord G b = ord_na" (by taut r1 oa ob ca cb))
				(s #"lowers H G → imm_hb G ⊆ imm_hb H" lowers_hb)
				(q1 #"imm_hb G ⊆ imm_hb H → related (imm_hb G) a b → related (imm_hb H) a b" related_sub)
				(q2 #"imm_hb G ⊆ imm_hb H → related (imm_hb G) b a → related (imm_hb H) b a" related_sub)
				(f4 #"lowers H G → ex_race H (imm_hb H) a b ∧ (a ∈ ex_E G ∧ b ∈ ex_E G) ∧ ex_loc G a = ex_loc G b → ¬ related (imm_hb G) a b ∧ ¬ related (imm_hb G) b a" (by taut r1 s q1 q2))
				(by taut f1 f2 f3 f4 r2)))
		# The graph with no events: each of its relations is the empty class
		(theorem F lw_none ((N X class)) #"X ⊆ field empty_class N → field empty_class N = X"
			(proof
				(fe #"field empty_class N = empty_class" field_empty)
				(se #"field empty_class N = empty_class → field empty_class N ⊆ empty_class" sub_of_eq)
				(es #"empty_class ⊆ X" empty_sub)
				(t #"field empty_class N ⊆ empty_class ∧ empty_class ⊆ X → field empty_class N ⊆ X" sub_trans)
				(a #"field empty_class N ⊆ X ∧ X ⊆ field empty_class N → field empty_class N = X" sub_antisym)
				(by taut fe se es t a)))
		(theorem F lw_none_kept ((N K class)) #"field empty_class N = keep K (field empty_class N)"
			(proof
				(k #"keep K (field empty_class N) ⊆ field empty_class N" lw_keep_sub)
				(n #"keep K (field empty_class N) ⊆ field empty_class N → field empty_class N = keep K (field empty_class N)" lw_none)
				(by taut k n)))
		(theorem F lw_event_none ((a set)) #"¬ a ∈ ex_E empty_class"
			(proof
				(fe #"ex_E empty_class = empty_class" field_empty)
				(c #"ex_E empty_class = empty_class → (a ∈ ex_E empty_class ↔ a ∈ empty_class)" (by congr))
				(ne #"¬ a ∈ empty_class" in_empty)
				(by taut fe c ne)))
		(theorem F lw_relations_none () #"lowers_relations empty_class empty_class"
			(proof
				(e1 #"ex_po empty_class = keep (ex_E empty_class) (ex_po empty_class)" lw_none_kept)
				(e2 #"ex_rmw empty_class = keep (ex_E empty_class) (ex_rmw empty_class)" lw_none_kept)
				(e3 #"ex_rf empty_class = keep (ex_E empty_class) (ex_rf empty_class)" lw_none_kept)
				(il #"inter_class (keep (ex_E empty_class) (ex_mo empty_class)) (ex_same_loc empty_class) ⊆ keep (ex_E empty_class) (ex_mo empty_class)" inter_sub_left)
				(ks #"keep (ex_E empty_class) (ex_mo empty_class) ⊆ ex_mo empty_class" lw_keep_sub)
				(t4 #"inter_class (keep (ex_E empty_class) (ex_mo empty_class)) (ex_same_loc empty_class) ⊆ keep (ex_E empty_class) (ex_mo empty_class) ∧ keep (ex_E empty_class) (ex_mo empty_class) ⊆ ex_mo empty_class → inter_class (keep (ex_E empty_class) (ex_mo empty_class)) (ex_same_loc empty_class) ⊆ ex_mo empty_class" sub_trans)
				(n4 #"inter_class (keep (ex_E empty_class) (ex_mo empty_class)) (ex_same_loc empty_class) ⊆ ex_mo empty_class → ex_mo empty_class = inter_class (keep (ex_E empty_class) (ex_mo empty_class)) (ex_same_loc empty_class)" lw_none)
				(e4 #"ex_mo empty_class = inter_class (keep (ex_E empty_class) (ex_mo empty_class)) (ex_same_loc empty_class)" (by taut il ks t4 n4))
				(e5 #"imm_data empty_class = keep (ex_E empty_class) (imm_data empty_class)" lw_none_kept)
				(e6 #"imm_addr empty_class = keep (ex_E empty_class) (imm_addr empty_class)" lw_none_kept)
				(e7 #"imm_ctrl empty_class = keep (ex_E empty_class) (imm_ctrl empty_class)" lw_none_kept)
				(e8 #"imm_casdep empty_class = keep (ex_E empty_class) (imm_casdep empty_class)" lw_none_kept)
				(i9 #"inter_class (imm_Wstrong empty_class) (ex_E empty_class) ⊆ imm_Wstrong empty_class" inter_sub_left)
				(n9 #"inter_class (imm_Wstrong empty_class) (ex_E empty_class) ⊆ imm_Wstrong empty_class → imm_Wstrong empty_class = inter_class (imm_Wstrong empty_class) (ex_E empty_class)" lw_none)
				(e9 #"imm_Wstrong empty_class = inter_class (imm_Wstrong empty_class) (ex_E empty_class)" (by taut i9 n9))
				(by taut e1 e2 e3 e4 e5 e6 e7 e8 e9 (lowers_relations empty_class empty_class))))
		(theorem F pub lowers_empty () #"lowers empty_class empty_class"
			(proof
				(sr #"ex_E empty_class ⊆ ex_E empty_class" sub_refl)
				(w #"ex_wf empty_class" ex_wf_empty)
				(l #"ex_wf empty_class → wf_labels empty_class" ex_labels)
				(nx #"¬ x ∈ ex_E empty_class" lw_event_none)
				(ny #"¬ y ∈ ex_E empty_class" lw_event_none)
				(k1 #"x ∈ ex_E empty_class → ¬ x ∈ ex_init empty_class ∧ (ex_tid empty_class x = ex_tid empty_class x ∧ ex_ord empty_class x = ex_ord empty_class x ∧ ex_excl empty_class x = ex_excl empty_class x) ∧ (ex_kind empty_class x = ex_kind empty_class x ∨ (ex_kind empty_class x = kind_new ∧ x ∈ ex_F empty_class))" (by taut nx))
				(a1 #"∀ x (x ∈ ex_E empty_class → ¬ x ∈ ex_init empty_class ∧ (ex_tid empty_class x = ex_tid empty_class x ∧ ex_ord empty_class x = ex_ord empty_class x ∧ ex_excl empty_class x = ex_excl empty_class x) ∧ (ex_kind empty_class x = ex_kind empty_class x ∨ (ex_kind empty_class x = kind_new ∧ x ∈ ex_F empty_class)))" (!! ax_gen x k1))
				(u #"lowers_events empty_class empty_class ↔ ex_E empty_class ⊆ ex_E empty_class ∧ wf_labels empty_class ∧ ∀ x (x ∈ ex_E empty_class → ¬ x ∈ ex_init empty_class ∧ (ex_tid empty_class x = ex_tid empty_class x ∧ ex_ord empty_class x = ex_ord empty_class x ∧ ex_excl empty_class x = ex_excl empty_class x) ∧ (ex_kind empty_class x = ex_kind empty_class x ∨ (ex_kind empty_class x = kind_new ∧ x ∈ ex_F empty_class)))" Lbiid)
				(p1 #"lowers_events empty_class empty_class" (by taut sr w l a1 u))
				(p2 #"lowers_relations empty_class empty_class" lw_relations_none)
				(ix #"x ∈ ex_access empty_class → x ∈ ex_E empty_class" lw_in_access)
				(k3 #"x ∈ ex_access empty_class ∧ y ∈ ex_access empty_class ∧ ex_loc empty_class x = ex_loc empty_class y → ex_loc empty_class x = ex_loc empty_class y" (by taut ix nx))
				(p3 #"lowers_placed empty_class empty_class" (!! ax_gen x (!! ax_gen y k3)))
				(k4 #"related (ex_rf empty_class) x y ∧ y ∈ ex_E empty_class → x ∈ ex_E empty_class ∧ (ex_loc empty_class x = ex_loc empty_class y ∧ ex_val empty_class x = ex_val empty_class y)" (by taut ny))
				(p4 #"lowers_reads empty_class empty_class" (!! ax_gen x (!! ax_gen y k4)))
				(uo #"ex_wf empty_class → relation_on (ex_E empty_class) (ex_rmw empty_class)" ex_rmw_on)
				(ua #"relation_on (ex_E empty_class) (ex_rmw empty_class) → related (ex_rmw empty_class) x y → x ∈ ex_E empty_class ∧ y ∈ ex_E empty_class" relation_on_at)
				(k5 #"related (ex_rmw empty_class) x y → (x ∈ ex_E empty_class ↔ y ∈ ex_E empty_class) ∧ (x ∈ ex_E empty_class → ex_loc empty_class x = ex_loc empty_class y)" (by taut w uo ua nx))
				(p5 #"lowers_updates empty_class empty_class" (!! ax_gen x (!! ax_gen y k5)))
				(by taut p1 p2 p3 p4 p5 (lowers empty_class empty_class))))))
