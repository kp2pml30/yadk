(define-library (backend baseline proof raw-elf-loadpost)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth)
		(prefix (only (backend baseline proof raw-elf-loadwindow) F) backend/baseline/proof/raw-elf-loadwindow:)
		(prefix (only (backend baseline proof raw-elf-loadmatch) F) backend/baseline/proof/raw-elf-loadmatch:)
		(prefix (only (backend baseline proof raw-elf-append) F) backend/baseline/proof/raw-elf-append:)
		(prefix (only (model yair raw shapeacts) F) model/yair/raw/shapeacts:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-loadpost"))
		(import-unit F backend/baseline/proof/raw-elf-loadwindow:F)
		(import-unit F backend/baseline/proof/raw-elf-loadmatch:F)
		(import-unit F backend/baseline/proof/raw-elf-append:F)
		(import-unit F model/yair/raw/shapeacts:F)

		(theorem F pub rbe_loadFacts ((M G D C A K T O P Y W N class))
			#"rbe_loadArgs M G A K T O P ∧ rbe_loadFx M D C A K T O P Y W N → (ym_actions kind_read P K O Y empty_class (ym_deps D A) C W N ∧ (pNat P ∧ pNat K ∧ pNat Y)) ∧ (ym_mapped M P K ∧ bytes_slice M P K = mem_raw_le K Y)"
			(let ((access '(Lsyl rbe_loadAccess anl)) (value (pth 'anrl 'anrl 'anrl)))
				`(iand (iand ,(fst 'anrr) (iand (Lsyl rbe_accessNat ,(fst access)) ,value)) (iand ,(snd access) ,(pth 'anrl 'anrr)))))
		(theorem F pub rbe_rawLog ((W L class) (s g d c t n i m h set))
			#"rbe_Raw W L s g d c t n i m h → seq_of t n seq_univ"
			(let ((state '(anwl rbe_rawState)))
				`(!! opsUse e (La1i ym_no_set) @ Lsyl (anld ym_ok_seq)
					(sylc ym_inv_at (anrd ,state) (mpbird (Lsyl rbe_setFlag anr) (anld ,state))))))
		(theorem F pub rbe_logSets ((T I W N class))
			#"seq_of T I seq_univ ∧ seq_of W N seq_univ → is_set (bytes_cat T I W) ∧ is_set (pAdd I N)"
			'(Lsyl (iand (!! seq_materialize w) (Lsyl (!! eximi j anr) seq_nat)) (sylc seq_catSeq anl anr)))
		(theorem F rbe_newSet ((T I K class) (d a c o p y w z set))
			#"(seq_of T I seq_univ ∧ seq_of w z seq_univ) ∧ ym_actions kind_read p K o y empty_class (ym_deps d a) c w z → is_set (ym_new I z)"
			(proof
				(kind #"ym_actions kind_read p K o y empty_class (ym_deps d a) c w z → bytes_at w j v → ym_of_kind v kind_read" (ym_kind_actions empty_is_set ym_deps_set_is_set set_is_set))
				(read #"ym_actions kind_read p K o y empty_class (ym_deps d a) c w z → (∃ v bytes_at w j v → ∃ v (bytes_at w j v ∧ ym_of_kind v kind_read))" (!! eximd v (exp (iand anr (sylc kind anl anr)))))
				(sub #"(seq_of T I seq_univ ∧ seq_of w z seq_univ) ∧ ym_actions kind_read p K o y empty_class (ym_deps d a) c w z → ym_new I z ⊆ ym_loads (bytes_cat T I w)"
					(!! ym_new_loads j v (exp (sylc read anlr (sylc (!! seq_total v) anllr anr)))))
				(sylc sub_is_set (Lsyl ym_loads_set (sylc seq_catSeq anll anlr)) sub)))
		(theorem F pub rbe_loadFields ((W L class) (s g d c t n i m h a k l o p y w z set))
			#"rbe_Raw W L s g d c t n i m h ∧ (rbe_loadArgs m g a k l o p ∧ rbe_loadFx m d c a k l o p y w z) → (is_set (bytes_cat t n w) ∧ is_set (pAdd n z)) ∧ is_set (ym_new n z)"
			(let* ((access (pth 'anrl 'anlr)) (order (pth 'anrl 'anrr)) (bits (pth 'anrr 'anl 'anrl))
					(acts (pth 'anrr 'anrl)) (suffix `(Lsyl yc_shape_seq (sylc yc_shape_load (iand (iand ,access ,order) ,bits) ,acts)))
					(seqs `(iand (Lsyl rbe_rawLog anl) ,suffix)))
				`(iand (Lsyl rbe_logSets ,seqs) (Lsyl rbe_newSet (iand ,seqs ,acts)))))
	))
