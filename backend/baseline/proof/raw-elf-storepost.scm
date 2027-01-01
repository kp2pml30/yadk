(define-library (backend baseline proof raw-elf-storepost)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth)
		(prefix (only (backend baseline proof raw-elf-loadpost) F) backend/baseline/proof/raw-elf-loadpost:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-storepost"))
		(import-unit F backend/baseline/proof/raw-elf-loadpost:F)

		(theorem F pub rbe_storeWindow ((W L A K T B O P Y V N class) (s g d c t n i m h set))
			#"rbe_Raw W L s g d c t n i m h ∧ rbe_storeFx m g d c A K T B O P Y V N → mem_raw_writable m P K"
			'(anrd (Lsyl rbe_rawWindow (iand anl (anld (Lsyl anlr anr))))))
		(theorem F rbe_accessBound ((P K T O class)) #"ym_access P K T O → ¬ paLT word_mod64 (pAdd P K)"
			(with-dummies (n) 'anr))
		(theorem F pub rbe_storeFacts ((M G D C A K T B O P Y V N class))
			#"rbe_storeFx M G D C A K T B O P Y V N → (ym_actions kind_write P K O Y (ym_deps D B) (ym_deps D A) C V N ∧ (pNat P ∧ pNat K ∧ pNat Y)) ∧ (ym_mapped M P K ∧ ¬ paLT word_mod64 (pAdd P K))"
			(let ((access (pth 'anlr 'anll)) (value (pth 'anll 'anr 'anrl)))
				`(iand (iand anrl (iand (Lsyl rbe_accessNat ,access) ,value)) (iand ,(pth 'anlr 'anlr) (Lsyl rbe_accessBound ,access)))))
		(theorem F pub rbe_storeFields ((W L class) (s g d c t n i m h a k l b o p y w z set))
			#"rbe_Raw W L s g d c t n i m h ∧ rbe_storeFx m g d c a k l b o p y w z → (is_set (bytes_cat t n w) ∧ is_set (pAdd n z)) ∧ is_set (seq_write m p (mem_raw_le k y) k)"
			(let* ((where (pth 'anr 'anlr)) (bits (pth 'anr 'anll 'anr)) (facts '(Lsyl rbe_storeFacts anr))
					(args `(iand (iand ,(pth where 'anll) ,(snd where)) ,bits))
					(suffix `(Lsyl yc_shape_seq (sylc yc_shape_store ,args ,(pth facts 'anll)))))
				`(iand (Lsyl rbe_logSets (iand (Lsyl rbe_rawLog anl) ,suffix)) (Lsyl (ax_mp set_is_set yq_word_set) ,(pth facts 'anlr)))))
	))
