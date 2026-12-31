(define-library (backend baseline proof raw-elf-listmatch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) an)
		(prefix (only (backend baseline proof raw-elf-rwmatch) F) backend/baseline/proof/raw-elf-rwmatch:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-listmatch"))
		(import-unit F backend/baseline/proof/raw-elf-rwmatch:F)

		# Only the shared read constructor accepts the raw list opcode
		(theorem F rbe_list_mmap ((Q wff) (u g d c e t n x a b f j set)) #"ym_mmap_step g d c e t n x (linux_amd64_list f a b) j u → Q" (proof (by cases (open ym_mmap_step))))
		(theorem F rbe_list_munmap ((Q wff) (u g d c e t n x a b f j set)) #"ym_munmap_step g d c e t n x (linux_amd64_list f a b) j u → Q" (proof (by cases (open ym_munmap_step))))
		(theorem F rbe_list_write ((M class) (Q wff) (u g d c e t n x a b f j set)) #"ym_write_step M g d c e t n x (linux_amd64_list f a b) j u → Q" (proof (by cases (open ym_write_step))))
		(theorem F rbe_list_only ((P L M class) (Q wff) (u g d c e t n x a b f j set) (q #"ym_read_step M g d c e t n x (linux_amd64_list f a b) j u → Q"))
			#"yi_lets P L M g d c e t n x (linux_amd64_list f a b) j u → Q"
			(proof
				(nu #"¬ u4 = u2" yi_ne42)
				(nq #"u4 = u2 → Q" (by taut nu))
				(b0 #"ym_let_step P L M g d c e t n x (pr u4 (pr (Tb1 u2) (pr f (pr a b)))) j u → Q" (yi_call_let ym_pair_set))
				(b1 #"ym_let_step P L M g d c e t n x (linux_amd64_list f a b) j u → Q" b0)
				(b2 #"ym_update_step M g d c e t n x (pr u4 (pr (Tb1 u2) (pr f (pr a b)))) j u → Q" (yi_no_update yi_set4 ym_pair_set nq))
				(b3 #"ym_update_step M g d c e t n x (linux_amd64_list f a b) j u → Q" b2)
				(o1 #"ym_mmap_step g d c e t n x (linux_amd64_list f a b) j u → Q" rbe_list_mmap)
				(o2 #"ym_munmap_step g d c e t n x (linux_amd64_list f a b) j u → Q" rbe_list_munmap)
				(o3 #"ym_write_step M g d c e t n x (linux_amd64_list f a b) j u → Q" rbe_list_write)
				(by taut b1 b3 o1 o2 o3 q (yi_lets P L M g d c e t n x (linux_amd64_list f a b) j u))))
		(theorem F rbe_listUse ((M class) (Q wff) (u g d c e t n x f a b j set) (bound v p k q set)
				(h #"(yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) ∧ q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b)) → Q"))
			#"ym_read_step M g d c e t n x (linux_amd64_list f a b) j u → Q"
			(proof
				(args #"(yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped M p k) → Q" (ax_mp yi_three_set (!! yi_val0 q (Lcom12 (exp h)))))
				(by cases (open ym_read_step) args)))
		(theorem F pub rbe_invertList ((W L M class) (s u g d c e t n i x f a b j set) (bound v p k q set))
			#"(s = ym_state g d c e t n i ∧ related (ym_step W L M) s u) ∧ i = yb_let x (linux_amd64_list f a b) j → ∃ v ∃ p ∃ k ∃ q rbe_rwArgs M g d f a b v p k q"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_list f a b) j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x (linux_amd64_list f a b) j u)" (rbe_letEdge ym_pair_set))
				(args #"yi_lets W L M g d c e t n x (linux_amd64_list f a b) j u → ∃ v ∃ p ∃ k ∃ q rbe_rwArgs M g d f a b v p k q" (rbe_list_only (!! rbe_listUse v1 p1 k1 q1 (!! rbe_rwPack v p k q))))
				(by taut edge args)))
		(theorem F pub rbe_liftList ((W L M class) (s u g d c e t n i x f a b j set))
			#"(s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_list f a b) j) ∧ ym_read_step M g d c e t n x (linux_amd64_list f a b) j u → related (ym_step W L M) s u"
			(proof
				(edge #"s = ym_state g d c e t n i ∧ i = yb_let x (linux_amd64_list f a b) j → (related (ym_step W L M) s u ↔ yi_lets W L M g d c e t n x (linux_amd64_list f a b) j u)" (rbe_letEdge ym_pair_set))
				(by taut edge (yi_lets W L M g d c e t n x (linux_amd64_list f a b) j u))))

		# Strip the read tag once and put the list tag on the same payload
		(theorem F rbe_listPayload ((v k r d i set))
			#"linux_amd64_readEvent v k r d = linux_amd64_readEvent v k r i → linux_amd64_listEvent v k r d = linux_amd64_listEvent v k r i"
			'(sylc xPairEq (La1i mEqId) (Lsyl anr (xInjD (xSetN pZeroNat) ym_pair_set (xSetN pZeroNat) ym_pair_set Lid))))
		(theorem F rbe_listData ((m m2 class) (v p k r l set) (bound z i set))
			#"linux_amd64_listRel m v p k r m2 l → ∃ z ∃ i (((bytes_seq z k ∧ m2 = seq_write m p z k) ∧ l = linux_amd64_listEvent v k r i) ∧ yi_got k z r i)"
			'(!! eex d @ Lmpd (Lsyl anr anl) @ !! eximd z @ !! eximd i @ exp
				@ iand (iand anrl (mEqTrd anlr (Lsyl rbe_listPayload (Lsyl anl anrr)))) (Lsyl anr anrr)))

		(def F rbe_listEffect ((g d c e t n x j f v p k q y r l m m2 z i h w u class)) wff
			#"(((((bytes_seq z k ∧ m2 = seq_write m p z k) ∧ l = linux_amd64_listEvent v k r i) ∧ ((linux_amd64_count k r ∧ i = bytes_slice z mz r ∧ h = q) ∨ (linux_amd64_error r ∧ i = bytes_empty ∧ h = ym_deps d f))) ∧ ym_fill p k z (union_class h (ym_new n u1)) c w) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w)) (pAdd n (pAdd u2 k)) j)")
		(theorem F rbe_listIntro ((m m2 class) (g d c e t n x j f a b v p k q y r l z i h w u set))
			#"(((yb_at g f (yb_bv u40) v ∧ yb_at g a (yb_bv u40) p ∧ yb_at g b (yb_bv u40) k) ∧ (¬ paLT word_mod64 (pAdd p k) ∧ ym_mapped m p k) ∧ q = union_class (ym_deps d f) (union_class (ym_deps d a) (ym_deps d b))) ∧ ym_running y) ∧ (((((bytes_seq z k ∧ m2 = seq_write m p z k) ∧ l = linux_amd64_listEvent v k r i) ∧ ((linux_amd64_count k r ∧ i = bytes_slice z mz r ∧ h = q) ∨ (linux_amd64_error r ∧ i = bytes_empty ∧ h = ym_deps d f))) ∧ ym_fill p k z (union_class h (ym_new n u1)) c w) ∧ u = ym_state (yb_set g x (pr (yb_bv u40) r)) (ym_deps_set d x (ym_new n u1)) c e (bytes_cat t n (bytes_cat (ym_emit y l q c) u2 w)) (pAdd n (pAdd u2 k)) j) →  ym_read_step m g d c e t n x (linux_amd64_list f a b) j u"
			(proof (by builds (open ym_read_step))))
		(theorem F pub rbe_makeList ((m m2 class) (g d c e t n x j f a b v p k q y r l set) (bound z i h w u set))
			#"((rbe_rwArgs m g d f a b v p k q ∧ ym_running y) ∧ linux_amd64_listRel m v p k r m2 l) → ∃ z ∃ i ∃ h ∃ w ∃ u ( ym_read_step m g d c e t n x (linux_amd64_list f a b) j u ∧ rbe_listEffect g d c e t n x j f v p k q y r l m m2 z i h w u)"
			`(Lmpd (Lsyl (!! rbe_listData z i) anr) @ !! eximd z @ !! eximd i @ exp
				@ Lmpd (Lsyl (!! rbe_readChoice h) anrr) @ !! eximd h @ exp
				@ Lmpd (Lsyl (!! rbe_fill w) ,(an 'l 'r 'l 'l 'l)) @ !! eximd w @ exp
				@ !! xPut u ym_pair_set @ Lsyl (iand rbe_listIntro anr) @ iand
				,(an 'l 'l 'l 'l 'l) (iand (iand (iand ,(an 'l 'l 'l 'r 'l) ,(an 'l 'l 'r)) anlr) anr)))

		(theorem F rbe_listSite ((N V class) (F B L n p r k set) (bound o e c s m n2 set))
			#"abl_ask N V n p r k F B L linux_amd64_listNr ∧ (mem_raw_readable n B L ∧ pNat B) → (∃ o pr (elf_state p r k) o ∈ elf_regStep N) ∧ ∀ o (pr (elf_state p r k) o ∈ elf_regStep N → ∃ e ∃ c (o = pr e c ∧ ∃ s ∃ m ∃ n2 (abl_back N V p r k c s m n2 ∧ linux_amd64_listRel n F B L (x_reg s x_rax) n2 e)))"
			'(iand (!! abl_listHas o) @ !! iald o @ exp
				@ Lmpd (Lsyl (!! rbe_outcome e c (xSetP xSetS (xSetP xSetS xSetS))) anr)
				@ !! eximd e @ !! eximd c @ exp @ iand anr
				@ sylc (!! abl_listStep s m n2) anll (sylc xElL (Lsyl xEq2 anr) anlr)))
		(theorem F rbe_listNat ((M F B K R D E class)) #"linux_amd64_listRel M F B K R D E → pNat R"
			'(!! eex d (Lsyl rbe_readNat anl)))
		(theorem F rbe_listRelEq ((M F B K R S D E class))
			#"R = S → (linux_amd64_listRel M F B K R D E ↔ linux_amd64_listRel M F B K S D E)" (proof (by congr)))
		(theorem F rbe_listResult ((M F B K R D E class) (bound r set))
			#"linux_amd64_listRel M F B K R D E → ∃ r (r = R ∧ linux_amd64_listRel M F B K r D E)"
			'(Lmpd rbe_listNat @ !! eximd r @ exp @ iand anrr (mpbird (Lsyl rbe_listRelEq anrr) anl)))

		(theorem F pub rbe_matchList ((W L N V class) (s g d c e t n i0 x f a b j m v p k q y pc R K set) (bound o l c2 s2 k2 m2 r z i h w u set))
			#"((s = ym_state g d c e t n i0 ∧ i0 = yb_let x (linux_amd64_list f a b) j) ∧ (rbe_rwArgs m g d f a b v p k q ∧ ym_running y)) ∧ (abl_ask N V m pc R K v p k linux_amd64_listNr ∧ (mem_raw_readable m p k ∧ pNat p)) → (∃ o pr (elf_state pc R K) o ∈ elf_regStep N) ∧ ∀ o (pr (elf_state pc R K) o ∈ elf_regStep N → ∃ l ∃ c2 (o = pr l c2 ∧ ∃ s2 ∃ k2 ∃ m2 (abl_back N V pc R K c2 s2 k2 m2 ∧ ∃ r (r = x_reg s2 x_rax ∧ (linux_amd64_listRel m v p k r m2 l ∧ ∃ z ∃ i ∃ h ∃ w ∃ u (related (ym_step W L m) s u ∧ rbe_listEffect g d c e t n x j f v p k q y r l m m2 z i h w u))))))"
			(let ((both '(Lsyl (!! rbe_listSite o l c2 s2 k2 m2) anr))
					(step `(Lsyl rbe_liftList (iand ,(an 'l 'l 'l 'l 'l) anrl)))
					(new `(Lsyl (!! rbe_makeList z i h w u) (iand ,(an 'l 'l 'l 'r) anrr))))
				`(iand (Lsyl anl ,both) @ !! iald o @ syld (Lsyl (!! eal o) (Lsyl anr ,both))
					@ !! eximd l @ !! eximd c2 @ anim2d @ !! eximd s2 @ !! eximd k2 @ !! eximd m2
					@ anim2d @ exp @ Lmpd (Lsyl (!! rbe_listResult r) anr) @ !! eximd r @ exp
					@ iand anrl @ iand anrr @ Lmpd ,new
					@ !! eximd z @ !! eximd i @ !! eximd h @ !! eximd w @ !! eximd u @ exp @ iand ,step anrr)))
	))
