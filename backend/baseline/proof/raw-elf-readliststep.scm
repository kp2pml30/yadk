(define-library (backend baseline proof raw-elf-readliststep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(prefix (only (backend baseline proof raw-elf-readlistdecode) F) backend/baseline/proof/raw-elf-readlistdecode:)
		(prefix (only (backend baseline proof raw-elf-readlistcut) F) backend/baseline/proof/raw-elf-readlistcut:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-readliststep"))
		(import-unit F backend/baseline/proof/raw-elf-readlistdecode:F)
		(import-unit F backend/baseline/proof/raw-elf-readlistcut:F)

		# Keep the outcome witnesses local to the match, outside the ambient context
		(def F local rbe_readMatches ((W E L class) (s g d c e t n m h j x f v p k q pc R K set) (dummy o l c2 s2 k2 m2 r z z1 h1 w u set)) wff
			#"(∃ o pr (elf_state pc R K) o ∈ elf_regStep (x_len E)) ∧ ∀ o (pr (elf_state pc R K) o ∈ elf_regStep (x_len E) → ∃ l ∃ c2 (o = pr l c2 ∧ ∃ s2 ∃ k2 ∃ m2 (abl_back (x_len E) E pc R K c2 s2 k2 m2 ∧ ∃ r (r = x_reg s2 x_rax ∧ (linux_amd64_readRel m v p k r m2 l ∧ ∃ z ∃ z1 ∃ h1 ∃ w ∃ u (related (ym_step W L m) s u ∧ rbe_readEffect g d c e t n x j f v p k q h r l m m2 z z1 h1 w u))))))")
		(theorem F rbe_readAt ((W E L Ls Z P D X Y A B J class) (s g d c e t n i0 m h j H x f a b v p k q i pc R K set) (bound o l c2 s2 k2 m2 r z z1 h1 w u set))
			#"(((rbe_Raw W L s g d c t n i0 m h ∧ e = mz) ∧ (xSet P ∧ xSet D)) ∧ (rbe_ioCut W L (x_len E) E Ls Z H P X J R K g D i pc j ∧ rbe_ioArgs m g d X Y A B x f a b v p k q)) ∧ rbe_readMatches W E L s g d c e t n m h j x f v p k q pc R K → elf_state pc R K ∈ rbe_Cut W E L Ls Z h"
			'(!! rbe_readCut o l c2 s2 k2 m2 r z z1 h1 w u (anld anll) (anrd anll) (anld anlr) (anrd anlr) anr))

		(def F local rbe_listMatches ((W E L class) (s g d c e t n m h j x f v p k q pc R K set) (dummy o l c2 s2 k2 m2 r z z1 h1 w u set)) wff
			#"(∃ o pr (elf_state pc R K) o ∈ elf_regStep (x_len E)) ∧ ∀ o (pr (elf_state pc R K) o ∈ elf_regStep (x_len E) → ∃ l ∃ c2 (o = pr l c2 ∧ ∃ s2 ∃ k2 ∃ m2 (abl_back (x_len E) E pc R K c2 s2 k2 m2 ∧ ∃ r (r = x_reg s2 x_rax ∧ (linux_amd64_listRel m v p k r m2 l ∧ ∃ z ∃ z1 ∃ h1 ∃ w ∃ u (related (ym_step W L m) s u ∧ rbe_listEffect g d c e t n x j f v p k q h r l m m2 z z1 h1 w u))))))")
		(theorem F rbe_listAt ((W E L Ls Z P D X Y A B J class) (s g d c e t n i0 m h j H x f a b v p k q i pc R K set) (bound o l c2 s2 k2 m2 r z z1 h1 w u set))
			#"(((rbe_Raw W L s g d c t n i0 m h ∧ e = mz) ∧ (xSet P ∧ xSet D)) ∧ (rbe_ioCut W L (x_len E) E Ls Z H P X J R K g D i pc j ∧ rbe_ioArgs m g d X Y A B x f a b v p k q)) ∧ rbe_listMatches W E L s g d c e t n m h j x f v p k q pc R K → elf_state pc R K ∈ rbe_Cut W E L Ls Z h"
			'(!! rbe_listCut o l c2 s2 k2 m2 r z z1 h1 w u (anld anll) (anrd anll) (anld anlr) (anrd anlr) anr))

		(define (step decode typed consume prefix)
			(let* ((edge '(Lsyl (!! rbe_sourceEdge e u0) anr))
					(live (snd 'anlr)) (support (fst 'anll))
					(machine `(Lsyl rbe_sourceMachine (iand ,(pth 'anll 'anrl) ,live)))
					(decoded `(Lsyl ,decode ,(pth 'anll 'anrr))) (site (pth decoded 'anrl))
					(body `(Lsyl rbe_siteBody ,site)) (args (fst decoded))
					(code `(Lsyl rbe_siteCode (iand ,support ,site)))
					(op `(sxn_syl3 ,typed ,(pth args 'anll) ,(pth args 'anlr) ,(snd args)))
					(sets `(Lsyl rbe_ioSets (iand (iand ,(pth machine 'anll 'anl) ,(pth machine 'anlr 'anl))
						(iand ,(pth body 'anrl) ,op))))
					(raw `(anld (Lsyl rbe_liveRaw ,live))) (running `(anrd (Lsyl rbe_rawReached ,raw)))
					(window `(anld (Lsyl rbe_ioWindow (iand (anwl ,raw) anrr))))
					(matches '(o l1 c2 s2 k2 m2 r1 z z1 h1 w u))
					(cut `(Lsyl (!! ,consume ,@matches) (iand (iand (Lsyl (iand (iand ,raw anrl) ,sets) ,(up 4))
						(iand ,(at 4 2) ,(snd (at 4 1)))) anr)))
					(go `(!! ,prefix x1 f1 a1 b1 v1 p k1 q q1 K1 a2 a3 a4 R1 i pc ,@matches
						anrr ,body ,args ,code ,(pth machine 'anll) ,(pth machine 'anlr) ,(snd machine) ,running ,window ,cut)))
				`(Lmpd ,edge @ !! opsElim e @ !! opsElim u0 @ exp @ Lsyl rbe_sourceSure (iand ,live ,go))))
		(theorem F pub rbe_stepRead ((W E set) (bound l ls Z r s g d c t n k m h S D I a R K x f v b j set))
			#"(r ⊆ rbe_Good W E l ls Z ∧ (rbe_head E S D I ∧ (rbe_LetSite E ls r k S D I x f v b j ∧ (rbe_fit Z D f ∧ (v = sxd_op f ∧ sx_head f = sym_bRead))))) ∧ (rbe_Basis W E l ls Z ∧ rbe_Live W E l ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E l ls Z h) a"
			(step 'rbe_decodeRead 'sx_isBOp_bRead 'rbe_readAt 'rbe_cutRead))
		(theorem F pub rbe_stepList ((W E set) (bound l ls Z r s g d c t n k m h S D I a R K x f v b j set))
			#"(r ⊆ rbe_Good W E l ls Z ∧ (rbe_head E S D I ∧ (rbe_LetSite E ls r k S D I x f v b j ∧ (rbe_fit Z D f ∧ (v = sxd_op f ∧ sx_head f = sym_bList))))) ∧ (rbe_Basis W E l ls Z ∧ rbe_Live W E l ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E l ls Z h) a"
			(step 'rbe_decodeList 'sx_isBOp_bList 'rbe_listAt 'rbe_cutList))
	))
