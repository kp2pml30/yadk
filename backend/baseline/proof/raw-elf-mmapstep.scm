(define-library (backend baseline proof raw-elf-mmapstep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(prefix (only (backend baseline proof raw-elf-mmapdecode) F) backend/baseline/proof/raw-elf-mmapdecode:)
		(prefix (only (backend baseline proof raw-elf-mmapmatchcut) F) backend/baseline/proof/raw-elf-mmapmatchcut:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-mmapstep"))
		(import-unit F backend/baseline/proof/raw-elf-mmapdecode:F)
		(import-unit F backend/baseline/proof/raw-elf-mmapmatchcut:F)

		# Keep the outcome witnesses local to the match, outside the ambient context
		(def F local rbe_mmapMatches ((W E L class) (s g d c e t n m j x a k pc R K set) (dummy o l c2 s2 k2 m2 r u set)) wff
			#"(∃ o pr (elf_state pc R K) o ∈ elf_regStep (x_len E)) ∧ ∀ o (pr (elf_state pc R K) o ∈ elf_regStep (x_len E) → ∃ l ∃ c2 (o = pr l c2 ∧ ∃ s2 ∃ k2 ∃ m2 (abl_back (x_len E) E pc R K c2 s2 k2 m2 ∧ (l = mz ∧ ∃ r (r = x_reg s2 x_rax ∧ (linux_amd64_mmapRel m k r m2 ∧ ∃ u (related (ym_step W L m) s u ∧ rbe_mmapEffect g d c e t n x j a k r m m2 u)))))))")
		(theorem F rbe_mmapAt ((W E L Ls Z P D X Y J class) (s g d c e t n i0 m h j H x a k i pc R K set) (bound o l c2 s2 k2 m2 r u set))
			#"(((rbe_Raw W L s g d c t n i0 m h ∧ e = mz) ∧ (xSet P ∧ xSet D)) ∧ (rbe_ioCut W L (x_len E) E Ls Z H P X J R K g D i pc j ∧ rbe_mmapArgs g X Y x a k)) ∧ rbe_mmapMatches W E L s g d c e t n m j x a k pc R K → elf_state pc R K ∈ rbe_Cut W E L Ls Z h"
			'(!! rbe_mmapCut o l c2 s2 k2 m2 r u (anld anll) (anrd anll) (anld anlr) (anrd anlr) anr))

		(theorem F pub rbe_stepMmap ((W E set) (bound l ls Z r s g d c t n k m h S D I a R K x f v b j set))
			#"(r ⊆ rbe_Good W E l ls Z ∧ (rbe_head E S D I ∧ (rbe_LetSite E ls r k S D I x f v b j ∧ (rbe_fit Z D f ∧ (v = sxd_op f ∧ sx_head f = sym_bMmap))))) ∧ (rbe_Basis W E l ls Z ∧ rbe_Live W E l ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E l ls Z h) a"
			(let* ((edge '(Lsyl (!! rbe_sourceEdge e u0) anr))
					(live (snd 'anlr)) (support (fst 'anll))
					(machine `(Lsyl rbe_sourceMachine (iand ,(pth 'anll 'anrl) ,live)))
					(decoded `(Lsyl rbe_decodeMmap ,(pth 'anll 'anrr))) (site (pth decoded 'anrl))
					(body `(Lsyl rbe_siteBody ,site)) (args (fst decoded))
					(code `(Lsyl rbe_siteCode (iand ,support ,site)))
					(op `(Lsyl sx_isBOp_bMmap ,args))
					(sets `(Lsyl rbe_ioSets (iand (iand ,(pth machine 'anll 'anl) ,(pth machine 'anlr 'anl))
						(iand ,(pth body 'anrl) ,op))))
					(raw `(anld (Lsyl rbe_liveRaw ,live)))
					(matches '(o l1 c2 s2 k2 m2 r1 u))
					(cut `(Lsyl (!! rbe_mmapAt ,@matches) (iand (iand (Lsyl (iand (iand ,raw anrl) ,sets) ,(up 4))
						(iand ,(at 4 2) ,(snd (at 4 1)))) anr)))
					(go `(!! rbe_cutMmap x1 a1 k1 q1 K1 a2 a3 a4 a5 a6 a7 R1 i pc ,@matches
						anrr ,body ,args ,code ,(pth machine 'anll) ,(pth machine 'anlr) ,(snd machine) ,cut)))
				`(Lmpd ,edge @ !! opsElim e @ !! opsElim u0 @ exp @ Lsyl rbe_sourceSure (iand ,live ,go))))
	))
