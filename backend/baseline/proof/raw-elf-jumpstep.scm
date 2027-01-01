(define-library (backend baseline proof raw-elf-jumpstep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(prefix (only (backend baseline proof raw-elf-dispatch) F) backend/baseline/proof/raw-elf-dispatch:)
		(prefix (only (backend baseline proof raw-elf-integrate) F) backend/baseline/proof/raw-elf-integrate:)
		(prefix (only (backend baseline proof raw-elf-armchild) F) backend/baseline/proof/raw-elf-armchild:)
		(prefix (only (backend baseline proof raw-elf-jumpraw) F) backend/baseline/proof/raw-elf-jumpraw:)
		(prefix (only (backend baseline proof raw-elf-jumpland) F) backend/baseline/proof/raw-elf-jumpland:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-jumpstep"))
		(import-unit F backend/baseline/proof/raw-elf-dispatch:F)
		(import-unit F backend/baseline/proof/raw-elf-integrate:F)
		(import-unit F backend/baseline/proof/raw-elf-armchild:F)
		(import-unit F backend/baseline/proof/raw-elf-jumpraw:F)
		(import-unit F backend/baseline/proof/raw-elf-jumpland:F)

		(def F local rbe_jumpTransferAt ((E class) (p w q b set) (dummy o set)) wff
			#"pr (elf_state p q b) (pr mz (elf_state w q b)) ∈ elf_regStep (x_len E) ∧ ∀ o (pr (elf_state p q b) o ∈ elf_regStep (x_len E) → o = pr mz (elf_state w q b))")
		(theorem F rbe_jumpAt ((W E L Ls Z V H class) (u g d c t n j m h i p w q b set) (bound o set))
			#"(((g = H ∧ rbe_Raw W L u g d c t n j m h) ∧ rbe_sig V (yb_types H)) ∧ (rbe_Code W E L Ls Z j (bl_enter V) (ab_params V (sx_B1 sx_Z)) i ∧ w = x_addr i)) ∧ ((abl_set (x_len E) E Ls sx_Nil b ∧ (abl_now (x_len E) E Ls (sx_arg1 (bl_enter V)) H m q b ∧ abl_widths (ab_params V (sx_B1 sx_Z)) H)) ∧ rbe_jumpTransferAt E p w q b) → elf_state p q b ∈ rbe_Cut W E L Ls Z h"
			'(!! rbe_jumpLand o an3l (anrd anll) anlr anrl anrr))

		# Only the indirect path adds a move between inversion and the shuffle
		(define (land depth control)
			(let* ((base (up depth)) (next (at depth 1)) (entry (pth next 'anrr))
					(raw `(anld (Lsyl rbe_liveRaw ,(pth base 'anll 'anrr))))
					(source `(iand ,raw ,(pth base 'anlr 'anl)))
					(edge `(iand ,(pth base 'anlr 'anrr) ,(pth next 'anlr)))
					(target `(iand ,(snd entry) ,(pth entry 'anlr)))
					(landed (at 3 1)) (params (pth landed 'anrr))
					(bank `(iand ,(pth landed 'anll) ,(pth landed 'anrl 'anr)))
					(now `(Lsyl rbe_jumpNow (iand ,bank ,(fst params))))
					(frame `(iand (anld anlr) (iand ,now ,(snd params)))))
				`(!! rbe_jumpRaw g2 d2 c2 ,control ,(pth base 'anr 'anll) ,source ,edge
					@ Lsyl (!! rbe_jumpAt o) @ iand (iand (iand anr (anwl ,(pth next 'anll 'anr))) (anwl ,target))
					(anwl (iand ,frame anrr)))))

		(theorem F pub rbe_stepJump ((W E set) (bound l ls Z r s g d c t n k m h S D I a R K set))
			#"(r ⊆ rbe_Good W E l ls Z ∧ (rbe_head E S D I ∧ rbe_jump W E l ls Z k S I)) ∧ (rbe_Basis W E l ls Z ∧ rbe_Live W E l ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E l ls Z h) a"
			(let* ((live (snd 'anlr)) (jump (pth 'anll 'anrr))
					(table `(anld (Lsyl rbe_staticTable ,(pth 'anll 'anrl 'anr))))
					(machine `(Lsyl rbe_sourceMachine (iand ,(pth 'anll 'anlr 'anl) (anwl ,live))))
					(frame `(Lsyl rbe_jumpFrame ,machine))
					(common `(,table (anrd anlr) ,(fst frame) ,(pth frame 'anrl) ,(snd machine)))
					(direct `(!! rbe_goJump j z v i q b p o ,@common anr ,(land 4 'xSetS)))
					(indirect `(!! rbe_goInd j w z v i y q b p o ,@common ,(pth frame 'anrr) anr ,(land 5 'rbe_armDeps))))
				`(Lmpd (Lsyl (!! rbe_sourceEdge e u) anr) @ !! opsElim e @ !! opsElim u @ exp
					@ Lsyl rbe_sourceSure (iand ,live (!! rbe_jumpE xs x H w ,jump ,direct ,indirect)))))
	))
