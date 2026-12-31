(define-library (backend baseline proof raw-elf-rwsite)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-outcome) F) backend/baseline/proof/raw-elf-outcome:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-rwsite"))
		(import-unit F backend/baseline/proof/raw-elf-outcome:F)

		(define (site has step)
			`(iand (!! ,has o) @ !! iald o @ exp
				@ Lmpd (Lsyl (!! rbe_outcome e c (xSetP xSetS (xSetP xSetS xSetS))) anr)
				@ !! eximd e @ !! eximd c @ exp @ iand anr
				@ sylc ,step anll (sylc xElL (Lsyl xEq2 anr) anlr)))
		(theorem F pub rbe_readSite ((N V class) (F B L n p r k set) (bound o e c s m n2 set))
			#"abl_ask N V n p r k F B L mz ∧ (mem_raw_readable n B L ∧ pNat B) → (∃ o pr (elf_state p r k) o ∈ elf_regStep N) ∧ ∀ o (pr (elf_state p r k) o ∈ elf_regStep N → ∃ e ∃ c (o = pr e c ∧ ∃ s ∃ m ∃ n2 (abl_back N V p r k c s m n2 ∧ linux_amd64_readRel n F B L (x_reg s x_rax) n2 e)))"
			(site 'abl_readHas '(!! abl_readStep s m n2)))
		(theorem F pub rbe_writeSite ((N V class) (F B L n p r k set) (bound o e c s m set))
			#"abl_ask N V n p r k F B L u1 ∧ (mem_raw_readable n B L ∧ pNat B) → (∃ o pr (elf_state p r k) o ∈ elf_regStep N) ∧ ∀ o (pr (elf_state p r k) o ∈ elf_regStep N → ∃ e ∃ c (o = pr e c ∧ ∃ s ∃ m (abl_back N V p r k c s m n ∧ linux_amd64_writeRel n F B L (x_reg s x_rax) e)))"
			(site 'abl_writeHas '(!! abl_writeStep s m)))
	))
