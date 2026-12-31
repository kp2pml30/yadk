(define-library (backend baseline proof raw-elf-opcodes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth)
		(only (backend amd64-bootstrap proof sx lits) add)
		(only (bootstrap sx lib context) tr sym)
		(prefix (only (backend baseline proof raw-elf-terminal) F) backend/baseline/proof/raw-elf-terminal:)
		(prefix (only (backend baseline proof raw-elf-transfer) F) backend/baseline/proof/raw-elf-transfer:)
		(prefix (only (backend baseline proof raw-elf-indirect) F) backend/baseline/proof/raw-elf-indirect:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-opcodes"))
		(import-unit F backend/baseline/proof/raw-elf-terminal:F)
		(import-unit F backend/baseline/proof/raw-elf-transfer:F)
		(import-unit F backend/baseline/proof/raw-elf-indirect:F)
		(theorem F rbe_jumpPc ((N V P S Q T W class))
			#"P = S → (abl_jumps N V P Q T W ↔ abl_jumps N V S Q T W)" (proof (by congr)))

		(theorem F rbe_relFour ((V P W class)) #"rbe_Rel V P u1 W → cpu_four V P u1"
			(with-dummies (i c) 'anl))
		# The next PC follows one opcode octet and four displacement octets
		(theorem F rbe_relJump ((N V P Q T W class))
			#"(xSet V ∧ elf_image T N = V) ∧ (a64_at V P mz cpu_xE9 ∧ rbe_Rel V P u1 W) → abl_jumps N V P Q T W"
			(let* ((next (tr (pth 'anr 'anl 'anll) `(Lsyl Taddeq2 (La1i ,(add 1 4)))))
					(nats '(Lsyl anl anrr)) (bounds '(Lsyl anrl anrr))
					(eq (tr `(Lsyl Taddeq2 ,(sym next)) '(Lsyl anrr anrr))))
				`(Lmpd (Lsyl anrr anr) (!! opsElim i @ !! opsElim c @ exp @ Lsyl abl_jumpsRel @ iand
					(iand anll (iand (Lsyl anrl anl) (Lsyl rbe_relFour (Lsyl anrr anl))))
					(iand (iand (iand (mpbid (Lsyl bNatCong ,next) ,(fst (fst nats))) ,(snd (fst nats))) ,(snd nats))
						(iand (iand (mpbid (Lsyl word_ltCongL ,next) ,(fst bounds)) ,(snd bounds)) ,eq))))))

		(define image (pth 'anrl 'anll))
		(define (terminal jump)
			`(!! rbe_terminal p @ Lsyl abl_goNow @ Lsyl h @ iand Lid
				(Lsyl (iand Lid (!! rbe_transfer u)) (mpbird (Lsyl rbe_jumpPc (Lsyl anr anrr)) ,jump))))
		(theorem F pub rbe_e9 ((G wff) (N C V J L class) (q t w set) (bound p u set)
				(ho #"G → a64_at V (x_addr J) mz cpu_xE9 ∧ rbe_Rel V (x_addr J) u1 w")
				(h #"(G ∧ (abl_set N V L sx_Nil t ∧ (pNat p ∧ p = x_addr J))) ∧ (abl_jumps N V p q t w ∧ (pr (elf_state p q t) (pr mz (elf_state w q t)) ∈ elf_regStep N ∧ ∀ u (pr (elf_state p q t) u ∈ elf_regStep N → u = pr mz (elf_state w q t)))) → elf_state p q t ∈ C"))
			#"G → abl_does N C V J L sx_Nil sx_Nil q t"
			(terminal `(Lsyl rbe_relJump (iand ,image (Lsyl ho anl)))))
		(theorem F pub rbe_ff ((G wff) (N C V J L class) (q t w set) (bound p u set)
				(ho #"G → (a64_at V (x_addr J) mz cpu_xFF ∧ a64_at V (x_addr J) u1 cpu_xE1) ∧ x_reg q x_rcx = w")
				(h #"(G ∧ (abl_set N V L sx_Nil t ∧ (pNat p ∧ p = x_addr J))) ∧ (abl_jumps N V p q t w ∧ (pr (elf_state p q t) (pr mz (elf_state w q t)) ∈ elf_regStep N ∧ ∀ u (pr (elf_state p q t) u ∈ elf_regStep N → u = pr mz (elf_state w q t)))) → elf_state p q t ∈ C"))
			#"G → abl_does N C V J L sx_Nil sx_Nil q t"
			(terminal `(mpbid (Lsyl abl_jumpsCg (Lsyl anr (Lsyl ho anl))) (Lsyl abl_jumpsReg (iand ,image (Lsyl anl (Lsyl ho anl)))))))
	))
