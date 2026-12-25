# The theorem of the backend, for every program
(define-library (backend amd64-baseline proof correct)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64-baseline proof backend) F) backend/amd64-baseline/proof/backend:)
		(prefix (only (backend amd64-baseline proof induct) F) backend/amd64-baseline/proof/induct:)
		(prefix (only (backend amd64-baseline proof jumps) F) backend/amd64-baseline/proof/jumps:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/correct"))
		(import-unit F backend/amd64-baseline/proof/backend:F)
		(import-unit F backend/amd64-baseline/proof/induct:F)
		(import-unit F backend/amd64-baseline/proof/jumps:F)
		(define bodies '(Lsyl (!! abl_everyBody a c abl_jumpOk abl_jumpIndOk) abl_imageFacts))
		(theorem F pub abl_lowBackend ((C class)) #"pNat C /\ ~ paLT C elf_codeEnd -> yb_lowBackend C abl_B" `(!! abl_lowBackendOf b o ,bodies))
		(theorem F pub abl_lowSound ((C B O class))
			#"(sx_isList sxt_BBlock B /\ bl_image B = sx_Some O) /\ (pNat C /\ ~ paLT C elf_codeEnd) -> refines (elf_regTraces (sxd_bytes O)) (yb_lowTraces C (sxd_prog B))"
			`(abl_lowSoundOf ,bodies))
		(theorem F pub abl_sound ((B O class) (bound b o set))
			#"ws_isSet O -> ws_isSet B -> sx_isList sxt_BBlock B /\ bl_image B = sx_Some O -> refines (elf_regTraces (sxd_bytes O)) (yb_traces (sxd_prog B))"
			`(!! abl_soundOf b o ,bodies))
		(theorem F pub abl_halts ((C B O H class) (bound l set) (nil #"mz e. H"))
			#"((sx_isList sxt_BBlock B /\ bl_image B = sx_Some O) /\ (pNat C /\ ~ paLT C elf_codeEnd)) /\ A. l (yb_layout (sxd_prog B) l /\ yb_low C l -> yl_halts (yb_start (sxd_prog B)) (yb_step (sxd_prog B) l) H) -> yl_halts (elf_start (sxd_bytes O)) (elf_regStep (x_len (sxd_bytes O))) H"
			`(!! abl_haltsOf l nil ,bodies))
))
