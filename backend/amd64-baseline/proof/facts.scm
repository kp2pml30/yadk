# What every case of the induction over a body knows of the image
(define-library (backend amd64-baseline proof facts)
	(import (owl toplevel)
		(core file)
		(prefix (only (backend amd64-baseline proof bodies) F) backend/amd64-baseline/proof/bodies:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/facts"))
		(import-unit F backend/amd64-baseline/proof/bodies:F)
		(def F abj_facts ((V B L Ls class)) wff
			#"((sx_isLabels Ls /\ abs_lb Ls) /\ (pNat (x_len V) /\ ~ paLT elf_codeEnd (pAdd u400000 (x_len V)))) /\ (sx_isList sxt_BBlock B /\ abl_placedOk V B L Ls)")
		(theorem F pub abj_factsAre ((V B L Ls class))
			#"abj_facts V B L Ls <-> ((sx_isLabels Ls /\ abs_lb Ls) /\ (pNat (x_len V) /\ ~ paLT elf_codeEnd (pAdd u400000 (x_len V)))) /\ (sx_isList sxt_BBlock B /\ abl_placedOk V B L Ls)" 'biid)
))
