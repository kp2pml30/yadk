(define-library (model yair raw order)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw fits) F) model/yair/raw/fits:)
		(prefix (only (model memory single raw) F) model/memory/single/raw:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/order"))
		(import-unit F model/yair/raw/fits:F)
		(import-unit F model/memory/single/raw:F)
		(theorem F pub yq_seen_po ((G class) (a b set)) #"single_consistent G ∧ imm_wf G → related (raw_seen G) a b → related (ex_po G) a b"
			(proof
				(within_union sr_hb (!! within_left z sr_t sr_po
					(!! within_both w sr_t within_identity (!! within_star x y sr_t (within_weak (within_union sr_ar sr_addr))))))))
		(theorem F pub yq_po_seen ((G class) (a b set)) #"related (ex_po G) a b → related (raw_seen G) a b" '(Lsyl raw_seen_hb imm_hb_po))))
