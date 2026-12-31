(define-library (model yair raw batchsingle)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw batchfr) F) model/yair/raw/batchfr:)
		(prefix (only (model yair raw batchrmw) F) model/yair/raw/batchrmw:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/batchsingle"))
		(import-unit F model/yair/raw/batchfr:F)
		(import-unit F model/yair/raw/batchrmw:F)
		(theorem F yg_base_wf ((G M W N class) (t set)) #"yg_base G t M W N → ex_wf G"
			(proof
				(f #"yg_base G t M W N → finite (ex_E G)" (sylc yg_batch_finite yg_base_batch yg_base_nat))
				(l #"yg_base G t M W N → wf_labels G" (Lsyl yg_batch_labels yg_base_batch))
				(iand (iand (iand (iand (iand (iand (iand f l) yg_base_wf_po) yg_base_wf_init)
					yg_base_wf_rf) yg_base_wf_mo) yg_base_wf_rmw) yg_base_orders)))
		(theorem F yg_base_order_po ((G M W N class) (t a b set))
			#"yg_base G t M W N → related (single_order G) a b → related (ex_po G) a b"
			(proof
				(m #"yg_base G t M W N → related (ex_mo G) a b → related (ex_po G) a b" (syl6 anll (bi1d yg_base_mo)))
				(within_union (within_union (within_union (La1i Lid) yg_base_rf_po) m) yg_base_fr_po)))
		(theorem F yg_base_consistent ((G M W N class) (t set)) #"yg_base G t M W N → single_consistent G"
			(proof
				(h #"yg_base G t M W N → related (closure (single_order G)) z z → related (ex_po G) z z" (!! within_closure x y yg_base_po_transitive yg_base_order_po))
				(i #"yg_base G t M W N → ¬ related (ex_po G) z z" (Lsyl irreflexive_at yg_base_po_irreflexive))
				(a #"yg_base G t M W N → acyclic (single_order G)" (!! iald z (mtd i h)))
				(iand (iand (iand yg_base_wf yg_base_complete) yg_base_single) a)))))
