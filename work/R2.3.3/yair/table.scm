# Transpiled once from R2.3.3/yair/table.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.3 yair table)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair graph) F) R2.3.3/yair/graph:))
	(export F)
	(begin
		(define F (unit "R2.3.3/yair/table"))
		(import-unit F R2.3.3/yair/graph:F)
		(def F table_cell ((s h i x set) (dummy t set)) wff #"E. t (state_table s h t /\ state_at t i x)")
		(def F table_get ((V N T class) (o s h i set) (bound x set) (C (wff x))) wff
			#"yRes o (wW V N i) x (table_cell s h i x /\ x ec. T) C")
		(def F table_update ((s h i x d set) (dummy g m m2 t t2 set)) wff
			#"E. g E. t E. m E. m2 E. t2 (zOp g t s /\ state_at t h m /\ graph_put m i x m2 /\ graph_put t h m2 t2 /\ zOp g t2 d)")
		# A write needs an already mapped, well-typed index; there is no growth operation.
		(def F table_set ((V N T class) (o s h i x set) (bound d set) (C (wff d)) (dummy u set)) wff
			#"yRes o (wW V N i /\ x ec. T /\ E. u (table_cell s h i u /\ u ec. T)) d (table_update s h i x d) C")))
