# The queue of the compiler in stack.scm: what each block of its result was compiled from
(define-library (frontend sx baseline proof queue)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend sx source dec) F) frontend/sx/source/dec:)
		(prefix (only (backend object proof dec) F) backend/object/proof/dec:)
		(prefix (only (frontend sx baseline export stack) F) frontend/sx/baseline/export/stack:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/queue"))
		(import-unit F frontend/sx/source/dec:F)
		(import-unit F backend/object/proof/dec:F)
		(import-unit F frontend/sx/baseline/export/stack:F)

		(def F skq_itemE ((dummy x set)) class #"sxb_fn x x")
		(def F skq_items ((X class)) class #"sxb_lst sym_Nil skq_itemE sxd_consK mz X")
		(def F skq_placed ((Q A N D L class) (dummy f x y o q set)) wff
			#"E. f E. x E. y E. o E. q (((sx_isSDo D /\ (sx_isNat L /\ sx_isList sxt_Nat A)) /\ (sx_isNat f /\ ((sx_isList sxt_SDo x /\ sx_isList sxt_SDo y) /\ sx_isList sxt_OBlock o))) /\ ((sk_loop f D L A x y o = sx_Some q /\ Q = list_append sk_io q) /\ (N = pAdd (natv sk_first) (natv (list_len o)) /\ natv L = pAdd (ms N) (pAdd (natv (list_len x)) (natv (list_len y))))))")))
