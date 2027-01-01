# In a state of `ys_first` the registers are in their order and no name has a place, as the proofs on registers say it: `ys_ready_registers`
(define-library (backend baseline proof start-registers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof formulas) add-decls decls-text)
		(rename (only (backend baseline proof states) theorem) (theorem named))
		(only (backend baseline proof start-way) run with-run ready)
		(prefix (only (backend baseline proof start-tables) F) backend/baseline/proof/start-tables:)
		(prefix (only (backend baseline proof start-way) F) backend/baseline/proof/start-way:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/start-registers"))
		(import-unit F backend/baseline/proof/start-way:F)
		(import-unit F backend/baseline/proof/start-tables:F)
		(define here (string-append "ys_ready L M " run " Source"))
		(define F
			(add-decls F
				(list
					(named 'ys_ready_registers 'pub (list (append '(L M) with-run)) (string-append here " → rl_order_ok M A ∧ rl_places M A sx_noPlace")
						(list ':steps
							(list 'g (string-append here " → " ready) 'Lid)
							(list 'm (string-append here " → yi_memory M") '(Lsyl (Lsyl anl anl) g))
							(list 'a (string-append here " → ys_arena M A ∧ ya_area M A blc_size_arena") '(Lsyl (Lsyl anr (Lsyl anl anr)) g))
							'(iand (ys_arena_ordered (Lsyl anl a)) (ys_arena_none m (Lsyl anr a) (Lsyl anl a))))))))
		(define mm0
			(decls-text F '("start-way.mm0" "start-tables.mm0") "Written by `../tests/safe.sh`: the registers at the first `next`, as the proofs on registers say it"))
))
