# What the items `15`, `op-const` and the end of `op-fence` do
(define-library (backend baseline proof walk-sink)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof walk) walks walks-text)
		(prefix (only (backend baseline proof lists) F) backend/baseline/proof/lists:)
		(prefix (only (backend baseline proof code) F) backend/baseline/proof/code:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/walk-sink"))
		(import-unit F backend/baseline/proof/lists:F)
		(import-unit F backend/baseline/proof/code:F)
		(define F
			(walks F "yws"
				'((yw_sink_forget "sink-forget" (A . "size_arena"))
					(yw_sink_const "sink-const" (A . "size_arena") (T A "item") (X T 24) (N T 8) (V T 56) (D A "gen"))
					(yw_sink_const_39 "sink-const+39" (A . "size_arena"))
					(yw_sink_fence "sink-fence" (A . "size_arena") (T A "item") (V T 56))
					(yw_sink_fence_26"sink-fence+26" (O . #false) (A . "size_arena") (V . #false) (R A "pos"))
					(yw_sink_fence_13 "sink-fence+13" (A . "size_arena")))))
		(define mm0
			(walks-text F '("lists.mm0" "code.mm0")
				'(("Written by `../tests/walks.sh` from walk-sink.scm\n--| An item without code" yw_sink_forget)
					("A constant: the item T gives the name X the width N and the value V. Its place is assigned where both are in bounds, else it is refused" yw_sink_const)
					("Behind the assignment" yw_sink_const_39)
					("A fence: whether its order V is one of `fence-orders`, the bits 2 to 5" yw_sink_fence)
					("A fence of the order V behind the check O that it is one: only `order-sc` has code, 3 octets at R" yw_sink_fence_26)
					("Behind the code" yw_sink_fence_13))))))
