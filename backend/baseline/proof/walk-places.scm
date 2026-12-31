# What the procedures do that bring values to registers and put code in the output
(define-library (backend baseline proof walk-places)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof walk) walks walk-specs walk-theorems walks-text)
		(only (backend baseline proof rank-0) rank-0 rank-0-blocks)
		(prefix (only (backend baseline proof calls) F) backend/baseline/proof/calls:)
		(prefix (only (backend baseline proof octets) F) backend/baseline/proof/octets:)
		(prefix (only (backend baseline proof code) F) backend/baseline/proof/code:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/walk-places"))
		(import-unit F backend/baseline/proof/calls:F)
		(import-unit F backend/baseline/proof/octets:F)
		(import-unit F backend/baseline/proof/code:F)
		(define groups
			'(("Written by `../tests/walks.sh` from walk-places.scm\n--| The address of a block, or where it waits for this, and a constant"
					"emit-label" "emit-label+29" "emit-label+15" "emit-constant" "emit-constant+27" "emit-constant+7")
				("The place of a name, and its value in a register"
					"assign" "assign+14" "fetch" "fetch+107" "fetch+64" "fetch+96" "fetch+87" "fetch+30" "move" "move+60" "move+55" "move+20")
				("An op of a register and an operand, and the bits that a width has"
					"alu" "alu+190" "alu+114" "alu+177" "alu+26" "narrow" "narrow+7")
				("Registers that are taken and that become free"
					"evict" "evict+75" "evict+70" "evict+21" "take" "take+13" "given" "given+41" "given+36" "free" "each" "free+48" "free+43" "free+22" "back" "free+67")
				("Comparisons that waited for the next item"
					"compare" "compare+18" "compare+13")
				("The bits above the width of a signed operand, and `lock` in front of an op"
					"signed" "signed+36" "signed+49" "locked" "locked+60" "locked+46" "locked+44")))
		(define F (walks F "ywp" (walk-specs "yw" rank-0 rank-0-blocks groups)))
		(define mm0 (walks-text F '("calls.mm0" "octets.mm0" "code.mm0") (walk-theorems "yw" groups)))))
