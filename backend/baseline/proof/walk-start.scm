# What the blocks up to the first item do, for an input of rank 0 whose output is an ELF
(define-library (backend baseline proof walk-start)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof walk) walks walk-specs walk-theorems walks-text)
		(only (backend baseline proof rank-0) rank-0 rank-0-blocks)
		(prefix (only (backend baseline proof calls) F) backend/baseline/proof/calls:)
		(prefix (only (backend baseline proof octets) F) backend/baseline/proof/octets:)
		(prefix (only (backend baseline proof code) F) backend/baseline/proof/code:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/walk-start"))
		(import-unit F backend/baseline/proof/calls:F)
		(import-unit F backend/baseline/proof/octets:F)
		(import-unit F backend/baseline/proof/code:F)
		(define groups
			'(("Written by `../tests/walks.sh` from walk-start.scm\n--| The input, and the memory for the arena and the output"
					"start" "fill" "loaded" "loaded+61" "loaded+50" "loaded+39" "loaded+32")
				("The header, and the arena from it"
					"compile" "compile+1664" "compile+1660" "compile+1657" "compile+1654" "compile+1651" "compile+1648" "compile+1646" "compile+1643" "compile+1638" "compile+1629"
					"compile+1625" "compile+1624" "clear-header" "compile+1619" "compile+1608" "compile+1597" "compile+1590" "compile+1579")
				("The tables of the arena"
					"clear-blocks" "clear-names" "no-shapes" "no-hashes" "fill-order" "compile+1355" "compile-lift-used+860" "compile-float-used+860" "compile-object-used+860")
				("The head of the ELF"
					"compile+1331" "compile+1330" "compile+1252" "head")))
		(define F (walks F "ywb" (walk-specs "yw" rank-0 rank-0-blocks groups)))
		(define mm0 (walks-text F '("calls.mm0" "octets.mm0" "code.mm0") (walk-theorems "yw" groups)))))
