# What the blocks between 2 items do
(define-library (backend baseline proof walk-next)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof walk) walks walk-specs walk-theorems walks-text)
		(only (backend baseline proof rank-0) rank-0 rank-0-blocks)
		(prefix (only (backend baseline proof calls) F) backend/baseline/proof/calls:)
		(prefix (only (backend baseline proof octets) F) backend/baseline/proof/octets:)
		(prefix (only (backend baseline proof code) F) backend/baseline/proof/code:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/walk-next"))
		(import-unit F backend/baseline/proof/calls:F)
		(import-unit F backend/baseline/proof/octets:F)
		(import-unit F backend/baseline/proof/code:F)
		(define groups
			'(("Written by `../tests/walks.sh` from walk-next.scm\n--| The next item: the end, a record that isn't read yet, or the topmost one of the stack"
					"ended" "next")
				("A record as an item"
					"next-record" "next-record+418" "next-record+409" "next-record+384" "next-record+372" "next-record+324" "next-record+294" "next-record+287" "next-record+315"
					"next-record+308" "next-record+302" "next-record+281" "next-record+276" "next-record+343" "next-record+336" "next-record+364" "next-record+357" "next-record+351"
					"next-record+330" "next-record+266" "next-record+259" "unused" "next-record+50" "next-record+248" "next-record+228" "next-record+221" "next-record+216"
					"next-record+211" "next-record+201" "next-record+193" "next-record+192" "next-record+186" "next-record+148" "types" "next-record+136" "next-record+127")
				("The room that an item needs, a comparison that waits for it, and the block of its row"
					"enter" "enter+141" "enter+133" "enter+128" "enter+123" "enter+119" "enter+112" "enter+105" "enter+94" "enter+87" "flush" "flush+62" "flush+53" "flush+50" "flush+45"
					"go")
				("The 2nd arm of a branch, for which the changes of the 1st one are undone"
					"second-arm" "undo")
				("The end: the output, or the number of what is refused and of the record"
					"finish" "finish+34" "compiled" "drain" "refused" "digits" "refused+18")))
		(define F (walks F "ywn" (walk-specs "yw" rank-0 rank-0-blocks groups)))
		(define mm0 (walks-text F '("calls.mm0" "octets.mm0" "code.mm0") (walk-theorems "yw" groups)))))
