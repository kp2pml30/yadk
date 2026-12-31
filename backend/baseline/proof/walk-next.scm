# What the blocks between 2 items do
(define-library (backend baseline proof walk-next)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof walk) walks walks-text)
		(prefix (only (backend baseline proof lists) F) backend/baseline/proof/lists:)
		(prefix (only (backend baseline proof code) F) backend/baseline/proof/code:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/walk-next"))
		(import-unit F backend/baseline/proof/lists:F)
		(import-unit F backend/baseline/proof/code:F)
		(define F
			(walks F "ywn"
				'((yw_ended "ended" (A . "size_arena"))
					(yw_next "next" (A . "size_arena") (T A "top") (R A "next") (S A "stop") (Z A "final")))))
		(define mm0
			(walks-text F '("lists.mm0" "code.mm0")
				'(("Written by `../tests/walks.sh` from walk-next.scm\n--| The end of a body: none is open, and the next item is due" yw_ended)
					("The next item: the end, a record that isn't read yet, or the topmost one of the stack, which is at work where it is if its op is below `final`, and as a copy\n--| with no front else"
						yw_next))))))
