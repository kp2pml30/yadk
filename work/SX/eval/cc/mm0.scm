# ya-elab -I work -I . work/SX/eval/cc/mm0.scm: writes the .mm0 of the units of cc/goals, each goal's value
# that of the untrusted Lisp run
(import (owl toplevel) (ya sys) (only (SX eval cc lits) cc-mm0) (only (SX eval cc goals) tmpl-goals front-goals emit-goals rec-goals))

(define units
	(list
		(list "work/SX/eval/tests/tmpl.mm0" '("../lemmas.mm0" "../../cc/full/fe/tmpl.mm0") tmpl-goals)
		(list "work/SX/eval/tests/front.mm0" '("../lemmas.mm0" "../../cc/full/fe/front.mm0") front-goals)
		(list "work/SX/eval/tests/emit.mm0" '("../lemmas.mm0" "../../cc/full/bk/emit.mm0") emit-goals)
		(list "work/SX/eval/tests/rec.mm0" '("../lemmas.mm0" "../../cc/full/base.mm0") rec-goals)))

(define (main sys)
	(for-each (λ (u) (write-file-string (sys-fs sys) (car u) (cc-mm0 (cadr u) (caddr u)))) units)
	0)
