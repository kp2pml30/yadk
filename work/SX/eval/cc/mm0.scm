# ya-elab -I work -I . -I elab work/SX/eval/cc/mm0.scm: writes tests/rec.mm0, each goal's value that of
# the untrusted Lisp run
(import (owl toplevel) (ya sys) (only (SX eval cc lits) cc-mm0) (only (SX eval cc goals) rec-goals))

(define (main sys)
	(write-file-string (sys-fs sys) "work/SX/eval/tests/rec.mm0" (cc-mm0 '("../lemmas.mm0" "../../cc/full/base.mm0") rec-goals))
	0)
