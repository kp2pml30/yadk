# ya-elab -I work -I . -I elab bootstrap/sx-compiler/eval-test/cc/mm0.scm: writes eval-test/rec.mm0, each goal's value that of
# the untrusted Lisp run
(import (owl toplevel) (ya sys) (only (bootstrap sx-compiler eval-test cc lits) cc-mm0) (only (bootstrap sx-compiler eval-test cc goals) rec-goals))

(define (main sys)
	(write-file-string (sys-fs sys) "bootstrap/sx-compiler/eval-test/rec.mm0" (cc-mm0 '("../../sx/eval/lemmas.mm0" "../export/base.mm0") rec-goals))
	0)
