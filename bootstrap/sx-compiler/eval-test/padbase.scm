# The base of the pad runs (bench.sh): the evaluator's lemmas and track E's compiler base
(define-library (bootstrap sx-compiler eval-test padbase)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (bootstrap sx-compiler export base) F) bootstrap/sx-compiler/export/base:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/eval-test/padbase"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(import-unit F bootstrap/sx-compiler/export/base:F)))
