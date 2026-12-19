# The base of the pad runs (bench.sh): the evaluator's lemmas and track E's compiler base
(define-library (SX eval bench padbase)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX eval lemmas) F) SX/eval/lemmas:)
		(prefix (only (SX cc full base) F) SX/cc/full/base:))
	(export F)
	(begin
		(define F (unit "SX/eval/bench/padbase"))
		(import-unit F SX/eval/lemmas:F)
		(import-unit F SX/cc/full/base:F)))
