# What a certified run of the verified compiler is proved over: its export, the equations of ./code and ./ops, and the
# octets of a text
(define-library (bootstrap sx-compiler fast verified)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx-compiler export sx verified) F) bootstrap/sx-compiler/export/sx/verified:)
		(prefix (only (bootstrap sx-compiler fast ops) F) bootstrap/sx-compiler/fast/ops:)
		(prefix (only (bootstrap sx-compiler fast text) F) bootstrap/sx-compiler/fast/text:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/fast/verified"))
		(import-unit F bootstrap/sx-compiler/export/sx/verified:F)
		(import-unit F bootstrap/sx-compiler/fast/ops:F)
		(import-unit F bootstrap/sx-compiler/fast/text:F)))
