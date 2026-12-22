# The export of sx-top-main, the SX compiler for the bottom subset from octets of Core to those of an ELF
(define-library (bootstrap sx-compiler export sx main)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx export export) sx-export)
		(only (bootstrap sx-compiler src sx main) sx-top-main)
		(prefix (only (bootstrap sx-compiler export sx front) F) bootstrap/sx-compiler/export/sx/front:)
		(prefix (only (bootstrap sx-compiler export sx arena) F) bootstrap/sx-compiler/export/sx/arena:)
		(prefix (only (backend amd64-bootstrap proof export image) F) backend/amd64-bootstrap/proof/export/image:)
		(prefix (only (bootstrap sx-compiler export yair) F) bootstrap/sx-compiler/export/yair:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/export/sx/main"))
		(import-unit F bootstrap/sx-compiler/export/sx/front:F)
		(import-unit F bootstrap/sx-compiler/export/sx/arena:F)
		(import-unit F backend/amd64-bootstrap/proof/export/image:F)
		# the constructors of Out, which sx-cc-yair has too
		(import-unit F bootstrap/sx-compiler/export/yair:F)
		(generate F (sx-export sx-top-main "" '()))))
