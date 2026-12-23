# What the program that the reader gives does
(define-library (frontend yair text means)
	(import (owl toplevel)
		(core file)
		(prefix (only (frontend yair text export bottom) F) frontend/yair/text/export/bottom:)
		(prefix (only (backend object proof dec) F) backend/object/proof/dec:))
	(export F)
	(begin
		(define F (unit "frontend/yair/text/means"))
		(import-unit F frontend/yair/text/export/bottom:F)
		(import-unit F backend/object/proof/dec:F)
		(def F yt_traces ((P class)) class
			#"ws_if (sx_head (yt_bottom P) = sym_Some) (yb_traces (sxd_prog (sx_arg1 (yt_bottom P)))) (yo_traces (yod_prog P))")))
