# A program without objects as it is, one with objects lowered
(define-library (bootstrap yair-compiler bottom)
	(import (owl toplevel) (bootstrap sx lang sx) (model yair bottom syntax) (model yair object syntax) (bootstrap sx-compiler src base)
		(frontend yair text bottom) (backend object lower))
	(export sx-yair-lower yc-lower)
	(begin
		(define-sx sx-yair-lower (sx-yair-low sx-object-lower)
			(define-fn (yc-lower (p (List OBlock))) (Option (List BBlock))
				(match (yt-bottom p) (('Some b) `(Some ,b)) ('None (ol-program p)))))))
