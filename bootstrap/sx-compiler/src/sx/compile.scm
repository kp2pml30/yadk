# The compiler of SX: the frontend (frontend/sx), the lowering of trees and calls to an arena (bootstrap/arena) and the
# backend

(define-library (bootstrap sx-compiler src sx compile)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (model yair sx)
		(frontend sx ast) (frontend sx front) (bootstrap arena mem) (bootstrap arena lower) (bootstrap sx-compiler src bk image))
	(export sx-top-sx sxc-lower sxc-compile)
	(begin
		(define-sx sx-top-sx (sx-fs-front sx-ar-lower sx-cc-bk-image)
			(define-type Image (or ('image (List Nat)) ('refused Lowered) 'tooLarge))
			# the program in the backend's input, with tables of 2^k cells
			(define-fn (sxc-lower (p Prog) (k Nat)) Lowered (match p (('prog ns _) (ar-lower (fs-blocks p) (list-len ns) k))))
			(define-fn (sxc-image (r Lowered)) Image
				(match r
					(('lowered l d) (match (c-p4c-compile lab-eq l d) (('ok bs) `(image ,bs)) ('err 'tooLarge)))
					(_ `(refused ,r))))
			(define-fn (sxc-compile (p Prog) (k Nat)) Image (sxc-image (sxc-lower p k))))))
