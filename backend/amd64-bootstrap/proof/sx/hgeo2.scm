# The geometry of each site of an image: its type, its place, its first instruction and the blocks around it
(define-library (backend amd64-bootstrap proof sx hgeo2)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend amd64-bootstrap proof sx lits)
		(backend amd64-bootstrap proof sx gind)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (backend amd64-bootstrap proof sx hgeo) F) backend/amd64-bootstrap/proof/sx/hgeo:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/hgeo2"))
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/hgeo:F)
		(define (s . l) (string-concatenate l))
		# a site is typed, its place is a natural
		(define (site-inv p) `(Lsyl sx_isSiteInv (Lsyl sx_isSite_elE ,p)))
		(theorem F local abs_gTy ((E class)) #"E e. sxt_Site -> xSet (abs_tyOf (sx_arg3 E))"
			`(Lsyl abs_tySet (Lsyl anr (Lsyl anr (Lsyl anr ,(site-inv 'Lid))))))
		(theorem F local abs_gNat ((E class)) #"E e. sxt_Site -> pNat (natv (sx_arg2 E))"
			`(Lsyl natvNat (Lsyl anl (Lsyl anr (Lsyl anr ,(site-inv 'Lid))))))
	))
