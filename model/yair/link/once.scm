(define-library (model yair link once)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair link link) F) model/yair/link/link:))
	(export F)
	(begin
		(define F (unit "model/yair/link/once"))
		(import-unit F model/yair/link/link:F)
		(def F yl_once ((T A class) (dummy h e f set)) wff
			#"A. h A. e A. f (pr e h e. T /\ pr f h e. T -> pr e f e. A)")
		(def F yl_alike ((dummy a b f n r s d o set)) class
			#"relationClass a b (a = b \/ ( E. f E. n E. r E. s E. d E. o (a = linux_amd64_readEvent f n r d /\ b = linux_amd64_readEvent f n s o) \/ E. f E. d E. r E. s (a = linux_amd64_writeEvent f d r /\ b = linux_amd64_writeEvent f d s)))")
		(def F yl_exact ((Q R A class) (dummy e f set)) wff
			#"A. e A. f (pr e f e. A /\ (yl_eventOf Q R e \/ yl_eventOf Q R f) -> e = f)")))
