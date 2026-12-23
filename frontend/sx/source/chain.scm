# Chains (`io_chain`) seen from their start
(define-library (frontend sx source chain)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd)
		(prefix (only (model linux io-history) F) model/linux/io-history:))
	(export F)
	(begin
		(define F (unit "frontend/sx/source/chain"))
		(import-unit F model/linux/io-history:F)

		(def F local ioH ((x set) (R class) (dummy y t set)) class #"{y | y = x \/ E. t (iterEdge x t R /\ io_chain t R y)}")
		(theorem F ioHAt ((x y set) (R class) (bound t set)) #"y ec. ioH x R <-> y = x \/ E. t (iterEdge x t R /\ io_chain t R y)"
			'(!! mBeta u @ oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (!! exeqd t @ aneq2d ioRC)))
		(theorem F ioHS ((G wff) (x v w set) (R class)) #"(G /\ v ec. ioH x R) /\ iterEdge v w R -> w ec. ioH x R"
			`(Lsyl (bi2i (!! ioHAt t))
				(Lmpd (Lsyl (bi1i (!! ioHAt t)) (Lsyl anr anl)) @ eord
					(exp @ orrd @ !! xPut t xSetS @ iand
						(mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(at 2 1))) (mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)) ,(snd (up 2))))
						(Lsyl ioR0 (opsSym anr)))
					(exp @ orrd @ Lmpd anr @ Lsyl (!! eximd t @ exp @ iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) anl))) (Lsyl anr anl)))))
		(theorem F pub io_chainHead ((x y set) (R class) (bound t set)) #"io_chain x R y -> y = x \/ E. t (iterEdge x t R /\ io_chain t R y)"
			'(Lsyl (bi1i (!! ioHAt t)) @ Lsyl (!! ioInd v w ioHS) @ iand (iand (La1i tru) (Lsyl (bi2i (!! ioHAt t)) (La1i (orl mEqId)))) Lid))
		(def F local ioC ((x set) (R class) (dummy y set)) class #"{y | io_chain x R y}")
		(theorem F ioCAt ((x y set) (R class)) #"y ec. ioC x R <-> io_chain x R y" '(!! mBeta u ioRC))
		(theorem F ioCS ((G wff) (x v w set) (R class)) #"(G /\ v ec. ioC x R) /\ iterEdge v w R -> w ec. ioC x R"
			'(Lsyl (bi2i ioCAt) @ Lsyl ioRS @ iand (Lsyl (bi1i ioCAt) (Lsyl anr anl)) anr))
		(theorem F pub io_chainCons ((x t y set) (R class)) #"iterEdge x t R /\ io_chain t R y -> io_chain x R y"
			'(Lsyl (bi1i ioCAt) @ Lsyl (!! ioInd v w ioCS) @
				iand (iand (La1i tru) (Lsyl (bi2i ioCAt) (Lsyl ioRS (iand (Lsyl ioR0 (La1i mEqId)) anl)))) anr))))
