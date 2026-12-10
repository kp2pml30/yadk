# Transpiled from R0.2b/library/compare.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b library compare)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library function) F) R0.2b/library/function:))
	(export F)
	(begin
		(define F (unit "R0.2b/library/compare.mm1"))
		(import-unit F R0.2b/library/function:F)
		(def F cmpRoot ((z set) (R S class) (dummy a b set)) wff
			#"A. a A. b (iterEdge a b R -> iterEdge z b S)")
		(def F cmpSync ((R S class) (dummy a b c d set)) wff
			#"A. a A. b A. c A. d (iterEdge a c S -> iterEdge a b R -> iterEdge c d R -> iterEdge b d S)")
		(def F cmpOut ((S class) (n u m v set)) wff #"(n =s m \/ iterEdge u v S) \/ iterEdge v u S")
		(def F local cmpAll ((z set) (R S class) (n u set) (dummy m v set)) wff
			#"A. m A. v (foldVal z R m v -> cmpOut S n u m v)")
		(def F local cmpClass ((z set) (R S class) (dummy n u set)) class
			#"relationClass n u (cmpAll z R S n u)")
		(theorem F cmpRootAt ((z set) (R S class) (bound a b set))
			#"cmpRoot z R S -> iterEdge a b R -> iterEdge z b S"
			(fresh '(Lsyl (!! eal b) (!! eal a))))
		(theorem F cmpSyncAt ((R S class) (bound a b c d set))
			#"cmpSync R S -> iterEdge a c S -> iterEdge a b R -> iterEdge c d R -> iterEdge b d S"
			(fresh '(Lsyl (!! eal d) @ Lsyl (!! eal c) @ Lsyl (!! eal b) (!! eal a))))
		(theorem F cmpClassAt ((z set) (R S class) (n u set))
			#"iterEdge n u (cmpClass z R S) <-> cmpAll z R S n u"
			(fresh
				'(!! relationAt x y @ exp @ !! aleqd m @ !! aleqd v @ imeq2d @ bitrd
					(oreq1d @ bitrd (oreq1d @ Lsyl eqeq1 anl) (oreq2d @ Lsyl edgeL anr))
					(oreq2d @ Lsyl edgeR anr))))
		(theorem F cmpAllAt ((z set) (R S class) (n u set) (bound m v set))
			#"cmpAll z R S n u -> foldVal z R m v -> cmpOut S n u m v"
			(fresh '(Lsyl (!! eal v) (!! eal m))))
		(def F local cmBoth ((z set) (R S class)) wff #"cmpRoot z R S /\ cmpSync R S")
		(theorem F leftEmpty ((z set) (R S class) (bound e m v set))
			#"(cmBoth z R S /\ zEmpty e) -> foldGen z R m v -> cmpOut S e z m v"
			(fresh
				'(eord (exp @ orld @ orld @ sylc zEmptyUnique anlr anrl)
					(Lcom12 @ !! eex i @ !! eex j @ Lcom12 @ exp @ orld @ orrd @ Lmpd anrr
						(Lsyl cmpRootAt an3l)))))
		(theorem F cmpStart ((z set) (R S class) (bound e set))
			#"cmBoth z R S -> zEmpty e -> cmpAll z R S e z"
			(fresh '(exp @ !! iald m @ !! iald v @ syl5 (bi1i foldUnfold) leftEmpty)))
		(def F local cmpStepHyp ((z set) (R S class) (i u n w set)) wff
			#"cmBoth z R S /\ cmpAll z R S i u /\ zSucc i n /\ iterEdge u w R")
		(theorem F rightEmpty ((z set) (R S class) (bound i u n w m v set))
			#"cmpStepHyp z R S i u n w -> (zEmpty m /\ v =s z) -> cmpOut S n w m v"
			(fresh
				'(exp @ orrd @ mpbird (Lsyl edgeL anrr)
					(Lmpd anlr (Lsyl cmpRootAt (anwl @ anwl @ anwl @ anwl anl))))))
		(theorem F succEqL ((a b s set)) #"a =s b -> (zSucc a s <-> zSucc b s)"
			(fresh '(!! aleqd i @ bieq2d @ bitrd (oreq1d memREq) (oreq2d eqeq2))))
		(theorem F pairIdx ((i n j m set)) #"zSucc i n -> zSucc j m -> i =s j -> n =s m"
			'(exp @ exp @ sylc zSuccUnique anll (mpbird (Lsyl succEqL anr) anlr)))
		(def F local bothSteps ((z set) (R S class) (i u n w j t m v set)) wff
			#"cmpStepHyp z R S i u n w /\ (foldVal z R j t /\ zSucc j m /\ iterEdge t v R)")
		(theorem F cmpPred ((z set) (R S class) (bound i u n w j t m v set))
			#"bothSteps z R S i u n w j t m v -> cmpOut S i u j t"
			'(Lmpd (anwr anll) (Lsyl cmpAllAt (anwl anllr))))
		(theorem F idxB ((z set) (R S class) (i u n w j t m v set))
			#"bothSteps z R S i u n w j t m v -> i =s j -> cmpOut S n w m v"
			'(exp @ orld @ orld @ Lmpd anr @ Lmpd (anwl @ anwr anlr) (Lsyl pairIdx (anwl @ anwl anlr))))
		(theorem F fwdB ((z set) (R S class) (bound i u n w j t m v set))
			#"bothSteps z R S i u n w j t m v -> iterEdge u t S -> cmpOut S n w m v"
			'(exp @ orld @ orrd @ Lmpd (anwl anrr) @ Lmpd (anwl anlr) @ Lmpd anr
				(Lsyl cmpSyncAt (anwl @ anwl @ anwl @ anwl @ anwl anr))))
		(theorem F revB ((z set) (R S class) (bound i u n w j t m v set))
			#"bothSteps z R S i u n w j t m v -> iterEdge t u S -> cmpOut S n w m v"
			'(exp @ orrd @ Lmpd (anwl anlr) @ Lmpd (anwl anrr) @ Lmpd anr
				(Lsyl cmpSyncAt (anwl @ anwl @ anwl @ anwl @ anwl anr))))
		(theorem F rightSuccessor ((z set) (R S class) (bound i u n w j t m v set))
			#"bothSteps z R S i u n w j t m v -> cmpOut S n w m v"
			'(Lmpd cmpPred @ eord (eord idxB fwdB) revB))
		(theorem F cmpAdvance ((z set) (R S class) (bound i u n w set))
			#"cmpStepHyp z R S i u n w -> cmpAll z R S n w"
			(fresh
				'(!! iald m @ !! iald v @ syl5 (bi1i foldUnfold) @ eord rightEmpty
					(Lcom12 @ !! eex j @ !! eex t @ expcom rightSuccessor))))
		(theorem F cmpStable ((z set) (R S class)) #"cmBoth z R S -> foldStable z R (cmpClass z R S)"
			(fresh
				'(iand (!! iald e @ syl6 (bi2i cmpClassAt) cmpStart)
					(!! iald i @ !! iald n @ !! iald u @ !! iald w @ exp @ exp @ exp @ Lsyl (bi2i cmpClassAt)
						@ Lsyl cmpAdvance @ iand (iand (iand an3l (Lsyl (bi1i cmpClassAt) anllr)) anlr) anr))))
		(theorem F pub foldCompare ((z set) (R S class) (bound n u m v set))
			#"cmpRoot z R S -> cmpSync R S -> foldVal z R n u -> foldVal z R m v -> cmpOut S n u m v"
			(fresh
				'(exp @ exp @ Lsyl cmpAllAt
					(Lsyl (bi1i cmpClassAt) (Lmpd anr (Lsyl foldInduction (Lsyl cmpStable anl)))))))))
