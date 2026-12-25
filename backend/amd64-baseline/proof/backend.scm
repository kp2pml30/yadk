# The backend is correct: the ELF of a program has only histories of the program, and it starts
(define-library (backend amd64-baseline proof backend)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up pth fst snd)
		(prefix (only (backend amd64-baseline proof sound) F) backend/amd64-baseline/proof/sound:)
		(prefix (only (backend amd64-baseline proof facts) F) backend/amd64-baseline/proof/facts:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/backend"))
		(import-unit F backend/amd64-baseline/proof/sound:F)
		(import-unit F backend/amd64-baseline/proof/facts:F)
		(define file '(!! abg_file c z s))
		(theorem F pub abl_imageFacts ((B O class)) #"sx_isList sxt_BBlock B /\ bl_image B = sx_Some O -> abj_facts (sxd_bytes O) B (abg_Lof B) (abg_labels B)"
			`(Lsyl (bi2i abj_factsAre) (iand (iand ,(pth file 'anl 'anr 'anr 'anl) (Lsyl elf_fileLen ,(pth file 'anl 'anl 'anl 'anl))) (iand anl ,(pth file 'anl 'anr 'anr 'anr)))))

		# -- The pairs of the backend

		(theorem F abl_isPair ((p x set) (bound b o set))
			#"pr p x e. abl_B <-> E. b E. o ((sx_isList sxt_BBlock b /\ bl_image b = sx_Some o) /\ (p = sxd_prog b /\ x = sxd_bytes o))"
			`(bitr3 xEdge (!! relationAt q y (exp (!! exeqd b (!! exeqd o (aneq2d (aneqd (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anl)) (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) anr))))))))))
		# G /\ pr p x e. abl_B -> Q, from Q in the context (image /\ (p = _ /\ x = _)) /\ G
		(define (of-pair q) `(Lmpd anl (Lsyl (!! eex b (exp (Lmpd anr (Lsyl (!! eex o (exp ,q)) anl)))) (Lsyl (bi1i (!! abl_isPair b o)) anr))))
		(define eqs (pth 'anl 'anr))
		(theorem F abl_refinesCg ((C X Y P Q class)) #"P = Q /\ X = Y -> (refines (elf_regTraces X) (yb_lowTraces C P) <-> refines (elf_regTraces Y) (yb_lowTraces C Q))" '(:steps (by congr)))
		(theorem F abl_lowBackendIs ((C B class) (bound p x set)) "yb_lowBackend C B <-> A. p A. x (pr p x e. B -> refines (elf_regTraces x) (yb_lowTraces C p))" 'biid)
		(theorem F pub abl_lowBackendOf ((C class) (bound b o set)
				(h #"sx_isList sxt_BBlock b /\ bl_image b = sx_Some o -> abl_bodiesOk (sxd_bytes o) b (abg_Lof b) (abg_labels b)"))
			#"pNat C /\ ~ paLT C elf_codeEnd -> yb_lowBackend C abl_B"
			`(Lsyl (bi2i (!! abl_lowBackendIs p x)) (!! iald p (!! ialda x ,(of-pair `(mpbird (Lsyl abl_refinesCg ,eqs) (Lsyl (abl_lowSoundOf h) (iand ,(pth 'anl 'anl) anr))))))))
		(theorem F abl_startCg ((X Y class) (bound s set)) "X = Y -> (E. s s ec. elf_start X <-> E. s s ec. elf_start Y)" '(:steps (by congr)))
		(theorem F pub abl_everyStarts ((bound p x s set)) "A. p A. x (pr p x e. abl_B -> E. s s ec. elf_start x)"
			`(!! ax_gen p (!! ax_gen x (ax_mp tru (exp ,(of-pair `(mpbird (Lsyl (!! abl_startCg s) ,(snd eqs)) (Lsyl ,(pth '(!! abg_file c z s) 'anl 'anl 'anr) ,(pth 'anl 'anl)))))))))
))
