# The process of an image refines its program, if every body is ahead of the bottom
(define-library (backend amd64-baseline proof sound)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd num)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend amd64-bootstrap proof layout) elf-code-end)
		(only (bootstrap sx lib context) tr sym)
		(prefix (only (backend amd64-baseline proof values) F) backend/amd64-baseline/proof/values:)
		(prefix (only (backend amd64-baseline proof lofset) F) backend/amd64-baseline/proof/lofset:)
		(prefix (only (backend amd64-baseline proof meets) F) backend/amd64-baseline/proof/meets:)
		(prefix (only (backend amd64-baseline proof starts) F) backend/amd64-baseline/proof/starts:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/sound"))
		(import-unit F backend/amd64-baseline/proof/values:F)
		(import-unit F backend/amd64-baseline/proof/lofset:F)
		(import-unit F backend/amd64-baseline/proof/meets:F)
		(import-unit F backend/amd64-baseline/proof/starts:F)
		(define (s . xs) (string-concatenate xs))

		# -- The end has no step

		(theorem F abj_notEnd ((N class) (x y z set) (bound s t p r k e u v set)) #"pr x (pr y z) e. elf_regStep N -> ~ x = mz"
			(with-dummies (q r2 k2 d)
				`(Lsyl (!! eex s (!! eex t (Lmpd anl (Lsyl (!! eex p (!! eex r (!! eex k (!! eex e (!! eex u (!! eex v (exp
						(mpbird (noteqd (Lsyl Teqeq1 ,(tr (sym (pth 'anr 'anl)) (pth 'anl 'anl 'anl 'anl)))) (La1i (xPairNe xSetS)))))))))) anr))))
					(!! xRelE s t xSetS (xSetP xSetS xSetS)))))
		(theorem F abj_endNo ((N class) (x y z set) (bound s t p r k e u v set) (Q wff)) #"x = mz /\ pr x (pr y z) e. elf_regStep N -> Q"
			'(sylc absurd (Lsyl (!! abj_notEnd s t p r k e u v) anr) anl))
		(theorem F abj_ubIs ((S class) (A set) (bound p set)) #"run_ub S A <-> ~ A = mz /\ ~ E. p pr A p e. S" 'biid)
		(theorem F abj_ubNo ((S class) (A set) (Q wff) (bound p set)) #"run_ub S A /\ (A = mz \/ E. p pr A p e. S) -> Q"
			'(Lmpd anr (eord (exp (sylc absurd (Lsyl anl (Lsyl (bi1i (!! abj_ubIs p)) (Lsyl anl anl))) anr))
				(exp (sylc absurd (Lsyl anr (Lsyl (bi1i (!! abj_ubIs p)) (Lsyl anl anl))) anr)))))

		# -- For the layout of the image

		(define image "sx_isList sxt_BBlock B /\\ bl_image B = sx_Some O")
		(define bottom "traces (yb_start (sxd_prog B)) (yb_step (sxd_prog B) (abg_Lof B))")
		(define file '(!! abg_file c z s))
		(define elf-file (pth file 'anl 'anl 'anl 'anl))
		(define words (pth file 'anl 'anr 'anl))
		(define labels (pth file 'anl 'anr 'anr 'anl))
		(define placed (pth file 'anl 'anr 'anr 'anr))
		(define v-set '(La1i sxd_spSet))
		(theorem F abj_world ((B O class) (bound c z s set)
				(h #"sx_isList sxt_BBlock B /\ bl_image B = sx_Some O -> abl_bodiesOk (sxd_bytes O) B (abg_Lof B) (abg_labels B)"))
			(s image " -> ((abl_bodiesOk (sxd_bytes O) B (abg_Lof B) (abg_labels B) /\\ ((sx_isLabels (abg_labels B) /\\ abs_lb (abg_labels B)) /\\ "
				"(pNat (x_len (sxd_bytes O)) /\\ ~ paLT elf_codeEnd (pAdd u400000 (x_len (sxd_bytes O)))))) /\\ xSet (sxd_bytes O)) /\\ "
				"(sx_isList sxt_BBlock B /\\ abl_placedOk (sxd_bytes O) B (abg_Lof B) (abg_labels B))")
			`(iand (iand (iand h (iand ,labels (Lsyl elf_fileLen ,elf-file))) ,v-set) (iand anl ,placed)))
		# The simulation: `hi`, `hu` and `hs` of `abj_refines` and `abj_halts`
		(define sim-start
			`(exp (Lmpd (Lsyl (Lsyl anr ,file) anl) (!! opsElim z (exp (Lsyl (!! abj_start b r j k)
				(iand (iand (iand (Lsyl h ,(up 2)) (Lsyl (iand anl ,placed) ,(up 2))) (iand (Lsyl (iand (iand ,v-set ,elf-file) ,(pth file 'anl 'anl 'anl 'anr)) ,(up 2)) anr)) (Lsyl anr anl))))))))
		(define (meets e c) `(Lsyl (! abj_meets _ _ _ _ a b ,e ,c w d) (iand (iand (Lsyl (!! abj_world c z s h) (Lsyl anl anl)) (Lsyl anr anl)) anr)))
		(define sim-stuck
			`(exp (Lmpd (Lsyl ,(meets 'a 'a) anl) (eord (exp (Lsyl (!! abj_ubNo w) (iand (Lsyl anr anl) (orld anr))))
				(exp (Lmpd anr (eord (exp (Lsyl (!! abj_ubNo w) (iand ,(pth (up 2) 'anr) (orrd (Lsyl anl anr))))) (exp anr))))))))
		(define sim-step
			`(exp (Lmpd (Lsyl ,(meets 'e 'c) anl) (eord (exp (Lsyl (!! abj_endNo s1 t1 p1 r1 k1 e1 u1 v1) (iand anr (Lsyl anr anl))))
				(exp (Lmpd anr (orim1d (exp (Lmpd ,(pth (up 2) 'anr) (Lsyl anr anr))))))))))
		(theorem F abj_core ((B O class) (bound a b c d e w z s s1 t1 p1 r1 k1 e1 u1 v1 set)
				(h #"sx_isList sxt_BBlock B /\ bl_image B = sx_Some O -> abl_bodiesOk (sxd_bytes O) B (abg_Lof B) (abg_labels B)"))
			(s image " -> refines (elf_regTraces (sxd_bytes O)) (" bottom ")")
			`(!! abj_refines a b c d e ,(fst words) (exp (Lsyl ,(pth '(!! abg_file c z a) 'anl 'anl 'anr) anl)) ,sim-start ,sim-stuck ,sim-step))
		(theorem F abj_coreHalts ((B O H class) (bound a b c d e w z s s1 t1 p1 r1 k1 e1 u1 v1 set) (nil #"mz e. H")
				(h #"sx_isList sxt_BBlock B /\ bl_image B = sx_Some O -> abl_bodiesOk (sxd_bytes O) B (abg_Lof B) (abg_labels B)"))
			(s "(" image ") /\\ yl_halts (yb_start (sxd_prog B)) (yb_step (sxd_prog B) (abg_Lof B)) H -> yl_halts (elf_start (sxd_bytes O)) (elf_regStep (x_len (sxd_bytes O))) H")
			(let ((in-image `(iand (iand (Lsyl anl ,(up 2)) (Lsyl anr anl)) anr)))
				`(!! abj_halts a b c d e nil (Lsyl ,(fst words) anl) (Lsyl ,sim-start anl) (Lsyl ,sim-stuck ,in-image) (Lsyl ,sim-step ,in-image) anr)))

		# -- For the bottom's machine with some layout

		(theorem F abj_startHas ((I S class) (bound a x set)) #"E. a a ec. I -> mz e. traces I S"
			`(!! eex a (Lsyl (bi2i (!! df_clel x)) (!! xPut x ,(num 0) (iand anr (Lsyl xTrace0 (iand anl anr)))))))
		(define (in-low l) (s "((yb_layout P " l " /\\ yb_low C " l ") /\\ h ec. traces (yb_start P) (yb_step P " l "))"))
		(theorem F abj_lowAt ((C P class) (h set) (bound l set)) (s "h ec. yb_lowTraces C P <-> E. l " (in-low "l")) '(!! mBeta i (!! exeqd l (aneq2d xClel))))
		(theorem F abj_lowCg ((C P M N class) (h set)) (s "M = N -> (" (in-low "M") " <-> " (in-low "N") ")") '(:steps (by congr)))
		(theorem F abj_lowIn ((C P L class) (h set) (bound l set)) (s "xSet L /\\ " (in-low "L") " -> h ec. yb_lowTraces C P")
			`(!! opsUse m anl (Lsyl (bi2i (!! abj_lowAt l)) (!! xPut l xSetS (mpbird (Lsyl abj_lowCg ,(tr 'anr '(Lsyl anr anl))) (Lsyl anr ,(up 2)))))))
		(theorem F abj_lowAny ((C P class) (h set) (bound l set)) #"h ec. yb_lowTraces C P -> h ec. yb_traces P"
			'(Lsyl (bi2i (!! xProgramAt l)) (Lsyl (!! eximi l (iand (Lsyl anl anl) anr)) (bi1i (!! abj_lowAt l)))))
		(theorem F pub abl_lowSoundOf ((C B O class)
				(h #"sx_isList sxt_BBlock B /\ bl_image B = sx_Some O -> abl_bodiesOk (sxd_bytes O) B (abg_Lof B) (abg_labels B)"))
			(s "(" image ") /\\ (pNat C /\\ ~ paLT C elf_codeEnd) -> refines (elf_regTraces (sxd_bytes O)) (yb_lowTraces C (sxd_prog B))")
			(let ((small '(Lsyl (Lsyl anl anl) (Lsyl abg_image anl))) (file '(Lsyl (!! abg_file c z s) anl)))
				`(iand (a1d (Lsyl (!! abj_startHas s x) ,(pth file 'anl 'anl 'anr)))
					(!! iald g (exp (Lsyl (!! abj_lowIn l) (iand (Lsyl (Lsyl abj_lofSet ,small) anl) (iand
						(Lsyl (iand (Lsyl abg_layout ,small) (Lsyl abg_lowWords (iand ,small anr))) anl)
						(Lmpd anr (Lsyl (!! eal g) (Lsyl anr (Lsyl (!! abj_core a b c d e w z s s1 t1 p1 r1 k1 e1 u1 v1 h) (Lsyl anl anl)))))))))))))
		(theorem F pub abl_soundOf ((B O class) (bound b o set)
				(h #"sx_isList sxt_BBlock B /\ bl_image B = sx_Some O -> abl_bodiesOk (sxd_bytes O) B (abg_Lof B) (abg_labels B)"))
			(s "ws_isSet O -> ws_isSet B -> " image " -> refines (elf_regTraces (sxd_bytes O)) (yb_traces (sxd_prog B))")
			(let ((low `(Lsyl (abl_lowSoundOf h) (iand Lid (La1i (iani ,(bkM-nat elf-code-end) (ax_mp ,(bkM-nat elf-code-end) ordIrrefl)))))))
				`(La1i (La1i (iand (a1d (Lsyl (!! abj_startHas s x) ,(pth '(!! abg_file c z s) 'anl 'anl 'anr)))
					(!! iald g (exp (Lsyl (!! abj_lowAny l) (Lmpd anr (Lsyl (!! eal g) (Lsyl anr (Lsyl ,low anl))))))))))))

		# -- The end of runs, if the program ends with each layout

		(define (ends l) (s "(yb_layout P " l " /\\ yb_low C " l " -> yl_halts (yb_start P) (yb_step P " l ") H)"))
		(theorem F abj_endsCg ((C P H M N class)) (s "M = N -> (" (ends "M") " <-> " (ends "N") ")") '(:steps (by congr)))
		(theorem F abj_endsAt ((C P H L class) (bound l set)) (s "A. l " (ends "l") " /\\ E. l l = L -> " (ends "L"))
			'(Lsyl (!! eex l (mpbid (Lsyl abj_endsCg anr) anl)) alanex))
		(theorem F pub abl_haltsOf ((C B O H class) (bound l set) (nil #"mz e. H")
				(h #"sx_isList sxt_BBlock B /\ bl_image B = sx_Some O -> abl_bodiesOk (sxd_bytes O) B (abg_Lof B) (abg_labels B)"))
			(s "((" image ") /\\ (pNat C /\\ ~ paLT C elf_codeEnd)) /\\ A. l (yb_layout (sxd_prog B) l /\\ yb_low C l -> yl_halts (yb_start (sxd_prog B)) (yb_step (sxd_prog B) l) H) -> "
				"yl_halts (elf_start (sxd_bytes O)) (elf_regStep (x_len (sxd_bytes O))) H")
			(let ((small `(Lsyl (Lsyl anl anl) (Lsyl abg_image ,(up 2)))))
				`(Lsyl (!! abj_coreHalts a b c d e w z s s1 t1 p1 r1 k1 e1 u1 v1 nil h) (iand ,(up 2)
					(Lmpd (iand (Lsyl abg_layout ,small) (Lsyl abg_lowWords (iand ,small (Lsyl anr anl))))
						(Lsyl (!! abj_endsAt l) (iand anr (Lsyl abj_lofSet ,small))))))))
))
