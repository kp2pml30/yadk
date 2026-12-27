# The claim about the compiler of `correct.mm0` holds for the ELF that the YAIR compiler makes of a text of that program
(define-library (frontend lisp compiler top elf)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (backend object proof simtac) V congr)
		(prefix (only (bootstrap yair-compiler correct) F) bootstrap/yair-compiler/correct:)
		(prefix (only (frontend lisp compiler free) F) frontend/lisp/compiler/free:)
		(prefix (only (frontend lisp compiler top correct) F) frontend/lisp/compiler/top/correct:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/top/elf"))
		(import-unit F frontend/lisp/compiler/top/correct:F)
		(import-unit F bootstrap/yair-compiler/correct:F)
		(import-unit F frontend/lisp/compiler/free:F)
		(define str string-append)

		# --What is claimed
		(define text #"(bytes_seq i n /\ a = io_cat F i)")
		(define success #"((io_in h a /\ io_out h o) /\ io_exits h mz)")
		(define ran (str #"((h ec. elf_regTraces X /\ " text #") /\ " success ")"))
		(def F lcc_elfFor ((X F class) (dummy i o h a n set)) class (str "relationClass i o (E. h E. a E. n " ran ")"))
		(define written #"(((sxt_text (sxd_bytes T) d /\ yr_program d = sx_yIs r) /\ yt_bottom r = sx_Some q) /\ lcc_isDirect (sxd_prog q))")
		(def F lcc_isText ((T class) (dummy d r q set)) wff (str "E. d E. r E. q " written))
		(define made #"(A. d (sxt_text (sxd_bytes T) d -> yr_program d = sx_yIs p) /\ refines (elf_regTraces X) (yt_traces p))")
		(def F lcc_elfOf ((T X class) (dummy p d set)) wff (str "E. p " made))

		# --Each pair of the ELF is one of the program
		(def F local lct_ran ((X F class) (i o set) (dummy h a n set)) wff (str "E. h E. a E. n " ran))
		(theorem F lct_ranOpen ((X F class) (i o set) (bound h a n set)) (str "lct_ran X F i o -> E. h E. a E. n " ran) 'Lid)
		(theorem F lct_ranC ((X F class) (i o x y set)) #"i = x /\ o = y -> (lct_ran X F i o <-> lct_ran X F x y)"
			(named '(!! exeqd h @ !! exeqd a @ !! exeqd n @ aneqd (aneq2d (aneqd (Lsyl xSeqC anl) (Lsyl Teqeq2 (Lsyl lct_catC anl)))) (aneq1d (aneq2d (Lsyl lct_outC anr))))))
		(theorem F lct_ranIs ((X F class) (i o set)) #"pr i o e. lcc_elfFor X F <-> lct_ran X F i o"
			'(bitr (ax_mp xEdge bicom) (!! relationAt a1 b1 (exp (Lsyl lct_ranC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F lct_directC ((P Q class)) "P = Q -> (lcc_isDirect P <-> lcc_isDirect Q)" '(:steps (by congr)))
		(theorem F lct_tracesC ((P Q class) (h set)) "P = Q -> (h ec. yb_traces P <-> h ec. yb_traces Q)" '(:steps (by congr)))
		(theorem F lct_refinesC ((T A B class)) "A = B -> (refines T A <-> refines T B)" '(:steps (by congr)))
		(theorem F lct_bottomC ((A B class)) "A = B -> yb_traces A = yb_traces B" '(:steps (by congr)))
		(theorem F lct_lineClose ((F class) (i o set) (bound p h a n set))
			(str #"E. p E. h E. a E. n (((lcc_isDirect p /\ h ec. yb_traces p) /\ " text #") /\ " success ") -> lct_line F i o") 'Lid)
		(theorem F lct_ranLine ((X D F class) (i o set) (bound p h a n set) (hd "xSet D"))
			#"(lcc_isDirect D /\ refines (elf_regTraces X) (yb_traces D)) /\ lct_ran X F i o -> lct_line F i o"
			`(Lsyl (!! lct_lineClose p h a n) (!! xPut p hd ,(map-ex '(h a n) `(Lsyl (!! lct_ranOpen h a n) ,(pth 'anl 'anr))
				`(iand (iand (iand (mpbird (Lsyl lct_directC ,(at 2 1)) ,(pth (up 2) 'anl 'anl))
						(mpbird (Lsyl lct_tracesC ,(at 2 1)) (sylc refines_at ,(pth (up 2) 'anl 'anr) ,(pth 'anr 'anl 'anl))))
					,(pth 'anr 'anl 'anr)) ,(snd 'anr))))))
		(theorem F lct_meansBottom ((P Q class)) "yt_bottom P = sx_Some Q -> yt_traces P = yb_traces (sxd_prog Q)"
			'(mEqTrd (Lsyl ws_ifT (mEqTrd sx_headEq (La1i sx_headNode))) (Lsyl lct_bottomC (Lsyl sxb_spEq (mEqTrd sx_arg1Eq (La1i sx_arg1Node))))))
		(theorem F lct_textOpen ((T class) (bound d r q set)) (str "lcc_isText T -> E. d E. r E. q " written) 'Lid)
		(theorem F lct_elfOpen ((T X class) (bound p d set)) (str "lcc_elfOf T X -> E. p " made) 'Lid)
		(theorem F lct_elfPair ((T X F class) (i o set) (bound d r q p h a n set)) #"(lcc_isText T /\ lcc_elfOf T X) /\ pr i o e. lcc_elfFor X F -> pr i o e. lcc_directFor F"
			(uses '(d r q) `(Lsyl (!! lct_textOpen d r q) ,(pth 'anl 'anl))
				(uses '(p) `(Lsyl (!! lct_elfOpen p d) ,(pth (up 1) 'anl 'anr))
					(let ((read (pth (at 2 1) 'anl 'anl)))
						`(Lsyl (bi2i lct_pairIs) (Lsyl (!! lct_ranLine p h a n sxd_spSet) (iand (iand ,(snd (at 2 1))
							(mpbid (Lsyl lct_refinesC (Lsyl lct_meansBottom (mEqTrd (Lsyl yt_bottomEq (Lsyl sx_yIs_inj1 ,(tr2 `(Lmpd ,(fst read) (Lsyl (!! eal d) ,(fst 'anr))) (snd read)))) ,(pth (at 2 1) 'anl 'anr))))
								,(snd 'anr)))
							(Lsyl (bi1i lct_ranIs) ,(snd (up 2))))))))))

		# --The ELF is correct
		(theorem F pub lcc_elfMade ((T O class)) #"sx_isList abs_byte T /\ yc_main T = sx_ok O -> lcc_elfOf T (sxd_bytes O)"
			'(Lsyl (!! eximi p (iand (Lsyl anr (Lsyl anl anl)) anr)) (sylc (!! yc_correct d p) anl anr)))
		(define given #"(lct_front F N P /\ (lct_reader F /\ lct_baseline F))")
		(theorem F pub lm_elfCorrectOf ((T X F N P class)) (str #"(lcc_isText T /\ lcc_elfOf T X) /\ " given " -> lm_correct (lcc_elfFor X F)")
			`(!! iald i (!! iald o (exp (Lsyl (!! lct_goodOpen p)
				(Lsyl (!! lct_pairGood p l i m a n r q k m1 b t x j c s m2 h n2 w e z m3 a1 w1 r1 s1 v g h1 x1 y o u d q1 n1 h3 i1 b1 c1)
					(iand ,(snd 'anl) (Lsyl (!! lct_elfPair d r q p h a n) (iand ,(fst 'anl) anr)))))))))
		(define compiled #"((sx_isList abs_byte T /\ yc_main T = sx_ok O) /\ lcc_isText T)")
		(theorem F pub lm_elfCorrect ((T O F N P class)) (str compiled #" /\ " given " -> lm_correct (lcc_elfFor (sxd_bytes O) F)")
			`(Lsyl lm_elfCorrectOf (iand (iand ,(snd 'anl) (Lsyl lcc_elfMade ,(fst 'anl))) anr)))
		(theorem F pub lf_elfCorrect ((T O F N P class)) (str compiled #" /\ " given " -> lf_correct (lcc_elfFor (sxd_bytes O) F)")
			'(Lsyl lf_correctOf lm_elfCorrect))
	))
