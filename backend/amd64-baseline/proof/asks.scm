# At SYSCALL: that the process asks for the op of a let, and what it knows of the names there
(define-library (backend amd64-baseline proof asks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof letbody) F) backend/amd64-baseline/proof/letbody:)
		(prefix (only (backend amd64-baseline proof after) F) backend/amd64-baseline/proof/after:)
		(prefix (only (backend amd64-baseline proof calls) F) backend/amd64-baseline/proof/calls:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/asks"))
		(import-unit F backend/amd64-baseline/proof/letbody:F)
		(import-unit F backend/amd64-baseline/proof/after:F)
		(import-unit F backend/amd64-baseline/proof/calls:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))

		# -- The names but that of the let

		(theorem F abl_knownLess ((Ls E R K G A class) (bound y t v n set)) "abl_known Ls E R K G -> abl_known Ls E R K (abl_but G A)"
			`(Lsyl (bi2i (!! abl_knownIs y t v n)) (!! iald y (!! iald t (!! ialda v (Lmpd (Lsyl anl (Lsyl (bi1i abj_butIs) anr))
				(Lsyl (!! eal v) (Lsyl (!! eal t) (Lsyl (!! eal y) (Lsyl (bi1i (!! abl_knownIs y t v n)) anl))))))))))
		(theorem F pub abl_knownBut ((Ls E X P R K G class) (bound n t v y set))
			#"abl_known Ls E R K G /\ ((sx_isPlaces E /\ sx_isNat X) /\ sx_isPlace P) -> abl_known Ls (bl_put E X P) R K (abl_but G (natv X))"
			`(!! abl_knownTo n t v (Lsyl (!! abl_knownLess y t v n) anl)
				(mpbird (Lsyl abl_heldTo ,(mp* 'abl_atNameNe (pth 'anl 'anr 'anl 'anl) (pth 'anl 'anr 'anl 'anr) (pth 'anr 'anl 'anl) (pth 'anl 'anr 'anr)
						`(mtd (Lsyl abj_butNot ,(pth 'anr 'anr 'anr 'anl)) (exp (Lsyl natvEq anr)))))
					,(pth 'anr 'anr 'anr 'anr))))
		(theorem F pub abl_lostPut ((E X D R class) (bound y z n set))
			#"(abl_words E R /\ abl_vacant E x_r11) /\ ((sx_isPlaces E /\ sx_isNat X) /\ sx_isPlace (sx_pReg D)) -> abj_lost (bl_put E X (sx_pReg D)) X R"
			(let* ((g '(Lsyl anl anl)) (nY (pth 'anl 'anr 'anl))
					(old (tr `(opsSym ,(mp* 'abl_atNameNe (pth g 'anr 'anl 'anl) (pth g 'anr 'anl 'anr) nY (pth g 'anr 'anr) 'anr)) (pth 'anl 'anr 'anr))) (is `(Lsyl abl_regHead ,old)))
				`(Lsyl (bi2i (!! abj_lostIs y z)) (!! iald y (!! ialda z (casesda (orld anr) (orrd (iand
					(mpbid (noteqd (Lsyl Teqeq1 (Lsyl natvEq ,(snd is)))) (Lmpd ,(fst is) (Lsyl (!! abl_vacantAt n) (iand ,(pth g 'anl 'anr) ,nY))))
					(Lsyl abl_wordsAt (iand ,(pth g 'anl 'anl) (iand (iand ,nY (La1i ws_setSet)) ,old)))))))))))

		# -- What is asked

		(define u40 "(yb_bv u40)")
		(define (io f a n u p c)
			(s "(O = linux_amd64_read " f " " a " " n #" /\ x_reg R x_rax = mz \/ O = linux_amd64_write " f " " a " " n #" /\ x_reg R x_rax = u1) /\ "
				"(((yb_at G " f " " u40 " " u #" /\ yb_at G " a " " u40 " " p #") /\ yb_at G " n " " u40 " " c #") /\ ((x_reg R x_rdi = " u #" /\ x_reg R x_rsi = " p #") /\ (x_reg R x_rdx = " c #" /\ x_word " c ")))"))
		(define (mmap n c) (s "(O = linux_amd64_mmap " n #" /\ yb_at G " n " " u40 " " c #") /\ ((x_reg R x_rax = Tb1 u4 /\ elf_mmapAsk R) /\ x_reg R x_rsi = " c ")"))
		(theorem F abl_ioCg ((G O R A B C U P N A2 B2 C2 U2 P2 N2 class))
			(s #"((A = A2 /\ B = B2) /\ C = C2) /\ ((U = U2 /\ P = P2) /\ N = N2) -> ((" (io "A" "B" "C" "U" "P" "N") ") <-> (" (io "A2" "B2" "C2" "U2" "P2" "N2") "))") '(:steps (by congr)))
		(theorem F abl_mmapCg ((G O R A B N M class)) (s #"A = B /\ N = M -> ((" (mmap "A" "N") ") <-> (" (mmap "B" "M") "))") '(:steps (by congr)))
		(theorem F abl_asksIo ((G O R Y C Z class) (u p c set) (bound f a n x q d set)) (s "(" (io "(natv Y)" "(natv C)" "(natv Z)" "u" "p" "c") ") -> abl_asks G O R")
			`(Lsyl (bi2i (!! abj_asksIs f a n x q d)) (orld
				(!! xPut f sxd_natvSet (!! xPut a sxd_natvSet (!! xPut n sxd_natvSet (!! xPut x xSetS (!! xPut q xSetS (!! xPut d xSetS
					(mpbird (Lsyl abl_ioCg (iand (iand (iand ,(at 6 1) ,(at 6 2)) ,(at 6 3)) (iand (iand ,(at 6 4) ,(at 6 5)) ,(at 6 6)))) ,(up 6)))))))))))
		(define ats (s "((yb_at G (natv Y) " u40 #" u /\ yb_at G (natv C) " u40 #" p) /\ yb_at G (natv Z) " u40 " c)"))
		(define (asks rax) (s ats #" /\ (((x_reg R x_rdi = u /\ x_reg R x_rsi = p) /\ (x_reg R x_rdx = c /\ x_word c)) /\ x_reg R x_rax = " rax ")"))
		(theorem F pub abl_asksRead ((G R Y C Z class) (u p c set) (bound f a n x q d set)) (s (asks "mz") " -> abl_asks G (linux_amd64_read (natv Y) (natv C) (natv Z)) R")
			`(Lsyl (!! abl_asksIo f a n x q d) (iand (orld (iand ,same ,(pth 'anr 'anr))) (iand anl ,(pth 'anr 'anl)))))
		(theorem F pub abl_asksWrite ((G R Y C Z class) (u p c set) (bound f a n x q d set)) (s (asks "u1") " -> abl_asks G (linux_amd64_write (natv Y) (natv C) (natv Z)) R")
			`(Lsyl (!! abl_asksIo f a n x q d) (iand (orrd (iand ,same ,(pth 'anr 'anr))) (iand anl ,(pth 'anr 'anl)))))
		(theorem F pub abl_asksMmap ((G R Y class) (c set) (bound f a n x q d set))
			(s "yb_at G (natv Y) " u40 #" c /\ ((x_reg R x_rax = Tb1 u4 /\ elf_mmapAsk R) /\ x_reg R x_rsi = c) -> abl_asks G (linux_amd64_mmap (natv Y)) R")
			`(Lsyl (bi2i (!! abj_asksIs f a x q d n)) (orrd (!! xPut x sxd_natvSet (!! xPut n xSetS
				(mpbird (Lsyl abl_mmapCg (iand anlr anr)) (iand (iand ,same (Lsyl anl ,(up 2))) (Lsyl anr ,(up 2)))))))))

		# -- The site of the call

		(define (site-op x f j t e d i)
			(s "((J = yb_let (natv " x ") (sxd_op " f ") (sxd_term " j #") /\ (sx_isNat " x #" /\ paLT (natv " x #") u1000)) /\ (abl_asks G (sxd_op " f #") R /\ abl_fits B " j " " t " " e "))"))
		(define (site-names x f j t e d i)
			(s "((abl_names Ls " t " R K (abl_but G (natv " x #")) /\ abl_widths " e " (abl_but G (natv " x #"))) /\ natv (ab_width " e " " x ") = u40)"))
		(define (site-place x f j t e d i) (s "(bl_place (sx_arg1 " t ") " x " = sx_pReg " d #" /\ abj_lost (sx_arg1 " t ") " x " R)"))
		(define (site-at x f j t e d i) (s "(pNat " i #" /\ P = x_addr " i ")"))
		(define (move d) (s "(bl_rr (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) " d " sx_Z sx_Nil)"))
		(define (site-text x f j t e d i) (s "abl_code V Ls " (move d) " " j " " t " " i " u2"))
		(define (site-code . xs) (s "(" (apply site-place xs) #" /\ (" (apply site-at xs) #" /\ " (apply site-text xs) "))"))
		(define (site . xs) (s (apply site-op xs) #" /\ (" (apply site-names xs) #" /\ " (apply site-code xs) ")"))
		(define (site-cg part)
			(s #"(((X = X2 /\ F = F2) /\ (T = T2 /\ S = S2)) /\ ((E = E2 /\ D = D2) /\ I = I2)) -> ((" (part "X" "F" "T" "S" "E" "D" "I") ") <-> (" (part "X2" "F2" "T2" "S2" "E2" "D2" "I2") "))"))
		(theorem F abl_siteOpCg ((B G J R X F T S E D I X2 F2 T2 S2 E2 D2 I2 class)) (site-cg site-op) '(:steps (by congr)))
		(theorem F abl_siteNamesCg ((Ls G R K X F T S E D I X2 F2 T2 S2 E2 D2 I2 class)) (site-cg site-names) '(:steps (by congr)))
		(theorem F abl_sitePlaceCg ((R X F T S E D I X2 F2 T2 S2 E2 D2 I2 class)) (site-cg site-place) '(:steps (by congr)))
		(theorem F abl_siteAtCg ((P X F T S E D I X2 F2 T2 S2 E2 D2 I2 class)) (site-cg site-at) '(:steps (by congr)))
		# `congr` in the text of the code takes more bound variables than there may be
		(theorem F abl_putsAt ((V E A B I J K class)) #"A = B /\ I = J -> (abl_text V E A I K <-> abl_text V E B J K)" '(:steps (by congr)))
		(theorem F abl_armsAt ((Z A B class)) "A = B -> (abl_arms Z A <-> abl_arms Z B)" '(:steps (by congr)))
		(theorem F abl_listAt ((T A B class)) "A = B -> (sx_isList T A <-> sx_isList T B)" '(:steps (by congr)))
		(theorem F abl_siteTextCg((V Ls X F T S E D I X2 F2 T2 S2 E2 D2 I2 class) (bound e q z set)) (site-cg site-text)
			(let* ((of-t (pth 'anl 'anr 'anl)) (of-s (pth 'anl 'anr 'anr)) (moves (mp* 'bl_rrEq same (pth 'anr 'anl 'anr) same same)))
				`(syl5bb (!! abj_codeIs e q z) (bitrd
					(aneqd (Lsyl abl_listAt ,moves) (!! exeqd e (!! exeqd q (!! exeqd z (aneq2d (aneqd (Lsyl abl_armsAt (sylc bl_sizesEq ,of-t ,of-s))
						(Lsyl abl_putsAt (iand ,(mp* 'ab_putsEq moves same (mp* 'bl_codeEq of-t of-s same same same)) ,(pth 'anr 'anr)))))))))
					(La1i (bicom (!! abj_codeIs e q z)))))))
		(theorem F abl_siteCodeCg ((V Ls P R X F T S E D I X2 F2 T2 S2 E2 D2 I2 class) (bound e q z set)) (site-cg site-code) '(aneqd abl_sitePlaceCg (aneqd abl_siteAtCg (!! abl_siteTextCg e q z))))
		(theorem F abl_siteCg ((V B Ls G J P R K X F T S E D I X2 F2 T2 S2 E2 D2 I2 class) (bound e q z set)) (site-cg site) '(aneqd abl_siteOpCg (aneqd abl_siteNamesCg (!! abl_siteCodeCg e q z))))
		(theorem F pub abl_atCallI ((V B Ls G J P R K X F T S E D I class) (bound x f j s e d i v y z set))
			(s #"(((xSet X /\ xSet F) /\ (xSet T /\ xSet S)) /\ ((xSet E /\ xSet D) /\ xSet I)) /\ (" (site "X" "F" "T" "S" "E" "D" "I") ") -> abl_atCall V B Ls G J P R K")
			(let ((of (λ (k . path) `(Lsyl ,(apply pth (cons 'anl path)) ,(up k)))))
				`(!! opsUse x ,(of 0 'anl 'anl 'anl) (!! opsUse f ,(of 1 'anl 'anl 'anr) (!! opsUse j ,(of 2 'anl 'anr 'anl) (!! opsUse s ,(of 3 'anl 'anr 'anr)
					(!! opsUse e ,(of 4 'anr 'anl 'anl) (!! opsUse d ,(of 5 'anr 'anl 'anr) (!! opsUse i ,(of 6 'anr 'anr)
						(Lsyl (bi2i (!! abj_atCallIs x f j s e d i))
							,(foldr (λ (x p) `(Lsyl (!! iex ,x) ,p))
								`(mpbird (Lsyl (!! abl_siteCg v y z) (iand (iand (iand ,(at 7 1) ,(at 7 2)) (iand ,(at 7 3) ,(at 7 4))) (iand (iand ,(at 7 5) ,(at 7 6)) ,(at 7 7))))
									(Lsyl anr ,(up 7))) '(x f j s e d i))))))))))))
))
