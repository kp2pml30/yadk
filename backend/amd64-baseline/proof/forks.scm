# The code of a branch: the test, the jump, and the 2 arms, each as the code of a body of its own
(define-library (backend amd64-baseline proof forks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend amd64-baseline proof sizes) F) backend/amd64-baseline/proof/sizes:)
		(prefix (only (backend amd64-baseline proof forkop) F) backend/amd64-baseline/proof/forkop:))
	(export F fork-code fork-first fork-second fork-jump fork-middle)
	(begin
		(define F (unit "backend/amd64-baseline/proof/forks"))
		(import-unit F backend/amd64-baseline/proof/sizes:F)
		(import-unit F backend/amd64-baseline/proof/forkop:F)
		(import-unit F logic/word/lia:F)
		(define same '(La1i mEqId))
		(define nil-t '(La1i sx_isList_Nil))
		(define (n k) `(La1i ,(nat k)))
		(define (s . xs) (string-concatenate xs))

		# the arms U after the places S and W after P, of the sizes Y and R; the end of all is E, of the address Q, and that of U is at the middle
		(define fork-first "(bl_code U S Y Ls (nat_sub Q (bl_total R)))")
		(define fork-second "(bl_code W P R Ls Q)")
		(define fork-jump "(abg_jcc J (bl_total Y))")
		(define fork-code (s "(bl_fork T Ls J (bl_total Y) " fork-first " " fork-second ")"))
		(define fork-middle (s "(pAdd (pAdd I (natv (bl_len T))) (pAdd (Tb0 (Tb1 u1)) (natv (list_len " fork-first "))))"))
		(def F abj_fork ((V Ls T J U S W P Y R Q E I class)) wff
			(s "(((sx_isBTerm U /\\ sx_isRegs S) /\\ (sx_isBTerm W /\\ sx_isRegs P)) /\\ ((sx_isLabels Ls /\\ abs_lb Ls) /\\ (sx_isNat Q /\\ (natv Q = pAdd u400000 E /\\ paLT (natv Q) u10000000)))) /\\ "
				"(((Y = bl_sizes U S /\\ R = bl_sizes W P) /\\ (sx_isList abs_ins T /\\ J e. abs_byte)) /\\ (pNat I /\\ abl_text V E " fork-code " I mz))"))
		(define fork "abj_fork V Ls T J U S W P Y R Q E I")

		# in the context of the fork
		(define-values (u-t s-t w-t p-t) (values (pth 'anl 'anl 'anl 'anl) (pth 'anl 'anl 'anl 'anr) (pth 'anl 'anl 'anr 'anl) (pth 'anl 'anl 'anr 'anr)))
		(define-values (labels lb) (values (pth 'anl 'anr 'anl 'anl) (pth 'anl 'anr 'anl 'anr)))
		(define-values (nQ q-is q-lt) (values (pth 'anl 'anr 'anr 'anl) (pth 'anl 'anr 'anr 'anr 'anl) (pth 'anl 'anr 'anr 'anr 'anr)))
		(define-values (y-is r-is ins byte) (values (pth 'anr 'anl 'anl 'anl) (pth 'anr 'anl 'anl 'anr) (pth 'anr 'anl 'anr 'anl) (pth 'anr 'anl 'anr 'anr)))
		(define-values (nI text) (values (pth 'anr 'anr 'anl) (pth 'anr 'anr 'anr)))
		(define (sizes-ty is t r) `(mpbird (Lsyl sx_indCong ,is) (sylc bl_sizesTy ,t ,r)))
		(define-values (y-t r-t) (values (sizes-ty y-is u-t s-t) (sizes-ty r-is w-t p-t)))
		(define middle `(sylc nat_subTy ,nQ (Lsyl bl_totalTy ,r-t)))
		(define (arms is) `(mpbird (Lsyl abg_armsEq (iand ,is ,same)) (La1i abg_armsSame)))
		(define (arm lemma t r z q is) `(Lsyl ,lemma (iand (iand ,t (iand ,r ,z)) (iand (iand ,labels ,q) ,(arms is)))))

		(theorem F abj_forkTypes ((V Ls T J U S W P Y R Q E I class)) (s fork " -> (sx_isSizes Y /\\ sx_isSizes R) /\\ sx_isNat (nat_sub Q (bl_total R))") `(iand (iand ,y-t ,r-t) ,middle))
		(theorem F abj_forkArms ((V Ls T J U S W P Y R Q E I class)) (s fork " -> abl_arms Y (bl_sizes U S) /\\ abl_arms R (bl_sizes W P)") `(iand ,(arms y-is) ,(arms r-is)))
		(theorem F abj_forkBytes ((V Ls T J U S W P Y R Q E I class)) (s fork " -> sx_isList abs_byte " fork-first " /\\ sx_isList abs_byte " fork-second)
			`(iand (Lmpd ,lb ,(arm 'abg_codeB u-t s-t y-t middle y-is)) (Lmpd ,lb ,(arm 'abg_codeB w-t p-t r-t nQ r-is))))
		(theorem F abj_forkLens ((V Ls T J U S W P Y R Q E I class))
			(s fork " -> natv (bl_total Y) = natv (list_len " fork-first ") /\\ natv (bl_total R) = natv (list_len " fork-second ")")
			(let ((of (λ (is len) (tr `(Lsyl natvEq (Lsyl sxx_arg1Eq ,is)) (sym len)))))
				`(iand ,(of y-is (arm 'abg_codeLen u-t s-t y-t middle y-is)) ,(of r-is (arm 'abg_codeLen w-t p-t r-t nQ r-is)))))

		(theorem F abj_endSum ((I A U W E class)) #"((pNat I /\ pNat A) /\ (pNat U /\ pNat W)) /\ pAdd (pAdd I mz) (pAdd A (pAdd (Tb0 (Tb1 u1)) (pAdd U W))) = E -> pAdd (pAdd (pAdd I A) (pAdd (Tb0 (Tb1 u1)) U)) W = E" (proof (by lia :cert ((0 1)))))
		(theorem F abj_endGe ((D W Q E class)) #"(pNat D /\ (pNat W /\ pNat E)) /\ (pAdd D W = E /\ Q = pAdd u400000 E) -> ~ paLT Q W" (proof (by lia :cert ((0 1) (1 -1)))))
		(theorem F abj_endMiddle ((D W Q E Z class)) #"((pNat D /\ (pNat W /\ pNat E)) /\ pNat Z) /\ ((pAdd D W = E /\ Q = pAdd u400000 E) /\ pAdd W Z = Q) -> Z = pAdd u400000 D" (proof (by lia :cert ((0 -1) (2 1) (1 1)))))
		(theorem F abj_endBelow ((W Q Z class)) #"(pNat W /\ pNat Z) /\ (pAdd W Z = Q /\ paLT Q u10000000) -> paLT Z u10000000" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F abj_forkEnds ((V Ls T J U S W P Y R Q E I class))
			(s fork " -> (pNat " fork-middle " /\\ pAdd " fork-middle " (natv (list_len " fork-second ")) = E) /\\ "
				"(natv (nat_sub Q (bl_total R)) = pAdd u400000 " fork-middle " /\\ paLT (natv (nat_sub Q (bl_total R))) u10000000)")
			(let* ((ty `(Lsyl abj_forkTypes Lid)) (ins-t `(Lsyl abg_insTy ,ins)) (cu (mp* 'bl_codeTy u-t s-t y-t labels middle)) (cv (mp* 'bl_codeTy w-t p-t r-t labels nQ))
					(len (λ (p) `(Lsyl natvNat (sylc list_lenTy ,p (La1i sxt_NatSized))))) (nA `(Lsyl natvNat (Lsyl bl_lenTy ,ins-t)))
					(whole `(Lsyl abg_forkLen (iand (iand (iand ,ins-t ,labels) (iand ,(fst `(Lsyl abs_byteE ,byte)) (Lsyl bl_totalTy ,y-t))) (iand ,cu ,cv))))
					(sum `(Lsyl abj_endSum (iand (iand (iand ,nI ,nA) (iand ,(len cu) ,(len cv))) ,(tr `(sylc pAddEq ,same ,(sym whole)) (pth text 'anr 'anr)))))
					(nD `(sylc pAddNat (sylc pAddNat ,nI ,nA) (sylc pAddNat ,(n 6) ,(len cu)))) (nE `(mpbid (Lsyl bNatCong ,sum) (sylc pAddNat ,nD ,(len cv))))
					(nums `(iand ,nD (iand ,(len cv) ,nE))) (r-len '(Lsyl anr abj_forkLens))
					(rest (tr `(sylc pAddEq ,(sym r-len) ,same) (mp* 'sxa_subV nQ `(Lsyl bl_totalTy ,r-t) `(mpbird (noteqd (Lsyl ordLtCongR ,r-len)) (Lsyl abj_endGe (iand ,nums (iand ,sum ,q-is)))))))
					(nZ `(Lsyl natvNat ,middle)))
				`(iand (iand ,nD ,sum) (iand (Lsyl abj_endMiddle (iand (iand ,nums ,nZ) (iand (iand ,sum ,q-is) ,rest))) (Lsyl abj_endBelow (iand (iand ,(len cv) ,nZ) (iand ,rest ,q-lt)))))))

		# -- What the code does

		(define arms-text (s "(list_append " fork-first " " fork-second ")"))
		(theorem F abj_forkDoes ((N X V Ls T J U S W P Y R Q E I class) (r k set))
			(s "(" fork " /\\ (cpu_taken (natv J) (x_reg r x_flags) \\/ cpu_kept (natv J) (x_reg r x_flags))) /\\ "
				"((cpu_taken (natv J) (x_reg r x_flags) -> abl_does N X V E Ls " fork-second " sx_Nil r k) /\\ "
				"(cpu_kept (natv J) (x_reg r x_flags) -> abl_does N X V " fork-middle " Ls " fork-first " sx_Nil r k)) -> "
				"abl_does N X V E Ls " arms-text " " fork-jump " r k")
			(let ((g (pth 'anl 'anl)))
				`(abl_doFork
					(iand (iand ,(pth 'anl 'anr) (iand (Lsyl bl_totalTy (Lsyl ,(pth 'anl 'anl) (Lsyl abj_forkTypes ,g))) (Lsyl (Lsyl anl abj_forkLens) ,g)))
						(iand (Lsyl abj_forkBytes ,g) (iand (Lsyl (Lsyl anl abj_forkEnds) ,g)
							(Lsyl ,(mp* 'ordTrans `(mpbid (Lsyl bNatCong ,q-is) (Lsyl natvNat ,nQ)) `(mpbid (Lsyl word_ltCongL ,q-is) ,q-lt) `(La1i ,(lt (expt 2 28) (expt 2 31)))) ,g))))
					(Lmpd anr (Lsyl ,(pth 'anr 'anl) anl)) (Lmpd anr (Lsyl ,(pth 'anr 'anr) anl)))))
		(theorem F abj_putsDoes ((N X V E Ls T J class) (r k set))
			"(sx_isList abs_ins J /\\ sx_isList abs_byte T) /\\ abl_does N X V E Ls T J r k -> abl_does N X V E Ls (ab_puts J Ls T) sx_Nil r k"
			(let* ((set (pth 'anr 'anl 'anl)) (place (pth 'anr 'anr 'anl)) (own (pth 'anl 'anl)) (labels (pth set 'anr 'anl 'anl)))
				`(!! abl_doesI i p (mpbird (Lsyl abl_goEq (iand ,(snd place) (iand ,same ,same))) (Lmpd
					(iand (iand (Lsyl abl_setT (iand ,set ,(snd own))) ,(fst own)) (iand ,(fst place)
						(mpbid (Lsyl abl_textEq ,(mp* 'abs_oxPutsN `(Lsyl sx_indSet ,labels) `(Lsyl sx_indSet ,(pth set 'anr 'anr)))) ,(pth 'anr 'anr 'anr))))
					(Lsyl abl_doesAt ,(pth 'anl 'anr)))))))
		(define behind (s "(ab_puts " fork-jump " Ls " arms-text ")"))
		(theorem F abj_forkIns ((V Ls T J U S W P Y R Q E I class)) (s fork " -> sx_isList abs_ins " fork-jump " /\\ (sx_isList abs_byte " arms-text " /\\ sx_isList abs_byte " behind ")")
			(let ((jcc `(Lsyl abg_jccB (iand ,byte (Lsyl bl_totalTy ,y-t)))) (both `(sxn_syl3 list_appendTy (Lsyl anl abj_forkBytes) (Lsyl anr abj_forkBytes) (La1i abs_byteSized))))
				`(iand ,jcc (iand ,both ,(mp* 'abs_putsB jcc labels lb both)))))
		(theorem F abj_forkEnd ((V Ls T J U S W P Y R Q E I class)) (s fork " -> pNat E")
			(let ((ends '(Lsyl anl abj_forkEnds)))
				`(mpbid (Lsyl bNatCong ,(snd ends)) (sylc pAddNat ,(fst ends) (Lsyl natvNat (sylc list_lenTy ,(mp* 'bl_codeTy w-t p-t r-t labels nQ) (La1i sxt_NatSized)))))))
		# the jump is taken if and only if p holds
		(theorem F abj_forkSure ((N X V Ls T J U S W P Y R Q E I class) (p wff) (r k set))
			(s "((" fork " /\\ ((cpu_taken (natv J) (x_reg r x_flags) \\/ cpu_kept (natv J) (x_reg r x_flags)) /\\ "
				"((cpu_taken (natv J) (x_reg r x_flags) -> p) /\\ (cpu_kept (natv J) (x_reg r x_flags) -> ~ p)))) /\\ "
				"((p -> abl_does N X V E Ls " fork-second " sx_Nil r k) /\\ (~ p -> abl_does N X V " fork-middle " Ls " fork-first " sx_Nil r k))) -> "
				"abl_does N X V E Ls " behind " sx_Nil r k")
			(let ((g (pth 'anl 'anl)) (flags (pth 'anl 'anr)))
				`(Lsyl abj_putsDoes (iand (iand (Lsyl (Lsyl anl abj_forkIns) ,g) (Lsyl (Lsyl anl (Lsyl anr abj_forkIns)) ,g))
					(Lsyl abj_forkDoes (iand (iand ,g ,(fst flags))
						(iand (syld ,(pth flags 'anr 'anl) ,(pth 'anr 'anl)) (syld ,(pth flags 'anr 'anr) ,(pth 'anr 'anr)))))))))
))
