# The process at the start of the code of a body, with all that is known there, and the bodies that are only an end
(define-library (backend amd64-baseline proof bodyat)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof opstate) F) backend/amd64-baseline/proof/opstate:)
		(prefix (only (backend amd64-baseline proof facts) F) backend/amd64-baseline/proof/facts:)
		(prefix (only (backend amd64-baseline proof meets) F) backend/amd64-baseline/proof/meets:))
	(export F site-mem site-place site-fits site-widths site-names site-words site-end site-sizes site-below site-arms site-text site-regs world-labels world-quads)
	(begin
		# from G -> `abj_site`, its parts; the types of the places; from G -> `abj_facts`, those of the labels
		(define (part . path) (λ (g) (apply pth (cons `(Lsyl (bi1i abj_siteIs) ,g) path))))
		(define site-mem (part 'anl 'anl 'anl 'anl))
		(define site-place (part 'anl 'anl 'anl 'anr))
		(define site-fits (part 'anl 'anl 'anr 'anl))
		(define site-widths (part 'anl 'anl 'anr 'anr))
		(define site-names (part 'anl 'anr 'anl))
		(define site-words (part 'anl 'anr 'anr))
		(define site-end (part 'anr 'anl 'anl 'anl))
		(define site-sizes (part 'anr 'anl 'anl 'anr))
		(define site-below (part 'anr 'anl 'anr))
		(define site-arms (part 'anr 'anr 'anl))
		(define site-text (part 'anr 'anr 'anr))
		(define (site-regs g) (pth `(Lsyl (bi1i abl_regsParts) ,(pth `(Lsyl abj_fitsE ,(site-fits g)) 'anr 'anr)) 'anl 'anl))
		(define (world-labels g) (pth `(Lsyl (bi1i abj_factsAre) ,g) 'anl 'anl 'anl))
		(define (world-quads g) (pth `(Lsyl (bi1i abj_factsAre) ,g) 'anl 'anl 'anr))

		(define F (unit "backend/amd64-baseline/proof/bodyat"))
		(import-unit F backend/amd64-baseline/proof/opstate:F)
		(import-unit F backend/amd64-baseline/proof/facts:F)
		(import-unit F backend/amd64-baseline/proof/meets:F)
		(define same '(La1i mEqId))
		(define nil-t '(La1i sx_isList_Nil))
		(define (s . xs) (string-concatenate xs))

		# the code lies at I, after the places S and widths D, with the sizes Z, and ends at E, whose address is Q
		(def F abj_site ((V B Ls M G J I R K S D E Q Z class)) wff
			(s "(((abl_mem (x_len V) V M R K /\\ pNat I) /\\ (abl_fits B J S D /\\ abl_widths D G)) /\\ (abl_names Ls S R K G /\\ abl_words (sx_arg1 S) R)) /\\ "
				"(((sx_isNat Q /\\ sx_isSizes Z) /\\ (natv Q = pAdd u400000 E /\\ paLT (natv Q) elf_codeEnd)) /\\ "
				"(abl_arms Z (bl_sizes J S) /\\ abl_text V E (bl_code J S Z Ls Q) I mz))"))
		(theorem F pub abj_siteIs ((V B Ls M G J I R K S D E Q Z class))
			(s "abj_site V B Ls M G J I R K S D E Q Z <-> (((abl_mem (x_len V) V M R K /\\ pNat I) /\\ (abl_fits B J S D /\\ abl_widths D G)) /\\ (abl_names Ls S R K G /\\ abl_words (sx_arg1 S) R)) /\\ "
				"(((sx_isNat Q /\\ sx_isSizes Z) /\\ (natv Q = pAdd u400000 E /\\ paLT (natv Q) elf_codeEnd)) /\\ "
				"(abl_arms Z (bl_sizes J S) /\\ abl_text V E (bl_code J S Z Ls Q) I mz))") 'biid)
		(theorem F pub abj_siteAt ((H wff) (V B L Ls M G J X class) (i r k set) (bound s d e q z set)
				(hf "H -> abj_facts V B L Ls")
				(h "H /\\ abj_site V B Ls M G J i r k s d e q z -> abl_go (x_len V) X (x_addr i) r k"))
			"H -> abl_atBody (x_len V) V B Ls M G J i r k -> abl_go (x_len V) X (x_addr i) r k"
			(let* ((facts `(Lsyl (Lsyl (bi1i abj_factsAre) hf) ,(up 3))) (place (pth 'anl 'anr 'anl)) (body (pth 'anl 'anr 'anr))
					(typed `(Lsyl abj_fitsE ,(pth body 'anl 'anl))) (regs (pth `(Lsyl (bi1i abl_regsParts) ,(pth typed 'anr 'anr)) 'anl 'anl)) (labels (pth facts 'anl 'anl 'anl))
					(code (pth place 'anr 'anr)) (nums (pth 'anr 'anl 'anl)) (set (λ (p) `(Lsyl sx_indSet ,p)))
					(octets (mp* 'bl_codeSet (set (pth typed 'anl 'anl)) (set regs) (set (snd nums)) (set labels) (set (fst nums))))
					(text `(mpbid (Lsyl abl_textEq ,(mp* 'abs_oxPutsN (set labels) octets)) ,(pth 'anr 'anr 'anr))))
				`(exp (Lmpd (Lsyl (bi1i (!! abj_atIs s d)) anr) (!! opsElim s (!! opsElim d (exp
					(Lmpd (Lsyl anr (Lsyl (bi1i (!! abj_codeIs e q z)) ,(pth 'anr 'anl 'anr 'anr))) (!! opsElim e (!! opsElim q (!! opsElim z (exp
						(Lsyl h (iand ,(up 3) (Lsyl (bi2i abj_siteIs) (iand
							(iand (iand (iand ,(fst place) ,(pth place 'anr 'anl)) ,(fst body)) ,(snd body))
							(iand ,(pth 'anr 'anl) (iand ,(pth 'anr 'anr 'anl) ,text))))))))))))))))))
		(theorem F pub abj_siteGo ((V B L Ls M G J X A T I R K S D E Q Z class))
			(s "((abj_facts V B L Ls /\\ abj_site V B Ls M G J I R K S D E Q Z) /\\ (bl_code J S Z Ls Q = ab_puts A Ls T /\\ (sx_isList abs_ins A /\\ sx_isList abs_byte T))) /\\ "
				"abl_does (x_len V) X V E Ls T A R K -> abl_go (x_len V) X (x_addr I) R K")
			(let* ((facts `(Lsyl (bi1i abj_factsAre) ,(pth 'anl 'anl 'anl))) (world (fst facts)) (site `(Lsyl (bi1i abj_siteIs) ,(pth 'anl 'anl 'anr)))
					(mem `(Lsyl abj_memE ,(pth site 'anl 'anl 'anl 'anl))) (code (pth 'anl 'anr)))
				`(Lmpd (iand
						(iand (iand (iand ,(pth mem 'anl 'anl) (iand (Lsyl abp_memRd ,(pth mem 'anl 'anr)) ,(snd world))) (iand ,(fst world) ,(pth code 'anr 'anr)))
							,(pth code 'anr 'anl))
						(iand ,(pth site 'anl 'anl 'anl 'anr) (mpbid (Lsyl abl_textEq ,(fst code)) ,(pth site 'anr 'anr 'anr))))
					(Lsyl abl_doesAt anr))))

		# -- The process at an instruction where it is compared with the bottom

		(define (compared p r k m g j)
			(s "((elf_state c u h = elf_state " p " " r " " k " /\\ b = yb_state " m " " g " " j ") /\\ abl_mem N V " m " " r " " k ") /\\ (abl_atJump N V L Ls " g " " j " " p " " r " " k " \\/ "
				"(abp_cSys V " p " /\\ pNat " p ") /\\ (abl_atExit " g " " j " " r " \\/ abl_atCall V B Ls " g " " j " " p " " r " " k "))"))
		(theorem F abj_comparedCg ((N V B L Ls J class) (c u h n f b p r k m g j set))
			(s "((p = c /\\ r = u) /\\ k = h) /\\ ((m = n /\\ g = f) /\\ j = J) -> (" (compared "p" "r" "k" "m" "g" "j") " <-> " (compared "c" "u" "h" "n" "f" "J") ")") '(:steps (by congr)))
		(define (related a b)
			(s "E. p E. r E. k E. m E. g E. j (((" a " = elf_state p r k /\\ " b " = yb_state m g j) /\\ abl_mem N V m r k) /\\ "
				"(abl_atJump N V L Ls g j p r k \\/ (abp_cSys V p /\\ pNat p) /\\ (abl_atExit g j r \\/ abl_atCall V B Ls g j p r k)))"))
		(theorem F abj_relatedCg ((N V B L Ls A D X Y class) (bound p r k m g j set)) (s "X = A /\\ Y = D -> (" (related "X" "Y") " <-> " (related "A" "D") ")") '(:steps (by congr)))
		(theorem F abj_relOf ((N V B L Ls A class) (a b set) (bound p r k m g j set)) (s "a = A /\\ " (related "A" "b") " -> pr a b e. abl_rel N V B L Ls")
			`(!! opsUse y (La1i xSetS) (!! opsUse z (La1i xSetS) (Lsyl (!! xRelI y z xSetS xSetS) (Lsyl (!! iex y) (Lsyl (!! iex z)
				(iand (iand anlr anr) (orrd (mpbird (Lsyl (!! abj_relatedCg p r k m g j) (iand (mEqTrd anlr ,(pth (up 2) 'anl)) anr)) ,(pth (up 2) 'anr))))))))))
		(theorem F pub abj_relAt ((N V B L Ls J class) (c u h n f b set) (hj #"xSet J"))
			(s "((b = yb_state n f J /\\ abl_mem N V n u h) /\\ (abl_atJump N V L Ls f J c u h \\/ (abp_cSys V c /\\ pNat c) /\\ (abl_atExit f J u \\/ abl_atCall V B Ls f J c u h))) -> "
				"elf_state c u h e. abp_simTo (abl_rel N V B L Ls) b")
			`(Lsyl (bi2i (!! df_clel x)) (!! xPut x (xSetP xSetS (xSetP xSetS xSetS)) (iand anr (Lsyl (bi2i ahhToAt) (Lsyl (!! abj_relOf p r k m g j) (iand
				anr (!! xPut p xSetS (!! xPut r xSetS (!! xPut k xSetS (!! xPut m xSetS (!! xPut g xSetS (!! xPut j hj
					(mpbird (Lsyl abj_comparedCg (iand (iand (iand ,(at 6 1) ,(at 6 2)) ,(at 6 3)) (iand (iand ,(at 6 4) ,(at 6 5)) ,(at 6 6))))
						(Lsyl (iand (iand (iand (La1i mEqId) ,(pth 'anl 'anl)) ,(pth 'anl 'anr)) anr) ,(up 7))))))))))))))))

		# -- The bodies that are only an end: the bottom waits there

		(theorem F abj_ubI ((S class) (A set) (bound p set)) #"~ A = mz /\ ~ E. p pr A p e. S -> run_ub S A" 'Lid)
		(theorem F abj_waitCg ((S N V B Ls M G J R class) (a b set) (bound i r k set))
			#"a = b -> ((run_ub S a \/ A. i A. r A. k (abl_atBody N V B Ls M G J i r k -> abl_go N (abp_simTo R a) (x_addr i) r k)) <-> (run_ub S b \/ A. i A. r A. k (abl_atBody N V B Ls M G J i r k -> abl_go N (abp_simTo R b) (x_addr i) r k)))"
			'(:steps (by congr)))
		(theorem F pub abj_bodyAt ((H wff) (V B L Ls J class) (bound m g b w i r k set)
				(h #"(H /\ b = yb_state m g (sxd_term J)) /\ E. w pr b w e. yb_step (sxd_prog B) L -> abl_atBody (x_len V) V B Ls m g J i r k -> abl_go (x_len V) (abp_simTo (abl_rel (x_len V) V B L Ls) b) (x_addr i) r k"))
			"H -> abl_bodyOk (x_len V) V B L Ls J"
			`(Lsyl (bi2i (!! abj_bodyIs m g b u i r k)) (!! iald m (!! iald g (!! iald b (exp (!! xPut u xSetS (iand (Lsyl abp_simSilent0 anr)
				(mpbird (Lsyl (!! abj_waitCg i r k) anr) (Lsyl (casesda (orrd (!! iald i (!! iald r (!! iald k h))))
					(orld (Lsyl (!! abj_ubI w) (iand (Lsyl abj_someState (Lsyl anr anl)) anr)))) anl))))))))))
		(theorem F pub abj_endAt ((H wff) (V B L Ls J class) (bound m g b w s d e q z i r k set)
				(hf #"H -> abj_facts V B L Ls /\ sx_isBTerm J")
				(hc #"H /\ abj_site V B Ls m g J i r k s d e q z -> bl_code J s z Ls q = ab_puts (bl_end s J Ls q) Ls sx_Nil")
				(h #"((H /\ b = yb_state m g (sxd_term J)) /\ E. w pr b w e. yb_step (sxd_prog B) L) /\ abj_site V B Ls m g J i r k s d e q z -> abl_does (x_len V) (abp_simTo (abl_rel (x_len V) V B L Ls) b) V e Ls sx_Nil (bl_end s J Ls q) r k"))
			"H -> abl_bodyOk (x_len V) V B L Ls J"
			(let* ((g (up 3)) (site '(Lsyl (bi1i abj_siteIs) anr)) (regs (pth `(Lsyl (bi1i abl_regsParts) (Lsyl ,(pth 'anr 'anr) (Lsyl abj_fitsE ,(pth site 'anl 'anl 'anr 'anl)))) 'anl 'anl)))
				`(!! abj_bodyAt m g b w i r k (!! abj_siteAt s d e q z (Lsyl (Lsyl anl hf) ,(up 2))
					(Lsyl abj_siteGo (iand (iand (iand (Lsyl (Lsyl anl hf) ,g) anr) (iand (Lsyl hc (iand ,g anr))
						(iand ,(mp* 'abl_endIns regs `(Lsyl (Lsyl anr hf) ,g) `(Lsyl ,(pth 'anl 'anl 'anl) (Lsyl (bi1i abj_factsAre) (Lsyl (Lsyl anl hf) ,g))) (pth site 'anr 'anl 'anl 'anl)) ,nil-t))) h))))))
))
