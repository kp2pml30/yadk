# The simulation relation of the baseline backend, and what the main induction says
(define-library (backend amd64-baseline proof rel)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair bottom low) F) model/yair/bottom/low:)
		(prefix (only (backend amd64-bootstrap proof sim narrow) F) backend/amd64-bootstrap/proof/sim/narrow:)
		(prefix (only (backend amd64-bootstrap proof sx split) F) backend/amd64-bootstrap/proof/sx/split:)
		(prefix (only (backend amd64-baseline proof export image) F) backend/amd64-baseline/proof/export/image:)
		(prefix (only (backend amd64-baseline proof ahead) F) backend/amd64-baseline/proof/ahead:)
		(prefix (only (backend amd64-baseline proof operand) F) backend/amd64-baseline/proof/operand:)
		(prefix (only (backend amd64-baseline proof endop) F) backend/amd64-baseline/proof/endop:)
		(prefix (only (backend amd64-baseline proof sysop) F) backend/amd64-baseline/proof/sysop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/rel"))
		(import-unit F model/yair/bottom/low:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/narrow:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/split:F)
		(import-unit F backend/amd64-baseline/proof/export/image:F)
		(import-unit F backend/amd64-baseline/proof/ahead:F)
		(import-unit F backend/amd64-baseline/proof/operand:F)
		(import-unit F backend/amd64-baseline/proof/endop:F)
		(import-unit F backend/amd64-baseline/proof/sysop:F)

		(def F abl_B ((dummy p x b o set)) class
			#"relationClass p x (E. b E. o ((sx_isList sxt_BBlock b /\ bl_image b = sx_Some o) /\ (p = sxd_prog b /\ x = sxd_bytes o)))")
		(def F abl_but ((G X class) (dummy y u set)) class #"relationClass y u (pr y u e. G /\ ~ y = X)")
		(def F abl_names ((Ls S R K G class) (dummy y t v n set)) wff
			#"A. y A. t A. v (yb_at G y t v -> E. n (((sx_isNat n /\ natv n = y) /\ paLT y u1000) /\ (x_word v /\ abl_held (bl_place (sx_arg1 S) n) Ls R K n v)))")
		(def F abl_words ((E R class) (dummy y z set)) wff #"A. y A. z (sx_isNat y /\ bl_place E y = sx_pReg z -> (abl_home z /\ paLT (natv y) u1000) /\ x_word (x_reg R (natv z)))")
		(def F abl_typed ((G class) (dummy y b t v set)) wff #"A. y A. b (pr y b e. G -> (E. t E. v b = pr t v) /\ abp_narrow b)")
		(def F abl_widths ((E G class) (dummy y t v n set)) wff
			#"A. y A. t A. v A. n (yb_at G y t v /\ (sx_isNat n /\ natv n = y) -> paLT mz (natv (ab_width E n)) -> t = yb_bv (natv (ab_width E n))) /\ abl_typed G")
		(def F abl_slotAt ((Q A Y class) (dummy b c set)) wff
			#"E. b E. c ((sx_isList sxt_Slot b /\ sx_isList sxt_Slot c) /\ Q = list_append b (sx_Cons (sx_slot A Y) c))")
		(def F abl_regsOk ((S class) (dummy a y z b c set)) wff
			(string-append #"(sx_isRegs S /\ sx_head (sx_arg2 S) = sym_Cons) /\ (A. a A. y (sx_isNat y /\ bl_place (sx_arg1 S) y = sx_pReg a -> abl_slotAt (sx_arg2 S) a y) /\ "
				#"A. a A. y A. b A. c ((sx_isList sxt_Slot b /\ sx_isList sxt_Slot c) /\ sx_arg2 S = list_append b (sx_Cons (sx_slot a y) c) -> "
				#"abl_home a /\ A. z (~ abl_slotAt b a z /\ ~ abl_slotAt c a z)))"))
		(def F abl_arms ((Z W class)) wff #"sx_head W = sym_fork -> sx_head Z = sym_fork /\ (sx_arg2 Z = sx_arg2 W /\ sx_arg3 Z = sx_arg3 W)")
		(def F abl_code ((V Ls Js J S I K class) (dummy e q z set)) wff
			(string-append #"sx_isList abs_ins Js /\ E. e E. q E. z (((sx_isNat q /\ sx_isSizes z) /\ (natv q = pAdd u400000 e /\ paLT (natv q) elf_codeEnd)) /\ "
				#"(abl_arms z (bl_sizes J S) /\ abl_text V e (ab_puts Js Ls (bl_code J S z Ls q)) I K))"))
		(def F abl_fits ((B J S E class)) wff #"(sx_isBTerm J /\ sx_isList sxt_Bind E) /\ (ab_fits J (list_len B) E = sx_True /\ abl_regsOk S)")
		(def F abl_placed ((Ls R K G class) (dummy s set)) wff
			#"A. s (sx_isList sxt_BTy s /\ sxd_from1 (sxd_ty s) = yb_types G -> abl_names Ls (bl_enter s) R K G /\ abl_words (sx_arg1 (bl_enter s)) R)")
		(def F abl_atJump ((N V L Ls G J P R K class) (dummy a b c s w set)) wff
			(string-append #"E. a E. w ((abl_jumps N V P R K w /\ (abl_placed Ls R K (yb_args G a) /\ abl_typed (yb_args G a))) /\ "
				#"(E. b (J = yb_jump b a /\ pr b w e. L) \/ E. c E. s (J = yb_jumpInd c a /\ yb_at G c (yb_code s) w)))"))
		(def F abl_atExit ((G J R class) (dummy c w set)) wff
			#"E. c E. w ((J = linux_amd64_exit c /\ yb_at G c (yb_bv u40) w) /\ (x_reg R x_rax = x_exitNr /\ x_reg R x_rdi = w))")
		(def F abl_callOf ((G O R F A N class) (dummy k j y set)) wff
			(string-append #"(O = linux_amd64_read F A N /\ x_reg R x_rax = mz \/ O = linux_amd64_write F A N /\ x_reg R x_rax = u1) \/ (O = linux_amd64_list F A N /\ x_reg R x_rax = linux_amd64_listNr \/ "
				#"E. k E. j E. y (yb_at G j (yb_bv u40) y /\ ((O = linux_amd64_ask k F A N j /\ x_reg R x_rax = k) /\ x_reg R cpu_r10 = y)))"))
		(def F abl_asks ((G O R class) (dummy f a n u p c set)) wff
			(string-append #"E. f E. a E. n E. u E. p E. c (abl_callOf G O R f a n /\ "
				#"(((yb_at G f (yb_bv u40) u /\ yb_at G a (yb_bv u40) p) /\ yb_at G n (yb_bv u40) c) /\ ((x_reg R x_rdi = u /\ x_reg R x_rsi = p) /\ (x_reg R x_rdx = c /\ x_word c)))) \/ "
				#"E. n E. c ((O = linux_amd64_mmap n /\ yb_at G n (yb_bv u40) c) /\ ((x_reg R x_rax = Tb1 u4 /\ elf_mmapAsk R) /\ x_reg R x_rsi = c))"))
		(def F abl_atCall ((V B Ls G J P R K class) (dummy x f j s e d i y z set)) wff
			(string-append #"E. x E. f E. j E. s E. e E. d E. i (((J = yb_let (natv x) (sxd_op f) (sxd_term j) /\ (sx_isNat x /\ paLT (natv x) u1000)) /\ "
				#"(abl_asks G (sxd_op f) R /\ abl_fits B j s e)) /\ "
				#"(((abl_names Ls s R K (abl_but G (natv x)) /\ abl_widths e (abl_but G (natv x))) /\ natv (ab_width e x) = u40) /\ "
				#"((bl_place (sx_arg1 s) x = sx_pReg d /\ A. y A. z (sx_isNat y /\ bl_place (sx_arg1 s) y = sx_pReg z -> y = x \/ ~ natv z = x_r11 /\ ((abl_home z /\ paLT (natv y) u1000) /\ x_word (x_reg R (natv z))))) /\ "
				#"((pNat i /\ P = x_addr i) /\ abl_code V Ls (bl_rr (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) d sx_Z sx_Nil) j s i u2))))"))
		(def F abl_mem ((N V M R K class)) wff #"((xSet V /\ elf_image K N = V) /\ abp_mem N K M) /\ pNat (x_reg R x_rax)")
		(def F abl_rel ((N V B L Ls class) (dummy a b p r k m g j set)) class
			(string-append #"relationClass a b (a = mz /\ b = mz \/ E. p E. r E. k E. m E. g E. j (((a = elf_state p r k /\ b = yb_state m g j) /\ abl_mem N V m r k) /\ "
				#"(abl_atJump N V L Ls g j p r k \/ (abp_cSys V p /\ pNat p) /\ (abl_atExit g j r \/ abl_atCall V B Ls g j p r k))))"))
		(def F abl_atBody ((N V B Ls M G J I R K class) (dummy s e set)) wff
			#"E. s E. e ((abl_mem N V M R K /\ (pNat I /\ abl_code V Ls sx_Nil J s I mz)) /\ ((abl_fits B J s e /\ abl_widths e G) /\ (abl_names Ls s R K G /\ abl_words (sx_arg1 s) R)))")
		(def F abl_bodyOk ((N V B L Ls J class) (dummy m g b q i r k set)) wff
			(string-append #"A. m A. g A. b (b = yb_state m g (sxd_term J) -> E. q (abp_simSilentRun (yb_step (sxd_prog B) L) b q /\ (run_ub (yb_step (sxd_prog B) L) q \/ "
				#"A. i A. r A. k (abl_atBody N V B Ls m g J i r k -> abl_go N (abp_simTo (abl_rel N V B L Ls) q) (x_addr i) r k))))"))
		(def F abl_placedOk ((V B L Ls class) (dummy i h n w j b set)) wff
			(string-append #"A. i A. h (pr i h e. sxd_elems B -> E. n E. w E. j ("
				#"((sx_isNat n /\ natv n = i) /\ (A. b (pr i b e. L <-> b = w) /\ (abl_fourI Ls (sx_iLab n) w /\ natv (bl_address (ab_quad_at Ls n)) = w))) /\ "
				#"(((pNat j /\ w = x_addr j) /\ paLT w elf_codeEnd) /\ "
				#"(abl_code V Ls sx_Nil (sx_arg2 h) (bl_enter (sx_arg1 h)) j mz /\ abl_fits B (sx_arg2 h) (bl_enter (sx_arg1 h)) (ab_params (sx_arg1 h) (sx_B1 sx_Z))))))"))))
