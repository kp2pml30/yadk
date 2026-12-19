# Lemmas of the premises generator (ya-elab/sx-cmd/prem.scm): the rule cases zf1b's validation leaves without an
# introduction, and the main theorem's premises from facts about a module's literal function table
(define-library (SX cmd prem lemmas)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top r34) F) R3.1.3/top/r34:)
		(prefix (only (R3.1.3 stage R3.1.2 fg xreC) F) xreC:))
	(export F)
	(begin
		(define F (unit "SX/cmd/prem/lemmas"))
		(import-unit F R3.1.3/top/r34:F)
		(import-unit F xreC:F)
		(theorem F sxp_tyI64 () #"ms mz e. ws_types"
			'(!! eximi a (iand Lid (Lsyl (bi2i ws_typesAt) orr)) (ws_natSet (pSuccNat pZeroNat))))
		(theorem F sxp_octet ((X class)) #"pNat X -> paLT X word_mod8 -> X e. seq_octets"
			'(exp @ !! opsUseNat x anl @ Lsyl (!! iex x) @ iand (Lsyl anr anr) @ Lsyl (bi2i seq_octetsAt) @ sylc fga_below anr (Lsyl anr anl)))
		(theorem F sxp_nthV ((L V W X class)) #"V = W -> (ws_nth L V X <-> ws_nth L W X)" (proof (by cong)))
		(theorem F sxp_w32C ((A B class)) #"A = B -> (ws_w32 A <-> ws_w32 B)" '(aneqd bNatCong word_ltCongL))
		# The empty code, `br` and `loop`, and `block` with its hypotheses apart
		(theorem F sxp_ruleEndI ((F L R D I G A P O V Bc K U Q H Fl class)
				(ha #"ws_tys A") (hk #"ws_tys K") (hp #"P = ws_len A"))
			#"ws_rule F L R D I G mz A A P O V Bc K U Q H Fl"
			'(iani (iani (iani ha ha) hk) (orl (orl (orl (orl (orl (iani (iani mEqId mEqId) hp))))))))
		(theorem F sxp_ruleBrI ((F L R D I G V A Z P K U Q H Fl class)
				(ha #"ws_tys A") (hz #"ws_tys Z") (hk #"ws_tys K") (hn #"ws_nth G V Fl") (he #"A = ws_app Fl K") (hp #"P = ws_len A"))
			#"ws_rule F L R D I G (ws_cons (ws_inst ws_tBr V) mz) A Z P ws_tBr V mz K U Q H Fl"
			'(iani (iani (iani ha hz) hk) (orl (orl (orl (orr (iani (iani (iani (iani (iani mEqId mEqId) mEqId) hn) he) hp)))))))
		(theorem F sxp_ruleBlockI ((F L R D I G V Bc A Z P K U Q H Fl class)
				(ha #"ws_tys A") (hz #"ws_tys Z") (hk #"ws_tys K") (hs #"ws_sig (ws_fst V)")
				(hb #"ws_before D I (ws_jdg (seq_cons (ws_fst V) G) (ws_snd V) bytes_empty (ws_fst V) H)")
				(ht #"ws_before D I (ws_jdg G Bc (ws_app (ws_fst V) A) Z Q)") (hp #"P = ws_max (pAdd (ws_len A) H) Q"))
			#"ws_rule F L R D I G (ws_cons (ws_inst ws_tBlock V) Bc) A Z P ws_tBlock V Bc K U Q H Fl"
			'(iani (iani (iani ha hz) hk) (orl (orr (iani (iani (iani (iani (iani mEqId mEqId) hs) hb) ht) hp)))))
		(theorem F sxp_ruleLoopI ((F L R D I G V Bc A Z P K U Q H Fl class)
				(ha #"ws_tys A") (hz #"ws_tys Z") (hk #"ws_tys K") (hs #"ws_sig (ws_fst V)")
				(hb #"ws_before D I (ws_jdg (seq_cons bytes_empty G) (ws_snd V) bytes_empty (ws_fst V) H)")
				(ht #"ws_before D I (ws_jdg G Bc (ws_app (ws_fst V) A) Z Q)") (hp #"P = ws_max (pAdd (ws_len A) H) Q"))
			#"ws_rule F L R D I G (ws_cons (ws_inst ws_tLoop V) Bc) A Z P ws_tLoop V Bc K U Q H Fl"
			'(iani (iani (iani ha hz) hk) (orr (iani (iani (iani (iani (iani mEqId mEqId) hs) hb) ht) hp))))
		# A module of a literal function table: validity, depth, room
		(theorem F sxp_validI ((FS Pg Dt N S class) (bound i f set) (h1 #"~ FS = bytes_empty") (h2 #"ws_le Pg u10000") (h3 #"bytes_seq Dt N")
				(h4 #"seq_of FS S seq_univ") (h5 #"A. i A. f (bytes_at FS i f -> ws_funcOk FS f)"))
			#"ws_valid (ws_module FS Pg Dt)"
			(with-dummies (aux1) '(iani
				(iani
					(iani (iani (ax_mp tru (mpbird (noteqd (La1i (Teqeq1 ws_getFuncs))) (La1i h1))) (mpbir (ws_leCong ws_getPages mEqId) h2))
						(ax_mp h3 (ax_mp ws_getData ws_bytesEx)))
					(ax_mp (mpbir (seq_ofCong ws_getFuncs) h4) ws_seqEx))
				(!! ax_gen i (!! ax_gen f
					(Lsyl (Lsyl (bi2i (ax_mp (iani ws_getFuncs mEqId) ws_funcOkEq)) (ax_mp (ax_mp h5 (!! eal i)) (!! eal f)))
						(bi1i (seq_edgeCong ws_getFuncs))))))))
		(theorem F sxp_deepI ((FS Pg Dt D class) (bound i f set)
				(h #"A. i A. f (bytes_at FS i f -> fg_der FS (fg_lt f) (ws_results f) D (ws_jdg (seq_cons (ws_results f) bytes_empty) (ws_body f) bytes_empty (ws_results f) (ws_peak f)))"))
			#"fg_deep (ws_module FS Pg Dt) D"
			'(!! ax_gen i (!! ax_gen f
				(Lsyl (Lsyl (bi2i (ax_mp ws_getFuncs fgx_derF)) (ax_mp (ax_mp h (!! eal i)) (!! eal f))) (bi1i (seq_edgeCong ws_getFuncs))))))
		(theorem F sxp_roomI ((FS Pg Dt B D class) (bound i f set) (hb #"pNat B") (hd #"pNat D") (hm #"paLT (pMul (ms D) B) word_mod64")
				(h #"A. i A. f (bytes_at FS i f -> paLT (pAdd B (ws_cost f)) word_mod64)"))
			#"fg_room (ws_module FS Pg Dt) B D"
			'(iani (iani (iani hb hd) hm)
				(!! ax_gen i (!! ax_gen f (Lsyl (ax_mp (ax_mp h (!! eal i)) (!! eal f)) (bi1i (seq_edgeCong ws_getFuncs)))))))
		# A function's derivation from its certificate, and the facts per function as its record changes
		(theorem F sxp_derFn ((F Ps Rs Vs Body P T N V D K Y class) (hs #"seq_of T N V") (hc #"ws_cert F (ws_app Ps Vs) Rs T")
				(hk #"fg_capped D T") (hn #"ws_nth T K Y") (hy #"ws_fst Y = ws_jdg (seq_cons Rs bytes_empty) Body bytes_empty Rs P"))
			#"fg_der F (fg_lt (ws_func Ps Rs Vs Body P)) (ws_results (ws_func Ps Rs Vs Body P)) D (ws_jdg (seq_cons (ws_results (ws_func Ps Rs Vs Body P)) bytes_empty) (ws_body (ws_func Ps Rs Vs Body P)) bytes_empty (ws_results (ws_func Ps Rs Vs Body P)) (ws_peak (ws_func Ps Rs Vs Body P)))"
			(with-dummies (aux1 aux2 aux3) '(mpbir (ax_mp (ws_jdgEq (seq_consCongX ws_getResults) ws_getBody mEqId ws_getResults ws_getPeak)
					(ax_mp ws_getResults (ax_mp (ws_appEq ws_getParams ws_getLocals) fgl_fDerCong)))
				(ax_mp (iani (iani hc hk) (ax_mp hn (eximi (eximi (iand (Lsyl anr anl) (mEqTrd (Lsyl ws_fstEq anr) (La1i hy)))))))
					(fgl_fEx1 (La1i (ws_seqSet hs)) (mpbird (Lsyl fgx_derB anr) anl))))))
		(theorem F sxp_derEq ((F D A B class))
			#"A = B -> (fg_der F (fg_lt A) (ws_results A) D (ws_jdg (seq_cons (ws_results A) bytes_empty) (ws_body A) bytes_empty (ws_results A) (ws_peak A)) <-> fg_der F (fg_lt B) (ws_results B) D (ws_jdg (seq_cons (ws_results B) bytes_empty) (ws_body B) bytes_empty (ws_results B) (ws_peak B)))"
			'(Lmpd fgx_jC (Lmpd fgk_resEq (Lsyl fgl_fDerCong fgx_ltC))))
		(theorem F sxp_costC ((A B class)) #"A = B -> ws_cost A = ws_cost B" (proof (by cong)))
		(theorem F sxp_roomC ((X A B class)) #"A = B -> (paLT (pAdd X (ws_cost A)) word_mod64 <-> paLT (pAdd X (ws_cost B)) word_mod64)"
			'(Lsyl word_ltCongL (Lsyl (pAddEq mEqId) sxp_costC)))))
