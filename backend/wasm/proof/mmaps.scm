# A let of an mmap: the bottom's step, and the module from the memory.grow to the body behind the let
(define-library (backend wasm proof mmaps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth named same)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend wasm proof counted) arm-is)
		(prefix (only (backend wasm proof callops) F) backend/wasm/proof/callops:)
		(prefix (only (backend wasm proof growth) F) backend/wasm/proof/growth:)
		(prefix (only (backend wasm proof related) F) backend/wasm/proof/related:)
		(prefix (only (backend object proof calls) F) backend/object/proof/calls:)
		(prefix (only (backend object proof memops) F) backend/object/proof/memops:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/mmaps"))
		(import-unit F backend/wasm/proof/callops:F)
		(import-unit F backend/wasm/proof/growth:F)
		(import-unit F backend/wasm/proof/related:F)
		(import-unit F backend/object/proof/calls:F)
		(import-unit F backend/object/proof/memops:F)
		(define (s . xs) (string-concatenate xs))
		(define (old p) `(Lsyl ,p anl))
		(define zero-set '(xSetN pZeroNat))
		(define bv-set `(xSetP ,zero-set (xSetN bwd_nat40)))

		# -- A name that is put twice

		(theorem F bwd_putAt ((L I A B class) (i b set) (bound j set))
			"pNat I -> (bytes_at (w32_put (w32_put L I A) I B) i b <-> bytes_at (w32_put L I B) i b)"
			(let ((in '(Lmpd anrr (sylc seq_writeIn anl anrl))) (out '(Lsyl seq_writeOut anr)))
				`(casesd (!! opsElim j (exp (bitrd ,in (bicomd ,in)))) (exp (bitrd ,out (bitrd ,out (bicomd ,out)))))))
		(theorem F bwd_localsVec ((L G class)) "bwd_locals L G -> seq_of L u1000 seq_univ" (named '(Lsyl anl anl)))
		(define name #"(sx_isNat X /\ paLT (natv X) u1000)")
		(define (put l v) (s "(w32_put " l " (natv X) (w32_val u40 " v "))"))
		(theorem F pub bwd_putTwice ((L G X V W class))
			(s #"(bwd_locals L G /\ " name #") /\ (yb_bits u40 V /\ yb_bits u40 W) -> " (put (put "L" "V") "W") " = " (put "L" "W"))
			(lets ((puts (λ (locals v) `(Lsyl bwd_localsPut (iand (iand ,locals ,(pth 'anl 'anr)) (iand (La1i ,zero-set) ,v))))) (first (pth 'anl 'anl)) (v (pth 'anr 'anl)) (w (pth 'anr 'anr)))
				`(Lmpd (!! iald i (!! iald b (Lsyl (!! bwd_putAt j) (Lsyl natvNat ,(pth 'anl 'anr 'anl)))))
					(Lmpd (Lsyl bwd_localsVec ,(puts first w)) (Lsyl seq_ext (Lsyl bwd_localsVec ,(puts (puts first v) w)))))))

		# -- The module at the body behind the let

		(define let-body "(sx_bLet X O J)")
		(def F bwd_wordLet ((M P F X O J D G L R class)) wff
			(s "(bwd_ofImage M P F /\\ (((" name #" /\ sx_isBOp O) /\ (sx_isBTerm J /\ bw_fits J (list_len P) (sx_Cons (sx_bind X (ab_ty O D)) D) = sx_True)) /\ "
				#"natv (ab_ty O D) = u40)) /\ ((sx_isList sxt_Bind D /\ bwd_widths D G) /\ (bwd_locals L G /\ (bwd_labels R /\ ws_isSet R)))"))
		(define word-let "bwd_wordLet M P F X O J D G L R")
		(theorem F bwd_wordLetIs ((M P F X O J D G L R class)) (s word-let " <-> (bwd_ofImage M P F /\\ (((" name #" /\ sx_isBOp O) /\ "
				#"(sx_isBTerm J /\ bw_fits J (list_len P) (sx_Cons (sx_bind X (ab_ty O D)) D) = sx_True)) /\ "
				#"natv (ab_ty O D) = u40)) /\ ((sx_isList sxt_Bind D /\ bwd_widths D G) /\ (bwd_locals L G /\ (bwd_labels R /\ ws_isSet R)))") 'biid)
		(theorem F pub bwd_wordLetOf ((M P F X O J D G L R Y class))
			(s #"(bwd_ofImage M P F /\ (sxd_op O = pr u4 Y \/ sxd_op O = pr u10 Y)) /\ ((sx_isBTerm " let-body #" /\ (sx_isList sxt_Bind D /\ (bw_fits " let-body
				#" (list_len P) D = sx_True /\ bwd_widths D G))) /\ (bwd_locals L G /\ (bwd_labels R /\ ws_isSet R))) -> " word-let)
			(lets ((body (pth 'anr 'anl)) (binds (pth body 'anr 'anl))
					(fits `(Lsyl bwd_fitsLet (iand (iand ,(pth body 'anl) (iand ,(pth 'anl 'anl 'bwd_imageLen 'anr 'anl) ,binds)) ,(pth body 'anr 'anr 'anl)))) (is-op (pth fits 'anl 'anr 'anl)))
				`(Lsyl (bi2i bwd_wordLetIs) (iand
					(iand ,(pth 'anl 'anl) (iand (iand (iand ,(pth fits 'anl 'anl) ,is-op) (Lsyl anr ,fits)) ,(mp* 'bwd_callType is-op (pth 'anl 'anr))))
					(iand (iand ,binds ,(pth body 'anr 'anr 'anr)) ,(pth 'anr 'anr))))))
		# the parts, in a context whose left part is the let
		(define at-let '(Lsyl (bi1i bwd_wordLetIs) anl))
		(define image (pth at-let 'anl 'anl))
		(define types (pth at-let 'anl 'anr 'anl))
		(define its-name (pth types 'anl 'anl))
		(define its-body (pth types 'anr 'anl))
		(define locals (pth at-let 'anr 'anr 'anl))
		(define labels (pth at-let 'anr 'anr 'anr))
		(define code-ty `(Lsyl bw_bodyTy ,its-body))
		(define labels-vec `(Lsyl bwd_labelsAre ,(pth labels 'anl)))

		(def F bwd_there ((F B J L X V R class)) class (s "bwd_run F B (bwd_code (bw_body J)) mz " (put "L" "V") " R"))
		(define there "(bwd_there F B J L X V R)")
		(define value "(yb_set G (natv X) (pr (yb_bv u40) V))")
		(theorem F bwd_bvOf ((A B class)) "A = B -> yb_bv A = yb_bv B" (proof (by congr)))
		(theorem F pub bwd_atThere ((M P F X O J D G L R B K V class))
			(s word-let #" /\ (bwd_mem B K /\ yb_bits u40 V) -> bwd_atBody P F " there " K " value #" J /\ ws_isSet " there)
			(lets ((mem (pth 'anr 'anl)) (bits (pth 'anr 'anr)))
				`(iand
					(Lsyl bwd_letNext (iand (iand ,types (iand (iand ,(pth at-let 'anr 'anl) (iand ,mem ,locals)) ,labels))
						(iand (iand (iand ,same (iand (La1i ,bv-set) ,bits)) (Lsyl abp_narrowBig (Lsyl ws_natSet ,(pth bits 'anr 'anl)))) (a1d (Lsyl bwd_bvOf (opsSym ,(pth at-let 'anl 'anr 'anr)))))))
					(Lsyl bwd_goodSet (iand ,code-ty (Lsyl bwd_goodOf (iand ,image (iand
						(iand ,mem (Lsyl bwd_localsPut (iand (iand ,locals ,its-name) (iand (La1i ,bv-set) ,bits)))) ,(pth labels 'anl)))))))))

		# -- The module behind the memory.grow

		(define back "(sx_wThen sx_wExtend (sx_wThen (sx_wSet X) sx_wEnd))")
		(define line "(bwd_line (sx_Cons sx_wExtend (sx_Cons (sx_wSet X) sx_Nil)))")
		(define label "(w32_label (w32_sig mz mz) mz (bwd_code (bw_address X (bw_body J))) mz)")
		(def F bwd_said ((F B J L X W R class)) class (s "bwd_run F B " line " (seq_cons (w32_val u20 W) mz) L (seq_cons " label " R)"))
		(def F bwd_addressIs ((W V class)) wff
			#"(~ ms W = u100000000 -> paRem (pMul W (pow2 u10)) (pow2 u40) V) /\ (ms W = u100000000 -> pAdd V (Tb0 (Tb0 (Tb1 u1))) = word_mod64)")
		(define back-ins '((La1i sx_isWIns_wExtend) (Lsyl sx_isWIns_wSet Lid)))
		(define (code-of ins) (foldr (λ (i k) `(sylc sx_isWCode_wThen ,i ,k)) '(La1i sx_isWCode_wEnd) ins))
		(theorem F bwd_backIs ((X class)) (s "sx_isNat X -> bwd_code " back " = " line) (arm-is back-ins))
		(theorem F bwd_backTy ((X class)) (s "sx_isNat X -> sx_isWCode " back) (code-of back-ins))
		(theorem F bwd_okRunC ((M F Y B C D V L R class)) "C = D -> (bwd_ok M F Y (bwd_run F B C V L R) <-> bwd_ok M F Y (bwd_run F B D V L R))" (proof (by congr)))
		(theorem F bwd_doesWith ((M F Y B K L N R class)) "L = N -> (bwd_does M F Y B K mz L R <-> bwd_does M F Y B K mz N R)" (proof (by congr)))
		(theorem F bwd_growBack ((M P F X O J D G L R B K W V Y class))
			(s word-let #" /\ ((bwd_mem B K /\ (yb_bits u20 W /\ yb_bits u40 V)) /\ bwd_addressIs W V) -> bwd_ok M F Y " there " -> bwd_ok M F Y (bwd_said F B J L X W R)")
			(lets ((nX (pth its-name 'anl)) (w (pth 'anr 'anl 'anr 'anl)) (v (pth 'anr 'anl 'anr 'anr)) (next `(iand ,its-name (iand ,locals ,w))) (ty `(sylc bw_addressTy ,nX ,code-ty))
					(good `(Lsyl bwd_goodOf (iand ,image (iand (iand ,(pth 'anr 'anl 'anl) ,locals)
						(Lsyl bwd_labelsMore (iand (iand ,(pth labels 'anl) ,labels-vec) (Lsyl bwd_labelSet (Lsyl ws_seqSet (Lsyl bwd_codeVec ,ty))))))))))
				`(exp (mpbid (Lsyl bwd_okRunC ,(old `(Lsyl bwd_backIs ,nX))) (Lmpd ,(old `(iand (Lsyl bwd_backTy ,nX) ,good)) (Lsyl (bi1i bwd_doesIs)
					(Lsyl bwd_doesSet32 (iand ,(old next) (Lsyl bwd_doesLeave (iand ,(old `(iand ,ty ,labels-vec))
						(Lsyl bwd_addressDoes (iand ,(old `(iand ,next (iand (iand (iand ,code-ty ,labels-vec) ,v) ,(pth 'anr 'anr))))
							(mpbird (Lsyl bwd_doesWith ,(old `(Lsyl bwd_putTwice (iand (iand ,locals ,its-name) (iand (Lsyl bwd_bitsWide ,w) ,v))))) (Lsyl bwd_doesI anr))))))))))))))

		# -- The bottom

		(define ahead "abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F)")
		(define (oks q t u) (s "bwd_ok M F (abp_simTo (bwd_rel P F) " q ") " t " -> bwd_ok M F (abp_simTo (bwd_rel P F) " q ") " u))
		(theorem F bwd_aheadBy ((M F P S T class) (a c set) (bound d q set))
			(s #"(a = S /\ ws_isSet T) /\ (A. d (d = T -> " ahead #" d c) /\ A. q (" (oks "q" "T" "S") ")) -> " ahead " a c")
			(named `(!! opsUse u ,(pth 'anl 'anr) (Lsyl (bi2i (!! bwd_aheadIs v)) (Lmpd (Lsyl (bi1i (!! bwd_aheadIs v)) (Lmpd anr ,(old `(Lsyl (!! bwd_behindAt d) ,(pth 'anr 'anl)))))
				(!! eximd v (exp (iand (Lsyl anl anr) (Lmpd (Lsyl anr anr) (orimd
					(exp (Lsyl bwd_okE (iand (Lmpd (Lsyl bwd_okI (iand ,(at 3 1) anr)) (Lsyl (!! bwd_oksAt q) (Lsyl ,(pth 'anr 'anr) ,(up 3)))) (Lsyl ,(pth 'anl 'anl) ,(up 3)))))
					(exp anr)))))))))))
		(theorem F bwd_mmapC ((M K V N W class)) "V = W -> (linux_amd64_mmapRel M K V N <-> linux_amd64_mmapRel M K W N)" (proof (by congr)))
		(theorem F bwd_valueC ((N G A V W J class)) "V = W -> yb_state N (yb_set G A (pr (yb_bv u40) V)) J = yb_state N (yb_set G A (pr (yb_bv u40) W)) J" (proof (by congr)))
		(theorem F bwd_steppedTo ((P A B C D E class)) #"(A = B /\ C = D) /\ mz = E -> (pr A (pr mz C) e. bwd_bottom P <-> pr B (pr E D) e. bwd_bottom P)" (proof (by congr)))
		(theorem F bwd_opWith ((P L F Q G M W O E class)) #"F = Q /\ E = mz -> (yb_op P L F G M W O E <-> yb_op P L Q G M W O mz)" (proof (by congr)))
		(define at-mmap#"(b = yb_state m g (yb_let (natv X) (sxd_op O) (sxd_term J)) /\ (sxd_op O = linux_amd64_mmap N /\ yb_at g N (yb_bv u40) k))")
		(theorem F pub bwd_mmapStep ((P X O J N V class) (b c m g k n set) (hN "xSet N"))
			(s "(" at-mmap #" /\ ws_isSet V) /\ (linux_amd64_mmapRel m k V n /\ c = yb_state n (yb_set g (natv X) (pr (yb_bv u40) V)) (sxd_term J)) -> pr b (pr mz c) e. bwd_bottom P")
			(let ((g (up 2)))
				(named `(!! opsUse v ,(pth 'anl 'anr) (!! opsUse e (La1i ,zero-set) (mpbird (Lsyl bwd_steppedTo (iand (iand (Lsyl ,(pth 'anl 'anl 'anl) ,g)
						(mEqTrd (Lsyl ,(pth 'anr 'anr) ,g) (Lsyl bwd_valueC (opsSym anlr)))) (opsSym anr)))
					(Lsyl (!! obl_stepLetC m1 t1 x1 f1 j1 v1 n1 e1 sxd_natvSet (ax_mp sxd_opSet Lid) (ax_mp sxd_trSet Lid) (xSetP ,bv-set xSetS)) (iand
						(mpbird (Lsyl bwd_opWith (iand (Lsyl ,(pth 'anl 'anl 'anr 'anl) ,g) anr))
							(Lsyl (obl_ybMmap hN) (iand (Lsyl ,(pth 'anl 'anl 'anr 'anr) ,g) (mpbird (Lsyl bwd_mmapC anlr) (Lsyl ,(pth 'anr 'anl) ,g)))))
						(La1i (xPairNe ,bv-set))))))))))
		(theorem F bwd_memoryC ((N K G J class)) "N = K -> yb_state N G J = yb_state K G J" (proof (by congr)))
		(theorem F bwd_leftC ((M K V N W class)) "N = W -> (linux_amd64_mmapRel M K V N <-> linux_amd64_mmapRel M K V W)" (proof (by congr)))
		(define v-set `(Lsyl ws_natSet ,(pth 'anr 'anl 'anr 'anr 'anr 'anl)))
		(theorem F bwd_behindSet ((A V J class) (n g set)) "ws_isSet V -> ws_isSet (yb_state n (yb_set g (natv A) (pr (yb_bv u40) V)) (sxd_term J))"
			(named `(!! opsUse v Lid (mpbird (Lsyl ws_isSetCong (Lsyl bwd_valueC (opsSym anr)))
				(La1i (xSetP xSetS (xSetP (abp_setSet xSetS (xSetP sxd_natvSet (xSetP ,bv-set xSetS))) (ax_mp sxd_trSet Lid))))))))
		(theorem F bwd_namesC ((G A V W class)) "V = W -> yb_set G A (pr (yb_bv u40) V) = yb_set G A (pr (yb_bv u40) W)" (proof (by congr)))
		(theorem F bwd_namesSet ((A V class) (g set)) "ws_isSet V -> ws_isSet (yb_set g (natv A) (pr (yb_bv u40) V))"
			(named `(!! opsUse v Lid (mpbird (Lsyl ws_isSetCong (Lsyl bwd_namesC (opsSym anr))) (La1i (abp_setSet xSetS (xSetP sxd_natvSet (xSetP ,bv-set xSetS))))))))
		(define ends (s "((bwd_wordLet M P F X O J D g L R /\\ bwd_bodyOk M P F J) /\\ " at-mmap #") /\ "
			#"(((bwd_mem B K /\ ws_isSet K) /\ (yb_bits u20 W /\ yb_bits u40 V)) /\ (bwd_addressIs W V /\ (linux_amd64_mmapRel m k V K /\ a = bwd_said F B J L X W R)))"))
		(theorem F pub bwd_growEnds ((M P F X O J D L R N B K W V class) (a b m g k set) (bound c set) (hN "xSet N"))
			(s ends #" -> E. c (pr b (pr mz c) e. bwd_bottom P /\ " ahead " a c)")
			(lets ((g (up 2)) (late (λ path `(Lsyl ,(apply pth path) ,g))) (word (pth 'anl 'anl 'anl)) (mem (pth 'anr 'anl 'anl)) (bits (pth 'anr 'anl 'anr))
					(there `(Lsyl bwd_atThere (iand ,word (iand ,(pth mem 'anl) ,(pth bits 'anr))))) (more (pth 'anr 'anr)))
				(named `(!! opsUse n ,(pth mem 'anr) (!! bwd_putD c ,(old `(Lsyl bwd_behindSet ,v-set)) (iand
					(Lsyl (bwd_mmapStep hN) (iand (iand ,(late 'anl 'anr) ,(late v-set)) (iand (mpbird (Lsyl bwd_leftC anlr) ,(late more 'anr 'anl)) anr)))
					(Lsyl (!! bwd_aheadBy d q) (iand (iand ,(late more 'anr 'anr) ,(late there 'anr)) (iand
						(Lsyl (!! bwd_bodyAt d) (iand ,(late 'anl 'anl 'anr) (iand
							(iand (mEqTrd anr (Lsyl bwd_memoryC anlr)) (iand ,(late mem 'anr) ,(late `(Lsyl bwd_namesSet ,v-set)))) ,(late there 'anl))))
						(!! iald q ,(late `(Lsyl bwd_growBack (iand ,word (iand (iand ,(pth mem 'anl) ,bits) ,(pth more 'anl)))))))))))))))
	))
