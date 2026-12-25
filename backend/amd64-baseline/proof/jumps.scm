# The 2 jumps at a block's end
(define-library (backend amd64-baseline proof jumps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) at up pth fst snd num)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof every) at-form)
		(only (backend amd64-baseline proof bodyat) site-mem site-fits site-widths site-names site-words site-end site-sizes site-below site-regs world-labels)
		(prefix (only (backend amd64-baseline proof jumpargs) F) backend/amd64-baseline/proof/jumpargs:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/jumps"))
		(import-unit F backend/amd64-baseline/proof/jumpargs:F)
		(define same '(La1i mEqId))
		(define nil-t '(La1i sx_isList_Nil))
		(define (s . xs) (string-concatenate xs))
		(define (set p) `(Lsyl sx_indSet ,p))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r 'bl_args 'bl_mov 'ab_raw 'nat_add 'nat_subb 'bl_address 'ab_quad_at))
				'((abl_endJump (S C X P Q) () (bl_end S (sx_bJump C X) P Q)) (abl_endJumpInd (S C X P Q) () (bl_end S (sx_bJumpInd C X) P Q))))))

		# -- The typing of the 2 forms

		(define (parts c) (let ((typed (at-form c 'Lid '(La1i sx_headNode))))
			`(iand (mpbid (Lsyl sx_indCong (La1i sx_arg1Node)) ,(fst typed)) (mpbid (Lsyl abl_natsOf (La1i sx_arg2Node)) ,(snd typed)))))
		(define names #"sx_isNat C /\ sx_isList sxt_Nat X")
		(theorem F abl_jumpTy ((C X class)) (s "sx_isBTerm (sx_bJump C X) -> " names) (parts 'bJump))
		(theorem F abl_jumpIndTy ((C X class)) (s "sx_isBTerm (sx_bJumpInd C X) -> " names) (parts 'bJumpInd))
		# from (the body is typed /\ (the program /\ the widths)) /\ it fits
		(define (fits ty lemma first)
			(let ((t `(Lsyl ,ty ,(pth 'anl 'anl))) (len `(sylc list_lenTy ,(pth 'anl 'anr 'anl) (La1i sxt_BBlockSized))))
				`(Lsyl abl_argsBool (iand ,(snd t) (Lsyl anr (sylc abs_boolT ,(first (fst t) len) ,(tr (sym (mp* lemma (pth 'anl 'anl) len (pth 'anl 'anr 'anr))) 'anr)))))))
		(define (fit j) (s "(sx_isBTerm " j " /\\ (sx_isList sxt_BBlock B /\\ sx_isList sxt_Bind D)) /\\ ab_fits " j " (list_len B) D = sx_True -> paLT (natv (list_len X)) u1000"))
		(theorem F abl_jumpFits ((C X B D class)) (fit "(sx_bJump C X)") (fits 'abl_jumpTy 'abs_fitsJump (λ (c len) `(sylc nat_ltTy ,c ,len))))
		(theorem F abl_jumpIndFits ((C X B D class)) (fit "(sx_bJumpInd C X)") (fits 'abl_jumpIndTy 'abs_fitsJumpInd (λ (c len) `(Lsyl ab_nameTy ,c))))

		# -- The word of the block that a jump goes to

		(define word "(natv (bl_address (ab_quad_at Ls C)))")
		(theorem F abl_hasWord ((L W class) (i set) (bound b set) (hw "xSet W")) "A. b (pr i b e. L <-> b = W) -> pr i W e. L"
			'(!! opsUse c (La1i hw) (mpbid (Lsyl abj_inCg anr) (mpbird (Lsyl (!! get b (bi1d (bieqd (Lsyl abj_inCg (bi2i mSetEq)) (Lsyl Teqeq1 (bi2i mSetEq))))) anl) anr))))
		(theorem F abl_jumpWord ((V B L Ls C class) (d set))
			(s #"(abj_facts V B L Ls /\ sx_isNat C) /\ pr (natv C) d e. sxd_prog B -> pr (natv C) " word #" e. L /\ paLT " word " u10000000")
			(let* ((facts `(Lsyl (bi1i abj_factsAre) ,(pth (up 3) 'anl 'anl))) (pos (pth 'anr 'anl 'anl)) (here (pth 'anr 'anl 'anr))
					(same-n (mp* 'natvInj (fst pos) (pth (up 3) 'anl 'anr) (tr (snd pos) (pth (up 2) 'anr))))
					(is `(mEqTrd ,(sym (snd (snd here))) (Lsyl natvEq (Lsyl bl_addressEq (sylc ab_quad_atEq ,same ,same-n))))))
				`(!! opsUse y (La1i sxd_natvSet) (Lmpd (sylc (!! abs_progEl h) (Lsyl ,(pth '(bi1i abj_factsAre) 'anr 'anl) ,(pth 'anl 'anl 'anl)) (mpbird (Lsyl abj_posCg anr) ,(pth 'anl 'anr))) (!! opsElim h (exp
					(Lmpd (Lmpd ,(pth 'anr 'anl) (Lsyl (!! abj_blockAt n u j z) (Lsyl ,(pth '(bi1i abj_factsAre) 'anr 'anr) ,(pth (up 1) 'anl 'anl 'anl)))) (!! opsElim n (!! opsElim u (!! opsElim j (exp
						(iand (mpbid (Lsyl abj_edge (iand ,(pth (up 2) 'anr) ,is)) (Lsyl (!! abl_hasWord z xSetS) ,(fst here)))
							(mpbid (Lsyl abl_ltOf ,is) ,(pth 'anr 'anr 'anl 'anr))))))))))))))

		# -- What both ends know, in the context of `abj_endAt`

		(define (world j) (s "(abj_facts V B L Ls /\\ sx_isBTerm " j ")"))
		(define (site j) (s "abj_site V B Ls M G " j " I R K S D E Q Z"))
		(define (code-of lemma)
			(let ((typed (pth 'anl 'anr)))
				(mp* lemma `(Lsyl sx_isBTermSized ,typed) (set typed) (set (site-regs 'anr)) (set (site-sizes 'anr)) (set (world-labels (pth 'anl 'anl))) (set (site-end 'anr)))))
		(define (code-is j) (s (world j) " /\\ " (site j) " -> bl_code " j " S Z Ls Q = ab_puts (bl_end S " j " Ls Q) Ls sx_Nil"))
		(theorem F abl_jumpCodeIs ((V B L Ls M G I R K S D E Q Z C X class)) (code-is "(sx_bJump C X)") (code-of 'abg_codeJump))
		(theorem F abl_jumpIndCodeIs ((V B L Ls M G I R K S D E Q Z C X class)) (code-is "(sx_bJumpInd C X)") (code-of 'abg_codeJumpInd))
		(theorem F abl_widthsAre ((E G class) (bound y t v n set))
			#"abl_widths E G <-> A. y A. t A. v A. n (yb_at G y t v /\ (sx_isNat n /\ natv n = y) -> paLT mz (natv (ab_width E n)) -> t = yb_bv (natv (ab_width E n))) /\ abl_typed G" 'biid)
		(define (knows j) (s (world j) " /\\ " (site j) " -> ((abl_mem (x_len V) V M R K /\\ (pNat (x_len V) /\\ ~ paLT u10000000 (pAdd u400000 (x_len V)))) /\\ sx_isPlaces (sx_arg1 S)) /\\ "
			"((abl_known Ls (sx_arg1 S) R K G /\\ abl_typed G) /\\ (sx_isList sxt_Nat X /\\ paLT (natv (list_len X)) u1000))"))
		(define (known-by ty fits)
			(let ((fit `(Lsyl abj_fitsE ,(site-fits 'anr))) (facts (pth 'anl 'anl)))
				`(iand (iand (iand ,(site-mem 'anr) ,(pth `(Lsyl (bi1i abj_factsAre) ,facts) 'anl 'anr)) (Lsyl anl (Lsyl anr (Lsyl sx_isRegsInv ,(site-regs 'anr)))))
					(iand (iand (Lsyl (bi1i abl_knownNames) ,(site-names 'anr)) (Lsyl (Lsyl anr (bi1i (!! abl_widthsAre y t v n))) ,(site-widths 'anr)))
						(iand (Lsyl anr (Lsyl ,ty ,(pth 'anl 'anr))) (Lsyl ,fits (iand (iand ,(pth 'anl 'anr) (iand ,(pth `(Lsyl (bi1i abj_factsAre) ,facts) 'anr 'anl) ,(pth fit 'anl 'anr))) ,(pth fit 'anr 'anl))))))))
		(theorem F abl_jumpKnows ((V B L Ls M G I R K S D E Q Z C X class)) (knows "(sx_bJump C X)") (known-by 'abl_jumpTy 'abl_jumpFits))
		(theorem F abl_jumpIndKnows ((V B L Ls M G I R K S D E Q Z C X class)) (knows "(sx_bJumpInd C X)") (known-by 'abl_jumpIndTy 'abl_jumpIndFits))

		# -- The 2 ends. The context is that of `abj_endAt` /\ what the bottom goes to, then what each instruction before gave;
		# G leads to the first of these

		(define ends-set '(ax_mp sxd_trSet Lid))
		(define (world-of g) (pth g 'anl 'anl 'anl 'anl 'anl))
		(define (typed-of ty g) `(Lsyl ,ty ,(pth g 'anl 'anl 'anl 'anl 'anr)))
		(define (state-of g) (pth g 'anl 'anl 'anl 'anr))
		(define (site-of g) (pth g 'anl 'anr))
		(define (knows-of lemma g) `(Lsyl ,lemma (iand ,(pth g 'anl 'anl 'anl 'anl) ,(site-of g))))
		# from the context of `abj_endAt`
		(define (asks lemma ty) `(Lmpd ,(pth 'anl 'anr) (Lsyl ,lemma (iand (Lsyl ,ty ,(pth 'anl 'anl 'anl 'anr)) ,(pth 'anl 'anl 'anr)))))
		(define (octets . ns) (foldr (λ (n l) `(ax_mp ,l (ax_mp (ax_mp ,(sxb-isnat n) sx_indSet) sx_Cons_set))) 'sx_Nil_set ns))
		(define (args-of ty g) `(Lsyl abl_argsSet ,(snd (typed-of ty g))))
		# at the jump, from the last 2 layers: the arguments are placed, and the process is there
		(define at-mem (pth (up 1) 'anr 'anl 'anl))
		(define (at-args lemma ty g) `(iand ,(pth (up 1) 'anr 'anr) (Lsyl abj_typedArgs (iand ,(pth (knows-of lemma g) 'anr 'anl 'anr) ,(args-of ty g)))))
		(define at-jump (pth 'anr 'anr))

		(theorem F pub abl_jumpOk ((V B L Ls C X class)) (s (world "(sx_bJump C X)") " -> abl_bodyOk (x_len V) V B L Ls (sx_bJump C X)")
			(let* ((ty (λ (g) (typed-of 'abl_jumpTy g))) (knows (knows-of 'abl_jumpKnows 'Lid)) (asked (asks '(!! abl_jumpAsks c w) 'abl_jumpTy))
					(word (λ (g) `(Lsyl abl_jumpWord (iand (iand ,(world-of g) ,(fst (ty g))) ,(snd g)))))
					(adr (λ (g) `(Lsyl bl_addressTy (sylc ab_quad_atTy ,(world-labels (world-of g)) ,(fst (ty g))))))
					(dist `(sxn_syl3 nat_subbTy (sylc nat_addTy ,(adr 'Lid) (La1i ,(sxb-isnat (expt 2 32)))) ,(site-end (site-of 'Lid)) (La1i sx_isBool_False)))
					(code-set `(sylc ab_rawSet (La1i ,(octets 233)) (sylc sx_Cons_set (Lsyl sx_iQuad_set (Lsyl sx_indSet ,dist)) (La1i sx_Nil_set))))
					(end (site-end (site-of 'anl))) (below (site-below (site-of 'anl)))
					(far (λ (n p) (mp* 'ordTrans `(Lsyl natvNat ,n) p `(La1i ,(lt #x10000000 #x80000000))))) (g (up 2)))
				`(!! abj_endAt m g b w s d e q z i r k Lid abl_jumpCodeIs
					(Lmpd ,(snd asked) (!! opsElim c (exp (mpbird (Lsyl abl_doesOf (La1i abl_endJump))
						(!! abl_jumpArgs p t
							(iand ,(pth knows 'anl 'anl) (iand ,(pth knows 'anl 'anr) ,code-set))
							(iand ,(pth knows 'anr 'anl) (iand ,(pth knows 'anr 'anr) (Lsyl ,(fst asked) anl)))
							(!! abl_doJump n
								(iand (iand ,(adr 'anl) ,end) (iand ,(fst below) (iand ,(far (adr 'anl) (snd (word 'anl))) ,(far end (snd below)))))
								(Lsyl (abj_relAt ,ends-set) (iand (iand ,(state-of g) ,at-mem) (orld
									(Lsyl (abl_atJumpTo sxd_natvSet sxd_natvSet) (iand ,(args-of 'abl_jumpTy g) (iand (iand ,at-jump ,(at-args 'abl_jumpKnows 'abl_jumpTy g))
										(iand (sylc sxd_termJump ,(fst (ty g)) ,(snd (ty g))) ,(fst (word g))))))))))))))))))

		(theorem F abl_jumpsCg ((N V P R K W U class)) "W = U -> (abl_jumps N V P R K W <-> abl_jumps N V P R K U)" '(:steps (by congr)))
		(theorem F abl_rcxVacant ((E R class)) #"sx_isPlaces E /\ abl_words E R -> abl_vacant E u1"
			(let ((eta `(Lsyl abl_regEta (iand (sylc bl_placeTy ,(pth 'anl 'anl) ,(pth 'anr 'anl)) ,(pth 'anr 'anr)))))
				`(Lsyl (bi2i (!! abl_vacantIs n)) (!! ialda n ,(pth `(Lsyl abl_wordsAt (iand ,(pth 'anl 'anr) (iand (iand ,(pth 'anr 'anl) (Lsyl sx_indSet ,(snd eta))) ,(fst eta))))
					'anl 'anl 'anr 'anl 'anr)))))
		(define num1 `(iani ,(sxb-isnat 1) (ax_mp tru (mpbird (Lsyl word_ltCongL ,(sxb-natv 1)) (La1i ,(lt 1 16))))))
		(theorem F pub abl_jumpIndOk ((V B L Ls C X class)) (s (world "(sx_bJumpInd C X)") " -> abl_bodyOk (x_len V) V B L Ls (sx_bJumpInd C X)")
			(let* ((ty (λ (g) (typed-of 'abl_jumpIndTy g))) (knows (λ (g) (knows-of 'abl_jumpIndKnows g))) (asked (asks '(!! abl_jumpIndAsks c w u) 'abl_jumpIndTy))
					(held `(Lsyl anr (Lsyl abl_knownAt (iand ,(pth (knows 'Lid) 'anr 'anl 'anl) (iand (iand ,(fst (ty 'Lid)) (La1i (iani (xSetP ,(num 1) xSetS) xSetS))) anr)))))
					# behind the move to rcx, from the context there
					(moved `(mpbid (Lsyl abj_toCg ,(sxb-natv 1)) anr)) (spare `(Lsyl abl_spareMov (iand (iand (La1i (ax_mp mEqId orl)) (Lsyl ,(pth held 'anl 'anl) anl)) ,moved)))
					(kn (knows 'anl)) (mem `(Lsyl abj_memE ,(pth kn 'anl 'anl 'anl))) (places (pth kn 'anl 'anr)) (g (up 3)))
				`(!! abj_endAt m g b w s d e q z i r k Lid abl_jumpIndCodeIs
					(Lmpd ,(snd asked) (!! opsElim c (!! opsElim u (exp (mpbird (Lsyl abl_doesOf (La1i abl_endJumpInd))
						(!! abl_doOpMov y (iand (La1i ,num1) ,held) (!! abl_jumpArgs p t
							(iand (iand (Lsyl abj_memI (iand ,(fst mem) (Lmpd ,(snd mem) (Lsyl abl_spareRax ,spare)))) ,(pth kn 'anl 'anl 'anr))
								(iand ,places (La1i (ax_mp sx_Nil_set (ax_mp ,(octets 255 225) ab_rawSet)))))
							(iand (iand (Lsyl abl_knownSpare (iand (iand ,(pth kn 'anr 'anl 'anl) (Lsyl abl_rcxVacant (iand ,places ,(site-words (site-of 'anl))))) ,spare)) ,(pth kn 'anr 'anl 'anr))
								(iand ,(pth kn 'anr 'anr) (Lsyl ,(fst asked) ,(up 2))))
							(!! abl_doJumpReg n (Lsyl (abj_relAt ,ends-set) (iand (iand ,(state-of g) ,at-mem) (orld
								(Lsyl (abl_atJumpCode xSetS sxd_natvSet xSetS) (iand ,(args-of 'abl_jumpIndTy g) (iand
									(iand (mpbid (Lsyl abl_jumpsCg ,(tr (pth (up 1) 'anr 'anl 'anr) `(Lsyl (Lsyl abl_movHas ,moved) ,(up 2)))) ,at-jump) ,(at-args 'abl_jumpIndKnows 'abl_jumpIndTy g))
									(iand (sylc sxd_termJumpInd ,(fst (ty g)) ,(snd (ty g))) ,(pth g 'anr)))))))))))))))))))
))
