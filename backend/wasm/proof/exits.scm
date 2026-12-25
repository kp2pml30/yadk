# The code of an exit
(define-library (backend wasm proof exits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example body) w32ex-nset)
		(only (model wasm wasm32 example hi_program) hi-lt hi-bits)
		(only (backend object proof tac) up at pth pS named)
		(only (backend object proof eval) equation)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof forks) F) backend/wasm/proof/forks:)
		(prefix (only (backend wasm proof hosted) F) backend/wasm/proof/hosted:)
		(prefix (only (backend wasm proof memops) F) backend/wasm/proof/memops:)
		(prefix (only (backend wasm proof states) F) backend/wasm/proof/states:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/exits"))
		(import-unit F backend/wasm/proof/forks:F)
		(import-unit F backend/wasm/proof/hosted:F)
		(import-unit F backend/wasm/proof/memops:F)
		(import-unit F backend/wasm/proof/states:F)
		(define any '(La1i xSetS))
		(define nil '(La1i bwd_vecNil))
		(define wide '(La1i (orr mEqId)))

		# -- The related states

		(define (related a b) (string-append a #" = mz \/ (bwd_atJump F " a " " b #" \/ bwd_atExit F " a " " b #") \/ (bwd_atCall P F " a " " b #" \/ bwd_atGrow P F " a " " b ")"))
		(theorem F bwd_relC ((P F class) (x y a b set)) (string-append #"x = a /\ y = b -> (" (related "x" "y") " <-> " (related "a" "b") ")") (proof (by congr)))
		(theorem F bwd_relI ((P F class) (a b set) (bound x y set)) (string-append (related "a" "b") " -> a ec. abp_simTo (bwd_rel P F) b")
			`(Lsyl (bi2i ahhToAt) (!! opsUse x ,any (!! opsUse y ,any (Lsyl (!! xRelI x y xSetS xSetS) (Lsyl (!! iex x) (Lsyl (!! iex y)
				(iand (iand anlr anr) (mpbird (Lsyl bwd_relC (iand anlr anr)) ,(up 2))))))))))
		(define (to state) (string-append state " -> a ec. abp_simTo (bwd_rel P F) b"))
		(theorem F pub bwd_toEnded ((P F class) (a b set)) (to "a = mz") '(Lsyl (!! bwd_relI x y) (orld (orld Lid))))
		(theorem F pub bwd_toJump ((P F class) (a b set)) (to "bwd_atJump F a b") '(Lsyl (!! bwd_relI x y) (orld (orrd (orld Lid)))))
		(theorem F pub bwd_toExit ((P F class) (a b set)) (to "bwd_atExit F a b") '(Lsyl (!! bwd_relI x y) (orld (orrd (orrd Lid)))))
		(theorem F pub bwd_toCall ((P F class) (a b set)) (to "bwd_atCall P F a b") '(Lsyl (!! bwd_relI x y) (orrd (orld Lid))))
		(theorem F pub bwd_toGrow ((P F class) (a b set)) (to "bwd_atGrow P F a b") '(Lsyl (!! bwd_relI x y) (orrd (orrd Lid))))

		# -- The state at an exit

		(define few "(Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))")
		(define bottom #"(b = yb_state m g (linux_amd64_exit e) /\ yb_at g e (yb_bv u40) w)")
		(define called "w32_pending (w32_importId u2 wp1_module wp1_exit) (w32_sig (bytes_one u20) mz) (bytes_one (w32_val u20 w)) mz (w32_store k (bwd_table F) mz)")
		(theorem F bwd_exitAt ((F class) (a b set) (bound m g e w k i r l n set))
			(string-append bottom #" /\ (bytes_seq k (w32_len k) /\ paLT w " few #" /\ E. i E. r a = " called #" r \/ "
				#"E. l E. r E. n (bwd_labels r /\ a = bwd_run F k (seq_cons (w32_returnCall u4) mz) mz l r)) -> bwd_atExit F a b")
			'(Lsyl (!! iex m) (Lsyl (!! iex g) (Lsyl (!! iex e) (Lsyl (!! iex w) (!! iex k))))))
		(theorem F bwd_calledBy ((F Q R class) (w k set)) (string-append "R = Q -> " called " R = " called " Q") (proof (by congr)))
		(theorem F bwd_meetsC ((X T U class)) "T = U -> (bwd_meets X T <-> bwd_meets X U)" (proof (by congr)))
		(theorem F bwd_calledMeets ((P F class) (b set) (bound m g e w k i r l n c set))
			(string-append bottom #" /\ (bytes_seq k (w32_len k) /\ paLT w " few #") -> bwd_meets (abp_simTo (bwd_rel P F) b) (" called " r)")
			`(!! iald c (exp (Lmpd anr (eord
				(exp (Lsyl bwd_toExit (Lsyl (!! bwd_exitAt m g e w k i r l n) (iand ,(pth 'anl 'anl 'anl) (orld (iand ,(pth 'anl 'anl 'anr)
					(Lsyl (!! iex i) (Lsyl (!! iex r) anr))))))))
				(exp (Lsyl bwd_toEnded anr)))))))
		(theorem F bwd_hangBy ((F L R class) (k l r set)) #"L = l /\ R = r -> bwd_run F k (seq_cons (w32_returnCall u4) mz) mz L R = bwd_run F k (seq_cons (w32_returnCall u4) mz) mz l r" (proof (by congr)))
		(theorem F bwd_labelsC ((R class) (r set)) "r = R -> (bwd_labels r <-> bwd_labels R)" (proof (by congr)))
		(theorem F bwd_runCode ((F B C D V L R class)) "C = D -> bwd_run F B C V L R = bwd_run F B D V L R" (proof (by congr)))
		(define tail-ins `(mEqTr bwv_iwTail (ax_mp (mEqTr (ax_mp sx_arg1Node natvEq) (ax_mp tru ,(sxb-natv 4))) congr_w32_returnCall)))
		(define call-ins `(mEqTr bwv_iwCall (ax_mp (ax_mp tru ,(sxb-natv 2)) congr_w32_call)))
		(theorem F bwd_hangCode () "bwd_code (sx_wThen (sx_wTail (sx_B0 (sx_B0 (sx_B1 sx_Z)))) sx_wEnd) = seq_cons (w32_returnCall u4) mz"
			`(mEqTr (ax_mp sx_isWCode_wEnd (ax_mp (ax_mp ,(sxb-isnat 4) sx_isWIns_wTail) bwd_codeThen)) (ax_mp (iani ,tail-ins bwd_codeEnd) congr_seq_cons)))
		(theorem F bwd_hangDoes ((M P F L R class) (b set) (bound m g e w k i r l n a set))
			(string-append #"((" bottom #" /\ ws_isSet L) /\ bwd_labels R) -> bwd_does M F (abp_simTo (bwd_rel P F) b) k (sx_wThen (sx_wTail (sx_B0 (sx_B0 (sx_B1 sx_Z)))) sx_wEnd) mz L R")
			(let ((there `(!! bwd_putD l (Lsyl ,(pth 'anl 'anr) anl) (!! bwd_putD r (Lsyl ws_seqSet (Lsyl bwd_labelsAre (Lsyl anr ,(up 2)))) (!! xPut n ,Z (iand
					(mpbird (Lsyl bwd_labelsC ,(at 3 2)) (Lsyl anr ,(up 4)))
					(mEqTrd (Lsyl anr ,(up 3)) (mEqTrd (La1i (ax_mp bwd_hangCode bwd_runCode)) (Lsyl bwd_hangBy (iand (opsSym ,(at 3 1)) (opsSym ,(at 3 2))))))))))))
				`(Lsyl (bi2i bwd_doesIs) (exp (Lsyl
					(Lsyl (!! bwd_okNow a) (!! iald a (exp (Lsyl bwd_toExit (Lsyl (!! bwd_exitAt m g e w k i r l n) (iand ,(pth 'anl 'anl 'anl) (orrd ,there)))))))
					anl)))))

		# -- The operand of the call

		(define size (w32ex-nset 32))
		(theorem F bwd_relOf ((V W X class) (x v w set)) #"(v = V /\ w = W) /\ x = X -> (w32_valRel v w x <-> w32_valRel V W X)" (proof (by congr)))
		(theorem F bwd_typedOne ((bound y x n i v w set)) "yb_bits u20 y -> w32_typed (bytes_one (w32_val u20 y)) (bytes_one u20)"
			(let ((is (λ (side) `(Lsyl anr (Lsyl (bi1i bytes_oneAt) (Lsyl ,side anlr)))))
					(one (λ (s) `(mpbird (Lsyl seq_lenCong anr) (La1i (w32ex_oneSeq ,s))))))
				(named `(!! xPut n ,(w32ex-nset 1) (iand (iand ,(one `(xSetP ,size xSetS)) ,(one size))
					(!! iald i (!! iald v (!! iald w (exp (!! xPut x xSetS (mpbird (Lsyl bwd_relOf (iand (iand ,(is 'anl) ,(is 'anr)) anr))
						(iand (iand (La1i (orl mEqId)) ,(up 3)) (La1i mEqId)))))))))))))
		(define args "(bytes_one (w32_val u20 x))")
		(define arg-set `(xSetP ,size xSetS))
		(define one-len `(w32ex_lenOf (w32ex_oneSeq ,size)))
		(theorem F bwd_takeOneS ((bound x y n i v w set)) (string-append "yb_bits u20 x -> w32_takeTyped (seq_cons (w32_val u20 x) mz) (bytes_one u20) " args)
			(let ((seq `(mpbir (seq_ofCong (w32ex_consOne ,arg-set)) (w32ex_oneSeq ,arg-set))))
				`(iand (La1i (iani
						(iani (w32ex_vecOf ,seq) (iani (iani pZeroNat (mpbir (bNatCong ,one-len) ,(lia-nat 1)))
							(mpbir (noteqi (ax_mp (ordLtCongR (mEqTr (Taddeq2 ,one-len) (Tadd01 ,(lia-nat 1)))) (ax_mp (word_ltCongL (w32ex_lenOf ,seq)) bitr))) (ordIrrefl ,(lia-nat 1)))))
						(Teqcom (mEqTr (ws_revEq (mEqTr (bwd_takeEq ,one-len) (mEqTr (ws_takeAll ,seq) (w32ex_consOne ,arg-set)))) (w32ex_revOne ,arg-set)))))
					(!! bwd_typedOne x y n i v w))))
		(theorem F bwd_dropBy ((S N M class)) "N = M -> seq_drop S N = seq_drop S M" (proof (by congr)))
		(theorem F bwd_dropOne ((X class)) "w32_vec (seq_drop (seq_cons X mz) (w32_len (bytes_one u20)))"
			`(mpbir (bwd_vecEq (mEqTr (ax_mp ,one-len bwd_dropBy) (w32ex_dropCons (! seq_emptySeq seq_univ)))) bwd_vecNil))

		# -- The code

		(generate F (λ (env mutation) (list (equation env '(bwd_codeExit (Z) ((sx_sized (sx_bExit Z)) (ws_isSet (sx_bExit Z))) (bw_body (sx_bExit Z))) 'bw_get 'bw_const 'bw_low))))
		(define call-code "(sx_wThen (sx_wCall (sx_B0 (sx_B1 sx_Z))) sx_wEnd)")
		(theorem F bwd_fewLow ((A class)) (string-append #"pNat A /\ paLT A " few " -> paLT A u100000000") (proof (by lia :cert ((0 1)))))
		(theorem F bwd_fewBits ((A class)) (string-append #"pNat A /\ paLT A " few " -> yb_bits u20 A") '(sylc w32ex_bits32 anl bwd_fewLow))
		(define (pairs . xs) (let ((r (reverse xs))) (fold (λ (t x) `(Lsyl bwd_twoSet (iand ,x ,t))) (car r) (cdr r))))
		(theorem F bwd_exitCallDoes ((M P F L R class) (b set) (bound m g e w k i r l n c set))
			(string-append #"((bwv_small M F /\ " bottom #") /\ (bytes_seq k (w32_len k) /\ (pNat w /\ paLT w " few #"))) /\ (ws_isSet L /\ w32_vec R) -> "
				"bwd_does M F (abp_simTo (bwd_rel P F) b) k " call-code " (seq_cons (w32_val u20 w) mz) L R")
			(let ((low `(Lsyl bwd_fewBits ,(pth 'anl 'anr 'anr))))
				`(Lsyl bwd_doesHost (iand
					(iand (iand (La1i (iani (ax_mp ,(sxb-isnat 2) sx_isWIns_wCall) ,call-ins)) (Lsyl bwd_hostExit ,(pth 'anl 'anl 'anl)))
						(iand (Lsyl (!! bwd_takeOneS w c i r l n) ,low) (iand (Lsyl bwd_pushVec (iand ,nil (iand (La1i (orl mEqId)) ,low))) (La1i bwd_dropOne))))
					(!! opsUse r ,(pairs `(La1i ,Z) '(La1i (ax_mp (ax_mp sx_isWCode_wEnd bwd_codeVec) ws_seqSet)) '(La1i (ax_mp bwd_dropOne ws_seqSet)) '(Lsyl anl anr)
							'(Lsyl ws_seqSet (Lsyl anr anr)) `(La1i ,(pS (set-of 'u2) Z)))
						(mpbid (Lsyl bwd_meetsC (Lsyl bwd_calledBy anr)) (Lsyl (Lsyl (!! bwd_calledMeets m g e w k i r l n c)
							(iand ,(pth 'anl 'anl 'anr) (iand ,(pth 'anl 'anr 'anl) ,(pth 'anl 'anr 'anr 'anr)))) anl)))))))
		(theorem F bwd_stateC ((M G J K class)) "J = K -> yb_state M G J = yb_state M G K" (proof (by congr)))
		(theorem F bwd_exitC ((A B class)) "A = B -> linux_amd64_exit A = linux_amd64_exit B" (proof (by congr)))
		(theorem F bwd_nameC ((G A B T W class)) "A = B -> (yb_at G A T W <-> yb_at G B T W)" (proof (by congr)))
		(theorem F bwd_bottomOf ((Z class) (b m g e w set))
			(string-append #"(sx_isNat Z /\ (b = yb_state m g (sxd_term (sx_bExit Z)) /\ yb_at g (natv Z) (yb_bv u40) w)) /\ e = natv Z -> " bottom)
			`(iand (mEqTrd ,(pth 'anl 'anr 'anl) (Lsyl bwd_stateC (mEqTrd (Lsyl sxd_termExit ,(pth 'anl 'anl)) (opsSym (Lsyl bwd_exitC anr)))))
				(mpbird (Lsyl bwd_nameC anr) ,(pth 'anl 'anr 'anr))))
		(define (then ins) `(ax_mp sx_isWCode_wEnd (ax_mp ,ins sx_isWCode_wThen)))
		(define call-typed (then `(ax_mp ,(sxb-isnat 2) sx_isWIns_wCall)))
		(define hang-typed (then `(ax_mp ,(sxb-isnat 4) sx_isWIns_wTail)))
		(define many `(La1i (ax_mp tru ,(sxb-natv 126))))
		(define num "(sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z)))))))")
		(theorem F bwd_manyBits () (string-append "yb_bits u40 (natv " num ")")
			`(ax_mp tru (mpbird (Lsyl xBits (iand ,same ,(sxb-natv 126))) (La1i (ax_mp ,(hi-bits 126) (!! bwd_bitsWord d))))))
		(define exit-does (string-append #"((bwv_small M F /\ sx_isNat Z) /\ (b = yb_state m g (sxd_term (sx_bExit Z)) /\ yb_at g (natv Z) (yb_bv u40) w)) /\ "
				#"((bytes_seq k (w32_len k) /\ bwd_locals l g) /\ bwd_labels r) -> bwd_does M F (abp_simTo (bwd_rel P F) b) k (bw_body (sx_bExit Z)) mz l r"))
		(theorem F bwd_exitDoesS ((M P F Z class) (b l r set) (bound m g w k e i n c a x q set)) exit-does
			(lets ((of (λ (d . steps) `(Lsyl ,(apply pth steps) ,(up d)))) (is-nat (λ (d) (of d 'anl 'anl 'anr)))
					(place (λ (d) `(Lsyl bwd_localAt (iand (iand ,(of d 'anr 'anl 'anr) (iand (Lsyl ws_natSet (Lsyl natvNat ,(is-nat d))) (iand (La1i (xSetP ,Z (xSetN bwd_nat40))) ,any))) ,(of d 'anl 'anr 'anr)))))
					(bits (λ (d) (pth (place d) 'anl 'anr)))
					(bottom `(Lsyl bwd_bottomOf (iand (iand ,(is-nat 2) ,(of 2 'anl 'anr)) ,(pth 'anl 'anr))))
					(labels (of 2 'anr 'anr)) (vec `(Lsyl bwd_labelsAre ,labels))
					(push (λ (v p) `(Lsyl bwd_pushVec (iand ,v (iand ,wide ,p))))) (one (λ (d) (push nil (bits d))))
					(arm (λ (flag bool where code) `(Lsyl bwd_doesNum (iand (La1i (iani sx_isWIns_wLtu bwv_iwLtu)) (iand
						(iand ,(push (one 2) '(La1i bwd_manyBits)) (Lsyl bwd_numLtu (iand (Lsyl bwd_operands (iand ,(bits 2) (La1i bwd_manyBits))) ,bool)))
						(iand (iand ,nil (Lsyl bwd_popTwo (iand ,nil ,(bits 2)))) (Lsyl bwd_doesFork (iand
							(iand (iand (sylc bw_lowTy ,(is-nat 2) (La1i ,call-typed)) (La1i ,hang-typed)) (La1i ,flag)) (iand (La1i ,where) ,code)))))))))
					(few `(iand ,(pth (bits 2) 'anr 'anl) (mpbid (Lsyl ordLtCongR ,many) anr))))
				`(mpbird (Lsyl bwd_doesC (Lsyl (sylc bwd_codeExit sx_isBTermSized sx_indSet) (Lsyl sx_isBTerm_bExit ,(pth 'anl 'anl 'anr)))) (!! opsUse e (La1i sxd_natvSet) (Lsyl bwd_doesGet (iand (iand ,(is-nat 1) ,(place 1)) (iand ,nil
					(Lsyl bwd_doesConst (iand (La1i (iani ,(sxb-isnat 126) bwd_manyBits)) (iand ,(one 1) (casesda
						,(arm (hi-bits 1) '(orld (iand anr (La1i mEqId))) `(iani (absurd ,(tag-ne 'u1 'mz)) (ax_mp mEqId ax_1))
							`(Lsyl bwd_lowIs (iand (iand ,(is-nat 2) ,(place 2)) (iand (Lsyl bwd_fewBits ,few) (Lsyl (!! bwd_exitCallDoes m g e w k i q x n c)
								(iand (iand (iand ,(of 2 'anl 'anl 'anl) ,bottom) (iand ,(of 2 'anr 'anl 'anl) ,few)) (iand ,any (Lsyl bwd_labelsVec (iand (La1i ,Z) ,vec)))))))))
						,(arm 'bwd_zero32 '(orrd (iand anr (La1i mEqId))) '(iani (ax_mp mEqId ax_1) (ax_mp mEqId absurdr))
							`(Lsyl (!! bwd_hangDoes m g e w k i q x n a) (iand (iand ,bottom ,any) (Lsyl bwd_labelsMore (iand (iand ,labels ,vec)
								(La1i ,(pS Z (pS Z Z) Z Z Z))))))))))))))))))
		(theorem F pub bwd_exitDoes ((M P F Z class) (b l r set) (bound m g w k set)) exit-does
			(with-dummies (e i n c a x q) 'bwd_exitDoesS))
	))
