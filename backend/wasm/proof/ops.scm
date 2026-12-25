# All ops that call nothing, in 1 theorem each about their values and about their code
(define-library (backend wasm proof ops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (backend object proof tac) at up pth named same)
		(only (backend object proof eval) equation)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof tac) by-op)
		(only (backend amd64-baseline proof silent) call inversion)
		(prefix (only (backend wasm proof memops) F) backend/wasm/proof/memops:)
		(prefix (only (backend wasm proof wideops) F) backend/wasm/proof/wideops:)
		(prefix (only (backend amd64-baseline proof dos) F) backend/amd64-baseline/proof/dos:)
		(prefix (only (backend amd64-baseline proof oplets) F) backend/amd64-baseline/proof/oplets:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/ops"))
		(import-unit F backend/wasm/proof/memops:F)
		(import-unit F backend/wasm/proof/wideops:F)
		(import-unit F backend/amd64-baseline/proof/dos:F)
		(import-unit F backend/amd64-baseline/proof/oplets:F)

		(define (s . xs) (string-concatenate xs))
		(define (cat . xs) (string->symbol (string-concatenate xs)))
		(define (old p) `(Lsyl ,p anl))
		(define any '(La1i xSetS))
		(define (elims names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		# the op is a system call, or at STEP it has no value, or it has REST
		(define (split name types step rest)
			(let ((h (call name)))
				(cond (h `(La1i (orl (orl ,h))))
					((member name '("Store" "Forget")) `(orld (orrd ,(pth (inversion name types step) 'anl 'anl))))
					(else `(orrd ,rest)))))

		# -- The values

		(def F bwd_word ((V class) (dummy t w set)) wff #"E. t E. w (V = pr t w /\ yb_bits u40 w)")
		(theorem F bwd_wordI ((V T S class)) #"(V = pr T S /\ (ws_isSet T /\ ws_isSet S)) /\ yb_bits u40 S -> bwd_word V"
			(named `(!! opsUse t ,(pth 'anl 'anr 'anl) (!! opsUse w ,(old (pth 'anl 'anr 'anr)) (Lsyl (!! iex t) (Lsyl (!! iex w)
				(iand (mEqTrd ,(old (old '(Lsyl anl anl))) (sylc xPairEq (opsSym (Lsyl anr anl)) (opsSym anr))) (mpbird (Lsyl xBits (iand ,same anr)) ,(old (old 'anr))))))))))
		(def F bwd_opIn ((Q O Z D L H class)) wff #"(bwd_locals L H /\ ab_fits_op O Z D = sx_True) /\ (sx_isNat Z /\ paLT (natv Z) u1000000)")
		(theorem F bwd_addrLow ((I Z class)) #"((pNat I /\ pNat Z) /\ paLT I Z) /\ paLT Z u1000000 -> paLT (pAdd wb_3 I) u10000000000000000" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bwd_addrBits ((Q I Z D L H class)) #"sx_isNat I /\ bwd_opIn Q (sx_bAddr I) Z D L H -> yb_bits u40 (pAdd wb_3 (natv I))"
			(lets ((nZ (pth 'anr 'anr 'anl)) (nI '(Lsyl natvNat anl)))
				(named `(Lsyl bwd_wordBits (iand (sylc pAddNat (La1i ,(lia-nat 3)) ,nI) (Lsyl bwd_addrLow (iand (iand (iand ,nI (Lsyl natvNat ,nZ))
					(mpbid (sylc sxa_ltV anl ,nZ) (mEqTrd (opsSym (La1i abs_fopAddr)) ,(pth 'anr 'anl 'anr)))) ,(pth 'anr 'anr 'anr))))))))
		(define gives #"(N = M /\ E = mz) /\ bwd_word V")
		(define (gives-all o) (s "bwd_opIn Q " o #" Z D L H /\ yb_op P (bwd_words Q) (sxd_op " o #") H M V N E -> (abl_isCall " o #" \/ V = mz) \/ (" gives ")"))
		(def F local bwd_givesAs ((O P Q Z D L H M V N E class)) wff (gives-all "O"))
		(theorem F bwd_opGivesIs ((O P Q Z D L H M V N E class)) (s "bwd_givesAs O P Q Z D L H M V N E <-> (" (gives-all "O") ")") 'biid)
		(theorem F bwd_opGivesCg ((P Q Z D L H M V N E X Y class)) "X = Y -> (bwd_givesAs X P Q Z D L H M V N E <-> bwd_givesAs Y P Q Z D L H M V N E)" (proof (by congr)))
		(define zero-set '(xSetN pZeroNat))
		(define bv-set `(La1i (xSetP ,zero-set xSetS)))
		(define natv-type `(La1i (xSetP ,zero-set sxd_natvSet)))
		(define (code-type p) `(La1i (xSetP (xSetN ,(lia-nat 1)) ,p)))
		(define (bv-type p) `(La1i (xSetP ,zero-set (xSetN ,p))))
		# the word is what the value V = <T, S> says, by the names EXS behind the op's inversion
		(define (word-of name types)
			(lets ((has (λ (exs is type set bits) (elims exs `(exp (Lsyl bwd_wordI (iand (iand ,is (iand ,type ,set)) ,bits))))))
					(ranged (λ (p) `(Lsyl (!! bwd_bitsWord c) ,p))) (first (ranged (pth 'anr 'anr 'anl 'anl))) (head '(Lsyl anl anr)) (last '(Lsyl anr anr))
					(local (λ (n type at) (pth `(Lsyl bwd_localAt (iand (iand ,(old (pth 'anr 'anl 'anl 'anl)) (iand (Lsyl ws_natSet (Lsyl natvNat ,(old n))) (iand ,type ,any))) ,at)) 'anl 'anr))))
				(cond
					((equal? name "Const") `(exp (Lsyl bwd_wordI (iand (iand ,last (iand ,natv-type (La1i sxd_natvSet))) ,(ranged head)))))
					((equal? name "Addr") (has '(d e t) last (code-type 'xSetS) any
						`(mpbird (Lsyl xBits (iand ,same (Lsyl bwd_wordIs (iand (Lsyl ws_natSet (Lsyl natvNat ,(old types))) ,(pth 'anr 'anl 'anr))))) ,(old `(Lsyl bwd_addrBits (iand ,types (Lsyl anl anr)))))))
					((member name '("Eq" "Ltu")) (has '(d e t u) head (bv-type (lia-nat 1)) any (ranged `(Lsyl bwd_boolBits ,(pth 'anr 'anr 'anr)))))
					((equal? name "Lts") (has '(d e t u) head (bv-type (lia-nat 1)) any (ranged `(Lsyl bwd_boolBits ,(pth 'anr 'anr 'anr 'anr)))))
					((equal? name "Zext") (has '(d e) head natv-type any first))
					((member name '("Trunc" "Sext")) (has '(d e t) head natv-type any first))
					((member name '("Shl" "Lshr" "Ashr")) (has '(d e t) head bv-set any first))
					((equal? name "Word") (has '(d e) last (bv-type 'bwd_nat40) any (local types (code-type 'xSetS) head)))
					((equal? name "Code") (has '(d) (pth 'anr 'anr 'anr) (code-type 'bwd_typesSet) any (local `(Lsyl anr ,types) (bv-type 'bwd_nat40) head)))
					((equal? name "Load") (has '(d e) last `(Lsyl (!! abpD_prSetS t u c) (iand (La1i ,zero-set) (Lsyl abpD_natSet (sylc pMulNat (La1i ,(lia-nat 8)) (Lsyl natvNat (Lsyl anr ,(old types)))))))
						any (ranged (pth 'anr 'anl 'anr 'anr 'anl))))
					(else (has '(d e t u) head bv-set any first)))))
		(theorem F pub bwd_opGives ((O P Q Z D L H M V N E class)) (s "sx_isBOp O -> " (gives-all "O"))
			(by-op 'bwd_opGivesCg 'bwd_opGivesIs (λ (name types) (split name types (pth 'anr 'anr)
				(if (member name '("Store" "Forget" "Read" "Write" "Mmap")) #f
					(let ((inv (inversion name types (pth 'anr 'anr)))) `(iand (Lsyl anl ,inv) (Lmpd (Lsyl anr ,inv) ,(word-of name types)))))))
				(pth 'anr 'anl 'anl 'anr)))

		# -- The code of an op with a value

		(define (does-with o code)
			(s "(bwd_mem B G /\\ bwd_opIn Q " o #" Z D L H) /\ (bwd_opHere L A D H " o #" Z /\ (yb_op P (bwd_words Q) (sxd_op " o #") H G p q r /\ bwd_next M F X B K L R A p)) -> "
				"(abl_isCall " o #" \/ p = mz) \/ bwd_does M F X B " code " mz L R"))
		(define (does-all o) (does-with o (s "(bw_op A " o " K)")))
		(def F local bwd_doesAs ((O M F X B K L R A D H Z P Q G class) (p q r set)) wff (does-all "O"))
		(theorem F bwd_opDoesIs ((O M F X B K L R A D H Z P Q G class) (p q r set)) (s "bwd_doesAs O M F X B K L R A D H Z P Q G p q r <-> (" (does-all "O") ")") 'biid)
		# with the code apart, as `congr` is slow in the body of `bw_op`
		(theorem F bwd_doesTo ((M F X B K L R A D H Z P Q G I J C E class) (p q r set)) (s #"I = J /\ C = E -> ((" (does-with "I" "C") ") <-> (" (does-with "J" "E") "))") (proof (by congr)))
		(theorem F bwd_opDoesCg ((M F X B K L R A D H Z P Q G I J class) (p q r set)) "I = J -> (bwd_doesAs I M F X B K L R A D H Z P Q G p q r <-> bwd_doesAs J M F X B K L R A D H Z P Q G p q r)"
			`(bitrd (La1i bwd_opDoesIs) (bitrd (Lsyl bwd_doesTo (iand Lid (sxn_syl3 bw_opEq ,same Lid ,same))) (La1i (bicom bwd_opDoesIs)))))
		(define (at-op v n e)
			(s #"bwd_opHere L A D H O Z /\ (yb_op P W (sxd_op O) H G " v " " n " " e #" /\ bwd_next M F X B K L R A " v ") -> bwd_does M F X B (bw_op A O K) mz L R"))
		(theorem F bwd_opOkC ((M F X B K L R A D H O Z P W G I J N T E U class)) (s #"I = J /\ (N = T /\ E = U) -> ((" (at-op "I" "N" "E") ") <-> (" (at-op "J" "T" "U") "))") (proof (by congr)))
		(theorem F bwd_opOkOf ((M F X B K L R A D H O Z P W G class) (bound v n e set)) (s "bwd_opOk M F X B K L R A D H O Z P W G -> " (at-op "v" "n" "e"))
			(named '(Lsyl (!! eal e) (Lsyl (!! eal n) (!! eal v)))))
		(theorem F bwd_opOkAt ((M F X B K L R A D H O Z P W G class) (v n e set)) (s "bwd_opOk M F X B K L R A D H O Z P W G -> " (at-op "v" "n" "e"))
			(named `(!! opsUse v1 (La1i xSetS) (!! opsUse n1 (La1i xSetS) (!! opsUse e1 (La1i xSetS)
				(mpbid (Lsyl bwd_opOkC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl (!! bwd_opOkOf v1 n1 e1) ,(up 3))))))))
		(theorem F pub bwd_opDoes ((O M F X B K L R A D H Z P Q G class) (p q r set)) (s "sx_isBOp O -> " (does-all "O"))
			(named (by-op 'bwd_opDoesCg 'bwd_opDoesIs (λ (name types) (split name types (pth 'anr 'anr 'anr 'anl)
				`(Lmpd ,(pth 'anr 'anr) (Lsyl bwd_opOkAt (Lsyl ,(if (equal? name "Load") '(!! bwd_opLoad v1 n1 e1) (cat "bwd_op" name)) ,(cond
					((equal? name "Addr") `(iand ,types (Lsyl bwd_addrBits (iand ,types ,(pth 'anr 'anl 'anr)))))
					((equal? name "Code") `(Lsyl anr ,types))
					((equal? name "Load") `(iand ,(pth 'anr 'anl 'anl) ,types))
					(else types)))))))
				(pth 'anr 'anl 'anr 'anl 'anr))))

		# -- An op without a value

		(define (fine-goal o) (s "E. n (yb_op P W (sxd_op " o #") H m mz n mz /\ abl_fine " o " m n)"))
		(define (fine-all o)
			(s #"bwd_locals L H /\ (((sx_isList sxt_Bind D /\ abl_widths D H) /\ ab_fits_op " o #" Z D = sx_True) /\ yb_op P W (sxd_op " o ") H m mz o E) -> " (fine-goal o)))
		(def F local bwd_fineAs ((O P W L Z D H E class) (m o set) (dummy n set)) wff (fine-all "O"))
		(theorem F bwd_opFineIs ((O P W L Z D H E class) (m o set) (bound n set)) (s "bwd_fineAs O P W L Z D H E m o <-> (" (fine-all "O") ")") 'biid)
		(theorem F bwd_opFineCg ((P W L Z D H E X Y class) (m o set)) "X = Y -> (bwd_fineAs X P W L Z D H E m o <-> bwd_fineAs Y P W L Z D H E m o)" (proof (by congr)))
		(theorem F pub bwd_opFine ((O P W L Z D H E class) (m o set) (bound n set)) (s "sx_isBOp O -> " (fine-all "O"))
			(lets ((op (pth 'anr 'anr 'anr)) (none (λ (type p) `(sylc absurd (La1i (xPairNe ,type)) (opsSym ,p)))) (bv64 `(xSetP ,zero-set (xSetN bwd_nat40)))
					(numbers (λ (n types) (let ((num (λ path `(Lsyl natvNat ,(apply pth (cons types path)))))) (if (= n 1) (num) `(iand (iand ,(num 'anl) ,(num 'anr 'anl)) ,(num 'anr 'anr))))))
					(io (λ (name types) `(Lsyl (!! ,(cat "abl_inv" name) d e t u) (iand ,(numbers 3 types) (mpbid (Lsyl abl_opOf (La1i ,(cat "sxd_op" name))) ,op)))))
					(no-io (λ (exs p) `(Lmpd ,p ,(elims exs `(exp ,(none bv64 '(Lsyl anr anr))))))))
				(named (by-op 'bwd_opFineCg '(!! bwd_opFineIs n) (λ (name types)
					(cond
						((equal? name "Read") (no-io '(d e t u) (io name types)))
						((equal? name "Write") (no-io '(d e t u) `(Lsyl anr ,(io name types))))
						((equal? name "Mmap") (no-io '(d e) `(Lsyl anr (Lsyl (!! abl_invMmap d e) (iand ,(numbers 1 types) (mpbid (Lsyl abl_opOf (La1i sxd_opMmap)) ,op))))))
						((equal? name "Store") `(!! xPut n xSetS (iand
							(mpbird (Lsyl abl_opTo (iand ,same (iand anr (opsSym (Lsyl ,(pth (inversion name types op) 'anl 'anr) anl))))) (Lsyl ,op anl)) (La1i (orl sx_headNode)))))
						((equal? name "Forget")
							`(Lmpd (Lsyl anr ,(inversion name types op)) ,(elims '(d e) `(exp
								(Lmpd (Lsyl (!! abl_forgetSame n w j b i x l xSetS) (iand
										,(pth `(Lsyl bwd_localAt (iand (iand ,(old (pth 'anr 'anl)) (iand (Lsyl ws_natSet (Lsyl natvNat (Lsyl anl ,(old types)))) (iand ,(bv-type 'bwd_nat40) ,any))) (Lsyl anl anr))) 'anl 'anr 'anr 'anl)
										(Lsyl anl (Lsyl (bi1i (!! abl_forgetIs t)) ,(pth 'anr 'anr 'anr)))))
									(!! eximd n (exp (iand
										(mpbird (Lsyl abl_opOf (La1i sxd_opForget)) (Lsyl (!! abl_opForgets p q) (iand ,(pth 'anl 'anr 'anl) (iand ,(pth 'anl 'anr 'anr 'anl) ,(pth 'anr 'anl)))))
										(orrd (iand (La1i sx_headNode) ,(pth 'anr 'anr)))))))))))
						(else `(sylc absurd (La1i (!! abl_namedNot t u)) (Lsyl ,(cat "abl_named" name) (iand ,types ,(pth 'anr 'anr)))))))
					(pth 'anr 'anr 'anl 'anr)))))

		(generate F (λ (env mutation)
			(list (equation env '(bwd_codeForget (A K Y C) () (bw_op A (sx_bForget Y C) K))))))
		(define (runs-with o code)
			(s "(bwd_mem B m /\\ (bwd_locals L H /\\ ab_fits_op " o #" Z D = sx_True)) /\ (yb_op P W (sxd_op " o #") H m mz n mz /\ abl_fine " o #" m n) -> "
				"bwd_follows M F X B " code " K L R n"))
		(define (runs-all o) (runs-with o (s "(bw_op A " o " K)")))
		(def F local bwd_runsAs ((O M F X B K L R A D H Z P W class) (m n set)) wff (runs-all "O"))
		(theorem F bwd_opRunsIs ((O M F X B K L R A D H Z P W class) (m n set)) (s "bwd_runsAs O M F X B K L R A D H Z P W m n <-> (" (runs-all "O") ")") 'biid)
		(theorem F bwd_runsTo ((M F X B K L R D H Z P W I J C E class) (m n set)) (s #"I = J /\ C = E -> ((" (runs-with "I" "C") ") <-> (" (runs-with "J" "E") "))") (proof (by congr)))
		(theorem F bwd_opRunsCg ((M F X B K L R A D H Z P W I J class) (m n set)) "I = J -> (bwd_runsAs I M F X B K L R A D H Z P W m n <-> bwd_runsAs J M F X B K L R A D H Z P W m n)"
			`(bitrd (La1i bwd_opRunsIs) (bitrd (Lsyl bwd_runsTo (iand Lid (sxn_syl3 bw_opEq ,same Lid ,same))) (La1i (bicom bwd_opRunsIs)))))
		(theorem F pub bwd_opRuns ((O M F X B K L R A D H Z P W class) (m n set)) (s "sx_isBOp O -> " (runs-all "O"))
			(lets ((fine `(Lsyl (bi1i abl_fineIs) ,(pth 'anr 'anr 'anr)))
					(not (λ (name con p) `(sylc absurd (mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne (string->symbol (string-append "b" name)) con))) ,p))))
				(named (by-op 'bwd_opRunsCg 'bwd_opRunsIs (λ (name types)
					(cond
						((equal? name "Store") `(Lsyl bwd_opStore (iand (iand ,(pth 'anr 'anl 'anl) ,types) (iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr 'anl)))))
						((equal? name "Forget") `(Lmpd ,fine (eord (exp ,(not name 'bStore 'anr)) (exp (mpbird (Lsyl bwd_followsC (La1i bwd_codeForget))
							(Lsyl (!! bwd_followsI q) (iand (Lsyl (!! bwd_memLess i o) (iand ,(old (pth 'anr 'anl 'anl)) (Lsyl anr anr))) (!! iald q (La1i Lid)))))))))
						(else `(Lmpd ,fine (eord (exp ,(not name 'bStore 'anr)) (exp ,(not name 'bForget '(Lsyl anl anr))))))))))))
	))
