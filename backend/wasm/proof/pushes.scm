# The names of a list come onto the operands, the last on top
(define-library (backend wasm proof pushes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic word lia)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) up at pth named)
		(only (backend object proof eval) equation)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend amd64-baseline proof tac) by-list ih)
		(backend wasm proof tac)
		(prefix (only (backend amd64-baseline proof natlists) F) backend/amd64-baseline/proof/natlists:)
		(prefix (only (backend wasm proof starts) F) backend/wasm/proof/starts:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/pushes"))
		(import-unit F backend/amd64-baseline/proof/natlists:F)
		(import-unit F backend/wasm/proof/starts:F)
		(define (s . l) (apply string-append l))
		(define wide '(La1i (orr mEqId)))

		# -- What is at a position from the bottom of the operands

		(theorem F bwd_revHas ((V Z I J class))
			(s #"((w32_vec V /\ (pNat I /\ pNat J)) /\ pAdd (ms I) J = w32_len V) /\ w32_hasAt V J Z -> w32_hasAt (w32_rev V) I Z")
			(let ((nat-i (pth 'anl 'anl 'anl 'anr 'anl)) (nat-j (pth 'anl 'anl 'anl 'anr 'anr)) (at-j (pth 'anl 'anr 'anl 'anl)))
				(named (ex '(j z) `(!! opsUse i (Lsyl ws_natSet ,(pth 'anl 'anl 'anr 'anl)) (mpbid (Lsyl congr_w32_hasAt ,(eqs same 'anr (pth 'anl 'anr 'anl 'anr)))
					(Lsyl bwv_hasOf (mpbird (sxn_syl3 seq_revIndex (Lsyl bwv_finOf (mpbird (Lsyl abj_natCg anr) ,nat-i)) (Lsyl bwv_finOf (mpbird (Lsyl abj_natCg ,at-j) ,nat-j))
							(mEqTrd (sylc pAddEq (Lsyl Tsuceq anr) ,at-j) ,(pth 'anl 'anl 'anr)))
						,(pth 'anl 'anr 'anr)))))))))
		(theorem F bwd_revBack ((V Z I class) (bound j set))
			#"w32_vec V /\ w32_hasAt (w32_rev V) I Z -> E. j (((w32_vec V /\ (pNat I /\ pNat j)) /\ pAdd (ms I) j = w32_len V) /\ w32_hasAt V j Z)"
			(let ((is-i (pth 'anl 'anr 'anl 'anl)) (is-z (pth 'anl 'anr 'anl 'anr)))
				(named (ex '(i z) `(Lmpd (Lsyl anr (Lsyl (bi1i seq_revAt) ,rest)) (!! eximd j (exp (iand
					(iand (iand ,(pth 'anl 'anl) (iand (mpbid (Lsyl abj_natCg ,is-i) (Lsyl (word_belowNat Lid) (Lsyl anl (Lsyl (bi1i (!! seq_revAt j))(Lsyl ,rest anl))))) (Lsyl indNatCv ,(pth 'anr 'anl 'anl))))
						(mEqTrd (sylc pAddEq (Lsyl Tsuceq (opsSym ,is-i)) ,same) ,(pth 'anr 'anl 'anr)))
					(mpbid (Lsyl congr_w32_hasAt ,(eqs same same is-z)) (Lsyl bwv_hasOf ,rest))))))))))
		(theorem F bwd_lenMore ((V C class)) #"w32_vec V /\ xSet C -> w32_len (seq_cons C V) = ms (w32_len V)" '(Lsyl w32ex_lenOf (sylc ws_consSeq (Lsyl ws_univ anr) anl)))
		(theorem F bwd_sumMore ((I J class)) #"pNat I /\ pNat J -> pAdd I (ms J) = ms (pAdd I J)" (proof (by lia)))
		(theorem F bwd_revMore ((V C I Z class) (bound j set)) #"(w32_vec V /\ xSet C) /\ w32_hasAt (w32_rev V) I Z -> w32_hasAt (w32_rev (seq_cons C V)) I Z"
			(lets ((nats (pth 'anr 'anl 'anl 'anr)) (new (pth 'anl 'anl)))
				`(Lmpd (Lsyl (!! bwd_revBack j) (iand ,(pth 'anl 'anl) anr)) (!! opsElim j (exp (Lsyl bwd_revHas (iand
					(iand (iand (Lsyl bwv_consVec (iand (Lsyl anr ,new) (Lsyl anl ,new))) (iand (Lsyl anl ,nats) (Lsyl pSuccNat (Lsyl anr ,nats))))
						,(tr `(Lsyl bwd_sumMore (iand (Lsyl pSuccNat (Lsyl anl ,nats)) (Lsyl anr ,nats))) `(Lsyl Tsuceq ,(pth 'anr 'anl 'anr)) (sym `(Lsyl bwd_lenMore ,new))))
					(Lsyl bwv_hasNext (iand (iand (Lsyl anr ,new) (Lsyl anl ,new)) ,rest)))))))))
		(theorem F bwd_revNew ((V C class)) #"w32_vec V /\ xSet C -> w32_hasAt (w32_rev (seq_cons C V)) (w32_len V) C"
			(let ((len '(Lsyl seq_nat anl)))
				`(Lsyl bwd_revHas (iand
					(iand (iand (Lsyl bwv_consVec (iand anr anl)) (iand ,len (La1i pZeroNat))) ,(tr `(Lsyl pAdd0 (Lsyl pSuccNat ,len)) (sym 'bwd_lenMore)))
					(Lsyl bwv_hasHead (iand anr anl))))))

		# -- `W` is `V` with the values of the names `X` on top

		(define (reps v) (s "(seq_rep u40 (w32_len " v "))"))
		(define keeps #"(w32_hasAt (w32_rev V) i v -> w32_hasAt (w32_rev W) i v)")
		(define values (λ (j y) (s "(pr " j " " y " e. sxd_nats X -> E. w (w32_hasAt L " y #" w /\ w32_hasAt (w32_rev W) (pAdd (w32_len V) " j ") w))")))
		(def F bwd_pushed ((L V X W class) (dummy i v j y w set)) wff
			(s "(w32_typed W " (reps "W") #" /\ w32_len W = pAdd (w32_len V) (natv (list_len X))) /\ (A. i A. v " keeps #" /\ A. j A. y " (values "j" "y") ")"))
		(theorem F bwd_pushedKeeps ((L V X W I Z class) (bound i v set))
			#"bwd_pushed L V X W /\ (xSet I /\ xSet Z) -> w32_hasAt (w32_rev V) I Z -> w32_hasAt (w32_rev W) I Z"
			(let ((eq `(Lsyl congr_w32_hasAt ,(eqs same (at 2 1) (at 2 2)))))
				(named `(!! opsUse i ,(pth 'anr 'anl) (!! opsUse v (Lsyl ,(pth 'anr 'anr) anl) (mpbid (imeqd ,eq ,eq)
					(Lsyl (Lsyl (!! eal v) (!! eal i)) (Lsyl ,(pth 'anl 'anr 'anl) ,(up 2)))))))))
		(theorem F bwd_valuesC ((L V X W J K Y Z class) (bound w set)) (s #"J = K /\ Y = Z -> (" (values "J" "Y") " <-> " (values "K" "Z") ")") (proof (by congr)))
		(theorem F bwd_pushedValue ((L V X W J Y class) (bound j y w set)) (s #"bwd_pushed L V X W /\ (xSet J /\ xSet Y) -> " (values "J" "Y"))
			(named `(!! opsUse j ,(pth 'anr 'anl) (!! opsUse y (Lsyl ,(pth 'anr 'anr) anl) (mpbid (Lsyl (!! bwd_valuesC w) (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl (Lsyl (!! eal y) (!! eal j)) (Lsyl ,(pth 'anl 'anr 'anr) ,(up 2))))))))
		(theorem F bwd_pushedNil ((L V class)) (s "w32_typed V " (reps "V") " -> bwd_pushed L V sx_Nil V")
			(named `(iand (iand Lid ,(sym (tr '(sylc pAddEq (La1i mEqId) (La1i bwv_lenNil)) '(Lsyl pAdd0 (Lsyl seq_nat bwd_typedVec)))))
				(La1i (iani (!! ax_gen i (!! ax_gen v Lid)) (!! ax_gen j (!! ax_gen y (Lsyl xNone (iand (La1i sxd_natsNil) Lid)))))))))
		(define more "(seq_cons (w32_val u40 Y) V)")
		(define pushed-first (s "((w32_typed V " (reps "V") #" /\ (sx_isNat X /\ sx_isList sxt_Nat R)) /\ (yb_bits u40 Y /\ w32_hasAt L (natv X) (w32_val u40 Y))) /\ bwd_pushed L " more " R W"))
		(define vec `(Lsyl bwd_typedVec ,(pth 'anl 'anl 'anl)))
		(define val-set `(Lsyl bwd_valSet ,(pth 'anl 'anr 'anl)))
		(define lens `(iand (Lsyl seq_nat ,vec) (Lsyl anl (Lsyl abl_lenNext ,(pth 'anl 'anl 'anr)))))
		(define new-len `(Lsyl bwd_lenMore (iand ,vec ,val-set)))
		(theorem F bwd_swapSum ((A N class)) #"pNat A /\ pNat N -> pAdd (ms A) N = pAdd A (ms N)" (proof (by lia)))
		(theorem F bwd_nextSum ((A B N class)) #"(pNat A /\ pNat N) /\ B = ms A -> pAdd B N = pAdd A (ms N)"
			(tr '(sylc pAddEq anr (La1i mEqId)) '(Lsyl bwd_swapSum anl)))
		(theorem F bwd_pushedLen ((L V X R W Y class)) (s pushed-first " -> w32_len W = pAdd (w32_len V) (natv (list_len (sx_Cons X R)))")
			(named (tr (pth 'anr 'anl 'anr) `(Lsyl bwd_nextSum (iand ,lens ,new-len)) `(sylc pAddEq (La1i mEqId) ,(sym `(Lsyl anr (Lsyl abl_lenNext ,(pth 'anl 'anl 'anr))))))))
		(define (has j) (s "(w32_hasAt L y w /\\ w32_hasAt (w32_rev W) " j " w)"))
		(theorem F bwd_hasC ((L W I J class) (y w set)) (s "I = J -> (" (has "I") " <-> " (has "J") ")") (proof (by congr)))
		(theorem F bwd_hasBothC ((L W I J A B C D class)) #"((A = B /\ C = D) /\ I = J) -> (w32_hasAt L A C /\ w32_hasAt (w32_rev W) I C <-> w32_hasAt L B D /\ w32_hasAt (w32_rev W) J D)" (proof (by congr)))
		(theorem F bwd_pushedTop ((L V X R W Y class) (j y set) (bound w set))
			(s "(" pushed-first #") /\ (j = mz /\ y = natv X) -> E. w " (has "(pAdd (w32_len V) j)"))
			(let ((g (up 2)))
				(named `(!! bwv_put w (Lsyl ,val-set anl) (mpbird (Lsyl bwd_hasBothC (iand (iand ,(pth 'anl 'anr 'anr) anr)
						,(tr `(sylc pAddEq (La1i mEqId) ,(pth 'anl 'anr 'anl)) `(Lsyl pAdd0 (Lsyl seq_nat (Lsyl ,vec ,g))))))
					(Lsyl (iand ,(pth 'anl 'anr 'anr) (Lmpd (Lsyl bwd_revNew (iand ,vec ,val-set)) (Lsyl bwd_pushedKeeps (iand anr (iand (Lsyl ws_natSet (Lsyl seq_nat ,vec)) ,val-set))))) ,g))))))
		(theorem F bwd_pushedNext ((L V X R W Y class) (j y i set) (bound w set))
			(s "(" pushed-first #") /\ (j = ms i /\ pr i y e. sxd_nats R) -> E. w " (has "(pAdd (w32_len V) j)"))
			(let ((nat-i `(Lsyl ,(pth 'anl 'anl) (Lsyl (!! abl_natsAt z) (iand ,(pth 'anl 'anl 'anl 'anr 'anr) (iand (La1i xSetS) ,rest))))))
				(named `(Lmpd (Lmpd ,rest (Lsyl (!! bwd_pushedValue j2 y2 w) (iand ,(pth 'anl 'anr) (La1i (iani xSetS xSetS))))) (!! eximd w (exp (mpbid
					(Lsyl bwd_hasC (Lsyl ,(tr `(Lsyl bwd_nextSum (iand (iand (Lsyl seq_nat (Lsyl ,vec anl)) ,nat-i) (Lsyl ,new-len anl))) `(sylc pAddEq (La1i mEqId) (opsSym ,first))) anl)) anr)))))))
		(theorem F bwd_pushedCons ((L V X R W Y class)) (s pushed-first " -> bwd_pushed L V (sx_Cons X R) W")
			(let ((g (up 1)))
				(named `(iand (iand ,(pth 'anr 'anl 'anl) bwd_pushedLen) (iand
					(!! iald i (!! iald v (exp (Lmpd (Lsyl bwd_revMore (iand (Lsyl (iand ,vec ,val-set) anl) anr)) (Lsyl bwd_pushedKeeps (iand ,(pth 'anl 'anr) (La1i (iani xSetS xSetS))))))))
					(!! iald j (!! iald y (exp (Lmpd (Lsyl (!! abj_natsInv k) (iand (iand ,(pth 'anl 'anl 'anl 'anr) (La1i (iani xSetS xSetS))) anr)) (eord
						(exp (Lsyl (!! bwd_pushedTop w) (iand ,(up 2) anr)))
						(!! opsElim k (exp (Lsyl (!! bwd_pushedNext w) (iand ,(up 2) anr))))))))))))))
	))
