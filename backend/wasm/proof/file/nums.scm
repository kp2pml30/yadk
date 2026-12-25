# The numbers of module.scm are octets, and appending a list to one appends it to what is behind the number
(define-library (backend wasm proof file nums)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-bootstrap proof sx lits) lt)
		(only (backend object proof tac) same)
		(prefix (only (backend wasm proof file leb) F) backend/wasm/proof/file/leb:))
	(export F lit-el lit-cons)
	(begin
		(define F (unit "backend/wasm/proof/file/nums"))
		(import-unit F backend/wasm/proof/file/leb:F)
		(define (nn k) `(La1i ,(sxb-isnat k)))

		# -- Octets
		(define (lit-el k)`(sylc abs_byteI ,(nn k) (mpbird (Lsyl word_ltCongL ,(sxb-natv k)) (La1i ,(lt k 256)))))
		(define (lit-cons k r) `(sylc sx_isList_Cons ,(lit-el k) ,r))
		(theorem F bwo_lt128 ((L class)) #"pNat L /\ paLT L u80 -> paLT (pAdd u80 L) word_mod8" (proof (by lia :cert ((0 1)))))
		(theorem F bwo_lt16 ((L class)) #"paLT L (Tb0 (Tb0 (Tb0 (Tb0 u1)))) /\ pNat L -> paLT L word_mod8" (proof (by lia :cert ((0 1)))))
		(theorem F bwo_lt32 ((L class)) #"paLT L u20 /\ pNat L -> paLT L word_mod8" (proof (by lia :cert ((0 1)))))
		(theorem F bwo_i31 ((X class)) #"pNat X /\ paLT X u80000000 -> paLT X u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwo_7 ((X R class)) #"sx_isNat X /\ sx_isList abs_byte R -> sx_isList abs_byte (bw_7 X R)"
			(let ((low `(sylc nat_lowTy anl ,(nn 7))))
				`(sylc sx_isList_Cons (sylc abs_byteI (sylc nat_addTy ,(nn 128) ,low)
					(mpbird (Lsyl word_ltCongL (mEqTrd (sylc sxa_addV ,(nn 128) ,low) (sylc pAddEq ,(sxb-natv 128) ,same)))
						(Lsyl bwo_lt128 (iand (Lsyl natvNat ,low) (Lsyl abs_lowLt7 anl))))) anr)))
		(define (sh k) `(sylc nat_shrTy anl ,(nn k)))
		(theorem F bwo_28 ((X R class)) #"sx_isNat X /\ sx_isList abs_byte R -> sx_isList abs_byte (bw_28 X R)"
			`(Lsyl bwo_7 (iand anl (Lsyl bwo_7 (iand ,(sh 7) (Lsyl bwo_7 (iand ,(sh 14) (Lsyl bwo_7 (iand ,(sh 21) anr)))))))))
		(define (top k lt bound) `(sylc abs_byteI (Lsyl ,(sh k) anl) (Lsyl ,lt (iand (Lsyl (imp ,bound) anl) (Lsyl natvNat (Lsyl ,(sh k) anl))))))
		(define (sh2 k) `(sylc nat_shrTy (Lsyl anl anl) ,(nn k)))
		(define (last k lt bound) `(sylc sx_isList_Cons (sylc abs_byteI ,(sh2 k) (Lsyl ,lt (iand (Lsyl (imp ,bound) anl) (Lsyl natvNat ,(sh2 k))))) anr))
		(theorem F bwo_32 ((X R class)) #"(sx_isNat X /\ paLT (natv X) u100000000) /\ sx_isList abs_byte R -> sx_isList abs_byte (bw_32 X R)"
			`(Lsyl bwo_28 (iand (Lsyl anl anl) ,(last 28 'bwo_lt16 'bwn_top32))))
		(theorem F bwo_local ((X R class)) #"(sx_isNat X /\ paLT (natv X) u1000) /\ sx_isList abs_byte R -> sx_isList abs_byte (bw_local X R)"
			`(Lsyl bwo_7 (iand (Lsyl anl anl) ,(last 7 'bwo_lt32 'bwn_topLocal))))
		(theorem F bwo_ifEl ((P wff) (A B T class)) #"A e. T /\ B e. T -> ws_if P A B e. T"
			'(casesd (exp (sylc xElL (opsSym (Lsyl ws_ifT anr)) (Lsyl anl anl))) (exp (sylc xElL (opsSym (Lsyl ws_ifF anr)) (Lsyl anr anl)))))
		(theorem F bwo_64 ((X R class)) #"sx_isNat X /\ sx_isList abs_byte R -> sx_isList abs_byte (bw_64 X R)"
			`(Lsyl bwo_28 (iand anl (Lsyl bwo_28 (iand ,(sh 28) (Lsyl bwo_7 (iand (sylc nat_shrTy ,(sh 28) ,(nn 28))
				(sylc sx_isList_Cons (Lsyl bwo_ifEl (iand ,(lit-el 0) ,(lit-el 127))) anr))))))))

		# -- Appending
		(theorem F bwa_cons ((A B R class)) #"sx_isNat A /\ (sx_isList sxt_Nat B /\ ws_isSet R) -> list_append (sx_Cons A B) R = sx_Cons A (list_append B R)"
			'(Lsyl abs_appCons (iand (sylc sx_isListSized (La1i sxt_NatSized) (sylc sx_isList_Cons (Lsyl sx_isNat_el anl) (Lsyl anl anr)))
				(iand (Lsyl sx_indSet anl) (iand (Lsyl sx_indSet (Lsyl anl anr)) (Lsyl anr anr))))))
		(theorem F bwa_consEq ((A B C class)) #"B = C -> sx_Cons A B = sx_Cons A C" '(sylc sx_Cons_eq (La1i mEqId) Lid))
		(theorem F bwa_7 ((X L R class)) #"sx_isNat X /\ (sx_isList sxt_Nat L /\ ws_isSet R) -> list_append (bw_7 X L) R = bw_7 X (list_append L R)"
			`(Lsyl bwa_cons (iand (sylc nat_addTy ,(nn 128) (sylc nat_lowTy anl ,(nn 7))) anr)))
		# a writer F of X at L, whose law is LAW, over the rest: its law, and the writer over that of what is behind it
		(define (over law eq x l p) `(mEqTrd (Lsyl ,law (iand ,x (iand ,l (Lsyl anr anr)))) (sylc ,eq ,same ,p)))
		(theorem F bwa_28 ((X L R class)) #"sx_isNat X /\ (sx_isList sxt_Nat L /\ ws_isSet R) -> list_append (bw_28 X L) R = bw_28 X (list_append L R)"
			(lets ((l '(Lsyl anl anr)) (r3 `(sylc bw_7Ty ,(sh 21) ,l)) (r2 `(sylc bw_7Ty ,(sh 14) ,r3)) (r1 `(sylc bw_7Ty ,(sh 7) ,r2)) (o (λ (x l p) (over 'bwa_7 'bw_7Eq x l p))))
				(o 'anl r1 (o (sh 7) r2 (o (sh 14) r3 (o (sh 21) l same))))))
		(define (nat-cons x) `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,x) (Lsyl anl anr)))
		(define (behind x) `(Lsyl bwa_cons (iand ,x anr)))
		(theorem F bwa_32 ((X L R class)) #"sx_isNat X /\ (sx_isList sxt_Nat L /\ ws_isSet R) -> list_append (bw_32 X L) R = bw_32 X (list_append L R)"
			(over 'bwa_28 'bw_28Eq 'anl (nat-cons (sh 28)) (behind (sh 28))))
		(theorem F bwa_local ((X L R class)) #"sx_isNat X /\ (sx_isList sxt_Nat L /\ ws_isSet R) -> list_append (bw_local X L) R = bw_local X (list_append L R)"
			(over 'bwa_7 'bw_7Eq 'anl (nat-cons (sh 7)) (behind (sh 7))))
		(theorem F bwa_64 ((X L R class)) #"sx_isNat X /\ (sx_isList sxt_Nat L /\ ws_isSet R) -> list_append (bw_64 X L) R = bw_64 X (list_append L R)"
			(lets ((s '(La1i bwn_signTy)) (y (sh 28)) (z `(sylc nat_shrTy ,y ,(nn 28))) (r2 (nat-cons s)) (r1 `(sylc bw_7Ty ,z ,r2)))
				(over 'bwa_28 'bw_28Eq 'anl `(sylc bw_28Ty ,y ,r1) (over 'bwa_28 'bw_28Eq y r1 (over 'bwa_7 'bw_7Eq z r2 (behind s))))))))
