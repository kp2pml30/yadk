# Lists of items behind their number, contents behind their size, and lengths below 2^32
(define-library (backend wasm proof file items)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) up at same num)
		(only (backend amd64-baseline proof tac) by-list ih)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend amd64-bootstrap proof sx list) F) backend/amd64-bootstrap/proof/sx/list:)
		(prefix (only (backend wasm proof file facts) F) backend/wasm/proof/file/facts:))
	(export F lt-parts)
	(begin
		(define F (unit "backend/wasm/proof/file/items"))
		(import-unit F backend/wasm/proof/file/facts:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/list:F)
		(import-unit F logic/word/lia:F)
		(define (nn k) `(La1i ,(sxb-isnat k)))

		# -- Lengths
		(def F bws_lt ((L class)) wff #"paLT (natv (list_len L)) u100000000")
		(theorem F bws_byteSized () #"sxx_allSized abs_byte" '(!! ax_gen x (Lsyl sx_isNatSized (Lsyl anl (Lsyl abs_byteE (Lsyl sx_elOf Lid))))))
		(theorem F bws_app ((A B class)) #"sx_isList abs_byte A /\ sx_isList abs_byte B -> sx_isList abs_byte (list_append A B)" '(sxn_syl3 list_appendTy anl anr (La1i bws_byteSized)))
		(generate F (λ (env mutation) (list (equation env '(bws_lenAt (H L) ((ws_isSet H) (ws_isSet L) (sx_sized (sx_Cons H L))) (list_len (sx_Cons H L))) 'nat_inc))))
		(define (len-ty l) `(sylc list_lenTy ,l (La1i sxt_NatSized)))
		(theorem F bws_lenCons ((H L class)) #"sx_isNat H /\ sx_isList sxt_Nat L -> natv (list_len (sx_Cons H L)) = ms (natv (list_len L))"
			`(mEqTrd (Lsyl natvEq (Lmpd (sylc sx_isListSized (La1i sxt_NatSized) (sylc sx_isList_Cons (Lsyl sx_isNat_el anl) anr)) (sylc bws_lenAt (Lsyl sx_indSet anl) (Lsyl sx_indSet anr))))
				(Lsyl sxa_incV ,(len-ty 'anr))))
		(theorem F bws_lenC ((X Y B class)) #"X = Y -> (natv (list_len (list_append X B)) = pAdd (natv (list_len X)) (natv (list_len B)) <-> natv (list_len (list_append Y B)) = pAdd (natv (list_len Y)) (natv (list_len B)))"
			`(Teqeqd (Lsyl natvEq (Lsyl list_lenEq (sylc list_appendEq Lid ,same))) (sylc pAddEq (Lsyl natvEq list_lenEq) ,same)))
		(theorem F bws_nil () #"natv (list_len sx_Nil) = mz" 'bwd_lenNil)
		(theorem F bws_addZ ((B class)) #"pNat B -> B = pAdd mz B" (proof (by lia)))
		(theorem F bws_addS ((A B C class)) #"(pNat A /\ pNat B) /\ C = pAdd A B -> ms C = pAdd (ms A) B" (proof (by lia :cert ((0 1)))))
		(theorem F bws_lenApp ((A B class)) #"sx_isList sxt_Nat B -> sx_isList sxt_Nat A -> natv (list_len (list_append A B)) = pAdd (natv (list_len A)) (natv (list_len B))"
			(lets ((x `(Lsyl sx_isNat_elE (Lsyl sx_elOf ,(at 3 1)))) (l (at 3 2)) (b (up 3)))
				(by-list 'bws_lenC
					`(mEqTrd (Lsyl natvEq (Lsyl list_lenEq (Lsyl abs_appNilT sx_indSet))) (mEqTrd (Lsyl bws_addZ (Lsyl natvNat ,(len-ty 'Lid))) (sylc pAddEq (La1i (ax_mp bws_nil Teqcom)) ,same)))
					`(mEqTrd (Lsyl natvEq (Lsyl list_lenEq (Lsyl bwa_cons (iand ,x (iand ,l (Lsyl sx_indSet ,b))))))
						(mEqTrd (Lsyl bws_lenCons (iand ,x (sxn_syl3 list_appendTy ,l ,b (La1i sxt_NatSized))))
							(mEqTrd (Lsyl bws_addS (iand (iand (Lsyl natvNat ,(len-ty l)) (Lsyl natvNat ,(len-ty b))) ,(ih 'bws_lenC 3)))
								(sylc pAddEq (opsSym (Lsyl bws_lenCons (iand ,x ,l))) ,same)))))))
		(theorem F bws_below ((A B class)) #"pNat A /\ (B = ms A /\ paLT B u100000000) -> paLT A u100000000" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F bws_belowApp ((A B C class)) #"(pNat A /\ pNat B) /\ (C = pAdd A B /\ paLT C u100000000) -> paLT A u100000000 /\ paLT B u100000000" (proof (by lia :cert (((0 -1) (1 1)) ((0 -1) (1 1))))))
		(theorem F bws_ltCons ((H L class)) #"(sx_isNat H /\ sx_isList sxt_Nat L) /\ bws_lt (sx_Cons H L) -> bws_lt L"
			`(Lsyl bws_below (iand (Lsyl natvNat ,(len-ty '(Lsyl anr anl))) (iand (Lsyl bws_lenCons anl) anr))))
		(theorem F bws_ltApp ((A B class)) #"(sx_isList sxt_Nat A /\ sx_isList sxt_Nat B) /\ bws_lt (list_append A B) -> bws_lt A /\ bws_lt B"
			`(Lsyl bws_belowApp (iand (iand (Lsyl natvNat ,(len-ty '(Lsyl anl anl))) (Lsyl natvNat ,(len-ty '(Lsyl anr anl)))) (iand (Lmpd (Lsyl anl anl) (Lsyl bws_lenApp (Lsyl anr anl))) anr))))
		(theorem F bws_lt7 ((X R class)) #"(sx_isNat X /\ sx_isList sxt_Nat R) /\ bws_lt (bw_7 X R) -> bws_lt R"
			`(Lsyl bws_ltCons (iand (iand (sylc nat_addTy ,(nn 128) (sylc nat_lowTy (Lsyl anl anl) ,(nn 7))) (Lsyl anr anl)) anr)))
		(define (sh k) `(sylc nat_shrTy (Lsyl anl anl) ,(nn k)))
		(theorem F bws_lt28 ((X R class)) #"(sx_isNat X /\ sx_isList sxt_Nat R) /\ bws_lt (bw_28 X R) -> bws_lt R"
			(lets ((r '(Lsyl anr anl)) (r1 `(sylc bw_7Ty ,(sh 21) ,r)) (r2 `(sylc bw_7Ty ,(sh 14) ,r1)) (r3 `(sylc bw_7Ty ,(sh 7) ,r2)) (step (λ (x r h) `(Lsyl bws_lt7 (iand (iand ,x ,r) ,h)))))
				(step (sh 21) r (step (sh 14) r1 (step (sh 7) r2 (step '(Lsyl anl anl) r3 'anr))))))
		(theorem F bws_lt32 ((X R class)) #"(sx_isNat X /\ sx_isList sxt_Nat R) /\ bws_lt (bw_32 X R) -> bws_lt R"
			`(Lsyl bws_ltCons (iand (iand ,(sh 28) (Lsyl anr anl)) (Lsyl bws_lt28 (iand (iand (Lsyl anl anl) (sylc sx_isList_Cons (Lsyl sx_isNat_el ,(sh 28)) (Lsyl anr anl))) anr)))))
		(theorem F bws_ltSized ((C R class)) #"(sx_isList sxt_Nat C /\ sx_isList sxt_Nat R) /\ bws_lt (bw_sized C R) -> bws_lt C /\ bws_lt R"
			`(Lsyl bws_ltApp (iand anl (Lsyl bws_lt32 (iand (iand ,(len-ty '(Lsyl anl anl)) (sxn_syl3 list_appendTy (Lsyl anl anl) (Lsyl anr anl) (La1i sxt_NatSized))) anr)))))
		# X of what a premise on Cons, bw_32 or bw_sized gives
		(define (lt-parts th x r h) `(Lsyl ,th (iand (iand ,x ,r) ,h)))

		# -- Contents behind their size
		(theorem F bws_lenOf ((X class)) #"sx_isList abs_byte X -> w32_len (sxd_bytes X) = natv (list_len X)" '(Lsyl ws_lenOf (Lsyl (bi1i seq_bytes) (Lsyl anr abs_octSeq))))
		(theorem F bws_sized ((G wff) (bound o x p set) (A (wff o x p)) (C R X class) (hc #"G -> sx_isList abs_byte C /\ sx_isList abs_byte R") (hl #"G -> bws_lt C")
				(h #"G -> wb_by o x p A (sxd_bytes (list_append C R)) X (sxd_bytes R)"))
			#"G -> sx_isList abs_byte (bw_sized C R) /\ wb_sized o x p A (sxd_bytes (bw_sized C R)) X (sxd_bytes R)"
			(lets ((c '(Lsyl anl hc)) (r '(Lsyl anr hc)) (cr '(Lsyl bws_app hc)) (n `(iand ,(len-ty `(Lsyl bwi_nats ,c)) hl)))
				`(iand (Lsyl bwo_32 (iand ,n ,cr))
					(bwr_sized (La1i sxd_natvSet) (La1i sxd_spSet) (Lsyl bwn_u32 (iand ,n (Lsyl bwi_nats ,cr))) h
						(mEqTrd (sylc pAddEq ,same (Lsyl bws_lenOf ,r)) (mEqTrd (opsSym (Lmpd (Lsyl bwi_nats ,c) (Lsyl bws_lenApp (Lsyl bwi_nats ,r)))) (opsSym (Lsyl bws_lenOf ,cr))))))))
		(theorem F bws_sizedApp ((C B R class)) #"(sx_isList sxt_Nat C /\ sx_isList sxt_Nat B) /\ ws_isSet R -> list_append (bw_sized C B) R = bw_sized C (list_append B R)"
			(let ((c '(Lsyl anl anl)) (b '(Lsyl anr anl)))
				`(mEqTrd (Lsyl bwa_32 (iand ,(len-ty c) (iand (sxn_syl3 list_appendTy ,c ,b (La1i sxt_NatSized)) anr))) (sylc bw_32Eq ,same (sxn_syl3 abs_appAss ,c ,b anr)))))

		# -- Lists
		(def F bws_times ((bound o x p set) (A (wff o x p)) (N O X P class) (dummy v set)) wff #"wb_ind (wb_timesRule o v p (E. x (v = bytes_one x /\ A))) (pr N (pr O (pr X P)))")
		(theorem F bws_timesC ((bound o x p set) (A (wff o x p)) (N O X P M Q Y R class)) #"(N = M /\ O = Q) /\ (X = Y /\ P = R) -> (bws_times o x p A N O X P <-> bws_times o x p A M Q Y R)"
			(with-dummies (v) '(Lsyl sx_indCong (sylc xPairEq (Lsyl anl anl) (sylc xPairEq (Lsyl anr anl) (sylc xPairEq (Lsyl anl anr) (Lsyl anr anr)))))))
		(theorem F bws_times0 ((bound o x p set) (A (wff o x p)) (P class)) #"xSet P -> bws_times o x p A mz P mz P" '(!! bwr_times0 o v p Lid))
		(theorem F bws_catOne ((X S class)) #"xSet X -> w32_cat (bytes_one X) S = seq_cons X S" '(sxn_syl3 ws_catEq (La1i mEqId) (mEqTrd (Lsyl ws_lenOf w32ex_oneSeq) (La1i Tb10)) (La1i mEqId)))
		(theorem F bws_times1 ((G wff) (bound o x p set) (A (wff o x p)) (N O X L Q P class) (S wff) (c #"o = O /\ (x = X /\ p = Q) -> (A <-> S)")
				(hn #"G -> pNat N") (ho #"G -> xSet O") (hx #"G -> xSet X") (hl #"G -> w32_vec L") (hq #"G -> xSet Q") (hp #"G -> xSet P") (h #"G -> S") (r #"G -> bws_times o x p A N Q L P"))
			#"G -> bws_times o x p A (ms N) O (seq_cons X L) P"
			'(!! bwr_times1 o v p hn ho (Lsyl bwr_oneSet hx) (Lsyl bwm_vecSet hl) (Lsyl bwm_vecSet (sylc bwd_vecCons hx hl)) hq hp (Lsyl bws_catOne hx) (!! bwr_item o x p v c ho hx hq h) r))
		(theorem F bws_one ((G wff) (bound o x p set) (A (wff o x p)) (K O X P class) (S wff) (c #"o = O /\ (x = X /\ p = P) -> (A <-> S)")
				(hk #"G -> K = ms mz") (ho #"G -> xSet O") (hx #"G -> xSet X") (hp #"G -> xSet P") (h #"G -> S"))
			#"G -> bws_times o x p A K O (bytes_one X) P"
			`(mpbird (Lsyl (!! bws_timesC o x p) (iand (iand hk ,same) (iand (mEqTrd (opsSym (Lsyl ws_appEmptyR (Lsyl w32ex_oneSeq hx))) (Lsyl bws_catOne hx)) ,same)))
				(!! bws_times1 o x p c (La1i pZeroNat) ho hx (La1i bwd_vecNil) hp hp h (Lsyl (!! bws_times0 o x p) hp))))
		(theorem F bws_list ((G wff) (bound o x p set) (A (wff o x p)) (K Q X P class) (hk #"G -> sx_isNat K /\ paLT (natv K) u100000000") (hq #"G -> sx_isList sxt_Nat Q")
				(h #"G -> bws_times o x p A (natv K) (sxd_bytes Q) X P"))
			#"G -> wb_list o x p A (sxd_bytes (bw_32 K Q)) X P"
			'(!! bwr_lists o v p (La1i sxd_natvSet) (La1i sxd_spSet) (Lsyl bwn_u32 (iand hk hq)) h))
		(theorem F bws_listC ((bound i r s set) (A (wff i r s)) (O X P Q Y R class)) #"O = Q /\ (X = Y /\ P = R) -> (wb_list i r s A O X P <-> wb_list i r s A Q Y R)" (proof (by congr)))
		(theorem F bws_sectC ((bound o x p set) (A (wff o x p)) (N M O X P class)) #"N = M -> (wb_section o x p N A O X P <-> wb_section o x p M A O X P)" (proof (by congr)))
		(theorem F pub bws_section ((G wff) (bound o x p i r s set) (A (wff i r s)) (I K J R X N class) (hi #"G -> I e. abs_byte /\ natv I = N") (hk #"G -> sx_isNat K /\ paLT (natv K) u100000000")
				(hj #"G -> sx_isList abs_byte J /\ sx_isList abs_byte R") (hl #"G -> bws_lt (bw_section I (bw_32 K J) R)")
				(hx #"G -> xSet X") (h #"G -> bws_times i r s A (natv K) (sxd_bytes (list_append J R)) X (sxd_bytes R)"))
			#"G -> sx_isList abs_byte (bw_section I (bw_32 K J) R) /\ wb_section o x p N (wb_list i r s A o x p) (sxd_bytes (bw_section I (bw_32 K J) R)) X (sxd_bytes R)"
			(lets ((byte '(Lsyl anl hi)) (k '(Lsyl anl hk)) (j '(Lsyl anl hj)) (r '(Lsyl anr hj)) (c `(Lsyl bwo_32 (iand hk ,j))) (i `(Lsyl anl (Lsyl abs_byteE ,byte))) (nats (λ (p) `(Lsyl bwi_nats ,p)))
					(sized `(!! bws_sized o x p (iand ,c ,r)
						(Lsyl anl (Lsyl bws_ltSized (iand (iand ,(nats c) ,(nats r)) (Lsyl bws_ltCons (iand (iand ,i (sylc bw_sizedTy ,(nats c) ,(nats r))) hl)))))
						(mpbird (Lsyl bwr_byC (iand (Lsyl sxb_spEq (Lsyl bwa_32 (iand ,k (iand ,(nats j) (Lsyl sx_indSet ,r))))) (iand ,same ,same)))
							(bwr_by bws_listC (La1i sxd_spSet) hx (La1i sxd_spSet) (bws_list hk ,(nats '(Lsyl bws_app hj)) h))))))
				`(iand (sylc sx_isList_Cons ,byte (Lsyl anl ,sized))
					(mpbid (Lsyl bws_sectC (Lsyl anr hi))
						(bwr_section (La1i sxd_spSet) (Lsyl bwn_byte (iand ,i (Lsyl bwi_nats (Lsyl anl ,sized)))) (Lsyl anr ,sized))))))))
