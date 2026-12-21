# Byte typing of the packed body: a Nat list whose octets are an old byte sequence is a list of `sxa_byteT`
(define-library (bootstrap sx-compiler bridge p4byte)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(only (bootstrap sx-compiler decode nat lsum) lst-all tsub)
		(only (bootstrap sx-compiler decode nat arith) pr-E)
		(only (bootstrap sx-compiler decode bytes) sxb-proj sxb-exps)
		(prefix (only (bootstrap sx-compiler bridge p4body) F) bootstrap/sx-compiler/bridge/p4body:)
		(prefix (only (bootstrap sx-compiler decode nat xlen) F) bootstrap/sx-compiler/decode/nat/xlen:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/p4byte"))
		(import-unit F bootstrap/sx-compiler/bridge/p4body:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/xlen:F)
		(define refl '(La1i mEqId))
		(define ws-x '(La1i ws_setSet))
		(define (appl th ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'sylc th (car ps) (cadr ps)) (cddr ps)))
		# every octet of S lies in V
		(def F local sxwb_vals ((S V class) (dummy i b set)) wff #"A. i A. b (bytes_at S i b -> b ec. V)")
		(theorem F sxwb_atCong ((A B class) (i b set)) #"A = B -> (bytes_at A i b <-> bytes_at B i b)"
			'(!! exeqd p @ aneq2d bCEval))
		(theorem F sxwb_valsEq ((S T V W class)) #"S = T -> V = W -> (sxwb_vals S V <-> sxwb_vals T W)"
			'(exp (!! aleqd i (!! aleqd b (imeqd (Lsyl sxwb_atCong anl) (Lsyl bCEval anr))))))
		(theorem F sxwb_seqVals ((S N V class)) #"seq_of S N V -> sxwb_vals S V"
			'(!! iald i (!! iald b (exp (Lsyl anr (sylc seq_bound anl anr))))))
		# the tail's octets are octets `ms k` of the cons
		(theorem F sxwb_tl ((H S N W V class)) #"seq_of S N W -> sxwb_vals (seq_cons H S) V -> sxwb_vals S V"
			(lets ((fin (λ (sS at) `(Lsyl anl (Lsyl anl (sylc seq_bound ,sS ,at)))))
					# under ((sS /\ vals) /\ at S k c) /\ a = ms k
					(sS (an 'l 'l 'l)) (vl (an 'l 'l 'r)) (at (an 'l 'r))
					(atC `(mpbird (Lsyl (!! sxb_consAt k) ,sS) (orrd (Lsyl iex (iand ,(fin sS at) (iand anr ,at))))))
					(body `(Lmpd ,atC (Lsyl eal (Lsyl eal ,vl))))
					(setX `(Lsyl ws_natSet (Lsyl pSuccNat (Lsyl bNatCv ,(fin (an 'l 'l) 'anr)))))
					(fin2 `(Lmpd Lid (Lmpd ,setX (La1i (!! eex a (expcom ,body)))))))
				`(exp (!! iald k (!! iald c (exp ,fin2))))))
		(define cT (cdr (cong '(wa (sx_isNat (cv w)) (paLT (natv (cv w)) (word_mod8))) (list (cons '(cv w) (cons 'A 'Lid))))))
		# the head is octet 0 of the cons
		(theorem F sxwb_hd ((H S N W class)) #"seq_of S N W -> sxwb_vals (seq_cons H S) seq_octets -> ws_isSet H -> paLT H word_mod8"
			(lets (# under ((P /\ a = H) /\ z = mz)
					(sS (an 'l 'l 'l 'l)) (vl (an 'l 'l 'l 'r)) (aH (an 'l 'r)) (zZ 'anr)
					(atC `(mpbird (Lsyl (!! sxb_consAt k) ,sS) (orld (iand ,zZ ,aH))))
					(oct `(Lsyl anr (Lsyl (bi1i seq_octetsAt) (Lmpd ,atC (Lsyl eal (Lsyl eal ,vl))))))
					(body `(mpbid (Lsyl word_ltCongL ,aH) ,oct))
					(inZ `(Lmpd (La1i (ax_mp pZeroNat ws_natSet)) (La1i (!! eex z (expcom ,body)))))
					(inA `(Lmpd anr (La1i (!! eex a (expcom (Lmpd Lid ,inZ)))))))
				`(exp @ exp @ Lmpd Lid ,inA)))
		(define b-seq '(!! sxb_bytesSeq i1 y1 z1 b1 a1 c1 d1 x1 l1 w1 v1 (!! sxb_natTE a1) (Lsyl ws_univ (Lsyl ws_natSet (Lsyl natvNat (!! sxb_natTE a1))))))
		(define ncons '(!! sxb_bytesNCons i1 y1 z1 b1 a1 c1 d1 x1 l1 w1 v1))
		(define (by-psi) '(wi (sxwb_vals (sxb_bytes (ws_fst (cv p))) (seq_octets)) (sx_isList (sxa_byteT) (ws_fst (cv p)))))
		# in the Cons case, under C /\ vals of the cons
		(define (by-step)
			(lets ((xT (an 'l 'l 'l 'l)) (lL (an 'l 'l 'l 'r)) (ihp (an 'l 'l 'r)) (vC 'anr)
					(xN `(Lsyl (!! sxb_natTE x) ,xT))
					(sq `(Lsyl ,b-seq ,lL))
					(vS `(mpbid (sylc sxwb_valsEq (sylc ,ncons ,xN ,lL) ,refl) ,vC))
					(hd (mp* 'sxwb_hd sq vS `(Lsyl ws_natSet (Lsyl natvNat ,xN))))
					(xB `(sylc (!! sx_abI w v ,cT) ,ws-x (iand ,xN ,hd)))
					(tl (mp* 'sxwb_tl sq vS))
					(ihv `(Lmpd ,tl ,(pr-E (by-psi) `(sylc sxa_allAt ,ihp (La1i sx_isNat_Z))))))
				`(exp (sylc sx_isList_Cons ,xB ,ihv))))
		(theorem F sxwb_byteL ((L N class))
			#"sx_isList sxt_Nat L -> seq_of (sxb_bytes L) N seq_octets -> sx_isList sxa_byteT L"
			`(exp (Lmpd (Lsyl sxwb_seqVals anr) (Lsyl (Lmpd (La1i sx_isNat_Z)
				,(tsub (lst-all (by-psi) '(sxt_Nat) '(Lsyl ax_1 (La1i sx_isList_Nil)) (by-step))
					(list (cons 'hT '(Lsyl sx_natSized (!! sxb_natTE x)))))) anl))))
		(theorem F pub sxc_p4_bodyByte ((G T E V X1 X2 X3 X4 class) (bound k set))
			(string-append "sxc_hyp G T -> sx_isList (sxt_List sxt_Nat) X1 -> sx_isNat X2 -> sx_isList sxt_Nat X3 -> sx_isc_Data T X4 -> sxx_allSized T -> "
				"A. k (sx_isNat k -> paLT (natv k) (natv (list_len X1)) -> x_at E (natv k) = sxb_bytes (c_bk_slot (list_nth_or X1 k sx_Nil))) -> "
				"paLT (natv X2) (ms (natv (list_len X1))) -> "
				"A. k (sx_isNat k -> paLT (natv k) (natv (list_len X3)) -> x_at V (natv k) = natv (list_nth_or X3 k sx_Z)) -> "
				"paLT (natv (c_bk_ncells (c_p4_old X4))) (ms (natv (list_len X3))) -> "
				"sxb_bytes (c_p4_blob X4 (c_p4_nh X4)) = p4_blob (sxb_data G X4) (p4_nh (sxb_data G X4)) -> "
				"p4_parts E (natv X2) V (sxb_data G X4) -> sx_isList sxa_byteT (c_p4_body X1 X2 X3 X4)")
			(lets ((p (λ (k) (sxb-proj k 12)))
					(bT (appl 'c_p4_bodyTy (list (p 2) (p 3) (p 4) (p 5) (p 6))))
					(eq (appl 'sxc_p4_body (map p '(1 2 3 4 5 6 7 8 9 10 11))))
					(sq `(mpbird (Lsyl seq_ofCong ,eq) (Lsyl (bi1i seq_bytes) (Lsyl p4_bodySeq ,(p 12))))))
				(sxb-exps 11 `(sylc sxwb_byteL ,bT ,sq))))))
