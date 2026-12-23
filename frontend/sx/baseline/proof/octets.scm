# Block 5: the loop over the octets that were read, from the last one
(define-library (frontend sx baseline proof octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(frontend sx baseline proof exec)
		(only (frontend sx baseline proof blocks) block-of after)
		(only (frontend sx baseline proof list) MZ BV8 BIT set-content)
		(only (frontend sx baseline proof bits) code-at)
		(prefix (only (frontend sx baseline proof bits) F) frontend/sx/baseline/proof/bits:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/octets"))
		(import-unit F frontend/sx/baseline/proof/bits:F)
		(define V 'xSetS)

		# 8 new octets are the word 0
		(theorem F sklDivC ((X K Q Y S class)) #"X = Y /\ Q = S -> (word_div X K Q <-> word_div Y K S)" (proof (by congr)))
		(theorem F sklDiv0 ((K R class)) #"pNat K /\ (pNat R /\ paLT R K) -> paLT mz K /\ pAdd (pMul mz K) mz = mz" (proof (by lia :cert (((0 1)) #false))))
		(theorem F sklRem0 () #"paRem mz word_mod8 mz" `(ax_mp ,(bkM-lt 0 256) (ax_mp pZeroNat (ax_mp word_mod8Nat word_remSmall))))
		(theorem F sklRemOf0 ((X B class)) #"X = mz /\ (pNat B /\ paRem X word_mod8 B) -> B = mz"
			`(word_uniqueD (La1i word_mod8Nat) ,(fst 'anr) (La1i pZeroNat) (mpbid (Lsyl word_remCongT anl) ,(snd 'anr)) (La1i sklRem0)))
		(theorem F sklDivOf0 ((x k q set) (bound r set)) #"x = mz /\ ((finiteNat x /\ (finiteNat k /\ finiteNat q)) /\ word_div x k q) -> q = mz"
			(uses '(r) (pth 'anr 'anr)
				(let* ((q (λ path `(Lsyl ,(apply pth (cons 'anr path)) anl))) (z '(Lsyl anl anl))
							(pos `(Lsyl sklDiv0 (iand (Lsyl indNatCv ,(q 'anl 'anr 'anl)) (iand (Lsyl indNatCv ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr))))))
					`(mEqTrd (Lsyl (bi2i mSetEq) (Lsyl xQuo (iand (iand ,(q 'anl 'anr 'anl) (iand ,(q 'anl 'anr 'anr) ,(q 'anl 'anl))) (iand ,(q 'anr)
							(mpbird (Lsyl sklDivC (iand ,z ,z)) (Lmpd ,(snd pos) (Lmpd ,(fst pos) (La1i (ax_mp pZeroNat sklDiv))))))))) ,z))))
		(theorem F sklOctetIs ((x i b set) (bound k q set))
			#"word_octet x i b <-> (finiteNat x /\ finiteNat i /\ finiteNat b) /\ ((zEmpty i /\ paRem x word_mod8 b) \/ (~ zEmpty i /\ E. k E. q (finiteNat k /\ finiteNat q /\ word_power word_mod8 i k /\ word_div x k q /\ paRem q word_mod8 b)))"
			(named '(ibii Lid Lid)))
		(define octet-cases '(Lsyl (Lsyl anr (bi1i (!! sklOctetIs k q))) anr))
		(theorem F sklOctetLow ((x i b set) (bound k q set)) #"zEmpty i /\ word_octet x i b -> paRem x word_mod8 b"
			(el2 octet-cases '(exp (Lsyl anr anr)) `(exp (sylc absurd (Lsyl anl anr) (Lsyl anl anl)))))
		(theorem F sklOctetHigh ((x i b set) (bound k q set))
			#"~ zEmpty i /\ word_octet x i b -> E. k E. q (finiteNat k /\ finiteNat q /\ word_power word_mod8 i k /\ word_div x k q /\ paRem q word_mod8 b)"
			(el2 octet-cases `(exp (sylc absurd (Lsyl anl anl) (Lsyl anl anr))) '(exp (Lsyl anr anr))))
		(theorem F sklOctetOf0 ((x i b set) (bound k q r set)) #"x = mz /\ word_octet x i b -> b = mz"
			(let* ((nats (λ (p) `(Lsyl (Lsyl anl (bi1i (!! sklOctetIs k q))) (Lsyl anr ,p)))) (nb (λ (p) `(Lsyl indNatCv ,(snd (nats p)))))
						(both '(iand anr (Lsyl anr anl))))
				`(casesd
					(exp (Lsyl sklRemOf0 (iand ,(fst 'anl) (iand ,(nb 'anl) (Lsyl (!! sklOctetLow k q) ,both)))))
					(exp ,(uses '(k q) `(Lsyl (!! sklOctetHigh k q) ,both)
						`(Lsyl sklRemOf0 (iand (Lsyl (!! sklDivOf0 r) (iand (Lsyl anl ,(up 2)) (iand (iand ,(pth (nats (up 2)) 'anl 'anl) ,(pth 'anr 'anl 'anl 'anl))
								,(pth 'anr 'anl 'anr)))) (iand ,(nb (up 2)) ,(snd 'anr)))))))))
		(theorem F sklZeroOctet ((x b set) (bound i c k q r set)) #"x = mz /\ (finiteNat i /\ b = mz) -> word_octet x i b"
			(uses '(c) `(Lsyl (!! xOctet i c) (iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anl) (La1i pZeroNat))) ,(fst 'anr)))
				`(mpbird (word_octetCong (La1i eqid) (La1i eqid) (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl ,(snd 'anr) anl) (opsSym (Lsyl (!! sklOctetOf0 k q r) (iand (Lsyl anl anl) anr)))))) anr)))
		(theorem F sklLeZero ((bound t i b c k q r x y set)) #"mem_raw_le u8 mz = seq_rep mz u8"
			`(ax_mp tru (!! opsUse x (La1i ,MZ) @ !! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d (bitrd (La1i (bicom (!! xLeRaw y))) (bitrd (Lsyl xLeAt anr) (ibid
				(exp (iand ,(fst 'anr) (Lsyl (!! sklOctetOf0 k q r) (iand (Lsyl anr anl) ,(snd 'anr)))))
				(exp (iand ,(fst 'anr) (Lsyl (!! sklZeroOctet i c k q r) (iand (Lsyl anr anl) (iand ,(pth 'anr 'anl 'anl) ,(snd 'anr))))))))))))
		(theorem F sklPlus0 ((I class)) #"pNat I -> pAdd mz I = I" (proof (by lia)))
		(theorem F sklRepSlice ((X N class) (bound t i b j l set)) #"bytes_slice (seq_rep X N) mz N = seq_rep X N"
			`(ax_mp tru (!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d (bitrd (La1i (bicom (!! bytes_sliceAt j))) (bitrd (seq_guardIff
				(La1i (Lsyl anl (bi1i (!! bytes_sliceAt j)))) (La1i (Lsyl anl (bi1i seq_repAt)))
				(exp (!! opsUse l (La1i xSetS) (bitrd (abp_ix ,(snd (up 1)) (mEqTrd (Lsyl sklPlus0 (word_belowNat ,(snd (up 1)))) (opsSym anr))) (Lsyl edgeL (Lsyl (bi1i mSetEq) anr))))))
				(La1i seq_repAt))))))
		(theorem F sklLoad0 ((bound t i b c j k l q r x y set)) #"mem_raw_loadRel (seq_rep mz u8) mz u8 mz"
			`(ax_mp tru (iand (iand (orrd ,refl) (La1i skvRepWritable))
				(iand (mpbird (La1i (ax_mp skv64 skvBitsC)) (La1i (ax_mp (iani ,(bkM-nat 0) ,(bkM-lt 0 (expt 2 64))) skxBits)))
					(mEqTrd (La1i (!! sklRepSlice t i b j l)) (opsSym (La1i (!! sklLeZero t i b c k q r x y))))))))
		(theorem F sklWordZ () #"pAdd (pMul u100 mz) mz = mz" (proof (by lia)))
		(theorem F sklNewZ ((H G O class)) #"yo_makes H mz u8 O G -> skt_keeps H G /\ skt_is G O sxm_Z"
			(let* ((made `(Lsyl skt_keepsNew (iand Lid (La1i sklSome8)))) (obj `(Lsyl skv_made (iand Lid (La1i (iani sklSome8 (iani pZeroNat ,(bkM-nat 8)))))))
						(zeros `(ax_mp (iani ,(bkM-nat 8) ,MZ) skv_repSet)) (slots `(ax_mp (iani pZeroNat (xSetP ,(num 1) ,MZ)) skv_repSet)))
				(named `(iand (Lsyl anl ,made) (Lsyl skt_isNodeC (iand (La1i ,MZ) (iand
					(Lsyl (bi2i (!! sktNodeAt q1)) (iand (La1i (iani pZeroNat (iani pZeroNat sklLt0))) (!! opsUse q2 (La1i ,zeros) ,(put-as 'q1 V
						(renamed `((q1 . (mEqTrd anr ,(snd (up 1))))) (λ (lf rl eq)
							(rl '(and (skv_obj G O mz u8 (seq_rep (yo_ofObj mz) mz) q1) (mem_raw_loadRel q1 mz u8 (pAdd (pMul u100 mz) mz)))
								`(iand (Lsyl ,obj ,(up 2)) (La1i (ax_mp (!! sklLoad0 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13) (bi2i (ax_mp sklWordZ sktLoadC))))))))))))
					(La1i (ax_mp (iani ,slots ,MZ) skt_restNilC)))))))))

		# The octets from K on
		(theorem F sklNoLtSelf ((N class)) #"pNat N -> ~ paLT N N" (proof (by lia)))
		(theorem F sklWhole ((S N class) (bound i b j l set)) #"bytes_seq S N -> bytes_seq (bytes_slice S mz N) N /\ bytes_slice S mz N = S"
			(let ((part `(Lsyl skmTakeSeq (iand Lid (iand bytes_nat (Lsyl sklNoLtSelf bytes_nat))))) (seq '(bi1i seq_bytes)))
				`(iand ,part (Lmpd (!! iald i @ !! iald b (seq_guardIff
						(La1i (Lsyl anl (bi1i (!! bytes_sliceAt j)))) (exp (Lsyl anl (sylc seq_bound (Lsyl ,seq anl) anr)))
						(exp (!! opsUse l (La1i xSetS) (bitrd (abp_ix ,(snd (up 1)) (mEqTrd (Lsyl sklPlus0 (word_belowNat ,(snd (up 1)))) (opsSym anr))) (Lsyl edgeL (Lsyl (bi1i mSetEq) anr)))))))
					(Lmpd ,seq (Lsyl seq_ext (Lsyl ,seq ,part)))))))
		(theorem F sklOctetsSet ((S N class)) #"bytes_seq S N -> xSet S"
			(named `(mpbid (Lsyl abp_scSetC ,(snd '(!! sklWhole q1 q2 q3 q4))) (Lsyl abp_scSliceSet ,(fst '(!! sklWhole q1 q2 q3 q4))))))
		(theorem F sklDropZero ((S N V class) (bound i b j set)) #"seq_of S N V -> seq_drop S mz = S"
			(let ((is (λ (fin) `(sylc seq_dropIndex ,fin (Lsyl sklPlus0 (Lsyl indNatCv ,fin))))))
				`(Lmpd (!! iald i @ !! iald b (ibid
						(exp (mpbid ,(is '(Lsyl anl (Lsyl (bi1i (!! seq_dropAt j)) anr))) anr))
						(exp (mpbird ,(is '(Lsyl anl (Lsyl anl (sylc seq_bound anl anr)))) anr))))
					(Lmpd Lid (Lsyl seq_ext (Lmpd (Dadd01 seq_nat) (Lmpd seq_nat (Lmpd (La1i pZeroNat) seq_dropSeq))))))))
		(theorem F sklDropAll ((S N class)) #"bytes_seq S N -> seq_drop S N = mz"
			(named `(Lsyl (!! skmNil q1 q2) (Lsyl (bi2i seq_bytes) (Lmpd (Dadd02 bytes_nat) (Lmpd (La1i pZeroNat) (Lmpd bytes_nat (Lsyl seq_dropSeq (bi1i seq_bytes)))))))))

		# Block 5, up to its test of the 2 addresses: B is what it says
		(define k5 (cadr (block-of 5)))
		(define split5 (after 4 k5))
		(define (q p) `(Lsyl ,p anl))
		(define ov (object-of `(La1i ,V)))
		(define wu (word-of (q 'nu)))
		(define (to-split b case go)
			(let* ((e1 (put-word 4 '(La1i pZeroNat) (enter (list ov wu (word-of (q 'ne)))))) (e2 (put-word 5 `(La1i ,(bkM-nat 1)) e1)) (e3 (put-word 6 `(La1i ,(bkM-nat 8)) e2)))
				`(skr_sets ,(run-let k5 BV64 (const-op 'anr 0) (run-let (after 1 k5) BV64 (const-op 'anr 1) (run-let (after 2 k5) BV64 (const-op 'anr 8)
					(run-let (after 3 k5) BIT (test-op 'skv_opEq 'anr (look e3 2) (look e3 3) (q 'nu) (q 'ne) case) (go (put-test 7 b e3)))))))))
		(define (branch rule env go)
			`(,rule ,(num 7) ,(set-of-body (caddr split5)) ,(set-of-body (cadddr split5)) ,(look env 7) ,go))
		(define (code p) (q (code-at 'cd p)))
		# at the start: the list is complete
		(theorem F sklLast ((Q wff) (I T P R H M U E B K class) (z set) (bound o j set) (hK #"xSet K")
				(nu #"Q -> pNat U") (ne #"Q -> pNat E") (is #"Q -> U = E") (cd #"Q -> skl_code P B T")
				(b9 #"Q -> skv_is P (Tb1 u4) (pr (sxd_from1 (sxd_cons yo_any (sxd_cons yo_any mz))) K)")
				(go #"Q /\ yo_makes H u1 mz o j -> skr_run I T P R j M (sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr yo_any (yo_ofObj z)) mz))) K B"))
			#"Q -> skr_run I T P R H M (skl_env3 z U E) skb_5 B"
			(to-split 1 `(orld (iand ,(q 'is) ,refl)) (λ (env)
				(branch 'skr_branch1 env (run-new 'o 'j (caddr split5) env 1 0 (list ov) 'hK (q 'b9) (code 1) (code 'exit) `(Lsyl go (iand ,(q 'anl) anr)))))))
		# before it: the octet at D goes to block 6, with a new 0
		(define k5b (cadddr split5))
		(theorem F sklBefore ((Q wff) (I T P R H M U D E B class) (z b set) (bound o j set)
				(nu #"Q -> pNat U") (nd #"Q -> pNat D") (ne #"Q -> pNat E") (lt #"Q -> paLT E word_mod64") (sum #"Q -> pAdd D u1 = E") (no #"Q -> ~ U = E")
				(nb #"Q -> pNat b") (load #"Q -> mem_raw_loadRel M D u1 b") (cd #"Q -> skl_code P B T")
				(go #"Q /\ (skt_keeps H j /\ skt_is j o sxm_Z) -> skr_run I T P R j M (skl_env6 o z U D b u8 mz) skb_6 B"))
			#"Q -> skr_run I T P R H M (skl_env3 z U E) skb_5 B"
			(to-split 0 `(orrd (iand ,(q 'no) ,refl)) (λ (env)
				(let* ((e1 (put-word 3 (q 'nd) env)) (e2 (cons (list 8 `(Lsyl sklOctet ,(q 'nb)) #t) e1)) (e3 (put-test 9 0 e2)) (one `(La1i ,(bkM-nat 1)))
							(vals (list ov wu (word-of (q 'nd)) (set-content BV8 (q 'nb)) (word-of `(La1i ,(bkM-nat 8))) (cons BIT `(La1i ,MZ)))))
					(branch 'skr_branch0 env
						(run-let k5b BV64 (word-op 'skv_opSub 'anr (look env 3) (look env 5) (q 'ne) one (q 'nd)
								(q '(Lsyl sklLtCount (iand (iand sum (iand nd ne)) lt))) (q '(Lsyl sklRemCount (iand sum (iand ne lt)))))
							(run-let (after 1 k5b) BV8 `(Lsyl (skv_opLoad ,(num 3) ,(num 1) ,(num 8) skn8Is) (iand anr (iand (iand ,(look e1 3) ,(q 'load)) (iand (Lsyl abpD_natSet ,(q 'nd)) (La1i ,V)))))
								(run-let (after 2 k5b) BIT `(Lsyl (skv_opConst ,(num 1)) (iand anr (La1i (ax_mp (iani pZeroNat ,(bkM-lt 0 2)) skvBit))))
									(run-new 'o 'j (after 3 k5b) e3 0 8 vals (set-of-body (cadr (block-of 6))) (code 6) (code 1) (code 'exit)
										`(Lsyl go (iand ,(q 'anl) (Lsyl sklNewZ anr))))))))))))

		# The loop, by induction on the octets that are left
		(theorem F sklStepSum ((U K class)) #"pNat U /\ pNat K -> (pAdd (pAdd U K) u1 = pAdd U (ms K) /\ paLT U (pAdd U (ms K))) /\ (pNat (pAdd U K) /\ pNat (pAdd U (ms K)))" (proof (by lia)))
		(theorem F sklStepLt ((U K L class)) #"((pNat U /\ pNat K) /\ pNat L) /\ ((~ paLT u100000000 L /\ ~ paLT u800000000000 (pAdd U u100000000)) /\ ~ paLT L (ms K)) -> paLT K L /\ (paLT (pAdd U (ms K)) word_mod64 /\ ~ paLT L K)" (proof (by lia :cert (((2 1)) (((1 1) (2 1) (0 1)) ((2 1)))))))
		(theorem F sklNatsC ((S A V class)) #"S = A -> (sxm_nats S V <-> sxm_nats A V)" (proof (by congr)))
		(theorem F sklAtC ((I T P R M U B S K N class)) #"K = N -> (~ paLT (x_len S) K -> skl_list I T P R M U (pAdd U K) B (seq_drop S K) <-> ~ paLT (x_len S) N -> skl_list I T P R M U (pAdd U N) B (seq_drop S N))" (proof (by congr)))
		(theorem F sklDropSet ((S N K class) (bound j set)) #"bytes_seq S N /\ (pNat K /\ ~ paLT N K) -> xSet (seq_drop S K)"
			(uses '(j) `(Lsyl (!! skmGap j) (iand (iand ,(fst 'anr) (Lsyl bytes_nat anl)) ,(snd 'anr)))
				`(Lsyl sklOctetsSet (Lsyl (bi2i seq_bytes) (Lmpd ,(snd 'anr) (Lmpd (Lsyl indNatCv ,(fst 'anr)) (Lmpd (Lsyl ,(pth 'anr 'anl) anl)
					(Lsyl seq_dropSeq (Lsyl (bi1i seq_bytes) (Lsyl anl anl))))))))))
		(theorem F sklLoop ((Q wff) (I T P R M U B K N class) (a set) (bound h z v o j s t k b i set) (hK #"xSet K")
				(inv #"Q -> skl_inv M U a") (cd #"Q -> skl_code P B T")
				(b9 #"Q -> skv_is P (Tb1 u4) (pr (sxd_from1 (sxd_cons yo_any (sxd_cons yo_any mz))) K)")
				(go #"Q /\ ((skt_is h z v /\ sxm_nats a v) /\ yo_makes h u1 mz o j) -> skr_run I T P R j M (sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr yo_any (yo_ofObj z)) mz))) K B"))
			#"Q -> pNat N -> ~ paLT (x_len a) N -> skl_list I T P R M U (pAdd U N) B (seq_drop a N)"
			(let* ((buf (pth 'inv 'anl)) (nu (pth buf 'anl 'anl 'anl)) (seq (pth buf 'anl 'anr 'anl)) (fit (pth buf 'anl 'anr 'anr)) (high (snd 'inv))
						(all (λ (body) `(Lsyl (bi2i (!! sklListIs h z v)) (!! iald h @ !! iald z @ !! iald v @ exp ,body))))
						(base (let ((q2 (λ (p) `(Lsyl ,p ,(up 2)))))
							(all `(!! sklLast o j hK ,(q2 nu) (sylc pAddNat ,(q2 nu) (La1i pZeroNat)) (opsSym (Dadd02 ,(q2 nu))) ,(q2 'cd) ,(q2 'b9)
								(Lsyl go (iand ,(up 3) (iand (Lsyl (iand ,(fst 'anr) (mpbid (Lsyl sklNatsC (Lsyl (!! sklDropZero s t k) (Lsyl (bi1i seq_bytes) ,(q2 seq)))) ,(snd 'anr))) anl) anr)))))))
						# in the context of the step, with N parts more
						(g (λ (n p) `(Lsyl ,p ,(up (+ n 4))))) (nk (λ (n) (at (+ n 4) 1)))
						(sums (λ (n) `(Lsyl sklStepSum (iand ,(g n nu) ,(nk n)))))
						(lts (λ (n) `(Lsyl sklStepLt (iand (iand (iand ,(g n nu) ,(nk n)) (Lsyl skmLen ,(g n seq))) (iand (iand ,(g n fit) ,(g n high)) ,(at (+ n 4) 3))))))
						(bound (λ (n) `(Lsyl sknBound (iand ,(g n seq) ,(at (+ n 4) 5)))))
						(nd (pth (sums 1) 'anr 'anl))
						(octet (let ((at-k (at 7 5)))
							`(!! opsUse s (Lsyl (!! sklDropSet i) (iand ,(g 2 seq) (iand (Lsyl pSuccNat ,(nk 2)) ,(at 6 3))))
								(Lsyl skl_octet (iand (iand
									(iand ,(g 3 'cd) (iand (iand ,(g 3 nu) ,(pth (sums 3) 'anr 'anl)) (iand (Lsyl anl ,(snd (bound 3))) (Lsyl anr ,(snd (bound 3))))))
									(iand (iand (Lmpd ,(pth (lts 3) 'anr 'anr) ,(at 7 2)) (iand (mEqTrd (Lsyl skn_drop (iand (Lsyl (bi1i seq_bytes) ,(g 3 seq)) ,at-k)) (Lsyl sknConsC (opsSym anr)))
											(Lsyl (!! sklDropSet i) (iand ,(g 3 seq) (iand ,(nk 3) ,(pth (lts 3) 'anr 'anr))))))
										(iand (mpbird (Lsyl sklNatsC anr) ,(snd (at 7 4))) (Lsyl skt_isKeep (iand ,(fst (at 7 6)) ,(fst (at 7 4)))))))
									,(snd (at 7 6)))))))
						(step (all (uses '(b) `(sylc (!! seq_total b) (Lsyl (bi1i seq_bytes) ,(g 0 seq)) (iand (Lsyl lit_fin ,(nk 0)) ,(fst (lts 0))))
							`(!! sklBefore o j ,(g 1 nu) ,nd ,(pth (sums 1) 'anr 'anr) ,(pth (lts 1) 'anr 'anl) ,(pth (sums 1) 'anl 'anl) (la_ltNe ,(g 1 nu) ,(pth (sums 1) 'anl 'anr))
								(word_belowNat ,(snd (bound 1))) (Lsyl skn_load (iand ,(g 1 buf) anr)) ,(g 1 'cd) ,octet)))))
				`(!! interpIndD k t sklAtC sklAtC sklAtC sklAtC (exp ,base) (exp (exp ,step)))))
		(theorem F pub skl_inputList ((bound h z v o j set) (Q wff) (I T P R H U B K class) (m a e i set) (hK #"xSet K")
				(made #"Q -> yo_makes H mz u8 e i") (inv #"Q -> skl_inv m U a") (cd #"Q -> skl_code P B T")
				(b9 #"Q -> skv_is P (Tb1 u4) (pr (sxd_from1 (sxd_cons yo_any (sxd_cons yo_any mz))) K)")
				(go #"Q /\ ((skt_is h z v /\ sxm_nats a v) /\ yo_makes h u1 mz o j) -> skr_run I T P R j m (sxd_from1 (sxd_cons (pr yo_any (yo_ofObj o)) (sxd_cons (pr yo_any (yo_ofObj z)) mz))) K B"))
			#"Q -> skr_run I T P R i m (skl_env3 e U (pAdd U (x_len a))) skb_4 B"
			(let* ((buf (pth 'inv 'anl)) (nu (pth buf 'anl 'anl 'anl)) (seq (pth buf 'anl 'anr 'anl)) (len `(Lsyl skmLen ,seq)))
				(named `(!! sklNil q1 q2 made ,nu (sylc pAddNat ,nu ,len) ,(code-at 'cd 5)
					(Lsyl skl_listAt (iand
						,(q `(Lmpd (Lsyl sklNoLtSelf ,len) (Lmpd ,len (!! sklLoop h z v o j q3 q4 q5 q6 q7 hK inv cd b9 go))))
						(iand (La1i (iani ,V (iani ,V (xSetP ,(num 3) ,MZ))))
							(iand ,(snd 'anr) ,(q `(mpbird (Lsyl sklNatsC (Lsyl sklDropAll ,seq)) (La1i skn_nil)))))))))))
))
