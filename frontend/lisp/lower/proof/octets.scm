# `lz-octets` writes all octets of a constant
(define-library (frontend lisp lower proof octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx text terms) refl sym tr)
		(only (frontend lisp push letters) mp* list-ind is-nat value digits number)
		(only (frontend sx baseline proof queue-calls) calls)
		(prefix (only (frontend lisp lower proof terms) F) frontend/lisp/lower/proof/terms:)
		(prefix (only (frontend lisp push places) F) frontend/lisp/push/places:)
		(prefix (only (backend amd64-bootstrap proof sx oct) F) backend/amd64-bootstrap/proof/sx/oct:)
		(prefix (only (bootstrap sx-compiler decode nat shift) F) bootstrap/sx-compiler/decode/nat/shift:)
		(prefix (only (bootstrap sx-compiler decode nat pow) F) bootstrap/sx-compiler/decode/nat/pow:)
		(prefix (only (backend amd64-bootstrap proof progtail) F) backend/amd64-bootstrap/proof/progtail:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/octets"))
		(import-unit F frontend/lisp/lower/proof/terms:F)
		(import-unit F frontend/lisp/push/places:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/oct:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/shift:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/pow:F)
		(import-unit F backend/amd64-bootstrap/proof/progtail:F)
		(define (natn n) `(La1i ,(is-nat n)))
		(define (val n) `(La1i ,(value n)))
		(define (term n) (if (= n 0) '(sx_Z) (list (if (even? n) 'sx_B0 'sx_B1) (term (quotient n 2)))))
		(define (set-of p) `(Lsyl sx_indSet ,p))
		(define cons-facts '((sx_sized (sx_Cons C R)) (ws_isSet C) (ws_isSet R)))
		(define call-facts '((ws_isSet I) (ws_isSet S) (ws_isSet W) (ws_isSet K)))
		(define last `(wceq (nat_eq S ,(term 56)) (sx_True)))
		(define small `(wceq (nat_lt C ,(term 256)) (sx_True)))
		(generate F (λ (env mutation)
			(calls env '(s_lz_octets_v)
				`((lzoNil (I S W K) ((sx_sized (sx_Nil)) ,@call-facts) (s_lz_octets (sx_Nil) I S W K))
					(lzoFull (C R I S W K) (,@cons-facts ,@call-facts ,last) (s_lz_octets (sx_Cons C R) I S W K))
					(lzoMore (C R I S W K) (,@cons-facts ,@call-facts (wn ,last)) (s_lz_octets (sx_Cons C R) I S W K))
					(lzoLenC (C R) ,cons-facts (list_len (sx_Cons C R)))
					(lzoAre (C R) (,@cons-facts ,small) (s_lz_are_octets (sx_Cons C R)))
					(lzoAreNot (C R) (,@cons-facts (wn ,small)) (s_lz_are_octets (sx_Cons C R)))))))
		# C is a member and R a list of the type T, sized by TY: the facts of `Cons C R`
		(define (consed ty c r) `(iand (iand (Lsyl (ax_mp ,ty sx_isListSized) (sylc sx_isList_Cons ,c ,r)) (Lsyl sxx_elSet ,c)) ,(set-of r)))
		(define nil-sized '(La1i (ax_mp sx_isList_Nil (ax_mp sxt_NatSized sx_isListSized))))

		# -- Octets

		(theorem F lzoAreC ((X Y class)) #"X = Y -> ((s_lz_are_octets X = sx_True -> sx_isList abs_byte X) <-> (s_lz_are_octets Y = sx_True -> sx_isList abs_byte Y))" (proof (by congr)))
		(theorem F lzoNoBool ((Q wff)) #"sx_False = sx_True -> Q" '(sylc absurd (La1i sxa_neTF) (Lsyl Teqcom Lid)))
		(theorem F lzoAreAll ((X class)) #"sx_isList sxt_Nat X -> s_lz_are_octets X = sx_True -> sx_isList abs_byte X"
			(list-ind 'lzoAreC '(La1i sx_isList_Nil)
				(let* ((c '(Lsyl anl anl)) (r '(Lsyl anr anl)) (facts (consed 'sxt_NatSized c r)) (n `(Lsyl sx_isNat_elE ,c)) (eq (λ (row) `(Lsyl ,row (iand (Lsyl ,facts anl) anr)))))
					`(exp (Lmpd anr (casesda
						(exp (sylc sx_isList_Cons
							(sylc abs_byteI (Lsyl ,n ,(up 3)) (mpbid (Lsyl ordLtCongR ,(val 256)) (mpbid (sylc sxa_ltV (Lsyl ,n ,(up 3)),(natn 256)) ,(snd 'anl))))
							(Lmpd (mEqTrd (opsSym (Lsyl ,(eq 'lzoAre) (iand ,(up 3),(snd 'anl)))) anr) (Lsyl anr (Lsyl anl (Lsyl anl anl))))))
						(exp (Lsyl lzoNoBool (mEqTrd (opsSym (Lsyl ,(eq 'lzoAreNot) (iand ,(up 3),(snd 'anl)))) anr)))))))))
		(theorem F pub lz_areOctets ((L class)) #"sx_isList sxt_Nat L /\ s_lz_are_octets L = sx_True -> sx_isList abs_byte L" '(Lmpd anr (Lsyl lzoAreAll anl)))

		# -- Powers

		(define bit "(pow2 (pMul u8 M))")
		(theorem F lzoEight ((M class)) #"pNat M -> pMul u8 (ms M) = pAdd u8 (pMul u8 M)" (proof (by lia)))
		(theorem F lzoMulC ((A B C class)) #"A = B -> pMul A C = pMul B C" (proof (by congr)))
		(define eight-m `(sylc pMulNat (La1i ,(bkM-nat 8)) Lid))
		(theorem F lzoPowMore ((M class)) (str "pNat M -> pow2 (pMul u8 (ms M)) = pMul u100 " bit)
			`(mEqTrd (Lsyl xPow lzoEight) (mEqTrd ,(mp* 'word_powAdd `(La1i ,(bkM-nat 2)) `(La1i ,(bkM-nat 8)) eight-m) (La1i (ax_mp skn_pow8 lzoMulC)))))
		(theorem F lzoNotC ((A B C class)) #"A = B -> (~ paLT A C <-> ~ paLT B C)" (proof (by congr)))
		(theorem F lzoPowTop ((A class) (bound d set)) #"pNat A /\ ~ paLT u40 A -> ~ paLT (pow2 u40) (pow2 A)"
			(uses '(d) `(Lsyl (!! skmGap d) (iand (iand anl (La1i ,(bkM-nat 64))) anr))
				(let ((n '(Lsyl anl anl)) (d '(Lsyl indNatCv (Lsyl anl anr))))
					`(mpbird (Lsyl lzoNotC (mEqTrd (Lsyl xPow (opsSym ,(snd 'anr))) ,(mp* 'word_powAdd `(La1i ,(bkM-nat 2)) n d)))
						,(mp* 'abpT_mulGe `(La1i word_powNat) '(La1i word_powNat) `(Lsyl abpT_pwPos ,d))))))
		(theorem F lzoTop ((A class)) #"pNat A /\ ~ paLT u40 A -> ~ paLT (pow2 u40) (pow2 A)" (named '(!! lzoPowTop d)))
		(theorem F lzoSixty((M class)) #"pNat M /\ ~ paLT u8 M -> ~ paLT u40 (pMul u8 M)" (proof (by lia :cert ((0 8)))))
		(theorem F lzoLtLe ((W P Q class)) #"((pNat W /\ pNat P) /\ pNat Q) /\ (paLT W P /\ ~ paLT Q P) -> paLT W Q" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzoBits ((W M class)) (str "(pNat W /\\ (pNat M /\\ ~ paLT u8 M)) /\\ paLT W " bit " -> yb_bits u40 W")
			`(iand (La1i skxOk64) (iand ,(fst 'anl) (Lsyl lzoLtLe (iand (iand (iand ,(fst 'anl) (La1i word_powNat)) (La1i word_powNat))
				(iand anr (Lsyl lzoTop (iand (sylc pMulNat (La1i ,(bkM-nat 8)) ,(pth 'anl 'anr 'anl)) (Lsyl lzoSixty ,(snd 'anl))))))))))

		# -- The place of the next octet

		(def F local lzoLayer ((S M class)) wff #"(sx_isNat S /\ natv S = pMul u8 M) /\ ((pNat M /\ paLT M u8) /\ lz_top M (pow2 (pMul u8 M)))")
		(define (under p) `(Lsyl ,p anl))
		(theorem F lzoZero8 () #"pMul u8 mz = mz" `(ax_mp ,(bkM-nat 8) pMul0))
		(define lay-s (fst 'anl)) (define lay-is (snd 'anl)) (define lay-m (pth 'anr 'anl 'anl)) (define lay-less (pth 'anr 'anl 'anr)) (define lay-top (snd 'anr))
		(theorem F lzoTopC ((M P Q class)) #"P = Q -> (lz_top M P <-> lz_top M Q)" (proof (by congr)))
		(theorem F lzoNone () #"pow2 (pMul u8 mz) = u1" `(mEqTr (ax_mp lzoZero8 xPow) (mEqTr (ax_mp ,(bkM-nat 2) word_powZero) skxOne)))
		(theorem F lzoLayer0 () #"lzoLayer sx_Z mz"
			`(iani (iani ,(is-nat 0) (mEqTr natv_Z (ax_mp lzoZero8 Teqcom))) (iani (iani ,(bkM-nat 0) ,(bkM-lt 0 8)) (ax_mp lz_topNone (bi2i (ax_mp lzoNone lzoTopC))))))
		(theorem F lzoLastIs ((M class)) #"pNat M /\ ms M = u8 -> pMul u8 M = Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1))))" (proof (by lia :cert ((0 8)))))
		(theorem F lzoLast ((S M class)) (str "lzoLayer S M /\\ ms M = u8 -> S = " (digits 56))
			`(Lmpd ,(tr (under lay-is) (tr `(Lsyl lzoLastIs (iand ,(under lay-m) anr)) (sym (val 56)))) (sylc natvInj (Lsyl ,lay-s anl) ,(natn 56))))
		(theorem F lzoEarly ((M class)) #"pNat M /\ paLT (ms M) u8 -> paLT (pMul u8 M) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))" (proof (by lia :cert ((0 8)))))
		(theorem F lzoNotYet ((S M class)) (str "lzoLayer S M /\\ paLT (ms M) u8 -> ~ S = " (digits 56))
			`(mtand (La1i (ax_mp ,(bkM-nat 56) ordIrrefl))
				(mpbid (Lsyl word_ltCongL ,(tr (sym (under (under lay-is))) (tr '(Lsyl natvEq anr) (val 56)))) (Lsyl lzoEarly (iand (Lsyl ,lay-m (Lsyl anl anl)) ,(snd 'anl))))))
		(theorem F lzoLayerMore ((S M class)) (str "lzoLayer S M /\\ paLT (ms M) u8 -> lzoLayer (nat_add " (digits 8) " S) (ms M)")
			(let ((of (λ (p) `(Lsyl ,p anl))))
				`(iand
					(iand (sylc nat_addTy ,(natn 8) ,(of lay-s))
						,(tr `(sylc sxa_addV ,(natn 8) ,(of lay-s)) (tr `(sylc pAddEq ,(val 8) ,(of lay-is)) (sym `(Lsyl lzoEight ,(of lay-m))))))
					(iand (iand (Lsyl pSuccNat ,(of lay-m)) anr)
						(mpbird (Lsyl lzoTopC (Lsyl lzoPowMore ,(of lay-m))) (Lsyl lz_topMore (iand (iand ,(of lay-m) (La1i word_powNat)) ,(of lay-top))))))))
		(theorem F lzoValue ((W C S M class))
			(str "(sx_isNat W /\\ sx_isNat C) /\\ lzoLayer S M -> natv (nat_add W (nat_shl C S)) = pAdd (natv W) (pMul (natv C) " bit ")")
			(let ((w '(Lsyl anl anl)) (c '(Lsyl anr anl)) (s `(Lsyl ,lay-s anr)))
				(tr `(sylc sxa_addV ,w (sylc nat_shlTy ,c ,s)) `(sylc pAddEq ,refl
					,(tr `(sylc sxa_shlV ,c ,s) `(sylc pMulEq ,refl
						,(tr `(Lsyl sxa_pow2V ,s) (tr `(Lsyl abp_pow2Eq (Lsyl natvNat ,s)) `(Lsyl xPow (Lsyl ,lay-is anr))))))))))
		(theorem F lzoNotOver ((C class)) (str "pNat C /\\ paLT C u100 -> ~ paLT " (number 255) " C") (proof (by lia :cert ((0 1)))))
		(theorem F lzoMostD ((W P Z Y class)) (str #"((pNat W /\ pNat P) /\ (pNat Z /\ pNat Y)) /\ (paLT W P /\ pAdd Z Y = pMul " (number 255) #" P) -> paLT (pAdd W Z) (pMul u100 P)") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzoMostAt ((W P C class) (bound d set)) #"((pNat W /\ paLT W P) /\ pNat P) /\ (pNat C /\ paLT C u100) -> paLT (pAdd W (pMul C P)) (pMul u100 P)"
			(uses '(d) `(Lsyl (!! skmGap d) (iand (iand ,(fst 'anr) (La1i ,(bkM-nat 255))) (Lsyl lzoNotOver anr)))
				(let ((np (pth 'anl 'anl 'anr)) (nc (pth 'anl 'anr 'anl)) (nd '(Lsyl indNatCv (Lsyl anl anr))))
					`(Lsyl lzoMostD (iand (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,np) (iand (sylc pMulNat ,nc ,np) (sylc pMulNat ,nd ,np)))
						(iand ,(pth 'anl 'anl 'anl 'anr) (mEqTrd (opsSym (Daddmul ,nc ,nd ,np)) (Lsyl lzoMulC ,(snd 'anr)))))))))
		(theorem F lzoMost ((W P C class)) #"((pNat W /\ paLT W P) /\ pNat P) /\ (pNat C /\ paLT C u100) -> paLT (pAdd W (pMul C P)) (pMul u100 P)" (named '(!! lzoMostAt d)))

		# the next octet goes to the word
		(theorem F lzoGrow ((M P W C R G class))
			#"((pNat M /\ lz_top M P) /\ (pNat W /\ paLT W P)) /\ ((pNat C /\ paLT C u100) /\ bytes_seq R G) -> io_cat (mem_raw_le (ms M) (pAdd W (pMul C P))) R = io_cat (mem_raw_le M W) (seq_cons C R)"
			(let ((oct (fst 'anr)) (r (snd 'anr)))
				`(mEqTrd (Lsyl ioCatC (iand (Lsyl lz_topAt (iand ,(pth 'anl 'anl 'anr) (iand ,(snd 'anl) ,oct))) ,refl))
					(mEqTrd (Lsyl lz_catAssoc (iand (iand (Lsyl x_seqView (Lsyl lzxLeSeq (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anr 'anl)))) (Lsyl lzxOneSeq ,oct)) ,r))
						(Lsyl ioCatC (iand ,refl (mEqTrd (Lsyl lz_consCat (iand ,oct (iand (La1i bytes_emptySeq) ,r))) (Lsyl lzxConsC (Lsyl ioCatNilL ,r)))))))))

		# -- The room

		(def F local lzoEights ((X class) (dummy a set)) wff #"E. a (finiteNat a /\ X = pMul u8 a)")
		(theorem F lzoEightsE ((X class) (bound a set)) #"lzoEights X -> E. a (finiteNat a /\ X = pMul u8 a)" 'Lid)
		(theorem F lzoEightsI ((X class) (bound a set)) #"E. a (finiteNat a /\ X = pMul u8 a) -> lzoEights X" 'Lid)
		(theorem F lzoMulR ((A B class)) #"A = B -> pMul u8 A = pMul u8 B" (proof (by congr)))
		(theorem F lzoEightsAt ((X A class) (bound a set)) #"pNat A /\ X = pMul u8 A -> lzoEights X"
			`(!! opsUseNat a anl (Lsyl (!! lzoEightsI a) (Lsyl (!! iex a) (iand ,(fst 'anr) (mEqTrd ,(snd 'anl) (Lsyl lzoMulR (opsSym ,(snd 'anr)))))))))
		(theorem F lzoEightsOf ((X A class)) #"pNat A /\ X = pMul u8 A -> lzoEights X" (named '(!! lzoEightsAt a)))
		(theorem F lzoEightsNext ((X class) (bound a set)) #"lzoEights X -> lzoEights (pAdd u8 X)"
			(uses '(a) '(!! lzoEightsE a) `(Lsyl lzoEightsOf (iand (Lsyl pSuccNat (Lsyl indNatCv ,(fst 'anr)))
				(mEqTrd (sylc pAddEq ,refl ,(snd 'anr)) (opsSym (Lsyl lzoEight (Lsyl indNatCv ,(fst 'anr)))))))))
		(theorem F lzoEightsMore ((X class)) #"lzoEights X -> lzoEights (pAdd u8 X)" (named '(!! lzoEightsNext a)))
		(def F local lzoRoom ((N I M L class)) wff #"(lzoEights N /\ lzoEights I) /\ (paLT N (pow2 u40) /\ paLT (pAdd (pAdd I M) L) N)")
		(define nats "((pNat I /\\ pNat M) /\\ pNat L)")
		(theorem F lzoApart ((A D I N M L class)) #"(((pNat A /\ pNat D) /\ (pNat M /\ pNat L)) /\ (I = pMul u8 A /\ N = pMul u8 D)) /\ ~ paLT A D -> ~ paLT (pAdd (pAdd I M) L) N" (proof (by lia :cert ((1 1) (2 8) (0 -1)))))
		(theorem F lzoFit ((A D I N class)) #"((pNat A /\ pNat D) /\ (I = pMul u8 A /\ N = pMul u8 D)) /\ paLT A D -> ~ paLT N (pAdd I u8)" (proof (by lia :cert ((0 1) (2 8) (1 -1)))))
		(theorem F lzoFitsAt ((N I M L class) (bound a d set)) (str "(pNat M /\\ pNat L) /\\ lzoRoom N I M L -> ~ paLT N (pAdd I u8)")
			(uses '(a) `(Lsyl (!! lzoEightsE a) ,(pth 'anr 'anl 'anr)) (uses '(d) `(Lsyl (!! lzoEightsE d) (Lsyl ,(pth 'anr 'anl 'anl) anl))
				(let ((both `(iand (Lsyl indNatCv ,(fst (at 2 1))) (Lsyl indNatCv ,(fst 'anr)))) (are `(iand ,(snd (at 2 1)) ,(snd 'anr))))
					`(Lsyl lzoFit (iand (iand ,both ,are)
						(Lmpd (Lsyl ,(pth 'anr 'anr 'anr) ,(up 2)) (con4d (Lsyl (exp lzoApart) (iand (iand ,both ,(fst (up 2))) ,are))))))))))
		(theorem F lzoFits ((N I M L class)) (str "(pNat M /\\ pNat L) /\\ lzoRoom N I M L -> ~ paLT N (pAdd I u8)") (named '(!! lzoFitsAt a d)))
		(theorem F lzoUnderSum ((I M L class)) (str nats " -> ~ paLT (pAdd (pAdd I M) L) I") (proof (by lia)))
		(theorem F lzoUnder ((I X N Z class)) #"((pNat I /\ pNat X) /\ (pNat N /\ pNat Z)) /\ (~ paLT X I /\ (paLT X N /\ paLT N Z)) -> paLT I Z" (proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(theorem F lzoRoomBits ((N I M L class)) (str nats " /\\ (pNat N /\\ lzoRoom N I M L) -> yb_bits u40 I")
			`(iand (La1i skxOk64) (iand ,(pth 'anl 'anl 'anl) (Lsyl lzoUnder (iand
				(iand (iand ,(pth 'anl 'anl 'anl) (sylc pAddNat (sylc pAddNat ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr)) ,(snd 'anl))) (iand ,(fst 'anr) (La1i word_powNat)))
				(iand (Lsyl lzoUnderSum anl) (iand ,(pth 'anr 'anr 'anr 'anr) ,(pth 'anr 'anr 'anr 'anl))))))))
		(theorem F lzoRoomC ((N I J M K L G class)) #"pAdd (pAdd I M) L = pAdd (pAdd J K) G -> (paLT (pAdd (pAdd I M) L) N <-> paLT (pAdd (pAdd J K) G) N)" (proof (by congr)))
		(theorem F lzoSumMore ((I M L class)) (str nats " -> pAdd (pAdd I (ms M)) L = pAdd (pAdd I M) (ms L)") (proof (by lia)))
		(theorem F lzoRoomMore ((N I M L class)) (str nats " /\\ lzoRoom N I M (ms L) -> lzoRoom N I (ms M) L")
			`(iand ,(fst 'anr) (iand ,(pth 'anr 'anr 'anl) (mpbird (Lsyl lzoRoomC (Lsyl lzoSumMore anl)) ,(pth 'anr 'anr 'anr)))))
		(theorem F lzoSumNext ((I M L class)) (str nats " /\\ ms M = u8 -> pAdd (pAdd (pAdd u8 I) mz) L = pAdd (pAdd I M) (ms L)") (proof (by lia :cert ((0 -1)))))
		(theorem F lzoRoomNext ((N I M L class)) (str "(" nats " /\\ ms M = u8) /\\ lzoRoom N I M (ms L) -> lzoRoom N (pAdd u8 I) mz L")
			`(iand (iand ,(pth 'anr 'anl 'anl) (Lsyl lzoEightsMore ,(pth 'anr 'anl 'anr)))
				(iand ,(pth 'anr 'anr 'anl) (mpbird (Lsyl lzoRoomC (Lsyl lzoSumNext anl)) ,(pth 'anr 'anr 'anr)))))

		# -- The induction

		(define (given l) (str #"(((sx_isOTerm K /\ (sx_isNat i /\ sx_isNat w)) /\ (lzoLayer s m /\ paLT (natv w) (pow2 (pMul u8 m)))) /\ (x_seq e /\ (pNat N /\ lzoRoom N (natv i) m (natv (list_len " l ")))))"))
		(define (go l)
			(str (given l) " -> lz_pour I T P X M B N e (natv i) (io_cat (mem_raw_le m (natv w)) (sxd_bytes " l ")) (yod_term K) (yod_term (s_lz_octets " l " i s w K))"))
		(def F local lzoGo ((I T P X M B N K L i s w m e class)) wff (go "L"))
		(theorem F lzoGoC ((I T P X M B N K L G S W A E class) (i s w m e set))
			#"(i = G /\ s = S) /\ ((w = W /\ m = A) /\ e = E) -> (lzoGo I T P X M B N K L i s w m e <-> lzoGo I T P X M B N K L G S W A E)" (proof (by congr)))
		(def F local lzoAll ((I T P X M B N K L class) (dummy i s w m e set)) wff #"A. i A. s A. w A. m A. e lzoGo I T P X M B N K L i s w m e")
		(theorem F lzoAllE ((I T P X M B N K L class) (bound i s w m e set)) #"lzoAll I T P X M B N K L -> lzoGo I T P X M B N K L i s w m e" (all-of '(i s w m e) 'Lid))
		(theorem F lzoAllI ((I T P X M B N K L class) (bound i s w m e set) (h #"lzoGo I T P X M B N K L i s w m e")) #"lzoAll I T P X M B N K L"
			(foldr (λ (x p) `(!! ax_gen ,x ,p)) 'h '(i s w m e)))
		(theorem F lzoAllD ((Q wff) (I T P X M B N K L class) (bound i s w m e set) (h #"Q -> lzoGo I T P X M B N K L i s w m e")) #"Q -> lzoAll I T P X M B N K L"
			(foldr (λ (x p) `(!! iald ,x ,p)) 'h '(i s w m e)))
		(theorem F lzoAllC ((I T P X M B N K L G class)) #"L = G -> (lzoAll I T P X M B N K L <-> lzoAll I T P X M B N K G)" (proof (by congr)))
		(theorem F lzoAt ((I T P X M B N K L G S W A E class) (bound i s w m e set))
			#"lzoAll I T P X M B N K L /\ (((sx_isNat G /\ sx_isNat S) /\ (sx_isNat W /\ pNat A)) /\ x_seq E) -> lzoGo I T P X M B N K L G S W A E"
			`(!! opsUse i (Lsyl sx_indSet ,(pth 'anr 'anl 'anl 'anl)) (!! opsUse s (Lsyl sx_indSet ,(pth (up 1) 'anr 'anl 'anl 'anr))
				(!! opsUse w (Lsyl sx_indSet ,(pth (up 2) 'anr 'anl 'anr 'anl)) (!! opsUse m (Lsyl abpD_natSet ,(pth (up 3) 'anr 'anl 'anr 'anr))
					(!! opsUse e (Lsyl lzSet ,(pth (up 4) 'anr 'anr))
						(mpbid (Lsyl lzoGoC (iand (iand ,(at 5 1) ,(at 5 2)) (iand (iand ,(at 5 3) ,(at 5 4)) ,(at 5 5)))) (Lsyl (!! lzoAllE i s w m e) ,(fst (up 5))))))))))
		(theorem F lzoGoAt ((I T P X M B N K L G S W A E class))
			#"lzoAll I T P X M B N K L /\ (((sx_isNat G /\ sx_isNat S) /\ (sx_isNat W /\ pNat A)) /\ x_seq E) -> lzoGo I T P X M B N K L G S W A E" (named '(!! lzoAt i s w m e)))
		(theorem F lzoPourC ((I T P X M B N E V U Q G J F D class)) #"V = U /\ (Q = G /\ F = D) -> (lz_pour I T P X M B N E V Q J F <-> lz_pour I T P X M B N E U G J D)" (proof (by congr)))
		(theorem F lzoTermC ((A B class)) #"A = B -> yod_term A = yod_term B" (proof (by congr)))
		(theorem F lzoLeX ((K X Y class)) #"X = Y -> mem_raw_le K X = mem_raw_le K Y" (proof (by congr)))
		(theorem F lzoLenC1 ((N I M L G class)) #"L = G -> (lzoRoom N I M L <-> lzoRoom N I M G)" (proof (by congr)))
		(theorem F lzoRoomIC ((N I J M L class)) #"I = J -> (lzoRoom N I M L <-> lzoRoom N J M L)" (proof (by congr)))

		# the parts of the premise GIVEN, from a proof of it
		(define g-k '(anl anl anl)) (define g-i '(anl anl anr anl)) (define g-w '(anl anl anr anr)) (define g-layer '(anl anr anl)) (define g-less '(anl anr anr))
		(define g-e '(anr anl)) (define g-n '(anr anr anl)) (define g-room '(anr anr anr))
		(theorem F lzoUnder8 ((M class)) #"pNat M /\ paLT M u8 -> ~ paLT u8 M" (proof (by lia :cert ((0 1)))))
		(theorem F lzoOver ((M class)) #"pNat M /\ paLT M u8 -> pNat M /\ ~ paLT u8 M" '(iand anl lzoUnder8))
		(theorem F lzoNotOver8 ((M class)) #"pNat M /\ ms M = u8 -> ~ paLT u8 (ms M)" (proof (by lia :cert ((0 1)))))
		(theorem F lzoLeK ((K J X class)) #"K = J -> mem_raw_le K X = mem_raw_le J X" (proof (by congr)))
		(theorem F lzoLess0 () #"paLT (natv sx_Z) (pow2 (pMul u8 mz))"
			`(mpbir (ax_mp natv_Z word_ltCongL) (ax_mp (ax_mp ,(bkM-nat 0) (ax_mp ,(bkM-nat 8) pMulNat)) abpT_pwPos)))
		(define natv-set 'sxd_natvSet)
		(theorem F lzoTermSet ((X class)) #"ws_isSet (yod_term X)" 'sxd_trSet)
		(theorem F lzoGoE ((I T P X M B N K L i s w m e class)) (str "lzoGo I T P X M B N K L i s w m e -> (" (go "L") ")") 'Lid)
		(define term-set 'lzoTermSet)
		(define (natv-nat p) `(Lsyl natvNat ,p))
		(define (len-nat l) (natv-nat `(sylc list_lenTy ,l (La1i sxt_NatSized))))
		# G gives the parts of GIVEN and LEN the length's type: that the room is enough for a word, and that I is one
		(define (in-room g len room)
			(let ((nm (pth (g g-layer) 'anr 'anl 'anl)))
				(values `(Lsyl lzoFits (iand (iand ,nm ,len) ,room))
					`(Lsyl lzoRoomBits (iand (iand (iand ,(natv-nat (g g-i)) ,nm) ,len) (iand ,(g g-n) ,room))))))
		(define (call-sets g) (map (λ (p) (set-of p)) (list (g g-i) (pth (g g-layer) 'anl 'anl) (g g-w) (g g-k))))
		(define (facts-with start more) (fold (λ (p q) `(iand ,p ,q)) start more))

		(theorem F lzoStepNil ((I T P X M B N K i s w m e class)) (go "sx_Nil")
			(let* ((g (λ (path) (apply pth path))) (nm (pth (g g-layer) 'anr 'anl 'anl)) (under-8 `(Lsyl lzoOver ,(pth (g g-layer) 'anr 'anl))) (w-nat (natv-nat (g g-w))))
				(lets ((fits bits (in-room g (len-nat '(La1i sx_isList_Nil)) (g g-room))))
					`(mpbird (Lsyl lzoPourC (iand ,refl (iand
							(Lsyl ioCatNil (iand (Lsyl x_seqView (Lsyl lzxLeSeq (iand ,nm ,w-nat))) (La1i sxd_bytesNil)))
							,(tr `(Lsyl lzoTermC (Lsyl lzoNil ,(facts-with nil-sized (call-sets g)))) `(Lsyl lz_termPut (iand (iand ,(g g-i) ,(g g-w)) ,(g g-k)))))))
						(Lsyl (lz_pourEnd ,natv-set ,natv-set ,term-set) (iand
							(iand ,(g g-e) (iand (iand ,bits (Lsyl lzoBits (iand (iand ,w-nat ,under-8) ,(g g-less)))) ,fits))
							,under-8))))))

		(theorem F lzoStepCons ((I T P X M B N K C R i s w m e class))
			(str "((C e. abs_byte /\\ sx_isList abs_byte R) /\\ lzoAll I T P X M B N K R) /\\ " (go "(sx_Cons C R)"))
			(let* ((g (λ (path) (apply pth (cons 'anr path)))) (byte `(Lsyl abs_byteE ,(pth 'anl 'anl 'anl))) (list-r `(Lsyl abs_octSeq ,(pth 'anl 'anl 'anr)))
					(nc (fst byte)) (oct `(iand ,(natv-nat nc) ,(snd byte))) (r (fst list-r)) (r-seq (snd list-r)) (nr (len-nat r))
					(layer (g g-layer)) (ns (pth layer 'anl 'anl)) (nm (pth layer 'anr 'anl 'anl)) (nw (g g-w)) (ni (g g-i)) (wn (natv-nat nw))
					(len (tr `(Lsyl natvEq (Lsyl lzoLenC ,(consed 'sxt_NatSized `(Lsyl sx_isNat_el ,nc) r))) `(Lsyl sxa_incV (sylc list_lenTy ,r (La1i sxt_NatSized)))))
					(room `(mpbid (Lsyl lzoLenC1 ,len) ,(g g-room)))
					(v `(sylc nat_addTy ,nw (sylc nat_shlTy ,nc ,ns))) (vn (natv-nat v)) (v-is `(Lsyl lzoValue (iand (iand ,nw ,nc) ,layer)))
					(grown (tr `(Lsyl ioCatC (iand ,refl (sylc sxd_bytesCons ,nc ,r)))
							(sym (tr `(Lsyl ioCatC (iand (Lsyl lzoLeX ,v-is) ,refl))
								`(Lsyl lzoGrow (iand (iand (iand ,nm ,(snd (snd layer))) (iand ,wn ,(g g-less))) (iand ,oct ,r-seq)))))))
					(v-less `(mpbird (Lsyl word_ltCongL ,v-is) (mpbird (Lsyl ordLtCongR (Lsyl lzoPowMore ,nm))
							(Lsyl lzoMost (iand (iand (iand ,wn ,(g g-less)) (La1i word_powNat)) ,oct)))))
					(facts (facts-with (consed 'sxt_NatSized `(Lsyl sx_isNat_el ,nc) r) (call-sets g)))
					(nats `(iand (iand ,(natv-nat ni) ,nm) ,nr))
					(ih (λ (i s w m e given) `(Lmpd ,given (Lsyl lzoGoE (Lsyl lzoGoAt (iand ,(under (pth 'anl 'anr)) (iand (iand (iand ,i ,s) (iand ,w ,m)) ,e)))))))
					(next `(sylc nat_addTy ,(natn 8) ,(under ni))) (next-is (tr `(sylc sxa_addV ,(natn 8) ,(under ni)) `(sylc pAddEq ,(val 8) ,refl)))
					(rest (mp* 's_lz_octetsTy (under r) next (natn 0) (natn 0) (under (g g-k))))
					(more
						(ih (under ni) `(sylc nat_addTy ,(natn 8) ,(under ns)) (under v) `(Lsyl pSuccNat ,(under nm)) (under (g g-e))
							`(iand
								(iand (iand ,(under (g g-k)) (iand ,(under ni) ,(under v))) (iand (Lsyl lzoLayerMore (iand ,(under layer) anr)) ,(under v-less)))
								(iand ,(under (g g-e)) (iand ,(under (g g-n)) (Lsyl lzoRoomMore (iand ,(under nats) ,(under room)))))))))
				(lets ((fits bits (in-room g (natv-nat `(mpbird (Lsyl sx_indCong ,(tr `(Lsyl lzoLenC ,(consed 'sxt_NatSized `(Lsyl sx_isNat_el ,nc) r)) refl)) (Lsyl nat_incTy (sylc list_lenTy ,r (La1i sxt_NatSized)))))
								(g g-room)))
						(e1 `(Lsyl ioCatSeq (iand ,(under (g g-e)) (Lsyl lzxLeSeq (iand (La1i ,(bkM-nat 8)) ,(under vn)))))))
					`(Lmpd (sylc ordSuccBound ,nm ,(pth layer 'anr 'anl 'anr)) (eord
						(exp (mpbird
							(Lsyl lzoPourC (iand ,refl (iand
								,(tr (under grown) `(Lsyl ioCatC (iand (Lsyl lzoLeK anr) ,refl)))
								,(tr `(Lsyl lzoTermC (Lsyl lzoFull (iand ,(under facts) (mpbird (sylc sxa_eqV ,(under ns) ,(natn 56)) (Lsyl lzoLast (iand ,(under layer) anr))))))
									`(Lsyl lz_termPut (iand (iand ,(under ni) ,(under v)) ,rest))))))
							(Lsyl (lz_pourFull ,natv-set ,natv-set ,term-set) (iand
								(iand
									(iand ,(under (g g-e)) (iand
										(iand ,(under bits) (Lsyl lzoBits (iand (iand ,(under vn) (iand (Lsyl pSuccNat ,(under nm)) (Lsyl lzoNotOver8 (iand ,(under nm) anr)))) ,(under v-less))))
										,(under fits)))
									,(under r-seq))
								(mpbid
									(Lsyl lzoPourC (iand ,(tr next-is `(Daddcom (La1i ,(bkM-nat 8)) ,(under (natv-nat ni))))
										(iand ,(tr `(Lsyl ioCatC (iand (Lsyl lzxLeNone ,(natv-nat (natn 0))) ,refl)) `(Lsyl ioCatNilL ,(under r-seq))) ,refl)))
									,(ih next (natn 0) (natn 0) `(La1i ,(bkM-nat 0)) e1
										`(iand
											(iand (iand ,(under (g g-k)) (iand ,next ,(natn 0))) (La1i (iani lzoLayer0 lzoLess0)))
											(iand ,e1 (iand ,(under (g g-n)) (mpbird (Lsyl lzoRoomIC ,next-is) (Lsyl lzoRoomNext (iand (iand ,(under nats) anr) ,(under room)))))))))))))
						(exp (mpbird
							(Lsyl lzoPourC (iand ,refl (iand ,(under grown)
								(Lsyl lzoTermC (Lsyl lzoMore (iand ,(under facts)
									(mtbird (sylc sxa_eqV ,(under ns) ,(natn 56)) (Lsyl lzoNotYet (iand ,(under layer) anr)))))))))
							,more)))))))
		(theorem F lzoNilGo ((I T P X M B N K i s w m e class)) #"lzoGo I T P X M B N K sx_Nil i s w m e" 'lzoStepNil)
		(theorem F lzoConsGo ((I T P X M B N K C R i s w m e class))
			#"(C e. abs_byte /\ sx_isList abs_byte R) /\ lzoAll I T P X M B N K R -> lzoGo I T P X M B N K (sx_Cons C R) i s w m e" '(exp lzoStepCons))
		(theorem F lzoAllLists ((I T P X M B N K X1 class) (bound i s w m e set)) #"sx_isList abs_byte X1 -> lzoAll I T P X M B N K X1"
			(list-ind 'lzoAllC '(!! lzoAllI i s w m e lzoNilGo) '(!! lzoAllD i s w m e lzoConsGo)))
		(theorem F lzoAllOf ((I T P X M B N K L class)) #"sx_isList abs_byte L -> lzoAll I T P X M B N K L" (named '(!! lzoAllLists i s w m e)))

		(theorem F lzoOneEight () #"u8 = pMul u8 u1" (proof (by lia)))
		(theorem F lzoPlus0 ((L class)) #"pNat L -> pAdd (pAdd u8 mz) L = pAdd u8 L" (proof (by lia)))
		(define pours-all (str #"((sx_isList abs_byte L /\ sx_isOTerm K) /\ x_seq E) /\ ((pNat D /\ N = pMul u8 D) /\ (paLT N (pow2 u40) /\ paLT (pAdd u8 (natv (list_len L))) N))"
			" -> lz_pour I T P X M B N E u8 (sxd_bytes L) (yod_term K) (yod_term (s_lz_octets L " (digits 8) " sx_Z sx_Z K))"))
		(theorem F pub lz_octetsPour ((I T P X M B N E K L D class)) pours-all
			(let* ((l (pth 'anl 'anl 'anl)) (nats `(Lsyl abs_octSeq ,l)) (k (pth 'anl 'anl 'anr)) (e (snd 'anl)))
				`(mpbid (Lsyl lzoPourC (iand ,(val 8) (iand ,(tr `(Lsyl ioCatC (iand (Lsyl lzxLeNone ,(natv-nat (natn 0))) ,refl)) `(Lsyl ioCatNilL ,(snd nats))) ,refl)))
					(Lmpd
						(iand
							(iand (iand ,k (iand ,(natn 8) ,(natn 0))) (La1i (iani lzoLayer0 lzoLess0)))
							(iand ,e (iand (mpbird (Lsyl bNatCong ,(pth 'anr 'anl 'anr)) (sylc pMulNat (La1i ,(bkM-nat 8)) ,(pth 'anr 'anl 'anl)))
								(mpbird (Lsyl lzoRoomIC ,(val 8)) (iand
									(iand (Lsyl lzoEightsOf ,(fst 'anr)) (La1i (ax_mp (iani ,(bkM-nat 1) lzoOneEight) lzoEightsOf)))
									(iand ,(pth 'anr 'anr 'anl) (mpbird (Lsyl word_ltCongL (Lsyl lzoPlus0 ,(len-nat (fst nats)))) ,(pth 'anr 'anr 'anr))))))))
						(Lsyl lzoGoE (Lsyl lzoGoAt (iand (Lsyl lzoAllOf ,l) (iand (La1i (iani (iani ,(is-nat 8) ,(is-nat 0)) (iani ,(is-nat 0) ,(bkM-nat 0)))) ,e))))))))
))
