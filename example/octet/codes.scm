(define-library (example octet codes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (e2e count) F) e2e/count:)
		(prefix (only (example octet ty) F) example/octet/ty:)
		(only (example octet defs) ex-set)
		(only (backend amd64 step unfold) unfold)
		(only (model amd64 mem sem) bkM-add bkM-nat)
		(only (frontend wasm instr xcompile) fex-inj fex-or fex-negX))
	(export F)
	(begin
		(define F (unit "example/octet/codes"))
		(import-unit F e2e/count:F)
		(import-unit F example/octet/ty:F)
		# The code lists reachable in `ex_mod`
		(def F local ex_code ((A class)) wff
			#"A = fe_cInvoke \/ A = mz \/ A = fe_cRet \/ A = ex_c1 \/ A = ex_c2 \/ A = ex_c3 \/ A = ex_c4 \/ A = ex_c5 \/ A = ex_c6 \/ A = ex_c7 \/ A = ex_c8 \/ A = ex_c9 \/ A = ex_c10 \/ A = ex_c11 \/ A = ex_c12")
		(define n 15)
		(theorem F ex_codeCong ((A B class)) #"A = B -> (ex_code A <-> ex_code B)" (proof (by cong)))
		# `ws_isSet ex_ck` from the set proof of its rest `ex_c(k+1)`
		(define (rest-set k)
			(map (λ (i) (list (list (string->symbol (string-append "ex_c" (number->string i))))
					(string->symbol (string-append "ex_c" (number->string i) "S"))))
				(if (< k 12) (list (+ k 1)) '())))
		(tactic F cset
			(λ (goal ctx args cert)
				(let* ((env (get ctx 'env #f)) (name (symbol->string (car (cadr goal)))))
					(values (ex-set env (rest-set (string->number (substring name 4 (string-length name)))) (unfold env (cadr goal) 0)) #f))))
		(theorem F ex_c12S () #"ws_isSet ex_c12" (proof (by cset)))
		(theorem F ex_c11S () #"ws_isSet ex_c11" (proof (by cset)))
		(theorem F ex_c10S () #"ws_isSet ex_c10" (proof (by cset)))
		(theorem F ex_c9S () #"ws_isSet ex_c9" (proof (by cset)))
		(theorem F ex_c8S () #"ws_isSet ex_c8" (proof (by cset)))
		(theorem F ex_c7S () #"ws_isSet ex_c7" (proof (by cset)))
		(theorem F ex_c6S () #"ws_isSet ex_c6" (proof (by cset)))
		(theorem F ex_c5S () #"ws_isSet ex_c5" (proof (by cset)))
		(theorem F ex_c4S () #"ws_isSet ex_c4" (proof (by cset)))
		(theorem F ex_c3S () #"ws_isSet ex_c3" (proof (by cset)))
		(theorem F ex_c2S () #"ws_isSet ex_c2" (proof (by cset)))
		(theorem F ex_c1S () #"ws_isSet ex_c1" (proof (by cset)))
		# The only successor of code `k` with opcode `op` is its rest, code `r`
		(define (succ op k r rest)
			(define (off group at) `(Lsyl (absurd ,(fex-negX op k group)) ,at))
			`(eori (eori (eori (Lsyl ,(fex-inj r n) (mEqTrd Lid (La1i ,rest))) ,(off '(12 13) 'anl)) ,(off '(15) 'anl)) ,(off '(14) 'anll)))
		(define (next k r set) (succ 'fex_op k r `(fex_set fex_rest ,set)))
		(define c32 0) (define s32 4) (define load 18) (define store 19)
		(theorem F ex_succInvoke ((d set)) #"fe_succ fe_cInvoke d -> ex_code d" (next 16 2 'fex_sMz))
		(theorem F ex_succMz ((d set)) #"fe_succ mz d -> ex_code d" (succ 'fex_opMz 0 2 '(fex_set fex_sndMz fex_sMz)))
		(theorem F ex_succRet ((d set)) #"fe_succ fe_cRet d -> ex_code d" (next 17 2 'fex_sMz))
		(theorem F ex_succ1 ((d set)) #"fe_succ ex_c1 d -> ex_code d" (next c32 5 'ex_c2S))
		(theorem F ex_succ2 ((d set)) #"fe_succ ex_c2 d -> ex_code d" (next c32 6 'ex_c3S))
		(theorem F ex_succ3 ((d set)) #"fe_succ ex_c3 d -> ex_code d" (next store 7 'ex_c4S))
		(theorem F ex_succ4 ((d set)) #"fe_succ ex_c4 d -> ex_code d" (next c32 8 'ex_c5S))
		(theorem F ex_succ5 ((d set)) #"fe_succ ex_c5 d -> ex_code d" (next load 9 'ex_c6S))
		(theorem F ex_succ6 ((d set)) #"fe_succ ex_c6 d -> ex_code d" (next c32 10 'ex_c7S))
		(theorem F ex_succ7 ((d set)) #"fe_succ ex_c7 d -> ex_code d" (next s32 11 'ex_c8S))
		(theorem F ex_succ8 ((d set)) #"fe_succ ex_c8 d -> ex_code d" (next load 12 'ex_c9S))
		(theorem F ex_succ9 ((d set)) #"fe_succ ex_c9 d -> ex_code d" (next load 13 'ex_c10S))
		(theorem F ex_succ10 ((d set)) #"fe_succ ex_c10 d -> ex_code d" (next c32 14 'ex_c11S))
		(theorem F ex_succ11 ((d set)) #"fe_succ ex_c11 d -> ex_code d" (next s32 15 'ex_c12S))
		(theorem F ex_succ12 ((d set)) #"fe_succ ex_c12 d -> ex_code d" (next load 2 'fex_sMz))
		(theorem F ex_codeSucc ((c d set)) #"ex_code c -> fe_succ c d -> ex_code d"
			(fex-or (map (λ (s) `(exp (Lsyl ,s (mpbid (Lsyl fex_succCong anl) anr))))
				'(ex_succInvoke ex_succMz ex_succRet ex_succ1 ex_succ2 ex_succ3 ex_succ4 ex_succ5 ex_succ6 ex_succ7 ex_succ8
					ex_succ9 ex_succ10 ex_succ11 ex_succ12))))
		# A function body is that of the module's function, or empty
		(theorem F ex_bodyCode ((i set)) #"ex_code (fe_set (ws_body (fe_fn ex_mod i)))"
			(let
				((fn `(Lsyl ,(fex-inj 4 n) (mEqTrd (Lsyl r34c_bodyCong (mEqTrd (mEqTrd (La1i (ws_atEq ws_getFuncs mEqId)) (bkS_Tsyl3 ws_atVal (La1i ex_fsSeq) (mpbid (La1i (seq_edgeCong ws_getFuncs)) anl) (La1i mEqId))) anr)) (La1i (fex_set ws_getBody ex_c1S))))))
				(with-dummies () `(cases
					(!! eex f @ Lmpd ex_fCases (exp ,fn))
					(Lsyl ,(fex-inj 2 n) (mEqTrd (Lsyl r34c_bodyCong r34c_atNone) (La1i (fex_set fex_bodyMz fex_sMz))))))))
		(theorem F ex_codeRoot ((d set)) #"fe_root ex_mod d -> ex_code d"
			(with-dummies () `(eori (eori (eori ,(fex-inj 1 n) ,(fex-inj 2 n)) ,(fex-inj 3 n)) (!! eex i @ mpbird ex_codeCong (La1i ex_bodyCode)))))
		# The part of a closed set that the predicate separates is closed
		(theorem F ex_subCode ((c set)) #"c ec. fe_sub ex_mod -> ex_code c"
			(let*
				((at (λ (v sep) `(Lsyl (! get w ,v _ _ (bi1d (bieqd elemEq (aneqd elemEq (Lsyl ex_codeCong (bi2i mSetEq)))))) ,sep)))
					(elem `(mpbid ,(at 'e '(Lsyl (Lsyl anr anl) anll)) anlr)))
				(with-dummies () `(ax_mp (ax_mp ex_valid fg_bndAll) @ !! eex y @ Lmpd (La1i (! separate y s w (ex_code w))) @ !! opsElim s @ exp @ exp @
					Lsyl anr @ mpbid ,(at 'c '(Lsyl anr anl)) @ Lmpd
						(iand
							(!! iald d @ exp @ mpbird ,(at 'd '(Lsyl (Lsyl anr anl) anl)) (iand (sylc r34c_rootIn (Lsyl (Lsyl anl anl) anl) anr) (Lsyl ex_codeRoot anr)))
							(!! iald e @ !! iald d @ exp @ exp @ mpbird ,(at 'd '(Lsyl (Lsyl anr anl) anll))
								(iand (bkS_Tsyl3 r34c_succIn (Lsyl (Lsyl anl anl) anll) (Lsyl anl ,elem) anr) (sylc ex_codeSucc (Lsyl anr ,elem) anr))))
						(Lsyl (!! r34c_inst x) (Lsyl (bi1i r34c_subAt) anr))))))
		(def F local ex_listed ((A class)) wff #"ex_code A \/ A = fe_aEntry \/ A = fe_aZf \/ A = fe_aCp \/ A = fe_aRet")
		(theorem F ex_listedCong ((A B class)) #"A = B -> (ex_listed A <-> ex_listed B)" (proof (by cong)))
		(theorem F ex_blockCode ((j set)) #"word_below (bk_nb (r34_blocks ex_mod)) j -> ex_listed (bk_bv (r34_blocks ex_mod) j)"
			(let*
				((code (λ (at s r t) `(Lsyl ex_listedCong (mEqTrd (Lsyl bkS_ffstCong ,at) (La1i (ax_mp (ax_mp ,t (ax_mp ,r ir_pairIsSet)) (ax_mp ,s r34t_ffst)))))))
					(helper (λ (k s r t) `(mpbird ,(code 'Lid s r t) (La1i (ax_mp mEqId ,(fex-inj k 5))))))
					(cases (fex-or (list
						`(!! eex c (mpbird ,(code 'anr 'ir_setIsSet 'r34t_S0S 'r34t_tmplS) (Lsyl ,(fex-inj 1 5) (Lsyl ex_subCode anl))))
						(helper 2 'r34t_aEntS 'r34t_S0S 'fgr_bEntry) (helper 3 'r34t_aZfS 'r34t_sZfS 'r34t_tZfS)
						(helper 4 'r34t_aCpS 'r34t_sCpS 'r34t_tCpS) (helper 5 'r34t_aRetS 'r34t_S0S 'r34t_tHRetS)))))
				(with-dummies () `(Lsyl (!! eex y @ mpbid (Lsyl ex_listedCong (Lsyl bkS_ffstCong anl)) @ Lsyl (Lsyl ,cases (bi1i (!! fev_progAt c))) anr)
					(Lsyl (ax_mp ex_deep (ax_mp ex_valid r34_atProg)) Lid)))))
		(define codes '(fe_cInvoke mz fe_cRet ex_c1 ex_c2 ex_c3 ex_c4 ex_c5 ex_c6 ex_c7 ex_c8 ex_c9 ex_c10 ex_c11 ex_c12 fe_aEntry fe_aZf fe_aCp fe_aRet))
		(define m (length codes))
		(def F local ex_sum ((L N class)) class
			#"pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (pAdd (tw_one L N fe_cInvoke) (tw_one L N mz)) (tw_one L N fe_cRet)) (tw_one L N ex_c1)) (tw_one L N ex_c2)) (tw_one L N ex_c3)) (tw_one L N ex_c4)) (tw_one L N ex_c5)) (tw_one L N ex_c6)) (tw_one L N ex_c7)) (tw_one L N ex_c8)) (tw_one L N ex_c9)) (tw_one L N ex_c10)) (tw_one L N ex_c11)) (tw_one L N ex_c12)) (tw_one L N fe_aEntry)) (tw_one L N fe_aZf)) (tw_one L N fe_aCp)) (tw_one L N fe_aRet)")
		(theorem F ex_sumGrow ((L class) (bound n set)) #"tw_inj L /\ word_below (bk_nb L) n -> tw_grow (ex_listed (bk_bv L n)) (ex_sum L n) (ex_sum L (ms n))"
			(let loop ((k (- m 1))) (if (= k 0) 'tw_oneGrow `(tw_growAdd ,(loop (- k 1)) tw_oneGrow))))
		(theorem F ex_sumNat ((L N class)) #"pNat (ex_sum L N)"
			(let loop ((k (- m 1))) (if (= k 0) 'tw_oneNat `(ax_mp tw_oneNat (ax_mp ,(loop (- k 1)) pAddNat)))))
		(theorem F ex_sumCap ((G wff) (L N class)) #"G -> ws_le (ex_sum L N) (Tb1 (Tb1 (Tb0 (Tb0 u1))))"
			(let loop ((k m))
				(if (= k 1) '(La1i tw_oneLe)
					(let ((nat (let sum ((i (- k 1))) (if (= i 1) 'tw_oneNat `(ax_mp tw_oneNat (ax_mp ,(sum (- i 1)) pAddNat))))))
						`(mpbid (La1i (ordLtCongR (Tsuceq ,(bkM-add (- k 1) 1))))
							(tm_addLe (La1i ,nat) (La1i tw_oneNat) (La1i ,(bkM-nat (- k 1))) (La1i ,(bkM-nat 1)) ,(loop (- k 1)) (La1i tw_oneLe)))))))
		# With all codes listed and no code twice, `n` blocks have `n` codes
		(def F local ex_all ((L class) (dummy j set)) wff #"A. j (word_below (bk_nb L) j -> ex_listed (bk_bv L j))")
		(def F local ex_count ((L X class)) wff #"ws_le X (bk_nb L) -> ws_le X (ex_sum L X)")
		(theorem F ex_oneCong ((L M N X class)) #"M = N -> tw_one L M X = tw_one L N X" (proof (by cong)))
		(theorem F ex_countCong ((L X Y class)) #"X = Y -> (ex_count L X <-> ex_count L Y)"
			`(imeqd word_ltCongL (sylc ws_leCong Lid ,(let loop ((k (- m 1))) (if (= k 0) 'ex_oneCong `(Taddeqd ,(loop (- k 1)) ex_oneCong))))))
		(theorem F ex_allAt ((L class) (bound n set)) #"ex_all L -> word_below (bk_nb L) n -> ex_listed (bk_bv L n)" (with-dummies () '(!! eal n)))
		(theorem F ex_countStep ((L class) (bound y set)) #"(tw_inj L /\ ex_all L) /\ pNat y -> ex_count L y -> ex_count L (ms y)"
			(let*
				((ny '(Lsyl anr anll)) (nN '(La1i bkL_lenNat)) (nS '(La1i ex_sumNat)) (lt `(mpbid (sylc ordSucc ,ny ,nN) anr)) (below `(iand (Lsyl bkS_Tfin ,ny) ,lt)))
				`(exp @ exp @ fgl_nLeTr (Lsyl pSuccNat ,ny) (La1i (pSuccNat ex_sumNat))
					(mpbird (sylc ordSucc ,ny (Lsyl pSuccNat ,nS)) (Lmpd (bkS_Tsyl3 tm_ltWs ,ny ,nN ,lt) anlr))
					(Lmpd (sylc ex_allAt (Lsyl anr (Lsyl anl anll)) ,below) (Lsyl (Lsyl anr anr) (Lsyl ex_sumGrow (iand (Lsyl anl (Lsyl anl anll)) ,below)))))))
		(theorem F ex_nbLe ((L class)) #"tw_inj L /\ ex_all L -> ws_le (bk_nb L) (Tb1 (Tb1 (Tb0 (Tb0 u1))))"
			(with-dummies () '(fgl_nLeTr (La1i bkL_lenNat) (La1i ex_sumNat)
				(Lmpd (fgl_leId (La1i bkL_lenNat)) (Lmpd (La1i bkL_lenNat) (!! interpIndD x y ex_countCong ex_countCong ex_countCong ex_countCong (a1d (fgc_le0 (La1i ex_sumNat))) ex_countStep)))
				ex_sumCap)))
		# 19 blocks: the 15 reachable codes and 4 helpers
		(theorem F ex_blocks () #"ws_le (bk_nb (r34_blocks ex_mod)) (Tb1 (Tb1 (Tb0 (Tb0 u1))))"
			(with-dummies () '(ax_mp (iani (ax_mp ex_deep (ax_mp ex_valid (!! r34_distinct i j))) (!! ax_gen j ex_blockCode)) ex_nbLe)))))
