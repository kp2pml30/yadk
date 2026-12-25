# The steps from a call of fd_read or fd_write: the host's answer, and the module's code behind it
(define-library (backend wasm proof returns)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example hi_program) hi-lt hi-bits)
		(only (model wasm wasm32 example body) w32ex-nset)
		(only (backend object proof tac) at ne up pth pS named)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend wasm proof tac) ex eqs same first rest set-of V Z)
		(prefix (only (backend wasm proof answers) F) backend/wasm/proof/answers:)
		(prefix (only (backend wasm proof calling) F) backend/wasm/proof/calling:)
		(prefix (only (backend wasm proof ends) F) backend/wasm/proof/ends:)
		(prefix (only (backend wasm proof grants) F) backend/wasm/proof/grants:)
		(prefix (only (backend wasm proof waits) F) backend/wasm/proof/waits:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/returns"))
		(import-unit F backend/wasm/proof/answers:F)
		(import-unit F backend/wasm/proof/calling:F)
		(import-unit F backend/wasm/proof/ends:F)
		(import-unit F backend/wasm/proof/grants:F)
		(import-unit F backend/wasm/proof/waits:F)
		(define (s . xs) (string-concatenate xs))
		(define (old p) `(Lsyl ,p anl))
		(define (elims names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define bv-set `(xSetP ,Z (xSetN bwd_nat40)))
		(define let-sets '((ax_mp sxd_opSet Lid) sxd_natvSet (ax_mp sxd_trSet Lid)))

		# -- Numbers

		(theorem F bwd_wordNat ((w set) (bound a y set)) "paLT w u100000000 -> pNat w"
			(named `(Lmpd Lid (Lcom12 (!! eex d1 (Lcom12 (exp (Lsyl (!! bwd_predNat a y)
				(Lmpd (mpbird (Lsyl bNatCong ,rest) (La1i ,(lia-nat (expt 2 32)))) (Lmpd (Lsyl indNatCv ,first)
					(Lsyl pAddNatL (mpbird (Lsyl (noteqd Teqeq1) ,rest) (La1i ,(ne (expt 2 32) 0))))))))))))))
		(theorem F bwd_lowBits ((U class) (z set)) "paRem U u100000000 z -> yb_bits u20 z" `(sylc w32ex_bits32 (Lsyl (!! bwd_wordNat a y) anl) anl))
		(theorem F bwd_lowSame ((U class) (z set)) #"paRem U u100000000 z /\ yb_bits u20 U -> z = U"
			(lets ((big '(La1i (mpbi (bNatCong w32ex_pow32) word_powNat))) (nU (pth 'anr 'anr 'anl)))
				(mp* 'word_remUnique big `(Lsyl ,(pth 'bwd_lowBits 'anr 'anl) anl) nU 'anl
					(mp* 'word_remSmall big nU `(mpbid (Lsyl ordLtCongR (La1i w32ex_pow32)) ,(pth 'anr 'anr 'anr))))))
		(theorem F bwd_errnoLow ((Y class)) #"pNat Y /\ ~ paLT (pAdd u40 (pAdd u8 u4)) Y -> ~ paLT word_mod64 Y" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_errnoTurn ((Y R class)) #"((pNat Y /\ pNat R) /\ paLT mz Y) /\ pAdd Y R = word_mod64 -> pAdd R Y = word_mod64 /\ paLT R word_mod64" (proof (by lia :cert (((0 1)) ((0 1) (1 1))))))
		(theorem F bwd_errorC ((R X Y class)) #"X = Y -> (wp1_errno X /\ pAdd R X = word_mod64 <-> wp1_errno Y /\ pAdd R Y = word_mod64)" (proof (by congr)))
		(theorem F bwd_errorOf ((r y set)) #"wp1_errno y /\ (pNat r /\ pAdd r y = word_mod64) -> wasip1_error r"
			(named `(iand ,(pth 'anr 'anl) (!! xPut e ,V (mpbird (Lsyl bwd_errorC anr) ,(old `(iand anl ,(pth 'anr 'anr))))))))
		(theorem F bwd_notNone ((Y class)) "paLT mz Y -> ~ Y = mz" `(Lsyl inot (exp (sylc absurd (La1i (ordIrrefl pZeroNat)) (mpbid (Lsyl ordLtCongR anr) anl)))))
		(define err-word #"((yb_bits u40 r /\ wasip1_error r) /\ (~ y = mz /\ pAdd r y = word_mod64))")
		(theorem F bwd_errWord ((y set) (bound r set)) (s "wp1_errno y -> E. r " err-word)
			(lets ((nY (pth 'anl 'anl 'anr 'anl)) (nR '(Lsyl indNatCv (Lsyl anl anr))) (turn `(Lsyl bwd_errnoTurn (iand (iand (iand ,(old nY) ,nR) ,(old (pth 'anl 'anr))) (Lsyl anr anr)))))
				(named `(Lmpd (Lsyl (!! bwd_gap r) (iand (iand ,nY (La1i ,(lia-nat (expt 2 64)))) (Lsyl bwd_errnoLow (iand ,nY anr)))) (!! eximd r (exp
					(iand (iand (Lsyl bwd_wordBits (iand ,nR (Lsyl anr ,turn))) (Lsyl bwd_errorOf (iand anl (iand ,nR (Lsyl anl ,turn)))))
						(iand ,(old `(Lsyl bwd_notNone ,(pth 'anl 'anr))) (Lsyl anl ,turn)))))))))
		(theorem F bwd_oneLow ((Y class)) "Y = u1 -> ~ paLT (pAdd u40 (pAdd u8 u4)) Y" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_oneErrno ((y set)) "y = u1 -> wp1_errno y"
			`(iand (iand (mpbird bwd_bitsAs (La1i ,(hi-bits 1))) (mpbird ordLtCongR (La1i ,(hi-lt 0 1)))) bwd_oneLow))
		(theorem F bwd_someError ((bound r y set)) #"E. r (yb_bits u40 r /\ wasip1_error r)"
			`(ax_mp tru (!! opsUse y (La1i ,(w32ex-nset 1)) (Lmpd (Lsyl (!! bwd_errWord r) (Lsyl bwd_oneErrno anr)) (La1i (!! eximi r anl))))))

		# -- The step of the bottom

		(define kind #"(sxd_op O = wasip1_read f a2 n /\ (d = mz /\ q = wp1_read) \/ sxd_op O = wasip1_write f a2 n /\ (d = u1 /\ q = wp1_write))")
		(define values #"((yb_at g f (yb_bv u40) u /\ yb_at g a2 (yb_bv u40) p) /\ yb_at g n (yb_bv u40) c)")
		(define at-let (s "(b = yb_state m g (yb_let (natv X) (sxd_op O) (sxd_term J)) /\\ (" kind #" /\ " values "))"))
		(define behind "yb_state k (yb_set g (natv X) (pr (yb_bv u40) v)) (sxd_term J)")
		(theorem F bwd_relRead ((J M U P C R N E class)) #"J = mz /\ bwd_ioRel J M U P C R N E -> wasip1_readRel M U P C R N E"
			(named `(Lmpd anr (eord (exp ,(pth 'anr 'anr)) (exp (sylc absurd (La1i ,(ne 0 1)) ,(tr (sym (old 'anl)) (pth 'anr 'anl))))))))
		(theorem F bwd_relWrite ((J M U P C R N E class)) #"J = u1 /\ bwd_ioRel J M U P C R N E -> wasip1_writeRel M U P C R E /\ N = M"
			(named `(Lmpd anr (eord (exp (sylc absurd (La1i ,(ne 1 0)) ,(tr (sym (old 'anl)) (pth 'anr 'anl)))) (exp ,(pth 'anr 'anr))))))
		(theorem F bwd_opMem ((P L O G M V N E K class)) "N = K -> (yb_op P L O G M V N E <-> yb_op P L O G M V K E)" (proof (by congr)))
		(theorem F bwd_ioStep ((P X O J class) (b m g k e t f a2 n u p c d q v set))
			(s at-let #" /\ (bwd_ioRel d m u p c v k e /\ t = " behind ") -> pr b (pr e t) e. bwd_bottom P")
			(lets ((kinds (pth 'anl 'anr 'anl)) (values (old (pth 'anl 'anr 'anr))) (rel (old (pth 'anr 'anl))))
				(named `(mpbird (Lsyl bwd_stepBy (iand ,(pth 'anl 'anl) (iand ,same ,(pth 'anr 'anr))))
					(Lsyl (!! obl_stepLetC m1 t1 x1 f1 j1 v1 n1 e1 sxd_natvSet (ax_mp sxd_opSet Lid) (ax_mp sxd_trSet Lid) (xSetP ,bv-set xSetS)) (iand
						(Lmpd ,kinds (eord
							(exp (mpbird (Lsyl abl_opOf (Lsyl anl anr)) (Lsyl abp_opFdRead (iand ,values (Lsyl bwd_relRead (iand ,(pth 'anr 'anr 'anl) ,rel))))))
							(exp ,(let ((write `(Lsyl bwd_relWrite (iand ,(pth 'anr 'anr 'anl) ,rel))))
								`(mpbird (Lsyl abl_opOf (Lsyl anl anr)) (mpbird (Lsyl bwd_opMem (Lsyl anr ,write)) (Lsyl abp_opFdWrite (iand ,values (Lsyl anl ,write)))))))))
						(La1i (xPairNe ,bv-set))))))))

		# -- What the bottom needs for its step

		(theorem F bwd_wordOne ((v x set)) "w32_val u40 v = w32_val u40 x -> v = x" `(Lsyl anr (xInjD (xSetN bwd_nat40) ,V (xSetN bwd_nat40) ,V Lid)))
		(theorem F bwd_sameWord ((L H Y T class) (v x set)) #"(bwd_locals L H /\ (ws_isSet Y /\ ws_isSet T)) /\ (yb_at H Y T v /\ yb_at H Y T x) -> v = x"
			(let ((has (λ (at) `(Lsyl anr (Lsyl bwd_localAt (iand (iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anr 'anl) (iand ,(pth 'anl 'anr 'anr) (La1i ,V)))) ,at))))))
				`(Lsyl bwd_wordOne (Lsyl bwd_hasOne (iand (Lsyl w32ex_vecOf (Lsyl bwd_localsVec ,(pth 'anl 'anl))) (iand ,(has (pth 'anr 'anl)) ,(has (pth 'anr 'anr))))))))
		(theorem F bwd_askedC ((M U P C X Y W class)) #"(X = U /\ Y = P) /\ W = C -> (bwd_ioAsked M X Y W <-> bwd_ioAsked M U P C)" (proof (by congr)))
		(theorem F bwd_askedOp ((P L G class) (l g m f a2 n u p c v k e set) (bound x2 p2 c2 r2 set))
			(s "((bwd_locals l g /\\ " values #") /\ (((G = wasip1_read f a2 n \/ G = wasip1_write f a2 n)) /\ yb_op P L G g m v k e)) -> bwd_ioAsked m u p c")
			(lets ((word (λ (is-now is-then) `(Lsyl bwd_sameWord (iand (iand (Lsyl ,(pth 'anl 'anl) ,(up 2)) (La1i (iani ,V ,bv-set))) (iand ,is-now (Lsyl ,is-then ,(up 2)))))))
					(asked (λ (inv rel) `(Lmpd ,inv ,(elims '(x2 p2 c2 r2) `(exp (mpbid
						(Lsyl bwd_askedC (iand (iand ,(word (pth 'anr 'anl 'anl 'anl 'anl) (pth 'anl 'anr 'anl 'anl)) ,(word (pth 'anr 'anl 'anl 'anl 'anr) (pth 'anl 'anr 'anl 'anr)))
							,(word (pth 'anr 'anl 'anl 'anr) (pth 'anl 'anr 'anr)))) (Lsyl ,rel ,(pth 'anr 'anl 'anr)))))))))
				(named `(Lmpd ,(pth 'anr 'anl) (eord
					(exp ,(asked `(Lsyl (!! abp_opFdReadE x2 p2 c2 r2) (mpbid (Lsyl abl_opOf anr) ,(old (pth 'anr 'anr)))) 'anl))
					(exp ,(asked `(Lsyl anr (Lsyl (!! abp_opFdWriteE x2 p2 c2 r2) (mpbid (Lsyl abl_opOf anr) ,(old (pth 'anr 'anr))))) 'anl)))))))
		(theorem F bwd_callAsked ((P X O J class) (l b m g f a2 n u p c d q set) (bound p3 s3 e2 t v k x j x2 p2 c2 r2 set))
			(s "(bwd_locals l g /\\ " at-let #") /\ E. p3 pr b p3 e. bwd_bottom P -> bwd_ioAsked m u p c")
			(let ((op (λ (side) `(exp (,side (Lsyl anl anr))))))
				`(Lmpd (Lsyl (!! bwd_someStep p3 s3) anr) (!! opsElim s3 (exp
					(Lmpd (Lsyl (!! abl_letOpened e2 t v k x j ,@let-sets) (iand ,(old (pth 'anl 'anr 'anl)) anr)) ,(elims '(e2 t) `(impd (exp ,(elims '(v k) `(exp
						(Lsyl (!! bwd_askedOp x2 p2 c2 r2) (iand (Lsyl (iand anl ,(pth 'anr 'anr 'anr)) (Lsyl anl ,(up 3)))
							(iand (Lmpd (Lsyl ,(pth 'anr 'anr 'anl) (Lsyl anl ,(up 3))) (eord ,(op 'orld) ,(op 'orrd))) (Lsyl anl anr)))))))))))))))

		# -- The module behind the call

		(define word-let "bwd_wordLet M P F X O J D g l r")
		(define at-word '(Lsyl (bi1i bwd_wordLetIs) anl))
		(define types (pth at-word 'anl 'anr 'anl))
		(define its-name (pth types 'anl 'anl))
		(define locals (pth at-word 'anr 'anr 'anl))
		(define labels (pth at-word 'anr 'anr 'anr))
		(define code-ty `(Lsyl bw_bodyTy ,(pth types 'anr 'anl)))
		(define there "(bwd_there F B J l X v r)")
		(define back "(bwd_back B (bwd_table F) (bwd_code (bw_count X (bw_body J))) W l r)")
		(define counts #"((W = mz -> wp1_word B u8 v) /\ (~ W = mz -> pAdd v W = word_mod64))")
		(theorem F bwd_countBack ((M P F X O J D B W Y class) (g l r n v set))
			(s word-let #" /\ ((bwd_mem B n /\ (yb_bits u20 W /\ yb_bits u40 v)) /\ " counts ") -> bwd_ok M F Y " there " -> bwd_ok M F Y " back)
			(lets ((w (pth 'anr 'anl 'anr 'anl)) (v (pth 'anr 'anl 'anr 'anr)) (labels-vec `(Lsyl bwd_labelsAre ,(pth labels 'anl)))
					(good `(Lsyl bwd_goodOf (iand ,(pth at-word 'anl 'anl) (iand (iand ,(pth 'anr 'anl 'anl) ,locals) ,(pth labels 'anl))))))
				`(exp (Lmpd ,(old `(iand (sylc bw_countTy ,(pth its-name 'anl) ,code-ty) ,good)) (Lsyl (bi1i bwd_doesIs)
					(Lsyl bwd_countDoes (iand ,(old `(iand (iand ,its-name (iand ,locals ,w)) (iand (iand (iand ,code-ty ,labels-vec) ,v) ,(pth 'anr 'anr))))
						(mpbird (Lsyl bwd_doesWith ,(old `(Lsyl bwd_putTwice (iand (iand ,locals ,its-name) (iand (Lsyl bwd_bitsWide ,w) ,v))))) (Lsyl bwd_doesI anr)))))))))
		(define ahead "abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F)")
		(define goes (s #"E. z (pr b (pr e z) e. bwd_bottom P /\ " ahead " t z)"))
		(define site (s "((" word-let #" /\ bwd_bodyOk M P F J) /\ " at-let ")"))
		(theorem F bwd_callLands ((M P F X O J D B W class) (g l r b m f a2 n u p c d q k v e t set) (bound z set))
			(s site #" /\ (((bwd_mem B k /\ (yb_bits u20 W /\ yb_bits u40 v)) /\ " counts #") /\ (bwd_ioRel d m u p c v k e /\ t = " back ")) -> " goes)
			(lets ((g (up 1)) (word (pth 'anl 'anl 'anl)) (mem (pth 'anr 'anl 'anl)) (there `(Lsyl bwd_atThere (iand ,word (iand ,(pth mem 'anl) ,(pth mem 'anr 'anr))))))
				(named `(!! bwd_putD z (La1i (ax_mp (ax_mp xSetS bwd_behindSet) Lid)) (iand
					(Lsyl bwd_ioStep (iand (Lsyl ,(pth 'anl 'anr) ,g) (iand (Lsyl ,(pth 'anr 'anr 'anl) ,g) anr)))
					(Lsyl (!! bwd_aheadBy d2 q2) (iand (iand (Lsyl ,(pth 'anr 'anr 'anr) ,g) (Lsyl ,(pth there 'anr) ,g)) (iand
						(Lsyl (!! bwd_bodyAt d2) (iand (Lsyl ,(pth 'anl 'anl 'anr) ,g) (iand
							(iand anr (La1i (iani xSetS (ax_mp (ax_mp xSetS bwd_namesSet) Lid)))) (Lsyl ,(pth there 'anl) ,g))))
						(!! iald q2 (Lsyl (Lsyl bwd_countBack (iand ,word ,(pth 'anr 'anl))) ,g))))))))))

		# -- After an errno, after a count, and in a state that waits for the host again

		(define done #"(bwd_ioAsked m u p c /\ ((d = mz \/ d = u1) /\ (e = mz /\ k = m \/ E. s bwd_ioMoved d m u p c s k e)))")
		(theorem F bwd_relTo ((J M U P C R N E K L class)) #"N = K /\ E = L -> (bwd_ioRel J M U P C R N E <-> bwd_ioRel J M U P C R K L)" (proof (by congr)))
		(theorem F bwd_ioFails ((d m u p c r k e set) (bound s set)) (s done #" /\ wasip1_error r -> bwd_ioRel d m u p c r k e")
			(let ((asked (pth 'anl 'anl)))
				(named `(Lmpd ,(pth 'anl 'anr 'anr) (eord
					(exp (mpbird (Lsyl bwd_relTo (iand ,(pth 'anr 'anr) ,(pth 'anr 'anl))) ,(old `(Lsyl bwd_ioRefused (iand (iand ,(pth 'anl 'anr 'anl) ,asked) anr)))))
					(Lsyl (!! opsElim s (exp (Lsyl bwd_ioTold (iand (iand ,(old 'anl) anr) (orrd ,(old 'anr)))))) (iand ,asked anr)))))))
		(define (back-at b w) (s "(bwd_back " b " (bwd_table F) (bwd_code (bw_count X (bw_body J))) " w " l r)"))
		(theorem F bwd_afterErrno ((M P F X O J D class) (g l r b m f a2 n u p c d q k e t h y set) (bound z v s set))
			(s "(" site #" /\ " done #") /\ ((bwd_mem h k /\ wp1_errno y) /\ t = " (back-at "h" "y") ") -> " goes)
			(named `(Lmpd (Lsyl (!! bwd_errWord v) ,(pth 'anr 'anl 'anr)) (!! opsElim v (exp
				(Lsyl (!! bwd_callLands z) (iand ,(old (pth 'anl 'anl)) (iand
					(iand (iand ,(old (pth 'anr 'anl 'anl)) (iand ,(old (pth 'anr 'anl 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anl)))
						(iand (exp (sylc absurd ,(old (pth 'anr 'anr 'anl)) anr)) (a1d ,(pth 'anr 'anr 'anr))))
					(iand (Lsyl (!! bwd_ioFails s) (iand ,(old (pth 'anl 'anr)) ,(pth 'anr 'anl 'anr))) ,(old (pth 'anr 'anr)))))))))))
		(theorem F bwd_wordOn ((B C A V class)) "B = C -> (wp1_word B A V <-> wp1_word C A V)" (proof (by congr)))
		(define stored "seq_write B u8 (mem_raw_le u4 v) u4")
		(theorem F bwd_movedOf ((J M U P C S Q N E class)) "S = Q -> (bwd_ioMoved J M U P C S N E <-> bwd_ioMoved J M U P C Q N E)" (proof (by congr)))
		(theorem F bwd_countAs ((N S Q class)) "S = Q -> (linux_amd64_count N S <-> linux_amd64_count N Q)" (proof (by congr)))
		(theorem F bwd_afterCount ((M P F X O J D B class) (g l r b m f a2 n u p c d q k e t h v set) (bound z set))
			(s "((" site #" /\ bwd_ioAsked m u p c) /\ ((bwd_mem B k /\ bwd_ioMoved d m u p c v k e) /\ (((linux_amd64_count c v /\ yb_bits u20 v) /\ h = " stored ") /\\ t = "
				(back-at "h" "mz") "))) -> " goes)
			(lets ((moved (pth 'anr 'anl 'anr)) (count (pth 'anr 'anr 'anl 'anl 'anl)) (bits (pth 'anr 'anr 'anl 'anl 'anr)) (is (pth 'anr 'anr 'anl 'anr))
					(put `(Lsyl bwd_cellPut (iand (iand ,(pth 'anr 'anl 'anl) (La1i bwd_cellEight)) ,bits))))
				`(Lsyl (!! bwd_callLands z) (iand ,(pth 'anl 'anl) (iand
					(iand (iand (mpbird (Lsyl bwd_memAs ,is) (Lsyl anl ,put)) (iand (La1i ,(hi-bits 0)) (Lsyl bwd_bitsWide ,bits)))
						(iand (a1d (mpbird (Lsyl bwd_wordOn ,is) (Lsyl anr ,put))) (exp (sylc absurd anr ,same))))
					(iand (!! opsUse s (La1i ,V) (Lsyl (!! bwd_ioTold s) (iand (iand ,(old (pth 'anl 'anr)) (mpbird (Lsyl bwd_movedOf anr) ,(old moved)))
						(orld (iand (mpbird (Lsyl bwd_countAs anr) ,(old count)) (opsSym anr)))))) ,(pth 'anr 'anr 'anr)))))))

		# -- The module that waits, for its table T and its code V

		(define (waits-of k o) (s "(bwd_waits d u q " o " " k " T V l r)"))
		(define sets #"(ws_isSet T /\ ws_isSet V)")
		(theorem F bwd_waitsC ((A B G H O Q class) (d u q k l r set)) #"(A = G /\ B = H) /\ O = Q -> bwd_waits d u q O k A B l r = bwd_waits d u q Q k G H l r" (proof (by congr)))
		(theorem F bwd_tokenC ((O Q class)) #"O = Q -> ((O = mz \/ O = u2) <-> (Q = mz \/ Q = u2))" (proof (by congr)))
		(define waits-here (s "((a = " (waits-of "k" "O") #" /\ wp1_direction q d) /\ (" sets #" /\ ws_isSet O))"))
		(define here `(mEqTrd (Lsyl ,(pth 'anl 'anl 'anl) ,(up 3)) (opsSym (Lsyl bwd_waitsC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))))))
		(define way `(Lsyl ,(pth 'anl 'anl 'anr) ,(up 3)))
		(define (with-sets k) `(!! opsUse g ,(pth 'anl 'anr 'anl 'anl) (!! opsUse v ,(old (pth 'anl 'anr 'anl 'anr)) (!! opsUse o (Lsyl ,(pth 'anl 'anr 'anr) ,(up 2)) ,k))))
		(theorem F bwd_waitAbort ((M T V O class) (a d u q k l r set) (bound g v o set))
			(s waits-here #" /\ ((O = mz \/ O = u2) /\ (bytes_seq k (w32_len k) /\ yb_bits u20 u)) -> w32_step M wp1_host a mz mz")
			(with-sets `(Lsyl bwd_abortStep (iand (iand ,here ,way) (iand (mpbird (Lsyl bwd_tokenC ,(at 3 3)) (Lsyl ,(pth 'anr 'anl) ,(up 3))) (Lsyl ,(pth 'anr 'anr) ,(up 3)))))))
		(define (told T V) (s #"((bytes_seq c (w32_len k) /\ wp1_io d u k mz u1 u8 O c e x) /\ (((x = w32_hostAbort -> t = mz) /\ "
			"(x = w32_hostContinue u2 -> t = bwd_waits d u q u2 c " T " " V #" l r)) /\ A. y (x = wp1_return y -> t = bwd_back c " T " " V " y l r)))"))
		(theorem F bwd_toldC ((A B G H O Q class) (d u q k l r e t set) (bound c x y set)) (s #"(A = G /\ B = H) /\ O = Q -> (E. c E. x "
			#"((bytes_seq c (w32_len k) /\ wp1_io d u k mz u1 u8 O c e x) /\ (((x = w32_hostAbort -> t = mz) /\ (x = w32_hostContinue u2 -> t = bwd_waits d u q u2 c A B l r)) /\ A. y (x = wp1_return y -> t = bwd_back c A B y l r))) <-> E. c E. x "
			#"((bytes_seq c (w32_len k) /\ wp1_io d u k mz u1 u8 Q c e x) /\ (((x = w32_hostAbort -> t = mz) /\ (x = w32_hostContinue u2 -> t = bwd_waits d u q u2 c G H l r)) /\ A. y (x = wp1_return y -> t = bwd_back c G H y l r))))")
			(proof (by congr)))
		(theorem F bwd_waitSteps ((M T V O class) (a d u q k l r e t set) (bound g v o c x y set))
			(s waits-here #" /\ w32_step M wp1_host a e t -> E. c E. x " (told "T" "V"))
			(with-sets `(mpbid (Lsyl bwd_toldC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))
				(Lmpd (Lsyl anr ,(up 3)) (Lsyl (!! bwd_ioSteps c x y) (iand ,here ,way))))))
		(theorem F bwd_waitLast ((M T V O class) (a d u q k l r e t set) (bound g v o set))
			(s waits-here #" /\ (O = u2 /\ w32_step M wp1_host a e t) -> e = mz /\ t = mz")
			(with-sets `(Lmpd (Lsyl ,(pth 'anr 'anr) ,(up 3)) (Lsyl bwd_lastSteps (iand (iand ,here ,way) (mEqTrd ,(at 3 3) (Lsyl ,(pth 'anr 'anl) ,(up 3))))))))
		(define waits2 (s "((t = " (waits-of "h" "u2") #" /\ wp1_direction q d) /\ (bytes_seq h (w32_len h) /\ yb_bits u20 u)) /\ " sets))
		(define ahead-of (λ (x) (s "abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) " x)))
		(theorem F bwd_canStep ((M F class) (a set) (bound t p set)) "w32_step (bwd_module M F) wp1_host a mz mz -> E. p pr a p e. bwd_steps M F"
			`(!! opsUse t (La1i ,Z) (!! xPut p (xSetP ,Z ,V) (sylc xElL (Lsyl xEq2 (opsSym anr))
				(Lsyl (Lsyl (bwd_stepsI ,Z) (mpbird (Lsyl congr_w32_step ,(eqs same same same same 'anr)) anl)) anl)))))
		(theorem F bwd_waitAhead ((M F P T V class) (t d u q h l r b set) (bound p e c g v o set)) (s waits2 " -> " (ahead-of "t b"))
			(lets ((state `(iand ,(pth 'anl 'anl) (iand anr (La1i ,(set-of 'u2)))))
					(last `(Lsyl (!! bwd_waitLast g v o) (iand ,(old state) (iand ,same (Lsyl bwd_stepsE anr))))))
				`(Lsyl abl_aheadHere (!! abl_sureStep p e c
					(Lsyl (!! bwd_canStep g p) (Lsyl (!! bwd_waitAbort g v o) (iand ,state (iand (La1i (orr mEqId)) ,(pth 'anl 'anr)))))
					(iand (Lsyl anl ,last) (Lsyl abl_sureNow (Lsyl bwd_toEnded (Lsyl anr ,last))))))))

		# -- What the host's answer makes of a call

		(define our-table "(bwd_table F)")
		(define our-code "(bwd_code (bw_count X (bw_body J)))")
		(define our-sets (s "(ws_isSet " our-table #" /\ ws_isSet " our-code ")"))
		(define (our-waits z k o) (s "bwd_waits d " z " q " o " " k " " our-table " " our-code " l r"))
		(theorem F bwd_backC ((T V Y W class) (h l r t x set)) "Y = W -> ((x = wp1_return Y -> t = bwd_back h T V Y l r) <-> (x = wp1_return W -> t = bwd_back h T V W l r))" (proof (by congr)))
		(theorem F bwd_backAt ((T V W class) (h l r t x set) (bound y set)) #"ws_isSet W /\ A. y (x = wp1_return y -> t = bwd_back h T V y l r) -> x = wp1_return W -> t = bwd_back h T V W l r"
			'(sylc (!! bwv_spec y bwd_backC) anl anr))
		(theorem F bwd_afterWait ((M P F X O J D class) (g l r b m f a2 n u p c d q k e t h set) (bound z v s y p1 e1 c1 g1 v1 o1 set))
			(s "(" site #" /\ " done #") /\ (((t = " (our-waits "u" "h" "u2") #" /\ wp1_direction q d) /\ (bytes_seq h (w32_len h) /\ yb_bits u20 u)) /\ " our-sets ") -> " goes)
			`(Lmpd (La1i (!! bwd_someError v y)) (!! opsElim v (exp (!! bwd_putD z (La1i (ax_mp (ax_mp xSetS bwd_behindSet) Lid)) (iand
				(Lsyl bwd_ioStep (iand (Lsyl ,(pth 'anl 'anl 'anr) ,(up 2)) (iand (Lsyl (!! bwd_ioFails s) (iand (Lsyl ,(pth 'anl 'anr) ,(up 2)) (Lsyl ,(pth 'anr 'anr) ,(up 1)))) anr)))
				(Lsyl (!! bwd_waitAhead p1 e1 c1 g1 v1 o1) (Lsyl anr ,(up 2)))))))))
		(define (heard-of low) (s #"((((bwd_mem k m /\ pNat p) /\ bwd_ioAsked m u p c) /\ ((paRem p u100000000 " low #" /\ wp1_word k mz " low #") /\ wp1_word k u4 c)) /\ (d = mz \/ d = u1))"))
		(define says (s #"((bytes_seq h (w32_len k) /\ wp1_io d u k mz u1 u8 mz h e x) /\ (((x = w32_hostAbort -> t = mz) /\ (x = w32_hostContinue u2 -> t = " (our-waits "u" "h" "u2")
			#")) /\ A. y (x = wp1_return y -> t = bwd_back h " our-table " " our-code " y l r)))"))
		(define standing (s "((" site #" /\ " (heard-of "i") #") /\ (wp1_direction q d /\ " our-sets "))"))
		(define (from d . path) `(Lsyl ,(apply pth (cons 'anl path)) ,(up d)))
		(define (says-at d . path) `(Lsyl ,(apply pth (cons 'anr path)) ,(up d)))
		(define (done-at d how) `(iand ,(from d 'anl 'anr 'anl 'anl 'anr) (iand ,(from d 'anl 'anr 'anr) ,how)))
		(define (back-from d W set x) `(Lmpd ,x (Lsyl (!! bwd_backAt y) (iand (La1i ,set) ,(says-at d 'anr 'anr)))))
		(theorem F bwd_callGoes ((M P F X O J D class) (g l r b m f a2 n u p c d q k e t h i x set) (bound z v s b2 n2 y y1 p1 e1 c1 g1 v1 o1 set))
			(s standing #" /\ " says #" -> (e = mz /\ t = mz) \/ " goes)
			(lets ((errno (λ (d mem how) `(orrd (Lsyl (!! bwd_afterErrno z v s) (iand (iand ,(from d 'anl 'anl) ,(done-at d how)) (iand (iand ,mem ,(pth 'anr 'anl)) ,(back-from d 'y1 V (pth 'anr 'anr))))))))
					(moved (λ (d) `(orrd (Lsyl (!! iex s) (Lsyl ,(pth 'anr 'anl 'anr) ,(up d))))))
					(mem2 (λ (d) `(mpbird (Lsyl bwd_memAs (Lsyl ,(pth 'anr 'anl) ,(up d))) (Lsyl ,(pth 'anr 'anl 'anl) ,(up (+ d 1)))))))
				`(Lmpd (Lsyl (!! bwd_ioHeard s b2 n2) (iand ,(pth 'anl 'anl 'anr) ,(pth 'anr 'anl 'anr))) (eord
					(exp (Lmpd ,(pth 'anr 'anr) (eord
						(exp (orld (iand (Lsyl ,(pth 'anr 'anl 'anr) anl) (Lmpd anr ,(says-at 2 'anr 'anl 'anl)))))
						(!! opsElim y1 (exp ,(errno 2 `(mpbird (Lsyl bwd_memAs (Lsyl ,(pth 'anr 'anl 'anl) anl)) ,(from 2 'anl 'anr 'anl 'anl 'anl 'anl)) `(orld (iand (Lsyl ,(pth 'anr 'anl 'anr) anl) ,same))))))))
					(!! opsElim s (!! opsElim b2 (!! opsElim n2 (exp (Lmpd ,(pth 'anr 'anr) (eord
						(exp (orrd (Lsyl (!! bwd_afterCount z) (iand (iand ,(from 2 'anl 'anl) ,(from 2 'anl 'anr 'anl 'anl 'anr)) (iand (Lsyl ,(pth 'anr 'anl) anl)
							(iand (iand (iand ,(pth 'anr 'anl 'anl 'anl 'anl) ,(pth 'anr 'anl 'anl 'anl 'anr)) ,(pth 'anr 'anl 'anr)) ,(back-from 2 'mz Z (pth 'anr 'anr))))))))
						(exp (Lmpd ,(pth 'anr 'anr) (eord
							(exp (orrd (Lsyl (!! bwd_afterWait z v s y p1 e1 c1 g1 v1 o1) (iand (iand ,(from 3 'anl 'anl) ,(done-at 3 (moved 2)))
								(iand (iand (iand (Lmpd anr ,(says-at 3 'anr 'anl 'anr)) ,(from 3 'anr 'anl)) (iand (Lsyl bwd_memOctets ,(mem2 1)) ,(from 3 'anl 'anr 'anl 'anl 'anr 'anl 'anl))) ,(from 3 'anr 'anr))))))
							(!! opsElim y1 (exp ,(errno 3 (mem2 1) (moved 2)))))))))))))))))

		# -- The state at a call

		(define ours #"(bwd_ofImage M P F /\ bwd_bodiesOk M P F)")
		(define is-call "bwd_callIs P F a b m g O X J k l r f a2 n u p c q d h i z")
		(define its-fits #"(sx_isList sxt_Bind D /\ (bw_fits (sx_bLet X O J) (list_len P) D = sx_True /\ bwd_widths D g))")
		(theorem F bwd_callSite ((M P F X O J D class) (a b m g k l r f a2 n u p c d q h i z set)) (s "(" ours #" /\ " is-call #") /\ " its-fits " -> " site)
			(lets ((is (pth 'anl 'anr)) (at-let (pth is 'anl 'anl)) (let-ty (pth at-let 'anl 'anr 'anl)) (types `(Lsyl bwd_letTyped ,let-ty)) (kinds (pth is 'anl 'anr 'anl))
					(is-b (tr (pth at-let 'anl 'anl) `(Lsyl abj_restCg (sxn_syl3 sxd_termLet ,(pth types 'anl) ,(pth types 'anr 'anl) ,(pth types 'anr 'anr)))))
					(one `(exp (Lsyl bwd_wordLetOf (iand (iand ,(old (pth 'anl 'anl 'anl)) (orrd (Lsyl anl anr)))
						,(old `(iand (iand ,let-ty anr) (iand ,(pth at-let 'anr 'anl 'anr) (iand ,(pth at-let 'anr 'anr) (La1i ,V))))))))))
				(named `(iand (iand (Lmpd ,kinds (eord ,one ,one)) (sylc bwd_bodiesAt ,(pth 'anl 'anl 'anr) ,(pth types 'anr 'anr))) (iand ,is-b (iand ,kinds ,(pth is 'anl 'anr 'anr)))))))
		(theorem F bwd_waitsTo ((K T V O class) (d u z q l r set)) "z = u -> bwd_waits d z q O K T V l r = bwd_waits d u q O K T V l r" (proof (by congr)))
		(theorem F bwd_wordVal ((B P X Y class)) "X = Y -> (wp1_word B P X <-> wp1_word B P Y)" (proof (by congr)))
		(theorem F bwd_callHeard ((M P F X O J D class) (a b m g k l r f a2 n u p c d q h i z set) (bound p3 s3 e2 t v k2 x j x2 p2 c2 r2 set))
			(s "(" site #" /\ " is-call #") /\ E. p3 pr b p3 e. bwd_bottom P -> " (heard-of "h") #" /\ z = u")
			(lets ((is (pth 'anl 'anr)) (at-let (pth is 'anl 'anl)) (locals (pth at-let 'anr 'anl 'anr)) (lows (pth is 'anr 'anl))
					(asked `(Lsyl (!! bwd_callAsked p3 s3 e2 t v k2 x j x2 p2 c2 r2) (iand (iand ,locals ,(pth 'anl 'anl 'anr)) anr)))
					(num `(Lsyl bwd_localAt (iand (iand ,locals (iand (La1i ,V) (iand (La1i ,bv-set) (La1i ,V)))) ,(pth is 'anl 'anr 'anr 'anl 'anr))))
					(d-is (λ (side) `(exp (,side ,(pth 'anr 'anr 'anl))))))
				`(iand
					(iand
						(iand (iand (iand ,(pth at-let 'anr 'anl 'anl) ,(pth num 'anl 'anr 'anr 'anl)) ,asked)
							(iand ,(pth lows 'anl) (mpbid (Lsyl bwd_wordVal (Lsyl bwd_lowSame (iand ,(pth lows 'anr 'anl) ,(pth asked 'anl 'anr)))) ,(pth lows 'anr 'anr))))
						(Lmpd ,(pth is 'anl 'anr 'anl) (eord ,(d-is 'orld) ,(d-is 'orrd))))
					(Lsyl bwd_lowSame (iand ,(pth is 'anr 'anr 'anl) ,(pth asked 'anl 'anl))))))
		(theorem F bwd_callState ((M P F X O J class) (a b m g k l r f a2 n u p c d q h i z set))
			(s ours #" /\ " is-call #" -> ((a = " (our-waits "z" "k" "mz") #" /\ wp1_direction q d) /\ (" our-sets #" /\ ws_isSet mz)) /\ (bytes_seq k (w32_len k) /\ yb_bits u20 z)")
			(lets ((at-let (pth 'anr 'anl 'anl)) (types (pth at-let 'anl 'anr 'anl 'bwd_letTyped)) (way (λ (side) `(exp (,side (iand ,(pth 'anr 'anr 'anr) ,(pth 'anr 'anr 'anl)))))))
				(named `(iand
					(iand (iand ,(pth 'anr 'anr 'anr 'anr) (Lmpd ,(pth 'anr 'anl 'anr 'anl) (eord ,(way 'orld) ,(way 'orrd))))
						(iand (iand (Lsyl bwd_smallTable (Lsyl bwd_imageSmall ,(pth 'anl 'anl))) (Lsyl ws_seqSet (Lsyl bwd_codeVec (sylc bw_countTy ,(pth types 'anl) (Lsyl bw_bodyTy ,(pth types 'anr 'anr))))))
							(La1i ,Z)))
					(iand (Lsyl bwd_memOctets ,(pth at-let 'anr 'anl 'anl)) (Lsyl bwd_lowBits ,(pth 'anr 'anr 'anr 'anl)))))))

		# -- The step

		(define next "E. p3 pr b p3 e. bwd_bottom P")
		(define hears '(!! bwd_callHeard p3 s3 e2 t3 v k2 x j x2 p2 c2 r2))
		(theorem F bwd_callMoves ((M P F X O J D class) (a b m g k l r f a2 n u p c d q h i z e t set) (bound z1 v s b2 n2 y y1 p1 e1 c1 g1 v1 o1 h1 x p3 s3 e2 t3 k2 j x2 p2 c2 r2 set))
			(s "((" ours #" /\ " is-call #") /\ " its-fits #") /\ (" next #" /\ w32_step (bwd_module M F) wp1_host a e t) -> (e = mz /\ t = mz) \/ E. z1 (pr b (pr e z1) e. bwd_bottom P /\ " ahead " t z1)")
			(lets ((site '(Lsyl bwd_callSite anl)) (state `(Lsyl bwd_callState ,(pth 'anl 'anl))) (heard `(Lsyl ,hears (iand (iand ,site ,(pth 'anl 'anl 'anr)) (Lsyl anl anr))))
					(way (pth state 'anl 'anl 'anr)) (sets (pth state 'anl 'anr)))
				`(Lmpd (Lsyl (!! bwd_waitSteps g1 v1 o1 h1 x y) (iand (iand (iand (mEqTrd ,(pth state 'anl 'anl 'anl) (Lsyl bwd_waitsTo (Lsyl anr ,heard))) ,way) ,sets) ,(pth 'anr 'anr)))
					(!! opsElim h1 (!! opsElim x (exp (Lsyl (!! bwd_callGoes z1 v s b2 n2 y y1 p1 e1 c1 g1 v1 o1) (iand ,(old `(iand (iand ,site (Lsyl anl ,heard)) (iand ,way (Lsyl anl ,sets)))) anr))))))))
		(define step-names '(z1 v s b2 n2 y y1 p1 e1 c1 g1 v1 o1 h1 x p3 s3 e2 t3 k2 j x2 p2 c2 r2))
		(theorem F bwd_callStep ((M P F X O J class) (a b m g k l r f a2 n u p c d q h i z set) (bound w e t z1 v s b2 n2 y y1 p1 e1 c1 g1 v1 o1 h1 x p3 s3 e2 t3 k2 j x2 p2 c2 r2 set))
			(s ours #" /\ " is-call " -> bwd_stepOk M P F a b")
			(lets ((state '(Lsyl bwd_callState anl)))
				`(Lmpd ,(pth 'anr 'anl 'anl 'anl 'anr 'anr) (!! opsElim w (exp (iand
					(Lsyl (!! bwd_notStuck t p1 ,Z) (iand (La1i ,Z) (Lsyl (!! bwd_waitAbort g1 v1 o1) (iand ,(pth state 'anl) (iand (La1i (orl mEqId)) ,(pth state 'anr))))))
					(!! iald e (!! iald t (exp (casesda
						(orld (Lmpd (Lsyl (!! bwd_callMoves ,@step-names) (iand ,(up 2) (iand anr (Lsyl bwd_stepsE (Lsyl anr anl)))))
							(eord (exp (orld (iand (Lsyl anl anr) (Lsyl (bi1i ahhToAt) (Lsyl bwd_toEnded (Lsyl anr anr)))))) (exp (orrd anr)))))
						(orrd (Lsyl (!! abj_ubI p3) (iand (Lsyl abj_someState (Lsyl ,(pth 'anl 'anr 'anl 'anl 'anl 'anl) ,(up 2))) anr)))))))))))))
		(theorem F pub bwd_fromCall ((M P F class) (a b set)) #"bwd_ofImage M P F /\ bwd_bodiesOk M P F -> bwd_atCall P F a b -> bwd_stepOk M P F a b"
			`(exp (Lsyl ,(ex '(m0 g0 o0 x0 j0 k0 l0 r0 f0 a0 n0 u0 p0 c0 q0 d0 h0 i0 z0) `(!! bwd_callStep w e t ,@step-names)) Lid)))
	))
