# The jumps of the program in the output
(define-library (backend object proof simjump)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(backend object proof text)
		(prefix (only (backend object proof entered) F) backend/object/proof/entered:)
		(prefix (only (backend object proof codes) F) backend/object/proof/codes:)
		(prefix (only (backend amd64-bootstrap proof jumpbot) F) backend/amd64-bootstrap/proof/jumpbot:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/simjump"))
		(import-unit F backend/object/proof/entered:F)
		(import-unit F backend/object/proof/codes:F)
		(import-unit F backend/amd64-bootstrap/proof/jumpbot:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (congr name . eqs) `(Lsyl ,name ,(foldr (λ (p q) (if q (list 'iand p q) p)) #f eqs)))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		(define str string-append)
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		(define names-set '(ax_mp sxd_spSet sxd_from1Set))
		(define args-set `(obl_argsSetC ,V ,names-set))
		(define types-set `(ax_mp ,args-set (!! abp_sjTypesC s9)))
		(define (cons-set a b) `(ax_mp ,b (ax_mp ,a sxd_consSet)))
		(define front-set `(ax_mp ,(cons-set (num 1) (cons-set (num 2) 'sxd_spSet)) sxd_from1Set))

		(theorem F pub obl_fitsArgs ((G A class)) #"obl_fitsEnv G -> obl_fitsEnv (yb_args G A)"
			`(!! iald y1 (!! iald v1 (exp (Lmpd (Lsyl (bi1i (!! obl_argsAt x1 ,V ,V)) anr) (!! opsElim x1 (exp
				(Lmpd anrr (Lsyl (!! eal v1) (Lsyl (!! eal x1) ,(up 2)))))))))))

		# --The first step of the output, to the block K, which has the word W
		(define (goes body det step enters)
			`(exp (exp ,(mps `(obl_goesDet ,body ,(pS V '(obl_argsSetC xSetS hB) 'hJ)) 'anll
				`(iand (Lsyl anl anlr) (iand (La1i (ax_mp tru ,det)) ,step))
				`(!! opsUse g1 (La1i (obl_argsSetC xSetS hB)) (sylc xElL (Lsyl xEq1 ,(congr 'congr_yb_state same 'anr same))
					(Lmpd (mpbird ,(congr 'congr_obl_env same same same 'anr same same) (Lsyl (Lsyl anr anr) (Lsyl ,enters anl))) (Lsyl (!! eal g1) anlr))))))))
		(theorem F obl_goesJump ((R D S L A E P Q K J B class) (a m g b set) (hK #"xSet K") (hJ #"xSet J") (hB #"xSet B"))
			#"a = yb_state m g (yb_jump K B) -> (yb_layout R D /\ abp_ybEnv g) /\ obl_enters R L A E P Q K J g B -> obl_next (yb_step R D) S L A E P Q J m b -> obl_goes (yb_step R D) S a b"
			(let ((enters '(Lsyl anr anlr)))
				(goes (pS (num 8) 'hK 'hB) '(obl_detJump hK hB) `(Lsyl (obl_stepJump hK hB hJ) (Lsyl (iand anl (Lsyl anl anr)) ,enters)) enters)))

		(theorem F obl_detJumpInd ((P L C B class) (m g set) (hC #"xSet C") (hB #"xSet B")) #"T. -> abp_ybDet P L g m (yb_jumpInd C B)"
			(named (dis 5 6 (put-names '() '((c hC) (a hB)) (λ (lf eq) (lf '(= (yb_jumpInd C B) (yb_jumpInd c a)) same))))))
		(theorem F obl_stepJumpInd ((P L C B J W class) (m g set) (hC #"xSet C") (hB #"xSet B") (hJ #"xSet J") (hW #"xSet W"))
			#"yb_argsOk g B /\ (yb_at g C (yb_code (yb_types (yb_args g B))) W /\ yb_blockAt P L (yb_types (yb_args g B)) W J) -> pr (yb_state m g (yb_jumpInd C B)) (pr mz (yb_state m (yb_args g B) J)) e. yb_step P L"
			(of-names '((m1 xSetS) (g1 xSetS) (c hC) (a hB) (j hJ) (w hW))
				'(imp (and (yb_argsOk g1 a) (and (yb_at g1 c (yb_code (yb_types (yb_args g1 a))) w) (yb_blockAt P L (yb_types (yb_args g1 a)) w j)))
					(wcel (pr (yb_state m1 g1 (yb_jumpInd c a)) (pr (mz) (yb_state m1 (yb_args g1 a) j))) (yb_step P L)))
				'(!! abp_ybJumpInd m1 g1 c a j w abp_sjSetArgs)))
		(theorem F obl_blockHere ((P L S K B W class) (hB #"xSet B")) #"pr B W e. L /\ pr B (pr S K) e. P -> yb_blockAt P L S W K"
			(named (put-names '() '((b1 hB)) (λ (lf eq) (lf '(and (wcel (pr b1 W) L) (wcel (pr b1 (pr S K)) P)) 'Lid)))))
		(theorem F obl_goesJumpInd ((R D S L A E P Q K J B C W class) (a m g b set) (hK #"xSet K") (hJ #"xSet J") (hB #"xSet B") (hC #"xSet C") (hW #"xSet W"))
			#"a = yb_state m g (yb_jumpInd C B) -> (yb_layout R D /\ abp_ybEnv g) /\ (obl_enters R L A E P Q K J g B /\ (yb_at g C (yb_code (yb_types (yb_args g B))) W /\ pr K W e. D)) -> obl_next (yb_step R D) S L A E P Q J m b -> obl_goes (yb_step R D) S a b"
			(let ((enters '(Lsyl anl (Lsyl anr anlr))) (word '(Lsyl anr (Lsyl anr anlr))))
				(goes (pS (num 9) 'hC 'hB) '(obl_detJumpInd hC hB)
					`(Lsyl (obl_stepJumpInd hC hB hJ hW) (iand (Lsyl anl ,enters) (iand (Lsyl anl ,word)
						(Lsyl (obl_blockHere hK) (iand (Lsyl anr ,word) (Lsyl anl (Lsyl anr ,enters)))))))
					enters)))

		# --The block that the program enters is the one that the output does
		(define A "(sxd_from1 (sxd_nats c))")
		(define B "(obl_front u1 u2 (sxd_nats (ol_xs c)))")
		(define args (str "(yb_args g " A ")"))
		(define low "(sxd_from1 (sxd_ty (obl_sig s)))")
		(define common "((obl_matched X /\\ P = sxd_cons U (sxd_prog (ol_blocks X))) /\\ (yb_layout P D /\\ Q = yod_prog X))")
		(define state "(obl_store m n h L v p q /\\ obl_env L v g t p q)")
		(theorem F obl_nextC ((S R L A G P Q K K2 class) (m b set)) #"K2 = K -> obl_next S R L A G P Q K m b -> obl_next S R L A G P Q K2 m b"
			(named `(exp (!! iald g1 (exp (sylc xElL (Lsyl xEq1 ,(congr 'congr_yb_state same same '(opsSym anll))) (Lmpd anr (Lsyl (!! eal g1) anlr))))))))
		(theorem F obl_toBlock ((X P U D Q L K class) (m t h n g v p q c j d set) (bound s k set) (hK #"xSet K"))
			(str "(" common " /\\ (obl_fitsEnv g /\\ " state ")) /\\ (sx_isList sxt_Nat c /\\ (yb_argsOk g " A " /\\ yo_enters Q K " args " j)) -> d = yo_state h n " args " j -> E. s E. k (((sx_isList__OTy s /\\ yb_types " args " = sxd_from1 (yod_ty s)) /\\ (obl_enters P L v " args " p q (ms K) k t " B " /\\ yb_types (yb_args t " B ") = " low ")) /\\ obl_next (yb_step P D) (obl_rel L) L v " args " p q k m d)")
			(let* ((sides (pth 'anl 'anll 'anl)) (states (pth 'anl 'anll 'anr)) (jump (pth 'anl 'anlr)) (env (pth states 'anr 'anr))
					(ok (pth jump 'anr 'anl)) (up-names `(iand ,(pth env 'anl 'anr) (Lsyl obl_xsUp ,(pth jump 'anl))))
					(leads (pth 'anr 'anr)) (block (pth 'anr 'anl)) (ats (pth env 'anr))
					(enters (mps `(obl_entersOf sxd_spSet ,(num 1) ,(num 2) ,V ,V)
						`(iand (iand ,up-names (iand ,ok ,(pth env 'anl 'anl))) (iand ,ats (Lsyl anl ,leads))) (pth leads 'anr)))
					(types `(Lsyl (obl_argsTypes ,(num 1) ,(num 2) ,V ,V)
						(iand (iand ,up-names (iand ,ok ,(pth env 'anl 'anl 'anl))) (iand ,ats (Lsyl anl ,leads)))))
					(next (mps 'obl_goodNext
						`(Lsyl (obl_relGood ,V ,V ,args-set ,V ,V ,V) (iand ,(pth block 'anr)
							(mEqTrd (Lsyl anr anl) ,(congr 'congr_yo_state same same same (pth block 'anl)))))
						(pth states 'anr 'anl))))
				`(exp (Lmpd
					(Lsyl (!! obl_entersBody s1 k1 hK ,args-set ,V) (iand ,(pth 'anll 'anl 'anl) (iand
						(mpbid ,(congr 'congr_yo_enters (pth 'anll 'anl 'anr 'anr) same same same) ,(pth 'anlr 'anr 'anr))
						(Lsyl obl_fitsArgs ,(pth 'anll 'anr 'anl)))))
					,(elim '(s1 k1) (put-names '() `((s ,V) (k sxd_trSet)) (λ (lf eq)
						`(iand
							,(lf '(and (and (sx_isList__OTy s) (= TYPES (sxd_from1 (yod_ty s)))) (and (obl_enters P L v ARGS p q K1 k t B) (= LOW (sxd_from1 (sxd_ty (obl_sig s))))))
								`(iand (Lsyl anl ,leads) (iand ,enters ,types)))
							(sylc obl_nextC ,(eq 'k #f) (Lsyl ,next ,(up 2)))))))))))

		# --A jump
		(define (text form eq body known)
			`(mEqTrd (Lsyl congr_sxd_term (sylc ,eq anl anr)) ,(cdr ((decoder form known) body))))
		(define names '(sx_Cons (sx_B1 (sx_Z)) (sx_Cons (sx_B0 (sx_B1 (sx_Z))) (ol_xs c))))
		(theorem F obl_textJump ((l c e set))
			(str "sx_isOTerm (sx_oJump l c) /\\ sx_isList sxt_OBind e -> sxd_term (ol_term (sx_oJump l c) e) = yb_jump (ms (natv l)) " B)
			(let ((form '(Lsyl obl_formJump anl)))
				(text `((l . ,(fst form)) (c . ,(snd form))) 'obq_termJump `(sx_bJump (nat_inc l) ,names) `(((nat_inc l) . (Lsyl sxa_incV ,(fst form)))))))
		(theorem F obl_textJumpInd ((y c e set))
			(str "sx_isOTerm (sx_oJumpInd y c) /\\ sx_isList sxt_OBind e -> sxd_term (ol_term (sx_oJumpInd y c) e) = yb_jumpInd (ms (ms (natv y))) " B)
			(let ((form '(Lsyl obl_formJumpInd anl)))
				(text `((y . ,(fst form)) (c . ,(snd form))) 'obq_termJumpInd `(sx_bJumpInd (ol_x y) ,names) '())))

		(theorem F obl_srcJump1 ((Q K B class) (h n g r set) (bound b1 a1 k1 j set) (hK #"xSet K") (hB #"xSet B"))
			#"T. -> pr (yo_state h n g (yb_jump K B)) r e. yo_step Q -> yb_argsOk g B /\ E. j (yo_enters Q K (yb_args g B) j /\ r = pr mz (yo_state h n (yb_args g B) j))"
			`(La1i (ax_mp mEqId ,(of-names `((b1 hK) (a1 hB) (k1 ,(pS (num 8) 'hK 'hB)))
				'(imp (= k1 (yb_jump b1 a1)) (imp (wcel (pr (yo_state h n g k1) r) (yo_step Q)) (and (yb_argsOk g a1)
					(ex j (and (yo_enters Q b1 (yb_args g a1) j) (= r (pr (mz) (yo_state h n (yb_args g a1) j))))))))
				'(!! obp_jumpE j)))))
		(theorem F obl_srcJumpInd1 ((Q K B class) (h n g r set) (bound b1 a1 k1 b j set) (hK #"xSet K") (hB #"xSet B"))
			#"T. -> pr (yo_state h n g (yb_jumpInd K B)) r e. yo_step Q -> yb_argsOk g B /\ E. b E. j ((yb_at g K (yb_code (yb_types (yb_args g B))) b /\ yo_enters Q b (yb_args g B) j) /\ r = pr mz (yo_state h n (yb_args g B) j))"
			`(La1i (ax_mp mEqId ,(of-names `((b1 hK) (a1 hB) (k1 ,(pS (num 9) 'hK 'hB)))
				'(imp (= k1 (yb_jumpInd b1 a1)) (imp (wcel (pr (yo_state h n g k1) r) (yo_step Q)) (and (yb_argsOk g a1)
					(ex b (ex j (and (and (yb_at g b1 (yb_code (yb_types (yb_args g a1))) b) (yo_enters Q b (yb_args g a1) j)) (= r (pr (mz) (yo_state h n (yb_args g a1) j)))))))))
				'(!! obp_jumpIndE b j)))))
		# the step of the program at a body that decodes by YOD, whose parts have the types FORM
		(define (source inv form yod)
			(mps inv '(La1i tru) `(sylc xElL (Lsyl xEq1 ,(congr 'congr_yo_state same same same `(sylc ,yod (Lsyl anl (Lsyl ,form anl)) (Lsyl anr (Lsyl ,form anl))))) anr)))
		(theorem F obl_srcJump ((Q class) (h n g l c r set) (bound j set))
			(str "sx_isOTerm (sx_oJump l c) /\\ pr (yo_state h n g (yod_term (sx_oJump l c))) r e. yo_step Q -> yb_argsOk g " A " /\\ E. j (yo_enters Q (natv l) " args " j /\\ r = pr mz (yo_state h n " args " j))")
			(source `(!! obl_srcJump1 b1 a1 k1 j sxd_natvSet ,names-set) 'obl_formJump 'yod_termJump))
		(theorem F obl_srcJumpInd ((Q class) (h n g y c r set) (bound b j set))
			(str "sx_isOTerm (sx_oJumpInd y c) /\\ pr (yo_state h n g (yod_term (sx_oJumpInd y c))) r e. yo_step Q -> yb_argsOk g " A " /\\ E. b E. j ((yb_at g (natv y) (yb_code (yb_types " args ")) b /\\ yo_enters Q b " args " j) /\\ r = pr mz (yo_state h n " args " j))")
			(source `(!! obl_srcJumpInd1 b1 a1 k1 b j sxd_natvSet ,names-set) 'obl_formJumpInd 'yod_termJumpInd))

		(theorem F obl_msSetC ((A class) (hA #"xSet A")) #"xSet (ms A)" (of-names '((i hA)) '(ex x (= x (ms i))) '(!! eximi x Lid obl_msSet)))
		(theorem F obl_envCodeC((L A G P Q S B Y class) (t set) (bound s w set) (hS #"xSet S") (hB #"xSet B") (hY #"xSet Y"))
			#"obl_env L A G t P Q -> yb_at G Y (yb_code S) B -> E. s E. w (((sx_isList__OTy s /\ obl_entry L (pr S B) w) /\ S = sxd_from1 (yod_ty s)) /\ yb_at t (ms (ms Y)) (yb_code (sxd_from1 (sxd_ty (obl_sig s)))) w)"
			(of-names '((a hY)) '(imp ENV (imp (yb_at G a CODE B) (ex s (ex w (and FACT (yb_at t (ms (ms a)) LOW w)))))) '(!! obl_envCode s w hS hB)))

		# In the context ((SIDES /\ (IN-BODY /\ STATE)) /\ a = ..) /\ a step, D assumptions more: the parts
		(define (part . path) (λ (d) (apply pth (cons (up d) (cons 'anll path)))))
		(define sides (part 'anl))
		(define typed (part 'anr 'anl 'anl 'anl))
		(define known (part 'anr 'anl 'anr 'anl))
		(define fits (part 'anr 'anl 'anr 'anr 'anr))
		(define state-of (part 'anr 'anr))
		# the program's step by SRC with the bound names NAMES enters the block K, a set by K-SET, as at the path ENTERS. REST ends
		# the proof after 3 assumptions more, the last one of obl_toBlock
		(define (simulate src names sides form k-set enters rest)
			(let ((step (λ (d) `(Lsyl ,src (iand ,(typed d) (Lsyl anr ,(up d)))))) (fact (λ path (apply pth (cons 'anlr path)))))
				`(exp (exp (Lmpd ,(snd (step 0)) ,(elim names
					`(!! xPut d ,(pS V V args-set V) (iand (mEqTrd ,(fact 'anr) (sylc xPairEq ,same (opsSym anr)))
						(Lmpd ,(mps `(!! obl_toBlock s1 k1 ,k-set)
								`(iand (iand ,(sides 2) (iand ,(fits 2) ,(state-of 2))) (iand (Lsyl anr (Lsyl ,form ,(typed 2))) (iand ,(fst (step 2)) ,(apply fact enters))))
								'anr)
							,(elim '(s1 k1) rest))))))))))
		(define (body-is d text) `(mEqTrd (Lsyl anlr ,(up d)) ,(congr 'congr_yb_state same same `(Lsyl ,text (iand ,(typed d) ,(known d))))))
		(define (runs d sides) `(iand ,(pth (sides d) 'anr 'anl) ,(pth (state-of d) 'anr 'anl 'anl)))
		(define (sim-text name sides)
			(str "(" sides " /\\ (obl_inBody (" name " c) e g /\\ " state ")) -> a = yb_state m t (sxd_term (ol_term (" name " c) e)) -> pr (yo_state h n g (yod_term (" name " c))) r e. yo_step Q -> E. d (r = pr mz d /\\ obl_goes (yb_step P D) (obl_rel L) a d)"))
		(theorem F pub obl_simJump ((X P U D Q L class) (a e m t h n g v p q l c r set) (bound d set))
			(sim-text "sx_oJump l" common)
			(simulate '(!! obl_srcJump j1) '(j1) sides 'obl_formJump 'sxd_natvSet '(anl)
				(mps `(obl_goesJump (obl_msSetC sxd_natvSet) ,V ,front-set) (body-is 3 'obl_textJump) `(iand ,(runs 3 sides) ,(pth 'anrl 'anr 'anl)) 'anrr)))
		(theorem F pub obl_simJumpInd ((X P U D Q L class) (a e m t h n g v p q y c r set) (bound d set))
			(sim-text "sx_oJumpInd y" (str "(" common " /\\ L = obl_words X D)"))
			(let* ((sides1 (part 'anl 'anl)) (block (λ path (apply pth (append '(anllr) path)))) (value (λ path (apply pth (cons 'anlr path))))
					(same-types `(Lsyl obl_from1Inj (iand (iand ,(value 'anl 'anl 'anl) ,(block 'anl 'anl 'anl)) (mEqTrd (opsSym ,(value 'anl 'anr)) ,(block 'anl 'anl 'anr)))))
					(low-types `(mEqTrd (Lsyl sxd_from1Eq (Lsyl congr_sxd_ty (Lsyl congr_obl_sig ,same-types))) (opsSym ,(block 'anl 'anr 'anr)))))
				(simulate '(!! obl_srcJumpInd b1 j1) '(b1 j1) sides1 'obl_formJumpInd V '(anl anr)
					`(Lmpd ,(mps `(!! obl_envCodeC s2 w1 ,types-set ,V sxd_natvSet) (pth (state-of 3) 'anr) (pth (up 2) 'anr 'anl 'anl)) ,(elim '(s2 w1)
						`(Lmpd (Lsyl (!! obl_wordsE k2) (mpbid (Lsyl obl_elR ,(pth (sides 4) 'anr)) (sylc xElL (Lsyl xEq1 (Lsyl xEq1 ,(pth 'anr 'anl 'anr)))
								,(pth 'anr 'anl 'anl 'anr 'anr)))) ,(elim '(k2)
							(mps `(obl_goesJumpInd obl_msSet ,V ,front-set (obl_msSetC (obl_msSetC sxd_natvSet)) ,V) (body-is 5 'obl_textJumpInd)
								`(iand ,(runs 5 sides1) (iand ,(block 'anl 'anr 'anl)
									(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq1 (Lsyl xEq2 ,low-types))) ,(value 'anr)) anrr)))
								(block 'anr)))))))))
		))
