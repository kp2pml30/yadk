# The final layout: octets for the code of each row of `blt_showsRule`, side by side, so that every ELF that has them shows the items
(define-library (backend baseline proof layout)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) el-ex leaf)
		(only (bootstrap sx lib context) tr mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend object proof tac)
		(only (backend amd64-bootstrap proof sx lits) lt)
		(prefix (only (backend amd64-baseline proof sizes) F) backend/amd64-baseline/proof/sizes:)
		(prefix (only (backend amd64-baseline proof forkop) F) backend/amd64-baseline/proof/forkop:)
		(prefix (only (backend baseline proof shows) F) backend/baseline/proof/shows:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/layout"))
		(import-unit F backend/baseline/proof/shows:F)
		(import-unit F backend/amd64-baseline/proof/sizes:F)
		(import-unit F backend/amd64-baseline/proof/forkop:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (sym p) `(opsSym ,p))
		(define (down p) `(Lsyl ,p anl))
		(define zero '(La1i pZeroNat))
		# G -> Q from E : G -> E. X P and BODY : G /\ P -> Q
		(define (with x e body) `(Lmpd ,e (Lcom12 (!! eex ,x (Lcom12 (exp ,body))))))
		(define (withs xs e body) `(Lmpd ,e (Lcom12 ,(el-ex xs (leaf body)))))
		(define (len ty) `(Lsyl natvNat (sylc list_lenTy ,ty (La1i abs_byteSized))))
		(define (nats ty) `(Lsyl anl (Lsyl abs_octSeq ,ty)))

		# --Octets from A to B with which each ELF has P
		(def F bly_lie ((A B L class) (bound v set) (P (wff v))) wff
			#"sx_isList abs_byte L /\ (pAdd A (natv (list_len L)) = B /\ A. v (abl_text v B L A mz -> P))")
		(def F bly_lies ((A B class) (bound v set) (P (wff v)) (dummy l set)) wff #"(pNat A /\ pNat B) /\ E. l bly_lie A B l v P")
		(theorem F bly_lieC ((A B L M class) (bound v set) (P (wff v))) #"L = M -> (bly_lie A B L v P <-> bly_lie A B M v P)" (proof (by congr)))
		(theorem F pub bly_liesI ((A B X class) (bound v set) (P (wff v))) #"(pNat A /\ pNat B) /\ bly_lie A B X v P -> bly_lies A B v P"
			(named
				`(iand anl (!! opsUse m (Lsyl sx_indSet ,(on 'anr 'anl)) (!! xPut l xSetS (mpbird (Lsyl (!! bly_lieC v) ,(tr 'anr (on 'anl 'anr))) ,(on 'anl 'anl 'anr)))))))
		(theorem F pub bly_liesOn ((A B class) (G wff) (bound v set) (P Q (wff v)) (h #"G /\ P -> Q")) #"G -> bly_lies A B v P -> bly_lies A B v Q"
			(named '(anim2d (!! eximd l (anim2d (anim2d (!! alimd v (imim2d (exp h)))))))))
		(theorem F bly_textAt ((V E L I J K class)) "I = J -> (abl_text V E L I K <-> abl_text V E L J K)" (proof (by congr)))
		(theorem F bly_lieBoth ((A C B L M class) (bound v set) (P Q (wff v)))
			(str #"((pNat A /\ (sx_isList abs_byte L /\ sx_isList abs_byte M)) /\ pAdd A (natv (list_len L)) = C) -> A. v (abl_text v C L A mz -> P) -> "
				#"A. v (abl_text v B M C mz -> Q) -> A. v (abl_text v B (list_append L M) A mz -> P /\ Q)")
			(let* ((g (λ steps (apply on (append '(anl anl anl) steps)))) (nA (g 'anl 'anl)) (t1 (g 'anl 'anr 'anl))
					(split `(Lsyl abl_textSplit (iand (iand (iand ,nA ,zero) (iand ,t1 ,(g 'anl 'anr 'anr))) anr)))
					(first (tr `(sylc pAddEq (Dadd02 ,nA) ,same) (g 'anr))))
				`(exp (Lsyl (!! alim v) (imp (!! alimd v (exp (exp (exp (iand
					(Lmpd (mpbid (Lsyl abl_textEnd ,first) ,(fst split)) ,(on 'anl 'anl 'anr))
					(Lmpd (mpbid (Lsyl bly_textAt ,(tr (sym `(Daddass ,nA ,zero ,(len t1))) first)) (Lsyl abl_textOn (iand (iand ,nA (sylc pAddNat ,zero ,(len t1))) ,(snd split))))
						,(on 'anl 'anr))))))))))))
		(theorem F pub bly_liesAnd ((A C B class) (bound v set) (P Q (wff v))) #"bly_lies A C v P /\ bly_lies C B v Q -> bly_lies A B v (P /\ Q)"
			(let* ((nA (on 'anl 'anl 'anl 'anl 'anl)) (nC (on 'anl 'anl 'anl 'anl 'anr)) (nB (on 'anl 'anl 'anr 'anl 'anr))
					(t1 (on 'anl 'anr 'anl)) (e1 (on 'anl 'anr 'anr 'anl)) (t2 (on 'anr 'anl)) (e2 (on 'anr 'anr 'anl)))
				(named
					(with 'l (on 'anl 'anr) (with 'm (on 'anl 'anr 'anr)
						`(Lsyl (!! bly_liesI v) (iand (iand ,nA ,nB) (iand ,(mp* 'list_appendTy t1 t2 '(La1i abs_byteSized))
							(iand ,(tr `(sylc pAddEq ,same ,(mp* 'abs_lenAppV (nats t1) (nats t2))) (sym `(Daddass ,nA ,(len t1) ,(len t2))) `(sylc pAddEq ,e1 ,same) e2)
								(Lmpd ,(on 'anr 'anr 'anr) (Lmpd ,(on 'anl 'anr 'anr 'anr) (Lsyl (!! bly_lieBoth v) (iand (iand ,nA (iand ,t1 ,t2)) ,e1)))))))))))))

		# --The place where they end
		(theorem F bly_sizeC ((A B U W class)) #"U = W -> ((sx_isNat U /\ pAdd A (natv U) = B) <-> (sx_isNat W /\ pAdd A (natv W) = B))" (proof (by congr)))
		(theorem F pub bly_liesSize ((A B class) (bound v set) (P (wff v)) (bound u set)) #"bly_lies A B v P -> E. u (sx_isNat u /\ pAdd A (natv u) = B)"
			(named
				(with 'l 'anr
					(let ((n `(sylc list_lenTy ,(on 'anr 'anl) (La1i abs_byteSized))))
						`(!! opsUse m (Lsyl sx_indSet ,n) (!! xPut u xSetS (mpbird (Lsyl bly_sizeC ,(tr 'anr (on 'anl 'anr))) (iand ,(down (down n)) ,(on 'anl 'anl 'anr 'anr 'anl)))))))))
		(theorem F bly_notLess ((A B U class)) #"(pNat A /\ pNat U) /\ pAdd A U = B -> ~ paLT B A" (proof (by lia :cert ((0 1)))))
		(theorem F pub bly_liesOrder ((A B class) (bound v set) (P (wff v))) #"bly_lies A B v P -> (pNat A /\ pNat B) /\ ~ paLT B A"
			(named
				`(iand anl ,(with 'u '(!! bly_liesSize v u) `(Lsyl bly_notLess (iand (iand ,(on 'anl 'anl 'anl) (Lsyl natvNat ,(on 'anr 'anl))) ,(on 'anr 'anr)))))))

		# --Octets for instructions, and for a test with its jump
		(define labels #"(sx_isLabels Ls /\ abs_lb Ls)")
		(theorem F bly_putsLen ((I L class)) #"sx_isList sxt_Ins I /\ sx_isLabels L -> natv (list_len (ab_puts I L sx_Nil)) = natv (bl_len I)"
			(tr '(Lsyl abg_lenPuts (iand Lid (La1i sx_isList_Nil))) `(sylc pAddEq ,same (La1i blg_lenNone)) '(Dadd02 (Lsyl natvNat (Lsyl bl_lenTy anl)))))
		(theorem F pub bly_liesText ((Ls X A B class) (bound v set))
			(str "(" labels #" /\ sx_isList abs_ins X) /\ (pNat A /\ pAdd A (natv (bl_len X)) = B) -> bly_lies A B v (blt_text v Ls X A B)")
			(let* ((ls (on 'anl 'anl 'anl)) (lb (on 'anl 'anl 'anr)) (ins (on 'anl 'anr)) (nA (on 'anr 'anl)) (typed `(Lsyl abg_insTy ,ins))
					(ends (on 'anr 'anr)) (nB `(mpbid (Lsyl bNatCong ,ends) (sylc pAddNat ,nA (Lsyl natvNat (Lsyl bl_lenTy ,typed))))))
				`(Lsyl (!! bly_liesI v) (iand (iand ,nA ,nB) (iand ,(mp* 'abs_putsB ins ls lb '(La1i sx_isList_Nil))
					(iand ,(tr `(sylc pAddEq ,same (Lsyl bly_putsLen (iand ,typed ,ls))) ends) (!! ialda v (iand (iand (iand ,(down nA) ,(down nB)) ,(down ins)) anr))))))))
		(def F local bly_forkBy ((V Ls X J I C N M U class)) wff
			#"(blt_text V Ls X I M /\ blt_text V Ls (blt_jcc J U) M C) /\ (sx_isNat U /\ pAdd C (natv U) = N)")
		(theorem F bly_forkByC ((V Ls X J I C N M U K W class)) #"M = K /\ U = W -> (bly_forkBy V Ls X J I C N M U <-> bly_forkBy V Ls X J I C N K W)" (proof (by congr)))
		(theorem F bly_forkSet ((V Ls X J I C N class) (bound m u set)) "bly_forkBy V Ls X J I C N m u -> blt_fork V Ls X J I C N" (named (ex '(m u) 'Lid)))
		(theorem F bly_forkI ((V Ls X J I C N M U class) (hM "xSet M")) "bly_forkBy V Ls X J I C N M U -> blt_fork V Ls X J I C N"
			(named
				`(!! opsUse m (La1i hM) (!! opsUse u (Lsyl sx_indSet ,(on 'anl 'anr 'anl)) (Lsyl bly_forkSet (mpbird (Lsyl bly_forkByC (iand ,(on 'anl 'anr) anr)) ,(on 'anl 'anl)))))))
		(theorem F bly_jccIs ((J U class)) #"J e. abs_byte /\ sx_isNat U -> sx_isList abs_ins (blt_jcc J U) /\ natv (bl_len (blt_jcc J U)) = Tb0 (Tb1 u1)"
			'(iand abg_jccB (Lsyl anr (Lsyl abg_jccLen (anim1 (Lsyl anl abs_byteE))))))
		(define byte "J e. abs_byte")
		(define forked (str "((" labels #" /\ sx_isList abs_ins X) /\ " byte #") /\ (pNat A /\ pAdd (pAdd A (natv (bl_len X))) (Tb0 (Tb1 u1)) = C)"))
		(theorem F pub bly_liesFork ((Ls X J A C N U class) (bound v set))
			(str "(" forked #") /\ (sx_isNat U /\ pAdd C (natv U) = N) -> bly_lies A C v (blt_fork v Ls X J A C N)")
			(let* ((ls (on 'anl 'anl 'anl 'anl)) (ins (on 'anl 'anl 'anl 'anr)) (nA (on 'anl 'anr 'anl)) (ends (on 'anl 'anr 'anr)) (jcc `(Lsyl bly_jccIs (iand ,(on 'anl 'anl 'anr) ,(on 'anr 'anl))))
					(mid `(sylc pAddNat ,nA (Lsyl natvNat (Lsyl bl_lenTy (Lsyl abg_insTy ,ins))))))
				`(Lmpd (Lsyl (!! bly_liesAnd v) (iand (Lsyl (!! bly_liesText v) (iand (iand ,ls ,ins) (iand ,nA ,same)))
						(Lsyl (!! bly_liesText v) (iand (iand ,ls ,(fst jcc)) (iand ,mid ,(tr `(sylc pAddEq ,same ,(snd jcc)) ends))))))
					(!! bly_liesOn v (Lsyl (bly_forkI blm_addSet) (iand anr ,(on 'anl 'anr)))))))

		# --A step from 3 derived ones, for any set that has them
		(define has #"((a es. i /\ b es. i) /\ d es. i)")
		(def F local bly_step3 ((R class) (a b d y set) (dummy i set)) wff (str "A. i (" has " -> iterEdge i y R)"))
		(theorem F bly_inUp ((R class) (c d set) (bound a set))#"incl c d /\ sx_in R c a -> sx_in R d a"
			(named
				'(iand (sylc inclAt anl (Lsyl sx_inMem anr)) (!! iald i (exp (sylc sx_inLeast (Lsyl anr anl) (sylc sx_lcDown (Lsyl anl anl) anr)))))))
		(theorem F bly_step3At ((R class) (a b d y set) (bound i set)) (str "bly_step3 R a b d y -> (" has " -> iterEdge i y R)") '(!! eal i))
		(theorem F bly_inStep3 ((R class) (c a b d set) (bound y set))
			#"(((sx_in R c a /\ sx_in R c b) /\ sx_in R c d) /\ y es. c) /\ bly_step3 R a b d y -> sx_in R c y"
			(let ((in (λ (p) `(sylc sx_inLeast ,(down p) anr))))
				(named
					`(iand ,(on 'anl 'anr) (!! iald i (exp (Lmpd (Lmpd (iand (iand ,(in (on 'anl 'anl 'anl 'anl)) ,(in (on 'anl 'anl 'anl 'anr))) ,(in (on 'anl 'anl 'anr))) (Lsyl (!! bly_step3At i) ,(on 'anl 'anr)))
						(sylc sx_lcAt anr ,(on 'anl 'anl 'anr)))))))))
		(theorem F bly_ind3 ((R class) (bound a b d y set))#"((sx_ind R a /\ sx_ind R b) /\ sx_ind R d) /\ bly_step3 R a b d y -> sx_ind R y"
			(let* ((in (λ (p) `(Lsyl (bi1i sx_indS) ,p))) (trans (λ (p q) `(sylc ws_inclTr ,p ,q))))
				(named
					`(!! opsUse c ,(in (on 'anl 'anl 'anl)) (!! opsUse e ,(in (on 'anl 'anl 'anl 'anr)) (!! opsUse f ,(in (on 'anl 'anl 'anl 'anr))
						(!! opsUse u (La1i (! ws_hull2 c e u)) (!! opsUse w (La1i (! ws_hull2 u f w)) (!! opsUse k (La1i (! hullExists w y k))
							(Lsyl sx_indOf (Lsyl bly_inStep3 (iand (iand (iand (iand
									(Lsyl bly_inUp (iand ,(trans (trans (fst (at 6 4)) (fst (at 6 5))) (fst (at 6 6))) ,(at 6 1)))
									(Lsyl bly_inUp (iand ,(trans (trans (snd (at 6 4)) (fst (at 6 5))) (fst (at 6 6))) ,(at 6 2))))
									(Lsyl bly_inUp (iand ,(trans (snd (at 6 5)) (fst (at 6 6))) ,(at 6 3)))) ,(snd (at 6 6)))
								,(snd (up 6))))))))))))))
		(theorem F bly_ind3c ((R A B D Y class) (G wff) (bound a b d y i set)
				(ha "G -> sx_ind R A") (hb "G -> sx_ind R B") (hd "G -> sx_ind R D") (hy "G -> xSet Y")
				(h #"((((G /\ a = A) /\ b = B) /\ d = D) /\ y = Y) /\ ((a es. i /\ b es. i) /\ d es. i) -> iterEdge i y R"))
			"G -> sx_ind R Y"
			(let ((is (λ (i p) `(mpbird (Lsyl sx_indCong ,(at 4 i)) (Lsyl ,p ,(up 4))))))
				`(!! opsUse a (Lsyl sx_indSet ha) (!! opsUse b (Lsyl sx_indSet (Lsyl hb anl)) (!! opsUse d (Lsyl sx_indSet (Lsyl hd (Lsyl anl anl))) (!! opsUse y (Lsyl hy ,(up 3))
					(mpbid (Lsyl sx_indCong anr) (Lsyl bly_ind3 (iand (iand (iand ,(is 1 'ha) ,(is 2 'hb)) ,(is 3 'hd)) (!! iald i (exp h)))))))))))

		# --The sets of the blocks
		(theorem F bly_andSet ((g q set)) "xSet (blm_and g q)"
			(named
				(let ((in (λ (part) `(sylc inclAt ,(on 'anl 'anl 'anr part) (Lsyl (bi1i mMember) (Lsyl sx_elAt anr))))))
					`(ax_mp tru (!! opsUse u (La1i (! ws_hull2 g q u)) (Lsyl (!! bsSep s t) (!! iald t (exp
						(Lmpd (Lsyl blh_inBoth (Lsyl sx_elOf anr)) (eord (exp ,(in 'anl)) (exp ,(in 'anr))))))))))))
		(theorem F bly_andC ((A B C D class)) #"A = C /\ B = D -> (xSet (blm_and A B) <-> xSet (blm_and C D))" (proof (by congr)))
		(theorem F bly_andSets ((K L class)) #"xSet K /\ xSet L -> xSet (blm_and K L)"
			(named `(!! opsUse k anl (!! opsUse l (Lsyl anr anl) (mpbid (Lsyl bly_andC (iand ,(on 'anl 'anr) anr)) (La1i bly_andSet))))))
		(theorem F bly_startsOne ((F class) (a b set)) #"blt_starts F a /\ blt_starts F b -> a = b"
			(let* ((fields (λ (n) (apply pS (map (λ (i) 'xSetS) (iota 0 1 n))))) (rest (λ (s n e) (snd `(xInjD ,s ,(fields n) ,s ,(fields n) ,e))))
					(both (rest 'xSetS 4 (rest 'xSetS 5 (rest (num 0) 6 (tr (sym (on 'anl 'anr)) 'anr))))))
				(named (withs '(n1 a1 c1 d1 v1) 'anl (withs '(n2 a2 c2 d2 v2) (on 'anl 'anr) (fst `(xInjD xSetS ,(fields 3) xSetS ,(fields 3) ,both)))))))
		(theorem F bly_blockC ((F K T class) (z y set) (bound o set)) #"z = y -> (E. o (blt_starts F o /\ z = pr o (pr K T)) <-> E. o (blt_starts F o /\ y = pr o (pr K T)))" (proof (by congr)))
		(theorem F bly_blockAt ((F K T class) (y set) (bound o set)) #"y ec. blt_block F K T -> E. o (blt_starts F o /\ y = pr o (pr K T))"
			(named '(Lsyl (!! sx_abE z v (!! bly_blockC o)) sx_elOf)))
		(theorem F bly_blockSet ((f k t o set)) "blt_starts f o -> xSet (blt_block f k t)"
			(named
				`(!! opsUse y (La1i ,(pS 'xSetS 'xSetS 'xSetS)) (!! opsUse u (La1i (! hullExists y y u)) (Lsyl (!! bsSep s j) (!! iald j (exp
					,(with 'p '(Lsyl (!! bly_blockAt p) anr)
						`(Lsyl (bi1i mMember) (Lsyl sx_elAt (sylc xElL
							,(tr (on 'anl 'anl 'anl 'anr) `(sylc xPairEq (Lsyl bly_startsOne (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anr 'anl))) ,same) (sym '(Lsyl anr anr)))
							(Lsyl sx_elOf (Lsyl (bi2i mMember) ,(on 'anl 'anl 'anr 'anr))))))))))))))

		# --The rows
		(define (is q s d h r i x rn j) (str "blt_is " q " " s " " d " " h " " r " " i " " x " " rn " " j))
		(define (shows x) (str "blt_shows V Ls Z Rr En (" x ")"))
		(define item "(pr (blt_with f e x) r)")
		(define with-set '(xSetP xSetS (xSetP xSetS xSetS)))
		(define more-set `(xSetP ,with-set xSetS))
		(define none-set (num 0))
		(define (three lemma a b c) `(ax_mp ,c (ax_mp ,b (ax_mp ,a ,lemma))))
		(define (two lemma a b) `(ax_mp ,b (ax_mp ,a ,lemma)))
		(define (made-with s q r x) (pS (pS (pS (num q) s 'xSetS 'xSetS) r 'xSetS) x 'xSetS 'xSetS))
		(define (made q r x) (made-with 'xSetS q r x))
		(define (deep n p) (if (= n 0) p `(orrd ,(deep (- n 1) p))))
		(def F bly_code ((Ls Z Rr En X A B class) (dummy v set)) wff "bly_lies A B v (blt_shows v Ls Z Rr En X)")
		(define (lies a b x) (str "bly_code Ls Z Rr En (" x ") " a " " b))
		(define (coded ins a c) (str "((" labels #" /\ sx_isList abs_ins (" ins #")) /\ (pNat " a #" /\ pAdd " a " (natv (bl_len (" ins "))) = " c "))"))
		(define (forks ins a c) (str "((" labels #" /\ sx_isList abs_ins (" ins #")) /\ (pNat " a #" /\ pAdd (pAdd " a " (natv (bl_len (" ins ")))) (Tb0 (Tb1 u1)) = " c "))"))
		# the row, from the proofs PS in G of its at most 3 premises, SET that the conclusion is a set, and BODY of that they are in i, G and the last equation
		(define (derived ps set row names body)
			(let* ((ps (append ps (map (λ (i) (last ps #false)) (iota 0 1 (- 3 (length ps))))))
					(mem (λ (eq in) `(Lsyl blt_mem (iand ,eq ,in)))))
				`(!! bly_ind3c a1 b1 d1 y1 i1 ,@ps ,set (Lsyl (bi2i blt_showsAt) (Lsyl (!! ,row ,@names)
					,(body (mem (on 'anl 'anl 'anl 'anl 'anr) (on 'anr 'anl 'anl)) (mem (on 'anl 'anl 'anl 'anr) (on 'anr 'anl 'anr)) (mem (on 'anl 'anl 'anr) (on 'anr 'anr)) (up 5) (on 'anl 'anr)))))))
		(define (step k names) (named (deep k `(orld ,(ex names 'Lid)))))

		# a value, and an op without one
		(define let-names '(s d h f e x r a b t g n o w c j))
		(define let-prem (is "mz" "(bl_after s n o)" "(yb_set d (natv n) w)" "h" "r" "c" "(pr t g)" "j" "b"))
		(define let-side #"(blt_let d f n o w /\ bl_fuse n o t = sx_Z)")
		(define let-text "blt_text V Ls (bl_op s o) a c")
		(define let-made (is "mz" "s" "d" "h" item "a" "(pr (sx_bLet n o t) g)" "j" "b"))
		(theorem F bly_rowLet ((V Ls Z Rr En class) (i y set) (bound s d h f e x r a b t g n o w c j set))
			(str "((" let-prem #" e. i /\ " let-side #") /\ " let-text #") /\ y = " let-made " -> blt_showsRow V Ls Z Rr En i y") (step 1 let-names))
		(theorem F bly_showsLet((V Ls Z Rr En class) (bound s d h f e x r a b t g n o w c j set))
			(str "(" (shows let-prem) #" /\ " let-side #") /\ " let-text " -> " (shows let-made))
			(derived (list '(Lsyl anl anl)) `(La1i ,(made 0 more-set (pS (three 'sx_bLet_set 'xSetS 'xSetS 'xSetS) 'xSetS))) 'bly_rowLet let-names
				(λ (m1 m2 m3 g y) `(iand (iand (iand ,m1 (Lsyl anr (Lsyl anl ,g))) (Lsyl anr ,g)) ,y))))
		(theorem F bly_liesLet((Ls Z Rr En class) (bound s d h f e x r a b t g n o w c j set))
			(str "(" (lies "c" "b" let-prem) #" /\ " let-side #") /\ " (coded "bl_op s o" "a" "c") " -> " (lies "a" "b" let-made))
			`(Lmpd (Lsyl (!! bly_liesAnd v) (iand (Lsyl (!! bly_liesText v) anr) (Lsyl anl anl)))
				(!! bly_liesOn v (Lsyl (!! bly_showsLet ,@let-names) (iand (iand ,(on 'anr 'anr) ,(on 'anl 'anl 'anr)) ,(on 'anr 'anl))))))
		(define do-names '(s d h f e x r a b t g o c j))
		(define do-prem (is "mz" "s" "d" "h" "r" "c" "(pr t g)" "j" "b"))
		(define do-made (is "mz" "s" "d" "h" item "a" "(pr (sx_bDo o t) g)" "j" "b"))
		(theorem F bly_rowDo ((V Ls Z Rr En class) (i y set) (bound s d h f e x r a b t g o c j set))
			(str "((" do-prem #" e. i /\ blt_do f o) /\ " let-text #") /\ y = " do-made " -> blt_showsRow V Ls Z Rr En i y") (step 2 do-names))
		(theorem F bly_showsDo((V Ls Z Rr En class) (bound s d h f e x r a b t g o c j set))
			(str "(" (shows do-prem) #" /\ blt_do f o) /\ " let-text " -> " (shows do-made))
			(derived (list '(Lsyl anl anl)) `(La1i ,(made 0 more-set (pS (two 'sx_bDo_set 'xSetS 'xSetS) 'xSetS))) 'bly_rowDo do-names
				(λ (m1 m2 m3 g y) `(iand (iand (iand ,m1 (Lsyl anr (Lsyl anl ,g))) (Lsyl anr ,g)) ,y))))
		(theorem F bly_liesDo((Ls Z Rr En class) (bound s d h f e x r a b t g o c j set))
			(str "(" (lies "c" "b" do-prem) #" /\ blt_do f o) /\ " (coded "bl_op s o" "a" "c") " -> " (lies "a" "b" do-made))
			`(Lmpd (Lsyl (!! bly_liesAnd v) (iand (Lsyl (!! bly_liesText v) anr) (Lsyl anl anl)))
				(!! bly_liesOn v (Lsyl (!! bly_showsDo ,@do-names) (iand (iand ,(on 'anr 'anr) ,(on 'anl 'anl 'anr)) ,(on 'anr 'anl))))))

		# a branch, alone and fused with the comparison before it
		(define blocks-set `(iani xSetS (ax_mp (iani xSetS xSetS) bly_andSets)))
		(define arms-set `(ax_mp ,blocks-set bly_andSets))
		(define (arms-body m1 m2 m3 g y) `(iand (iand (iand ,m1 (iand ,m2 ,m3)) (Lsyl anr (Lsyl anl ,g))) (iand (Lsyl anr ,g) ,y)))
		(define arms-from (list '(Lsyl anl (Lsyl anl anl)) '(Lsyl anl (Lsyl anr (Lsyl anl anl))) '(Lsyl anr (Lsyl anr (Lsyl anl anl)))))
		# G is the 3 parts and what is known, then the test with its jump J, a proof of that it is an octet
		(define (arms-lie shows names octet)
			(let ((mid `(Lsyl (!! bly_liesAnd v) (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anl 'anr 'anl)))))
				(with 'u1 `(Lsyl (!! bly_liesSize v u1) ,mid)
					`(Lmpd (Lsyl (!! bly_liesAnd v) (iand
							(Lsyl (!! bly_liesFork v) (iand (iand (iand ,(on 'anl 'anr 'anl) (La1i ,octet)) ,(on 'anl 'anr 'anr)) anr))
							(Lsyl (!! bly_liesAnd v) (iand ,(down mid) ,(on 'anl 'anl 'anl 'anr 'anr)))))
						(Lsyl (!! bly_liesOn v (Lsyl (!! ,shows ,@names)
								(iand (iand (iand ,(on 'anr 'anr 'anl 'anl) (iand ,(on 'anr 'anr 'anl 'anr) ,(on 'anr 'anr 'anr))) ,(on 'anl 'anl 'anr)) ,(on 'anr 'anl))))
							anl)))))
		(define (three-lie p1 p2 p3 side) (str "(" (lies "c" "k" p1) #" /\ (" (lies "k" "m" p2) #" /\ " (lies "m" "b" p3) #")) /\ " side))
		(define (three-show p1 p2 p3 side) (str "(" (shows p1) #" /\ (" (shows p2) #" /\ " (shows p3) #")) /\ " side))
		(define (three-in p1 p2 p3 side) (str "(" p1 #" e. i /\ (" p2 #" e. i /\ " p3 #" e. i)) /\ " side))
		(define branch-1 (is "mz" "s" "d" "h" "r" "c" "(pr t g)" "j" "k"))
		(define branch-2 (is "u1" "s" "d" "h" "j" "k" "q" "l" "m"))
		(define branch-3 (is "mz" "s" "d" "h" "l" "m" "(pr u w)" "p" "b"))
		(define octet-84 "(sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))")
		(define branch-fork (λ (v) (str "blt_fork " v " Ls (bl_test s (sx_bWord n)) " octet-84 " a c m")))
		(define branch-made (is "mz" "s" "d" "h" item "a" "(pr (sx_bBranch n t u) (blm_and g (blm_and q w)))" "p" "b"))
		(define arm-names '(s d h f e x r a b t g n c j k l m p q u w))
		(theorem F bly_rowBranch ((V Ls Z Rr En class) (i y set) (bound s d h f e x r a b t g n c j k l m p q u w set))
			(str "(" (three-in branch-1 branch-2 branch-3 "blt_branch f n") #") /\ (" (branch-fork "V") #" /\ y = " branch-made ") -> blt_showsRow V Ls Z Rr En i y") (step 3 arm-names))
		(theorem F bly_showsBranch((V Ls Z Rr En class) (bound s d h f e x r a b t g n c j k l m p q u w set))
			(str "(" (three-show branch-1 branch-2 branch-3 "blt_branch f n") #") /\ " (branch-fork "V") " -> " (shows branch-made))
			(derived arms-from `(La1i ,(made 0 more-set (pS (three 'sx_bBranch_set 'xSetS 'xSetS 'xSetS) arms-set))) 'bly_rowBranch arm-names arms-body))
		(define byte-84 `(ax_mp tru (sylc abs_byteI (La1i ,(sxb-isnat 132)) (mpbird (Lsyl word_ltCongL ,(sxb-natv 132)) (La1i ,(lt 132 256))))))
		(theorem F bly_liesBranch((Ls Z Rr En class) (bound s d h f e x r a b t g n c j k l m p q u w set))
			(str "(" (three-lie branch-1 branch-2 branch-3 "blt_branch f n") #") /\ " (forks "bl_test s (sx_bWord n)" "a" "c") " -> " (lies "a" "b" branch-made))
			(arms-lie 'bly_showsBranch arm-names byte-84))
		(define waiting "(pr s (pr n o))")
		(define waiting-set '(xSetP xSetS (xSetP xSetS xSetS)))
		(define fused-let "(sx_bLet n o (sx_bBranch n t u))")
		(define fused-set (three 'sx_bLet_set 'xSetS 'xSetS (three 'sx_bBranch_set 'xSetS 'xSetS 'xSetS)))
		(define wait-names '(s d h f e x r a b t g n o w j u))
		(define wait-side #"(blt_let d f n o w /\ ~ bl_fuse n o (sx_bBranch n t u) = sx_Z)")
		(define (wait-prem r g) (is "u2" waiting "d" "h" r "a" (str "(pr " fused-let " " g ")") "j" "b"))
		(define (wait-made r g) (is "mz" "s" "d" "h" (str "(pr (blt_with f e x) " r ")") "a" (str "(pr " fused-let " " g ")") "j" "b"))
		(theorem F bly_rowWaits ((V Ls Z Rr En class) (i y set) (bound s d h f e x r a b t g n o w j u set))
			(str "((" (wait-prem "r" "g") #" e. i /\ " wait-side #") /\ y = " (wait-made "r" "g") ") -> blt_showsRow V Ls Z Rr En i y") (step 4 wait-names))
		(theorem F bly_showsWaits ((V Ls Z Rr En class) (bound s d h f e x r a b t g n o w j u set))
			(str (shows (wait-prem "r" "g")) #" /\ " wait-side " -> " (shows (wait-made "r" "g")))
			(derived (list 'anl) `(La1i ,(made 0 more-set (pS fused-set 'xSetS))) 'bly_rowWaits wait-names
				(λ (m1 m2 m3 g y) `(iand (iand ,m1 (Lsyl anr ,g)) ,y))))
		(define (wait-lies r g) (str (lies "a" "b" (wait-prem r g)) #" /\ " wait-side " -> " (lies "a" "b" (wait-made r g))))
		(theorem F bly_liesWaits ((Ls Z Rr En class) (bound s d h f e x r a b t g n o w j u set)) (wait-lies "r" "g")
			`(Lmpd anl (!! bly_liesOn v (Lsyl (!! bly_showsWaits ,@wait-names) (iand anr anlr)))))
		(theorem F bly_waitsC ((Ls Z Rr En R G class) (s d h f e x r a b t g n o w j u set))
			(str #"r = R /\ g = G -> ((" (wait-lies "r" "g") ") <-> (" (wait-lies "R" "G") "))") (proof (by congr)))
		(theorem F bly_liesWaitsOf ((Ls Z Rr En R G class) (bound s d h f e x r a b t g n o w j u set) (hR "xSet R") (hG "xSet G")) (wait-lies "R" "G")
			`(ax_mp tru (!! opsUse r (La1i hR) (!! opsUse g (La1i hG) (mpbid (Lsyl bly_waitsC (iand ,(at 2 1) ,(at 2 2))) (La1i (!! bly_liesWaits ,@wait-names)))))))
		(define fused-names '(s d h z r a b t g n o c j k l m p q u w))
		(define (fused-arm v) (str "(bl_set s n (sx_pConst " v "))"))
		(define fused-1 (is "mz" (fused-arm "(sx_B1 sx_Z)") "(yb_set d (natv n) u1)" "h" "r" "c" "(pr t g)" "j" "k"))
		(define fused-3 (is "mz" (fused-arm "sx_Z") "(yb_set d (natv n) u1)" "h" "l" "m" "(pr u w)" "p" "b"))
		(define fuse "bl_fuse n o (sx_bBranch n t u)")
		(define fused-side (str #"(blt_branch z n /\ ~ " fuse " = sx_Z)"))
		(define fused-fork (λ (v) (str "blt_fork " v " Ls (bl_test s o) (" fuse ") a c m")))
		(define branch-item "(pr (blt_with z mz mz) r)")
		(define branch-set `(xSetP (xSetP xSetS (xSetP ,none-set ,none-set)) xSetS))
		(define fused-blocks "(blm_and g (blm_and q w))")
		(define fused-made (is "u2" waiting "d" "h" branch-item "a" (str "(pr " fused-let " " fused-blocks ")") "p" "b"))
		(theorem F bly_rowFused ((V Ls Z Rr En class) (i y set) (bound s d h z r a b t g n o c j k l m p q u w set))
			(str "(" (three-in fused-1 branch-2 fused-3 fused-side) #") /\ (" (fused-fork "V") #" /\ y = " fused-made ") -> blt_showsRow V Ls Z Rr En i y") (step 5 fused-names))
		(theorem F bly_showsFused ((V Ls Z Rr En class) (bound s d h z r a b t g n o c j k l m p q u w set))
			(str "(" (three-show fused-1 branch-2 fused-3 fused-side) #") /\ " (fused-fork "V") " -> " (shows fused-made))
			(derived arms-from `(La1i ,(made-with waiting-set 2 branch-set (pS fused-set arms-set))) 'bly_rowFused fused-names arms-body))
		(theorem F bly_liesWaiting ((Ls Z Rr En class) (bound s d h z r a b t g n o c j k l m p q u w set))
			(str "(" (three-lie fused-1 branch-2 fused-3 fused-side) #") /\ " (forks "bl_test s o" "a" "c") " -> " (lies "a" "b" fused-made))
			(arms-lie 'bly_showsFused fused-names '(ax_mp tru abg_fuseB)))
		# the comparison with the branch right behind it
		(define both-side (str #"((blt_let d f n o y /\ blt_branch z n) /\ ~ " fuse " = sx_Z)"))
		(theorem F bly_liesFused ((Ls Z Rr En class) (bound s d h f e x z r a b t g n o y c j k l m p q u w set))
			(str "(" (three-lie fused-1 branch-2 fused-3 both-side) #") /\ " (forks "bl_test s o" "a" "c") " -> "
				(lies "a" "b" (is "mz" "s" "d" "h" (str "(pr (blt_with f e x) " branch-item ")") "a" (str "(pr " fused-let " " fused-blocks ")") "p" "b")))
			(let ((side (on 'anl 'anr)))
				`(Lsyl (!! bly_liesWaitsOf s d h f e x k a b t l n o y p u ,branch-set ,arms-set) (iand
					(Lsyl (!! bly_liesWaiting ,@fused-names) (iand (iand ,(on 'anl 'anl) (iand ,(pth side 'anl 'anr) ,(pth side 'anr))) anr))
					(iand ,(pth side 'anl 'anl) ,(pth side 'anr))))))

		# an item of a higher rank, the end of a body, and no block
		(define lift-names '(s d h f r a b c j k q x))
		(define lift-prem (is "q" "s" "d" "k" "c" "a" "x" "j" "b"))
		(define lift-made (is "q" "s" "d" "h" "(pr f r)" "a" "x" "j" "b"))
		(define lifted #"(pr (pr h (pr f r)) (pr k c) e. Rr /\ (q = u1 <-> blt_opens f))")
		(theorem F bly_rowLift ((V Ls Z Rr En class) (i y set) (bound s d h f r a b c j k q x set))
			(str "(" lift-prem #" e. i /\ " lifted #") /\ y = " lift-made " -> blt_showsRow V Ls Z Rr En i y") (step 6 lift-names))
		(theorem F bly_showsLift((V Ls Z Rr En class) (bound s d h f r a b c j k q x set))
			(str (shows lift-prem) #" /\ " lifted " -> " (shows lift-made))
			(derived (list 'anl) `(La1i ,(pS (pS (pS 'xSetS 'xSetS 'xSetS 'xSetS) (pS 'xSetS 'xSetS) 'xSetS) 'xSetS 'xSetS 'xSetS)) 'bly_rowLift lift-names
				(λ (m1 m2 m3 g y) `(iand (iand ,m1 (Lsyl anr ,g)) ,y))))
		(theorem F bly_liesLift((Ls Z Rr En class) (bound s d h f r a b c j k q x set))
			(str (lies "a" "b" lift-prem) #" /\ " lifted " -> " (lies "a" "b" lift-made))
			`(Lmpd anl (!! bly_liesOn v (Lsyl (!! bly_showsLift ,@lift-names) (iand anr (Lsyl anr anl))))))
		(define end-made (is "mz" "s" "d" "h" item "a" "(pr t mz)" "r" "b"))
		(theorem F bly_liesEnd((Ls Z Rr En class) (bound s d h f e x r a b t p set))
			(str #"(blt_end f e x t /\ (sx_isNat p /\ natv p = pAdd Z b)) /\ " (coded "bl_end s t Ls p" "a" "b") " -> " (lies "a" "b" end-made))
			`(Lmpd (Lsyl (!! bly_liesText v) anr) (!! bly_liesOn v (Lsyl (!! blt_showsEnd s d h f e x r a b t p) (iand ,(on 'anl 'anl 'anl) (iand ,(on 'anl 'anl 'anr) anr))))))
		(define none-made (is "u1" "s" "d" "h" "r" "a" "mz" "r" "a"))
		(theorem F bly_liesNone((Ls Z Rr En class) (bound s d h r a set)) (str "pNat a -> " (lies "a" "a" none-made))
			`(Lsyl (!! bly_liesI v) (iand (iand Lid Lid) (iand (La1i sx_isList_Nil) (iand ,(tr `(sylc pAddEq ,same (La1i blg_lenNone)) '(Dadd02 Lid))
				(!! ialda v (Lsyl (!! blt_showsNone s d h r a) anl)))))))

		# a block
		(define block-names '(s d h f e x r a b t g n c j k l m w))
		(define block-1 (is "mz" "(bl_enter k)" "l" "w" "r" "a" "(pr t g)" "j" "c"))
		(define block-2 (is "u1" "s" "d" "h" "j" "c" "m" "n" "b"))
		(define block-side #"((E. o (blt_starts f o /\ blt_address Ls o (pAdd Z a)) /\ blt_params k e x l) /\ pr (pr h (blt_with f e x)) w e. En)")
		(define block-made (is "u1" "s" "d" "h" item "a" "(blm_and (blt_block f k t) (blm_and g m))" "n" "b"))
		(theorem F bly_rowBlock ((V Ls Z Rr En class) (i y set) (bound s d h f e x r a b t g n c j k l m w o set))
			(str "((" block-1 #" e. i /\ " block-2 #" e. i) /\ " block-side #") /\ y = " block-made " -> blt_showsRow V Ls Z Rr En i y") (named (deep 8 (ex block-names 'Lid))))
		(theorem F bly_setsC ((X Y class) (s d h ri a n b set)) (str "X = Y -> (xSet (" (is "u1" "s" "d" "h" "ri" "a" "X" "n" "b") ") <-> xSet (" (is "u1" "s" "d" "h" "ri" "a" "Y" "n" "b") "))") (proof (by congr)))
		(theorem F bly_madeC ((X class) (s d h ri a n b set)) (str "xSet X -> xSet (" (is "u1" "s" "d" "h" "ri" "a" "X" "n" "b") ")")
			(named `(!! opsUse x1 Lid (mpbid (Lsyl bly_setsC anr) (La1i ,(made 1 'xSetS 'xSetS))))))
		(theorem F bly_itemC ((R I Q S D Y A X N B class)) #"R = I -> (xSet (blt_is Q S D Y R A X N B) <-> xSet (blt_is Q S D Y I A X N B))" (proof (by congr)))
		(theorem F bly_showsBlock((V Ls Z Rr En class) (bound s d h f e x r a b t g n c j k l m w o set))
			(str "(" (shows block-1) #" /\ " (shows block-2) #") /\ " block-side " -> " (shows block-made))
			(derived (list '(Lsyl anl anl) '(Lsyl anr anl))
				`(!! opsUse r1 (La1i ,more-set) (mpbid (Lsyl bly_itemC anr) (Lsyl bly_madeC (Lsyl bly_andSets (iand
					(Lsyl (!! eex o (Lsyl bly_blockSet anl)) ,(on 'anl 'anr 'anl 'anl)) (La1i (ax_mp (iani xSetS xSetS) bly_andSets)))))))
				'bly_rowBlock (append block-names '(o)) (λ (m1 m2 m3 g y) `(iand (iand (iand ,m1 ,m2) (Lsyl anr ,g)) ,y))))
		(theorem F bly_liesBlock((Ls Z Rr En class) (bound s d h f e x r a b t g n c j k l m w o set))
			(str "(" (lies "a" "c" block-1) #" /\ " (lies "c" "b" block-2) #") /\ " block-side " -> " (lies "a" "b" block-made))
			`(Lmpd (Lsyl (!! bly_liesAnd v) anl) (!! bly_liesOn v (Lsyl (!! bly_showsBlock ,@block-names o) (iand anr (Lsyl anr anl))))))
	))
