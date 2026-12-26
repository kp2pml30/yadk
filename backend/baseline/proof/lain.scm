# Where `blt_shows` has a body or blocks, their code lies in the ELF as `abl_lies` says: the rows of the rule, 1 lemma each
(define-library (backend baseline proof lain)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) el-ex leaf)
		(only (bootstrap sx lib context) tr mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (backend amd64-baseline proof every) at-form)
		(backend object proof tac)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend amd64-baseline proof like) F) backend/amd64-baseline/proof/like:)
		(prefix (only (backend amd64-baseline proof fuses) F) backend/amd64-baseline/proof/fuses:)
		(prefix (only (backend baseline proof zones) F) backend/baseline/proof/zones:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lain"))
		(import-unit F backend/amd64-baseline/proof/like:F)
		(import-unit F backend/amd64-baseline/proof/fuses:F)
		(import-unit F backend/baseline/proof/zones:F)
		(import-unit F logic/word/lia:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (sym p) `(opsSym ,p))
		(define (down p) `(Lsyl ,p anl))
		# G -> Q from E : G -> E. XS P and BODY : G /\ P -> Q
		(define (withs xs e body) `(Lmpd ,e (Lcom12 ,(el-ex xs (leaf body)))))

		# --Blocks with typed bodies
		(def F blt_typed ((X class) (dummy o x k t set)) wff #"A. o A. x (pr o x e. X -> E. k E. t (x = pr k t /\ (sx_isList sxt_BTy k /\ sx_isBTerm t)))")
		(theorem F blt_typedAnd ((X Y class)) #"blt_typed (blm_and X Y) -> blt_typed X /\ blt_typed Y"
			(named
				(let ((side (λ (in) `(!! iald o (!! ialda x (Lmpd (Lsyl ,in anr) (Lsyl (!! eal x) (Lsyl (!! eal o) anl))))))))
					`(iand ,(side 'blm_inLeft) ,(side 'blm_inRight)))))
		(theorem F blt_blockC ((F K T Z Y class) (bound o set)) #"Z = Y -> (E. o (blt_starts F o /\ Z = pr o (pr K T)) <-> E. o (blt_starts F o /\ Y = pr o (pr K T)))" (proof (by congr)))
		(theorem F blt_startsC ((F A B class)) "A = B -> (blt_starts F A <-> blt_starts F B)" (proof (by congr)))
		(theorem F blt_blockHas ((f k t set) (bound o set)) "blt_starts f o -> pr o (pr k t) e. blt_block f k t"
			(named `(sylc (!! sx_abI z v (!! blt_blockC o1)) (La1i (xSetP xSetS (xSetP xSetS xSetS))) (!! xPut o1 xSetS (iand (mpbird (Lsyl blt_startsC anr) anl) (sylc xPairEq ,(sym 'anr) ,same))))))
		(theorem F blt_typedOne ((f k t set) (bound o set)) #"blt_starts f o /\ blt_typed (blt_block f k t) -> sx_isList sxt_BTy k /\ sx_isBTerm t"
			(named
				`(!! opsUse x (La1i (xSetP xSetS xSetS)) ,(withs '(k1 t1) `(Lmpd (sylc xElL (sylc xPairEq ,same (opsSym anr)) (Lsyl blt_blockHas ,(on 'anl 'anl))) (Lsyl (!! eal x) (Lsyl (!! eal o) ,(on 'anl 'anr))))
					(let ((is `(xInjD xSetS xSetS xSetS xSetS ,(tr (sym (on 'anl 'anr)) (on 'anr 'anl)))))
						`(iand (mpbird (Lsyl sx_indCong ,(fst is)) ,(on 'anr 'anr 'anl)) (mpbird (Lsyl sx_indCong ,(snd is)) ,(on 'anr 'anr 'anr))))))))

		# --What a member of the rule says
		(define (known b) (str "(bly_labels Ls /\\ paLT (pAdd u400000 " b ") elf_codeEnd)"))
		# the body T from the registers S on lies at A, the blocks G at the ends of its arms behind it, all before B
		(def F blt_bodyLies ((V Ls S A T G B class)) wff
			(str #"((pNat A /\ pNat B) /\ ~ paLT B A) /\ ((" (known "B") #" /\ (sx_isRegs S /\ (sx_isBTerm T /\ blt_typed G))) -> paLT A B /\ (abl_lies V Ls T S A /\ blt_zone V Ls G (ms A) B))"))
		(def F blt_blocksLie ((V Ls X A B class)) wff
			(str #"((pNat A /\ pNat B) /\ ~ paLT B A) /\ (" (known "B") #" /\ blt_typed X -> blt_zone V Ls X A B)"))

		# --Order
		(define nats3 #"((pNat A /\ pNat C) /\ pNat B)")
		(theorem F blt_orderOn ((A B C class)) (str nats3 #" /\ (~ paLT C A /\ ~ paLT B C) -> ~ paLT B A") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blt_lessOn ((A B C class)) (str nats3 #" /\ (~ paLT C A /\ paLT C B) -> paLT A B") (proof (by lia :cert ((0 1) (1 1)))))
		# that the part from K to M is within that from I to J
		(define (within i j k m) (str "(((pNat " i #" /\ pNat " j #") /\ (pNat " k #" /\ pNat " m #")) /\ (~ paLT " k " " i #" /\ ~ paLT " j " " m "))"))
		(define (between i j k) (str "(((pNat " i #" /\ pNat " j #") /\ pNat " k #") /\ (~ paLT " k " " i #" /\ ~ paLT " j " " k "))"))
		(theorem F blt_behindWithin ((A B C class)) (str nats3 #" /\ ~ paLT C A -> " (within "(ms A)" "B" "(ms C)" "B")) (proof (by lia :cert (#false (((0 1)) #false)))))
		(theorem F blt_forkOrder ((A D C U N class)) #"((((pNat A /\ pNat D) /\ ~ paLT D A) /\ ((pNat D /\ pNat C) /\ ~ paLT C D)) /\ pNat U) /\ pAdd C U = N -> ((pNat A /\ pNat C) /\ pNat N) /\ (~ paLT C A /\ ~ paLT N C)"
			(proof (by lia :cert (#false (((1 1) (2 1)) ((0 1)))))))
		(define nats5 #"(((pNat A /\ pNat C) /\ (pNat K /\ pNat M)) /\ pNat B)")
		(define order5 #"((~ paLT C A /\ ~ paLT K C) /\ (~ paLT M K /\ ~ paLT B M))")
		(define arms5 (str "(" nats5 #" /\ " order5 ")"))
		(theorem F blt_arms5 ((A C K M B class))
			(str #"(((pNat A /\ pNat C) /\ pNat M) /\ (~ paLT C A /\ ~ paLT M C)) /\ (((pNat C /\ pNat K) /\ ~ paLT K C) /\ (((pNat K /\ pNat M) /\ ~ paLT M K) /\ ((pNat M /\ pNat B) /\ ~ paLT B M))) -> " arms5)
			`(iand (iand (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anr 'anl 'anl)) ,(on 'anr 'anr 'anr 'anl 'anr)) (iand (iand ,(on 'anl 'anr 'anl) ,(on 'anr 'anl 'anr)) (iand ,(on 'anr 'anr 'anl 'anr) ,(on 'anr 'anr 'anr 'anr)))))
		(theorem F blt_armsOrder ((A C K M B class)) (str arms5 #" -> (pNat A /\ pNat B) /\ ~ paLT B A") (proof (by lia :cert (#false ((0 1) (1 1) (2 1) (3 1))))))
		(theorem F blt_armsNear ((A C K M B class)) (str arms5 #" -> ~ paLT B K /\ ~ paLT B M") (proof (by lia :cert (((2 1) (3 1)) ((3 1))))))
		(theorem F blt_armsLess ((A C K M B class)) (str arms5 #" /\ paLT C K -> paLT A B") (proof (by lia :cert ((0 1) (4 1) (2 1) (3 1)))))
		(theorem F blt_armsFirst ((A C K M B class)) (str arms5 " -> " (within "(ms A)" "K" "(ms C)" "K")) (proof (by lia :cert (#false (((0 1)) #false)))))
		(theorem F blt_armsAll ((A C K M B class)) (str arms5 #" /\ paLT C K -> " (between "(ms A)" "B" "K")) (proof (by lia :cert (#false (((0 1) (4 1)) ((2 1) (3 1)))))))
		(theorem F blt_armsSecond ((A C K M B class)) (str arms5 " -> " (within "M" "B" "(ms M)" "B")) (proof (by lia)))
		(theorem F blt_armsRest ((A C K M B class)) (str arms5 " -> " (between "K" "B" "M")) (proof (by lia :cert (#false (((2 1)) ((3 1)))))))
		(theorem F blt_blockFirst ((A C B class)) (str nats3 #" /\ (paLT A C /\ ~ paLT B C) -> " (between "A" "B" "(ms A)")) (proof (by lia :cert (#false (#false ((0 1) (1 1)))))))
		(theorem F blt_blockRest ((A C B class)) (str nats3 #" /\ (paLT A C /\ ~ paLT B C) -> " (between "(ms A)" "B" "C")) (proof (by lia :cert (#false (((0 1)) ((1 1)))))))
		(theorem F blt_belowEnd ((C B class)) #"((pNat C /\ pNat B) /\ ~ paLT B C) /\ paLT (pAdd u400000 B) elf_codeEnd -> paLT (pAdd u400000 C) elf_codeEnd" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blt_sumOrder ((A N B class)) #"(pNat A /\ pNat N) /\ pAdd (pAdd A mz) N = B -> pNat B /\ ~ paLT B A" (proof (by lia :cert (#false ((0 1))))))
		(theorem F blt_sumLess ((A N B class)) #"((pNat A /\ pNat N) /\ paLT mz N) /\ pAdd (pAdd A mz) N = B -> paLT A B" (proof (by lia :cert ((0 1) (1 1)))))
		(define (known-to c b order p) `(iand ,(fst p) (Lsyl blt_belowEnd (iand (iand (iand ,c ,b) ,order) ,(snd p)))))

		# --Code between 2 places
		(theorem F blt_spanIs ((V Ls X I J class)) "blt_text V Ls X I J -> abl_span V Ls X I J" 'Lid)
		(define (length-of p) `(Lsyl natvNat (sylc list_lenTy ,(pth p 'anr 'anl) (La1i abs_byteSized))))
		(theorem F blt_textOrder ((V Ls X I J class)) #"blt_text V Ls X I J -> (pNat I /\ pNat J) /\ ~ paLT J I"
			`(iand ,(on 'anl 'anl) (Lsyl anr (Lsyl blt_sumOrder (iand (iand ,(on 'anl 'anl 'anl) ,(length-of 'Lid)) ,(on 'anr 'anr 'anr))))))
		(theorem F blt_forkParts ((V Ls X J I C N class) (bound m u set))
			#"blt_fork V Ls X J I C N -> E. m E. u (((abl_span V Ls X I m /\ abl_span V Ls (abl_jcc J u) m C) /\ (sx_isNat u /\ pAdd C (natv u) = N)) /\ (((pNat I /\ pNat C) /\ pNat N) /\ (~ paLT C I /\ ~ paLT N C)))"
			(named `(Lmpd Lid (!! eximd m (!! eximd u (exp (iand anr (Lsyl blt_forkOrder (iand
				(iand (iand (Lsyl blt_textOrder ,(on 'anr 'anl 'anl)) (Lsyl blt_textOrder ,(on 'anr 'anl 'anr))) (Lsyl natvNat ,(on 'anr 'anr 'anl))) ,(on 'anr 'anr 'anr))))))))))

		# --The rows for bodies
		(theorem F blt_endForm ((F E X T class)) "blt_end F E X T -> abg_isEnd T" (named (withs '(i1 n1 a1 b1 c1 d1 v1 m1) 'Lid
			(let ((is (λ steps `(mEqTrd (Lsyl sx_headEq ,(apply on steps)) (La1i sx_headNode)))))
				`(Lmpd ,(on 'anr 'anr) (eord
					(exp (Lsyl ,(el-ex '(s1) `(Lmpd anr (eord (exp (orld ,(is 'anr 'anr))) (exp (orrd (orld ,(is 'anr 'anr 'anr))))))) anr))
					(exp (orrd (orrd ,(is 'anr 'anr 'anr))))))))))
		(theorem F blt_lieEnd ((V Ls class) (s f e x t a set) (bound p b set))
			#"blt_end f e x t /\ ((sx_isNat p /\ natv p = pAdd u400000 b) /\ blt_text V Ls (bl_end s t Ls p) a b) -> blt_bodyLies V Ls s a t mz b"
			(let* ((text (on 'anr 'anr)) (p-is (on 'anr 'anl)) (labels (on 'anr 'anl 'anl)) (regs (on 'anr 'anr 'anl)) (ty (on 'anr 'anr 'anr 'anl)) (form `(Lsyl blt_endForm ,(on 'anl 'anl))))
				(named `(iand (Lsyl blt_textOrder ,text) (exp (iand
					(Lsyl blt_sumLess (iand (iand (iand ,(down (pth text 'anl 'anl 'anl)) ,(length-of (down text)))
							(sylc ordNonzero ,(length-of (down text)) (Lsyl anr (Lsyl abg_endLen (iand (iand (iand ,regs ,ty) ,form) (iand (iand ,(fst labels) ,(down (fst p-is))) (iand ,(fst labels) ,(down (fst p-is)))))))))
						,(down (pth text 'anr 'anr 'anr))))
					(iand (Lsyl abl_liesEndI (iand (iand (La1i (iani xSetS (iani xSetS xSetS))) ,form)
							(Lsyl (!! iex p) (Lsyl (!! iex b) (iand (iand ,(down (fst p-is)) (iand ,(down (snd p-is)) (mpbird (Lsyl abs_lfLtL ,(down (snd p-is))) ,(on 'anr 'anl 'anr)))) (Lsyl blt_spanIs ,(down text)))))))
						(La1i blt_zoneNone))))))))
		(define (own p) `(Lsyl ,p ,(up 2)))
		(define (three lemma a b c) `(ax_mp ,c (ax_mp ,b (ax_mp ,a ,lemma))))
		(define (sets term) `(La1i (iani ,term (iani xSetS xSetS))))
		(define let-set (three 'sx_bLet_set 'xSetS 'xSetS 'xSetS))
		(define (constant k) `(La1i (ax_mp ,(sxb-isnat k) sx_isPlace_pConst)))

		# what lies behind the octets from A to C, for the whole
		(define nats-3 `(iand ,(on 'anl 'anl) ,(on 'anr 'anl 'anl 'anr)))
		(define up-to #"(((pNat A /\ pNat C) /\ ~ paLT C A) /\ blt_bodyLies V Ls R C K G B)")
		(theorem F blt_behindOrder ((V Ls A C B R K G class)) (str up-to #" -> (pNat A /\ pNat B) /\ ~ paLT B A")
			`(iand (iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anl 'anl 'anr)) (Lsyl blt_orderOn (iand ,nats-3 (iand ,(on 'anl 'anr) ,(on 'anr 'anl 'anr))))))
		(theorem F blt_behind ((V Ls A C B R K G class))
			(str up-to #" /\ (" (known "B") #" /\ (sx_isRegs R /\ (sx_isBTerm K /\ blt_typed G))) -> paLT A B /\ (abl_lies V Ls K R C /\ blt_zone V Ls G (ms A) B)")
			`(Lmpd (Lmpd anr ,(on 'anl 'anr 'anr)) (exp (iand (Lsyl blt_lessOn (iand ,(own nats-3) (iand ,(own (on 'anl 'anr)) ,(on 'anr 'anl))))
				(iand ,(on 'anr 'anr 'anl) (Lsyl blt_zoneWiden (iand (Lsyl blt_behindWithin (iand ,(own nats-3) ,(own (on 'anl 'anr)))) ,(on 'anr 'anr 'anr))))))))
		# the body BODY behind the op of `blt_text`: its registers and it are typed by REGS and KTY, and LIES puts the 2 together
		(define (behind-op body regs kty lies)
			(let ((place `(iand (Lsyl blt_textOrder anr) ,body)))
				(named `(iand (Lsyl blt_behindOrder ,place) (exp (Lmpd (Lsyl blt_behind (iand ,(down place) (iand ,(on 'anr 'anl) (iand ,regs (iand ,kty ,(on 'anr 'anr 'anr 'anr))))))
					(exp (iand ,(on 'anr 'anl) (iand (Lsyl ,(car lies) (iand ,(cadr lies) (iand (Lsyl blt_spanIs ,(own 'anr)) ,(on 'anr 'anr 'anl)))) ,(on 'anr 'anr 'anr))))))))))
		(define regs-s (on 'anr 'anr 'anl))
		(define its-ty (on 'anr 'anr 'anr 'anl))
		(define let-ty `(Lsyl abj_letTy ,its-ty))
		(theorem F blt_lieLet ((V Ls class) (s t g n o a b c set))
			#"(blt_bodyLies V Ls (bl_after s n o) c t g b /\ bl_fuse n o t = sx_Z) /\ blt_text V Ls (bl_op s o) a c -> blt_bodyLies V Ls s a (sx_bLet n o t) g b"
			(behind-op (on 'anl 'anl) (mp* 'bl_afterTy regs-s (fst let-ty) (pth let-ty 'anr 'anl)) (pth let-ty 'anr 'anr)
				(list 'abl_liesLetI `(iand ,(sets let-set) (mEqTrd (Lsyl sx_headEq ,(own (on 'anl 'anr))) (La1i sx_headNode))))))
		(theorem F blt_doTy ((F K class)) "sx_isBTerm (sx_bDo F K) -> sx_isBTerm K"
			`(mpbid (Lsyl sx_indCong (La1i sx_arg2Node)) ,(snd (at-form 'bDo 'Lid '(La1i sx_headNode)))))
		(theorem F blt_lieDo ((V Ls class) (s t g o a b c set)) #"blt_bodyLies V Ls s c t g b /\ blt_text V Ls (bl_op s o) a c -> blt_bodyLies V Ls s a (sx_bDo o t) g b"
			(behind-op 'anl regs-s `(Lsyl blt_doTy ,its-ty) (list 'abl_liesDoI (sets '(ax_mp xSetS (ax_mp xSetS sx_bDo_set))))))

		# 2 arms with blocks between them
		(define arms #"((((pNat A /\ pNat C) /\ pNat M) /\ (~ paLT C A /\ ~ paLT M C)) /\ (blt_bodyLies V Ls S C T G K /\ (blt_blocksLie V Ls Q K M /\ blt_bodyLies V Ls R M U W B)))")
		(define their-order `(Lsyl blt_arms5 (iand anl (iand ,(on 'anr 'anl 'anl) (iand ,(on 'anr 'anr 'anl 'anl) ,(on 'anr 'anr 'anr 'anl))))))
		(define all-blocks "(blm_and G (blm_and Q W))")
		(theorem F blt_armsLie ((V Ls A B C K M S R T U G Q W class))
			(str arms #" /\ (" (known "B") #" /\ ((sx_isRegs S /\ sx_isRegs R) /\ ((sx_isBTerm T /\ sx_isBTerm U) /\ blt_typed " all-blocks "))) -> "
				#"(paLT A B /\ paLT (pAdd u400000 M) elf_codeEnd) /\ ((abl_lies V Ls T S C /\ abl_lies V Ls U R M) /\ blt_zone V Ls " all-blocks " (ms A) B)")
			(let* ((o (down their-order)) (near `(Lsyl blt_armsNear ,o)) (k (pth o 'anl 'anl 'anr 'anl)) (m (pth o 'anl 'anl 'anr 'anr)) (b (pth o 'anl 'anr)) (all-known (on 'anr 'anl))
					(regs (on 'anr 'anr 'anl)) (terms (on 'anr 'anr 'anr 'anl)) (typed `(Lsyl blt_typedAnd ,(on 'anr 'anr 'anr 'anr))) (typed-2 `(Lsyl blt_typedAnd ,(snd typed)))
					(known-m (known-to m b (snd near) all-known))
					(p1 `(Lmpd (iand ,(known-to k b (fst near) all-known) (iand ,(fst regs) (iand ,(fst terms) ,(fst typed)))) ,(on 'anl 'anr 'anl 'anr)))
					(p2 `(Lmpd (iand ,known-m ,(fst typed-2)) ,(on 'anl 'anr 'anr 'anl 'anr)))
					(p3 `(Lmpd (iand ,all-known (iand ,(snd regs) (iand ,(snd terms) ,(snd typed-2)))) ,(on 'anl 'anr 'anr 'anr 'anr)))
					(q1 (at 3 1)) (q2 (at 3 2)) (q3 (at 3 3)) (far (λ (p) `(Lsyl ,p ,(up 3)))) (less `(iand ,(far o) ,(fst q1))))
				`(Lmpd ,p1 (exp (Lmpd ,(down p2) (exp (Lmpd ,(own p3) (exp (iand (iand (Lsyl blt_armsLess ,less) ,(far (snd known-m)))
					(iand (iand ,(pth q1 'anr 'anl) ,(pth q3 'anr 'anl)) (Lsyl blt_zoneAnd (iand (Lsyl blt_armsAll ,less) (iand (Lsyl blt_zoneWiden (iand (Lsyl blt_armsFirst ,(far o)) ,(pth q1 'anr 'anr)))
						(Lsyl blt_zoneAnd (iand (Lsyl blt_armsRest ,(far o)) (iand ,q2 (Lsyl blt_zoneWiden (iand (Lsyl blt_armsSecond ,(far o)) ,(pth q3 'anr 'anr)))))))))))))))))))
		# the arms and the blocks are ARMS, FORK is the test with the jump; the rest is typed by REGS and TERMS, and LIES puts all together
		(define (arms-lie regs terms lies)
			(named (withs '(m1 u1) '(Lsyl (!! blt_forkParts m1 u1) anr)
				(let ((arms `(iand ,(on 'anr 'anr) ,(on 'anl 'anl 'anl))) (fork (λ steps (own (apply on (append '(anr anl) steps))))))
					`(iand (Lsyl blt_armsOrder (Lsyl ,their-order ,arms)) (exp (Lmpd (Lsyl blt_armsLie (iand ,(down arms) (iand ,(on 'anr 'anl) (iand ,regs (iand ,terms ,(on 'anr 'anr 'anr 'anr))))))
						(exp (iand ,(on 'anr 'anl 'anl) (iand (Lsyl ,(car lies) (iand ,(cadr lies) (iand (iand ,(fork 'anl) (iand ,(fork 'anr) ,(on 'anr 'anl 'anr))) ,(on 'anr 'anr 'anl)))) ,(on 'anr 'anr 'anr)))))))))))
		(define octet-84 "(sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))")
		(define its-blocks "(blm_and g (blm_and q v))")
		(theorem F blt_lieBranch ((V Ls class) (f s t g n u q v a b c j k m set))
			(str #"((blt_bodyLies V Ls s c t g k /\ (blt_blocksLie V Ls q k m /\ blt_bodyLies V Ls s m u v b)) /\ blt_branch f n) /\ blt_fork V Ls (bl_test s (sx_bWord n)) " octet-84 " a c m -> "
				"blt_bodyLies V Ls s a (sx_bBranch n t u) " its-blocks " b")
			(arms-lie `(iand ,regs-s ,regs-s) `(Lsyl (Lsyl anr abj_branchTy) ,its-ty) (list 'abl_liesBranchI (sets (three 'sx_bBranch_set 'xSetS 'xSetS 'xSetS)))))
		(theorem F blt_fuseHead ((X F J class)) #"sx_isBTerm (sx_bLet X F J) /\ ~ bl_fuse X F J = sx_Z -> ~ sx_head (bl_fuse X F J) = sym_Z"
			(let ((ty '(Lsyl abj_letTy (Lsyl anl anl)))) `(mtand anr (Lsyl obl_headZ (iand ,(mp* 'bl_fuseTy (fst ty) (pth ty 'anr 'anl) (pth ty 'anr 'anr)) anr)))))
		(define fuse "bl_fuse n o (sx_bBranch n t u)")
		(define (arm k) (str "(bl_set s n (sx_pConst " k "))"))
		(theorem F blt_lieFused ((V Ls class) (s t g n o u q v a b c j k m set))
			(str "((blt_bodyLies V Ls " (arm "(sx_B1 sx_Z)") #" c t g k /\ (blt_blocksLie V Ls q k m /\ blt_bodyLies V Ls " (arm "sx_Z") #" m u v b)) /\ ~ " fuse #" = sx_Z) /\ "
				"blt_fork V Ls (bl_test s o) (" fuse ") a c m -> blt_bodyLies V Ls s a (sx_bLet n o (sx_bBranch n t u)) " its-blocks " b")
			(let ((put (λ (k) (mp* 'bl_setTy regs-s (fst let-ty) (constant k)))))
				(arms-lie `(iand ,(put 1) ,(put 0)) `(Lsyl (Lsyl anr abj_branchTy) ,(pth let-ty 'anr 'anr))
					(list 'abl_liesFuseI `(iand ,(sets (three 'sx_bLet_set 'xSetS 'xSetS (three 'sx_bBranch_set 'xSetS 'xSetS 'xSetS))) (Lsyl blt_fuseHead (iand ,(down its-ty) ,(own (on 'anl 'anl 'anr)))))))))

		# --The rows for blocks
		(theorem F blt_lieNone ((V Ls class) (a set)) "pNat a -> blt_blocksLie V Ls mz a a" '(iand (iand (iand Lid Lid) ordIrrefl) (La1i (La1i blt_zoneNone))))
		(theorem F blt_lieBlock ((V Ls class) (f set) (bound k t o set) (g i a b c set))
			(str #"(blt_bodyLies V Ls (bl_enter k) a t g c /\ blt_blocksLie V Ls i c b) /\ (blt_starts f o /\ blt_address Ls o (pAdd u400000 a)) -> "
				"blt_blocksLie V Ls (blm_and (blt_block f k t) (blm_and g i)) a b")
			(let* ((n-a (on 'anl 'anl 'anl 'anl 'anl)) (n-c (on 'anl 'anl 'anl 'anl 'anr)) (n-b (on 'anl 'anr 'anl 'anl 'anr)) (nats `(iand (iand ,n-a ,n-c) ,n-b)) (end (on 'anl 'anr 'anl 'anr))
					(typed `(Lsyl blt_typedAnd ,(on 'anr 'anr))) (typed-2 `(Lsyl blt_typedAnd ,(snd typed))) (one `(Lsyl blt_typedOne (iand ,(on 'anl 'anr 'anl) ,(fst typed))))
					(p1 `(Lmpd (iand ,(known-to (down n-c) (down n-b) (down end) (on 'anr 'anl)) (iand (Lsyl bl_enterTy ,(fst one)) (iand ,(snd one) ,(fst typed-2)))) ,(on 'anl 'anl 'anl 'anr)))
					(p2 `(Lmpd (iand ,(on 'anr 'anl) ,(snd typed-2)) ,(on 'anl 'anl 'anr 'anr)))
					(far (λ (p) `(Lsyl ,p ,(up 3)))) (order `(iand ,(far nats) (iand ,(on 'anl 'anr 'anl) ,(far end)))))
				(named `(iand (iand (iand ,n-a ,n-b) (Lsyl blt_orderOn (iand ,nats (iand ,(on 'anl 'anl 'anl 'anr) ,end)))) (exp (Lmpd ,p1 (exp (Lmpd ,(down p2) (exp
					(Lsyl blt_zoneAnd (iand (Lsyl blt_blockFirst ,order) (iand
						(Lsyl blt_zoneOne (iand (iand ,(far (on 'anr)) ,(far n-a)) (iand ,(own (fst one)) ,(on 'anl 'anr 'anr 'anl))))
						(Lsyl blt_zoneAnd (iand (Lsyl blt_blockRest ,order) (iand ,(on 'anl 'anr 'anr 'anr) anr)))))))))))))))
		(theorem F blt_lieSomeBlock ((V Ls class) (f set) (bound k t o set) (g i a b c set))
			(str #"(blt_bodyLies V Ls (bl_enter k) a t g c /\ blt_blocksLie V Ls i c b) /\ E. o (blt_starts f o /\ blt_address Ls o (pAdd u400000 a)) -> "
				"blt_blocksLie V Ls (blm_and (blt_block f k t) (blm_and g i)) a b")
			'(imp (Lcom12 (!! eex o (Lcom12 (exp (!! blt_lieBlock k t o)))))))
	))
