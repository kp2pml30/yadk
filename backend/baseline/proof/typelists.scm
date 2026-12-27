# What the 2 halves of a row of rank 2 both say of its names: their number and types, the list of all, and the item in place of what it pushes
(define-library (backend baseline proof typelists)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx lib context) tr)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (frontend sx text terms) eqs)
		(only (frontend lisp push letters) is-nat value digits)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx baseline proof queue-lists) by-list equal-of step-in all-in)
		(backend object proof tac)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof terms) add-public)
		(prefix (only (backend baseline proof listed) F) backend/baseline/proof/listed:)
		(prefix (only (backend baseline proof lisps) F) backend/baseline/proof/lisps:)
		(prefix (only (backend baseline proof means) F) backend/baseline/proof/means:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/typelists"))
		(import-unit F backend/baseline/proof/listed:F)
		(import-unit F backend/baseline/proof/lisps:F)
		(import-unit F backend/baseline/proof/means:F)
		(define str string-append)
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define (sym p) `(opsSym ,p))
		(define V '(La1i xSetS))
		(define N '(La1i sxd_natvSet))

		# --A list with 1 element more at its end, as another list with something behind it: that is in the first part, or it is the new element
		(define behind "(sx_Cons t c)")
		(define one "(sx_Cons V sx_Nil)")
		(define first #"sx_sized b /\ sx_head b = sym_Nil")
		(define later #"sx_sized b /\ ~ sx_head b = sym_Nil")
		(define cons-set '(La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))))
		(define tail-set '(ax_mp (ax_mp (ax_mp ws_setSet sxx_sndSet) sxx_sndSet) sxx_fstSet))
		(define ty-sized '(ax_mp sxt_OTySized sx_isListSized))
		(define nil-sized `(ax_mp sx_isList_Nil ,ty-sized))
		(define (one-type p) `(sylc sx_isList_Cons (Lsyl sx_isOTy_el ,p) (La1i sx_isList_Nil)))
		(define (set-is p) `(Lsyl sx_indSet ,p))
		# an equation of the list X, then L, behind which SET is a set
		(define (at-cons eq x l . sets)
			`(Lsyl ,eq ,(fold (λ (p s) `(iand ,p ,s)) `(iand (iand (Lsyl ,ty-sized (sylc sx_isList_Cons ,x ,l)) (Lsyl sxx_elSet ,x)) ,(set-is l)) sets)))
		(theorem F blz_appendFirst ((X class) (b set)) (str "(" first #") /\ ws_isSet X -> list_append b X = X")
			(tr '(Lsyl ble_appendStep (iand anll (iand (La1i ws_setSet) anr))) '(Lsyl ws_ifT anlr)))
		(theorem F blz_appendLater ((X class) (b set)) (str "(" later #") /\ ws_isSet X -> list_append b X = sx_Cons (sx_arg1 b) (list_append (sx_arg2 b) X)")
			(tr '(Lsyl ble_appendStep (iand anll (iand (La1i ws_setSet) anr))) '(Lsyl ws_ifF anlr)))
		(define not-cons `(sylc absurd (La1i ,(sx-sym-ne 'Nil 'Cons)) ,(tr '(La1i (Teqcom sx_headNode)) '(Lsyl sx_headEq (Lsyl anr anr)) '(La1i sx_headNode))))
		(theorem F blz_nilNot ((P wff) (b t c set)) (str "sx_Nil = list_append b " behind " -> P")
			`(Lmpd (Lsyl ble_appendCases (iand Lid (La1i sx_nodeNe))) (eord (exp ,not-cons) (exp ,not-cons))))
		(theorem F blz_nilNotC ((P wff) (J B class) (t c set)) (str "J = B -> ((sx_Nil = list_append J " behind " -> P) <-> (sx_Nil = list_append B " behind " -> P))") (proof (by congr)))
		(theorem F blz_nilNotAt ((P wff) (B class) (t c set) (bound b set) (hB "xSet B")) (str "sx_Nil = list_append B " behind " -> P")
			(named '(ax_mp tru (!! opsUse b (La1i hB) (mpbid (Lsyl blz_nilNotC anr) (La1i blz_nilNot))))))
		(theorem F blz_lenNil () "T. -> list_len sx_Nil = sx_Z" (tr `(Lsyl ble_lenStep (La1i (iani ,nil-sized sx_Nil_set))) '(Lsyl ws_ifT (La1i sx_headNode))))

		(def F local blz_either ((V S B X class) (dummy d set)) wff #"(E. d S = list_append B (sx_Cons X d)) \/ (X = V /\ list_len B = list_len S)")
		(define (ends-at b) (str "(list_append S " one " = list_append " b " " behind " -> blz_either V S " b " t)"))
		(def F local blz_ends ((V S class) (dummy b t c set)) wff (str "A. b A. t A. c " (ends-at "b")))
		(theorem F blz_endsAtC ((V S J B class) (t c set)) (str "J = B -> (" (ends-at "J") " <-> " (ends-at "B") ")") (proof (by congr)))
		(theorem F blz_eitherOut ((V S B X class) (bound d set)) #"blz_either V S B X -> (E. d S = list_append B (sx_Cons X d)) \/ (X = V /\ list_len B = list_len S)" 'Lid)
		(theorem F blz_endsAt ((V S B class) (bound b t c set) (hB "xSet B")) (str #"blz_ends V S /\ list_append S " one " = list_append B " behind " -> blz_either V S B t")
			(named `(!! opsUse b (La1i hB) (Lmpd (Lsyl anr anl) (mpbid (Lsyl blz_endsAtC anr) (Lsyl (!! eal c) (Lsyl (!! eal t) (Lsyl (!! eal b) ,(from 1 'anl)))))))))
		(define (p-ends x) (str "sx_isOTy V -> blz_ends V " x))
		(theorem F blz_endsC ((V X Y class)) (equal-of p-ends) (proof (by congr)))
		(theorem F blz_endsZ ((V class)) (p-ends "sx_Nil")
			(named `(!! iald b (!! iald t (!! ialda c
				(Lmpd (Lsyl ble_appendCases (iand ,(tr (sym `(Lsyl skqAppN (iand (La1i ,nil-sized) ,(set-is (one-type 'anl))))) 'anr) (La1i sx_nodeNe))) (eord
					(exp (orrd (iand ,(sym '(Lsyl sx_Cons_inj1 anrr)) ,(tr '(Lsyl ble_lenFirst anrl) (sym '(Lsyl blz_lenNil (La1i tru)))))))
					(exp (Lsyl (blz_nilNotAt ,tail-set) (Lsyl sx_Cons_inj2 anrr))))))))))
		(theorem F blz_endsS ((V X L class)) (step-in "sxt_OTy" p-ends)
			(let* ((x (λ (d) (from d 'anl 'anl 'anl))) (l (λ (d) (from d 'anl 'anl 'anr))) (is (λ (d) (from d 'anr)))
					(more (at-cons 'skqAppC (x 1) (l 1) (set-is (one-type (is 1))))))
				(named `(exp (!! iald b (!! iald t (!! ialda c
					(Lmpd (Lsyl ble_appendCases (iand ,(tr (sym more) 'anr) (La1i sx_nodeNe))) (eord
						(exp (orld (!! skqPut d ,(set-is (l 2)) ,(tr '(sylc sx_Cons_eq (Lsyl sx_Cons_inj1 (Lsyl anrr anl)) (opsSym anr)) (sym `(Lsyl blz_appendFirst (iand (Lsyl anrl anl) ,cons-set)))))))
						(exp (Lmpd (Lsyl (!! blz_eitherOut e) (Lsyl (!! blz_endsAt b2 t c ,tail-set) (iand (Lmpd ,(is 2) ,(from 2 'anl 'anr)) (Lsyl sx_Cons_inj2 anrr)))) (eord
							(!! opsElim e (exp (orld (!! skqPut d ,V ,(tr `(sylc sx_Cons_eq (Lsyl sx_Cons_inj1 ,(from 2 'anr 'anr)) anlr) (sym `(Lsyl blz_appendLater (iand ,(from 2 'anr 'anl) ,cons-set)))
								`(sylc list_appendEq ,same (sylc sx_Cons_eq ,same (opsSym anr))))))))
							(exp (orrd (iand anrl ,(tr '(Lsyl ble_lenLater (Lsyl anrl anl)) '(Lsyl nat_incEq anrr) (sym (at-cons 'skqLenC (x 3) (l 3)))))))))))))))))))
		(theorem F blz_endsAll ((V X class)) (all-in "sxt_OTy" p-ends) (by-list 'blz_endsC 'blz_endsZ 'blz_endsS))

		# --The words of the types, with 1 more
		(define (kind-row t x) (str #"(sx_isList sxt_OTy T /\ natv (list_len T) = E) /\ A. b A. t A. c (T = list_append b " behind #" -> E. x (pr (natv (list_len b)) x e. X /\ blz_kind t x))"))
		(theorem F blz_kindsAll ((T E X class) (bound b t c x set)) (str "blz_kinds T E X -> " (kind-row "t" "x")) 'Lid)
		(theorem F blz_kindsList ((T E X class)) #"blz_kinds T E X -> sx_isList sxt_OTy T /\ natv (list_len T) = E" (named '(Lsyl anl (!! blz_kindsAll b t c x))))
		(theorem F blz_kindC ((T V X W class)) #"T = V /\ X = W -> (blz_kind T X <-> blz_kind V W)" (proof (by congr)))
		(theorem F blz_kindsC ((S T E J X class)) #"S = T /\ E = J -> (blz_kinds S E X <-> blz_kinds T J X)" (proof (by congr)))
		(theorem F blz_kindsNext ((S E X V W class) (bound b t c d x set) (hW "xSet W"))
			#"blz_kinds S E X /\ (sx_isOTy V /\ blz_kind V W) -> blz_kinds (s_lz_types S V) (ms E) (blr_lispTyped X E W)"
			(let* ((listed (λ (d) `(Lsyl blz_kindsList ,(from d 'anl)))) (list (λ (d) (fst (listed d)))) (len (λ (d) (snd (listed d)))) (type (λ (d) (from d 'anr 'anl))) (in (λ (p) `(mpbird (Lsyl blr_lispTypedIs (iand ,N ,V)) ,p))))
				(named `(iand (iand (sylc s_lz_typesTy ,(list 0) ,(type 0)) ,(tr `(Lsyl lz_typesLen (iand ,(list 0) ,(type 0))) `(Lsyl Tsuceq ,(len 0))))
					(!! iald b (!! iald t (!! ialda c (Lmpd (Lsyl (!! blz_eitherOut d) (Lsyl (!! blz_endsAt b2 t c xSetS) (iand (Lmpd ,(type 1) (Lsyl blz_endsAll ,(list 1))) anr))) (eord
						(!! opsElim d (exp
							(Lmpd (Lmpd anr (Lsyl (!! eal d) (Lsyl (!! eal t) (Lsyl (!! eal b) (Lsyl anr (Lsyl (!! blz_kindsAll b t d x) ,(from 2 'anl)))))))
								(!! eximd x (exp (iand ,(in '(orld anrl)) anrr))))))
						(exp (!! skqPut x (La1i hW) (iand ,(in `(orrd (iand ,(tr '(Lsyl natvEq (Lsyl anrr anl)) (len 3)) anr)))
							(mpbird (Lsyl blz_kindC (iand (Lsyl anrl anl) anr)) ,(from 3 'anr 'anr))))))))))))))
		(define two-more (λ (s) (str "(sx_Cons sx_oAny (sx_Cons sx_oAny " s "))")))
		(def F pub blz_named ((N S X class)) wff (str #"(sx_isNat N /\ (sx_isList sxt_OTy S /\ natv (list_len S) = natv N)) /\ blz_kinds " (two-more "S") " (ms (ms (natv N))) X"))
		(define any '(La1i (ax_mp sx_isOTy_oAny sx_isOTy_el)))
		(theorem F blz_typesUnder ((V X L class)) #"sx_isOTy V /\ (X e. sxt_OTy /\ sx_isList sxt_OTy L) -> s_lz_types (sx_Cons X L) V = sx_Cons X (s_lz_types L V)"
			(at-cons 'skqAppC 'anrl 'anrr (set-is (one-type 'anl))))
		(define F (add-public F 'blz_namedNext '((N S X V W class) (hW "xSet W"))
			#"blz_named N S X /\ (sx_isOTy V /\ blz_kind V W) -> blz_named (nat_inc N) (s_lz_types S V) (blr_lispTyped X (ms (ms (natv N))) W)"
			(let* ((nat (from 0 'anl 'anl 'anl)) (list (from 0 'anl 'anl 'anr 'anl)) (len (from 0 'anl 'anl 'anr 'anr)) (type (from 0 'anr 'anl)) (inc `(Lsyl sxa_incV ,nat)))
				(named `(iand (iand (Lsyl nat_incTy ,nat) (iand (sylc s_lz_typesTy ,list ,type) ,(tr `(Lsyl lz_typesLen (iand ,list ,type)) `(Lsyl Tsuceq ,len) (sym inc))))
					(mpbid (Lsyl blz_kindsC (iand
							,(tr `(Lsyl blz_typesUnder (iand ,type (iand ,any (sylc sx_isList_Cons ,any ,list)))) `(sylc sx_Cons_eq ,same (Lsyl blz_typesUnder (iand ,type (iand ,any ,list)))))
							(Lsyl Tsuceq (Lsyl Tsuceq ,(sym inc)))))
						(Lsyl (!! blz_kindsNext b t c d x hW) (iand ,(from 0 'anl 'anr) anr))))))))
		# what a name of any type adds, as the rows write it
		(define F (add-public F 'blz_kindAny '() "T. -> blz_kind sx_oAny blc_any_type" (named '(orld (La1i (iani mEqId mEqId))))))

		# the words with 1 more are a set
		(theorem F blz_memC ((A B X class)) "A = B -> (A e. X <-> B e. X)" (proof (by congr)))
		(theorem F blz_andOf ((S T class) (t set)) #"t ec. S \/ t ec. T -> t ec. blm_and S T" (named '(bi2i (!! mBeta x (oreqd xClel xClel)))))
		(theorem F blz_typedSet ((X K T class) (hX "xSet X") (hK "xSet K") (hT "xSet T")) "xSet (blr_lispTyped X K T)"
			(let ((member (λ (in) `(Lsyl (bi1i mMember) (mpbird (Lsyl blz_inC ,(from 2 'anl 'anr)) (Lsyl blz_andOf ,in))))))
				(named `(ax_mp tru (!! opsUse a (La1i ,(pS 'hK 'hT)) (!! opsUse u (La1i (! pairExists a a u)) (!! opsUse s (La1i (blz_andSet hX xSetS)) (Lsyl (!! bsSep s2 z) (!! iald z (exp
					(Lmpd (Lsyl (bi1i (!! relationBit j w)) anr) (!! opsElim j (!! opsElim w (exp (Lmpd anrr (eord
						(exp ,(member '(orld (Lsyl sx_elAt (mpbird (Lsyl blz_memC (Lsyl (bi1i xOp) (Lsyl anrl anl))) anr)))))
						(exp ,(member `(orrd (Lsyl (bi2i mMember) (sylc ax_8 (Lsyl (bi1i mSetEq) ,(tr (from 4 'anl 'anr) '(sylc xPairEq (opsSym anrl) (opsSym anrr)) '(opsSym (Lsyl (bi1i xOp) (Lsyl anrl anl))))) (Lsyl upLeft ,(from 3 'anl 'anr)))))))))))))))))))))))

		# --All names in order, which an object hands to the block behind it
		(define small (- (offset "blc_names") 5))
		(define (seq-row k x) (str "((pNat " k #" /\ paLT " k #" E) /\ (sx_isNat " x #" /\ natv " x " = pAdd " k " u2))"))
		(def F local blz_seqs ((E class) (dummy k x set)) class (str "relationClass k x " (seq-row "k" "x")))
		(theorem F blz_seqsC ((E class) (k x l y set)) (str #"k = l /\ x = y -> (" (seq-row "k" "x") " <-> " (seq-row "l" "y") ")") (proof (by congr)))
		(theorem F blz_seqsIn ((E class) (k x set)) (str "pr k x e. blz_seqs E <-> " (seq-row "k" "x"))
			(named `(bitr3 xEdge (!! relationAt i1 y1 @ exp @ Lsyl blz_seqsC (iand ,(eqs 'anl) ,(eqs 'anr))))))
		(theorem F blz_seqsInC ((E J class) (k x set)) (str "k = J -> ((pr k x e. blz_seqs E <-> " (seq-row "k" "x") ") <-> (pr J x e. blz_seqs E <-> " (seq-row "J" "x") "))") (proof (by congr)))
		(theorem F blz_seqsIs ((E J class) (x set) (bound k set) (hJ "xSet J")) (str "pr J x e. blz_seqs E <-> " (seq-row "J" "x"))
			(named '(ax_mp tru (!! opsUse k (La1i hJ) (mpbid (Lsyl blz_seqsInC anr) (La1i blz_seqsIn))))))
		(define (seq-of n i j k) (str "(((sx_isNat " n #" /\ sx_isNat " i #") /\ (pNat " j #" /\ pAdd " j " " k #" = E)) /\ (natv " n " = " k #" /\ natv " i " = pAdd " j " u2) -> ble_good sxt_Nat (blz_seqs E) " j " " k " (s_lz_seq " n " " i "))"))
		(def F local blz_seqGood ((E K class) (dummy n i j set)) wff (str "A. n A. i A. j " (seq-of "n" "i" "j" "K")))
		(theorem F blz_seqGoodC ((E K L class)) "K = L -> (blz_seqGood E K <-> blz_seqGood E L)" (proof (by congr)))
		(theorem F blz_seqOfC ((E K N I J class) (n i j set)) (str #"(n = N /\ i = I) /\ j = J -> (" (seq-of "n" "i" "j" "K") " <-> " (seq-of "N" "I" "J" "K") ")") (proof (by congr)))
		(define seq-given #"(((sx_isNat N /\ sx_isNat I) /\ (pNat J /\ pAdd J K = E)) /\ (natv N = K /\ natv I = pAdd J u2))")
		(theorem F blz_seqGoodAt ((E K N I J class) (bound n i j set)) (str #"blz_seqGood E K /\ " seq-given " -> ble_good sxt_Nat (blz_seqs E) J K (s_lz_seq N I)")
			(named `(!! opsUse n ,(set-is (from 0 'anr 'anl 'anl 'anl)) (!! opsUse i ,(set-is (from 1 'anr 'anl 'anl 'anr)) (!! opsUse j (Lsyl abl_natSet ,(from 2 'anr 'anl 'anr 'anl))
				(Lmpd ,(from 3 'anr) (mpbid (Lsyl blz_seqOfC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) (Lsyl (!! eal j) (Lsyl (!! eal i) (Lsyl (!! eal n) ,(from 3 'anl)))))))))))
		(theorem F blz_seqNone ((E class)) "pNat E -> blz_seqGood E mz"
			(named `(!! iald n (!! iald i (!! ialda j (mpbird (Lsyl ble_goodS (Lsyl lzkSeqNone (iand ,(from 0 'anr 'anl 'anl) (Lmpd ,(from 0 'anr 'anr 'anl) (Lsyl lzkHeadZero ,(from 0 'anr 'anl 'anl 'anl))))))
				(Lsyl ble_goodNone (La1i tru))))))))
		(theorem F blz_upTwo ((J class)) "pNat J -> ms (pAdd J u2) = pAdd (ms J) u2" (proof (by lia)))
		(theorem F blz_seqMore ((E class) (k set) (bound n i j s set)) #"pNat E /\ pNat k -> blz_seqGood E k -> blz_seqGood E (ms k)"
			(let* ((n (λ (d) (from d 'anr 'anl 'anl 'anl))) (i (λ (d) (from d 'anr 'anl 'anl 'anr))) (j (λ (d) (from d 'anr 'anl 'anr 'anl))) (k (λ (d) (from d 'anl 'anl 'anr)))
					(pred (λ (d) `(Lsyl nat_predTy ,(n d)))) (inc (λ (d) `(Lsyl nat_incTy ,(i d))))
					(not-zero (λ (d) `(Lsyl lzkNotZ (iand (iand ,(n d) ,(k d)) ,(from d 'anr 'anr 'anl)))))
					(lia (λ (d) `(Lsyl ble_belowLia (iand (iand (iand ,(j d) ,(k d)) ,(from d 'anl 'anl 'anl)) ,(from d 'anr 'anl 'anr 'anr)))))
					(pred-is `(mpbid (sylc pPeano2 (Lsyl natvNat ,(pred 1)) ,(k 1)) ,(tr `(sylc sxa_predV ,(n 1) ,(not-zero 1)) (from 1 'anr 'anr 'anl))))
					(inc-is (tr `(Lsyl sxa_incV ,(i 1)) `(Lsyl Tsuceq ,(from 1 'anr 'anr 'anr)) `(Lsyl blz_upTwo ,(j 1)))))
				(named `(exp (!! iald n (!! iald i (!! ialda j (!! opsUse s ,(set-is `(sylc s_lz_seqTy ,(pred 0) ,(inc 0)))
					(mpbird (Lsyl ble_goodS ,(tr `(Lsyl lzkSeqMore (iand ,(from 1 'anr 'anl 'anl) ,(not-zero 1))) `(sylc sx_Cons_eq ,same ,(sym 'anr))))
						(Lsyl ble_goodMore (iand (iand
								(iand (mpbird (Lsyl ble_goodS anr) (Lsyl (!! blz_seqGoodAt n1 i1 j1) (iand ,(from 1 'anl 'anr) (iand (iand (iand ,(pred 1) ,(inc 1)) ,(snd (lia 1))) (iand ,pred-is ,inc-is))))) (La1i sxt_NatSized))
								(iand (Lsyl sx_isNat_el ,(i 1)) (mpbird (La1i (blz_seqsIs xSetS)) (iand (iand ,(j 1) ,(fst (lia 1))) (iand ,(i 1) ,(from 1 'anr 'anr 'anr))))))
							,(j 1))))))))))))
		(theorem F blz_seqAll ((E class)) "pNat E -> blz_seqGood E E"
			(named '(Lmpd Lid (!! interpIndD k1 k2 blz_seqGoodC blz_seqGoodC blz_seqGoodC blz_seqGoodC blz_seqNone blz_seqMore))))
		(theorem F blz_seqLow ((J E class)) (str #"(pNat J /\ pNat E) /\ (paLT J E /\ ~ paLT " (number-text small) #" E) -> paLT (pAdd J u2) " (number-text (+ small 2))) (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blz_seqNotZero ((J class)) "pNat J -> ~ pAdd J u2 = mz" (proof (by lia)))

		# --Lists all of whose words are names
		(theorem F blz_noneAre () "T. -> blz_areNames mz" (named '(!! iald j (!! ialda w (Lsyl (!! blt_noEl u1) anr)))))
		(theorem F blz_areRowC ((J K W T class)) #"J = K /\ W = T -> (pNat J /\ blz_isName W <-> pNat K /\ blz_isName T)" (proof (by congr)))
		(theorem F blz_typedAre ((X K T class)) #"blz_areNames X /\ (pNat K /\ blz_isName T) -> blz_areNames (blr_lispTyped X K T)"
			(named `(!! iald j (!! ialda w (Lmpd (mpbid (Lsyl blr_lispTypedIs (iand ,V ,V)) anr) (eord
				(exp (Lmpd anr (Lsyl (!! blz_areNamesAt j w) ,(from 2 'anl)))) (exp (mpbird (Lsyl blz_areRowC anr) ,(from 2 'anr)))))))))
		(define names-end (number-text (+ small 2)))
		(define (from-fits e s) (str "(paLT mz " s #" /\ ~ paLT " names-end " (pAdd " e " " s "))"))
		(theorem F blz_fromLow ((J E S class)) (str #"((pNat J /\ pNat E) /\ pNat S) /\ (paLT J E /\ ~ paLT " names-end " (pAdd E S)) -> paLT (pAdd J S) " names-end) (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blz_fromMore ((J S class)) #"(pNat J /\ pNat S) /\ paLT mz S -> ~ pAdd J S = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F blz_fromAre ((E S class)) (str #"(pNat E /\ pNat S) /\ " (from-fits "E" "S") " -> blz_areNames (blr_namesFrom E S)")
			(let* ((row `(mpbid (Lsyl blr_namesFromIs (iand ,V ,V)) anr)) (j-nat (fst (fst row))))
				(named `(!! iald j (!! ialda w (iand ,j-nat (mpbird (Lsyl blz_nameC ,(snd row)) (iand (sylc pAddNat ,j-nat ,(from 1 'anl 'anr))
					(iand (Lsyl blz_fromMore (iand (iand ,j-nat ,(from 1 'anl 'anr)) ,(from 1 'anr 'anl)))
						(Lsyl blz_fromLow (iand (iand (iand ,j-nat ,(from 1 'anl 'anl)) ,(from 1 'anl 'anr)) (iand ,(snd (fst row)) ,(from 1 'anr 'anr)))))))))))))
		(theorem F blz_seqFrom ((E class)) (str #"pNat E /\ ~ paLT " (number-text small) " E -> " (from-fits "E" "u2")) (proof (by lia :cert (#false ((0 1))))))
		(define F (add-public F 'blz_seqNames '((N E class))
			(str #"(sx_isNat N /\ natv N = E) /\ (pNat E /\ ~ paLT " (number-text small) " E) -> blz_names E (blr_namesFrom E u2) (s_lz_seq N " (digits 2) ")")
			(let* ((e (λ (d) (from d 'anr 'anl)))
					(good (λ (d) `(Lsyl (!! blz_seqGoodAt n i j) (iand (Lsyl blz_seqAll ,(e d)) (iand (iand (iand ,(from d 'anl 'anl) (La1i ,(is-nat 2))) (iand (La1i pZeroNat) (Dadd01 ,(e d))))
						(iand ,(from d 'anl 'anr) ,(tr `(La1i ,(value 2)) (sym `(Dadd01 (La1i ,(bkM-nat 2)))))))))))
					(here `(Lsyl (ble_goodAt xSetS) (iand ,(good 1) anr)))
					(nat `(Lsyl natvNat ,(fst here)))
					(row `(mpbid (La1i (blz_seqsIs sxd_natvSet)) (mpbid (Lsyl ble_plainC ,nat) ,(snd here)))))
				(named `(iand (iand ,(fst (good 0)) (!! iald b (!! iald x (!! ialda c (iand
					(mpbird (Lsyl blr_namesFromIs (iand ,N ,N)) (iand ,(fst row) ,(snd (snd row))))
					(iand ,(fst (snd row)) (mpbird (Lsyl blz_nameC ,(snd (snd row))) (iand (sylc pAddNat ,nat (La1i ,(bkM-nat 2)))
						(iand (Lsyl blz_seqNotZero ,nat) (Lsyl blz_seqLow (iand (iand ,nat ,(e 1)) (iand ,(snd (fst row)) ,(from 1 'anr 'anr)))))))))))))
					(Lsyl blz_fromAre (iand (iand ,(e 0) (La1i ,(bkM-nat 2))) (Lsyl blz_seqFrom anr))))))))

		# --An item that starts no body, in place of the items that its row pushes
		(define opens (λ (i) (str "(" i #" = blc_op_block \/ (" i #" = blc_any_block \/ (" i #" = blc_op_start \/ (~ paLT " i #" blc_op_program /\ ~ paLT blc_op_rest " i "))))")))
		(theorem F blz_opensC ((I J class)) (str "I = J -> (" (opens "I") " <-> " (opens "J") ")") (proof (by congr)))
		(theorem F blz_opensOut ((F class) (bound i r x set)) (str #"blt_opens F -> E. i E. r E. x (F = pr (pr i r) x /\ (" (opens "i") "))") 'Lid)
		(theorem F blz_opensAt ((I R X class) (bound i r x set) (hI "xSet I") (hR "xSet R") (hX "xSet X")) (str "blt_opens (pr (pr I R) X) -> " (opens "I"))
			(named '(Lmpd (!! blz_opensOut i r x) (!! opsElim i (!! opsElim r (!! opsElim x (exp
				(mpbird (Lsyl blz_opensC (Lsyl anl (xInjD hI hR xSetS xSetS (Lsyl anl (xInjD (xSetP hI hR) hX (xSetP xSetS xSetS) xSetS anrl))))) anrr))))))))
		(define F (add-public F 'blz_opensNot '((I R X class) (hI "xSet I") (hR "xSet R") (hX "xSet X")
				(h1 "~ I = blc_op_block") (h2 "~ I = blc_any_block") (h3 "~ I = blc_op_start") (h4 "paLT blc_op_rest I"))
			"T. -> ~ blt_opens (pr (pr I R) X)"
			(let ((not (λ (h) `(exp (sylc absurd (La1i ,h) anr)))))
				(named `(casesd (exp (Lmpd (Lsyl (!! blz_opensAt i r x hI hR hX) anr) (eord ,(not 'h1) (eord ,(not 'h2) (eord ,(not 'h3) (exp (sylc absurd anrr (La1i h4)))))))) (exp anr))))))
		(define F (add-public F 'blz_doesLift '((Rr En U I T A O W Y C L H D Dn N S K F R J Re class)
				(hD "xSet D") (hDn "xSet Dn") (hF "xSet F") (hR "xSet R") (hJ "xSet J"))
			#"blz_does Rr En U I T A O W Y C L H Dn N S J K Re /\ (pr (pr D (pr F R)) (pr Dn J) e. Rr /\ ~ blt_opens F) -> blz_does Rr En U I T A O W Y C L H D N S (pr F R) K Re"
			(named `(Lmpd (Lsyl (!! blz_doesOut v g p) anl) (!! opsElim v (!! opsElim g (exp
				(Lsyl (!! blz_doesOf p xSetS xSetS) (iand
					(iand ,(from 0 'anr 'anl 'anl) (Lmpd (Lsyl (!! blz_codeOut a j u) ,(from 0 'anr 'anl 'anr)) (!! opsElim a (!! opsElim j (!! opsElim u (exp
						(Lsyl (blz_codeOf xSetS xSetS xSetS) (iand (iand
							(Lsyl (blz_showsLift hD hF (xSetP xSetS xSetS) hR xSetS ,(num 0) hDn hJ) (iand ,(from 0 'anr 'anl 'anl) (iand ,(from 2 'anr 'anl) (Lsyl blz_notOpens ,(from 2 'anr 'anr)))))
							,(from 0 'anr 'anl 'anr)) anrr))))))))
					anrr)))))))))
	))
