# The memory, the functions and the table of the module of a program, for the steps
(define-library (backend wasm proof facts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) up at pth pS named)
		(only (backend wasm proof valtac) rw puts)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof tails) F) backend/wasm/proof/tails:)
		(prefix (only (backend wasm proof whole) F) backend/wasm/proof/whole:)
		(prefix (only (backend wasm proof mem) F) backend/wasm/proof/mem:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/facts"))
		(import-unit F backend/wasm/proof/mem:F)
		(import-unit F backend/wasm/proof/tails:F)
		(import-unit F backend/wasm/proof/whole:F)
		(define N1 (set-of 'u1))

		# -- The parts of the module

		(define types "(bwd_types (natv M))")
		(define funcs "(bwv_fs (bwd_funcs F))")
		(define size "(ms (natv (list_len F)))")
		(define small "bwv_small M F")
		(define len-nat '(Lsyl seq_nat (Lsyl bwd_funcsVec (Lsyl anr anl))))
		(define funcs-vec '(Lsyl w32ex_vecOf (Lsyl bwd_funcsVec (Lsyl anr anl))))
		(theorem F bwd_moduleIs ((M F class)) (string-append small " -> bwd_module M F = bwv_whole M F")
			`(Lsyl ,(rw '((f . bwv_fsCat)) '(w32_module V f V V V V V V V) #t) ,funcs-vec))
		(theorem F bwd_moduleParts ((M F class) (bound y0 f0 t0 m0 g0 e0 d0 x0 s0 set))
			(string-append small #" -> E. y0 E. f0 E. t0 E. m0 E. g0 E. e0 E. d0 E. x0 E. s0 (bwd_module M F = w32_module y0 f0 t0 m0 g0 e0 d0 x0 s0 /\ ((y0 = " types
				#" /\ f0 = " funcs #") /\ t0 = w32_some " size "))")
			(let ((of (λ (n . path) (list n `(Lsyl ,(apply pth path) bwv_wholeSets)))) (none '(La1i (xSetN pZeroNat))))
				(puts (list (of 'y0 'anl 'anl 'anl) (of 'f0 'anl 'anl 'anr) (of 't0 'anl 'anr 'anl) `(m0 (La1i (xSetP (xSetN ,(lia-nat 16)) (xSetN ,(lia-nat 65536)))))
						(list 'g0 none) (of 'e0 'anl 'anr 'anr) (list 'd0 none) (of 'x0 'anr) (list 's0 none))
					(λ (lf _) `(iand ,(lf '(= V (w32_module y0 f0 t0 m0 g0 e0 d0 x0 s0)) 'bwd_moduleIs) (iand (iand ,(at 9 1) ,(at 9 2)) ,(at 9 3)))))))
		(define nine (list V V V V V V V V V))
		(theorem F bwd_moduleInj ((y f t m g e d x s a b c h k n p q r set))
			#"w32_module y f t m g e d x s = w32_module a b c h k n p q r -> y = a /\ f = b"
			(let ((es (parts-eq 'Lid nine nine))) `(iand ,(nth es 0) ,(nth es 1))))
		(theorem F bwd_moduleTable ((y f t m g e d x s a b n h k c p q r set))
			#"w32_module y f t m g e d x s = w32_module a b (w32_some n) h k c p q r -> t = w32_some n"
			(nth (parts-eq 'Lid nine (list V V (pS Z V) V V V V V V)) 2))

		# K in the context (small /\ what is known with the names NS) /\ the names for the parts
		(define (with-parts ns k)
			(ex ns `(Lsyl ,(ex '(y0 f0 t0 m0 g0 e0 d0 x0 s0) k) (iand Lid (Lsyl (!! bwd_moduleParts y0 f0 t0 m0 g0 e0 d0 x0 s0) anl)))))
		# what is known, at the path STEPS
		(define (known . steps) (apply pth (append '(anl anr) steps)))
		(define (inj how fact) `(Lsyl ,how (mEqTrd (opsSym ,first) ,fact)))
		(define (is-part side) `(mEqTrd (opsSym (Lsyl ,side ,(inj 'bwd_moduleInj (known 'anl)))) ,(pth rest 'anl side)))
		(define (has-in e p) `(mpbid (Lsyl congr_w32_hasAt ,(eqs e same same)) ,p))
		(theorem F bwd_funcIs ((M F I A Y class) (bound j set))
			(string-append small #" /\ w32_funcAt (bwd_module M F) I A Y -> E. j ((w32_hasAt " funcs #" I A /\ w32_funcType A j) /\ w32_hasAt " types " j Y)")
			(named (with-parts '(a2 b2 c2 h2 k2 n2 p2 q2 r2 j2) `(!! xPut j ,V (iand
				(iand (Lsyl ,(has-in (is-part 'anr) (known 'anr 'anl 'anl)) anl)
					(mpbird (Lsyl congr_w32_funcType ,(eqs same 'anr)) (Lsyl ,(known 'anr 'anl 'anr) anl)))
				(mpbird (Lsyl congr_w32_hasAt ,(eqs same 'anr same)) (Lsyl ,(has-in (is-part 'anl) (known 'anr 'anr)) anl)))))))
		(theorem F bwd_typeIs ((M F I Y class)) (string-append small #" /\ w32_typeAt (bwd_module M F) I Y -> w32_hasAt " types " I Y")
			(named (with-parts '(a2 b2 c2 h2 k2 n2 p2 q2 r2) (has-in (is-part 'anl) (known 'anr)))))
		(theorem F bwd_someInj ((A class) (n set)) #"w32_some n = w32_some A /\ ws_isSet A -> n = A"
			`(!! opsUse a anr (mEqTrd (Lsyl anr (xInjD ,Z ,V ,Z ,V (mEqTrd ,(pth 'anl 'anl) (opsSym (sylc xPairEq ,same anr))))) anr)))
		(theorem F bwd_sizeIs ((M F class) (n set)) (string-append small #" /\ w32_tableSize (bwd_module M F) n -> n = " size)
			(named (with-parts '(a2 b2 c2 h2 k2 n2 p2 q2) `(Lsyl bwd_someInj (iand
				(mEqTrd (opsSym ,(inj 'bwd_moduleTable (known))) ,(pth rest 'anr)) (Lsyl ws_natSet (Lsyl pSuccNat (Lsyl ,len-nat ,(up 2)))))))))
		(define F (congr-lemmas F '((w32_store 3 #f))))

		# -- The memory

		(theorem F bwd_ltNext ((K N class)) #"(pNat K /\ pNat N) /\ paLT K N -> paLT (ms K) (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_nextNz ((K class)) "pNat K -> ~ ms K = mz" (proof (by lia)))
		(theorem F bwd_nextRef ((K class)) "pNat K -> pAdd wb_3 K = pAdd u2 (ms K)" (proof (by lia)))
		(define entry #"ws_if (i = mz) mz (w32_some (pAdd u2 i))")
		(theorem F bwd_caseIs ((P wff) (A B C class)) #"P /\ C = A \/ ~ P /\ C = B <-> C = ws_if P A B"
			`(ibii (eori (mEqTrd anr (opsSym (Lsyl ws_ifT anl))) (mEqTrd anr (opsSym (Lsyl ws_ifF anl))))
				(casesda (orld (iand anr (mEqTrd anl (Lsyl ws_ifT anr)))) (orrd (iand anr (mEqTrd anl (Lsyl ws_ifF anr)))))))
		(theorem F bwd_tableIs ((F class) (i b set))
			(string-append "bytes_at (bwd_table F) i b <-> word_below " size #" i /\ (i = mz /\ b = mz \/ ~ i = mz /\ b = w32_some (pAdd u2 i))")
			(named (let ((l '(Lsyl (bi2i mSetEq) anl)) (r '(Lsyl (bi2i mSetEq) anr)))
				`(!! relationAt x y (exp (aneqd (aneqd (Lsyl bFin anl) (Lsyl word_ltCongL ,l))
					,(rw `((x . ,l) (y . ,r)) '(or (and (= x Z) (= y Z)) (and (not (= x Z)) (= y (w32_some (pAdd V x))))) #f)))))))
		(theorem F bwd_tableAt ((F class) (i b set)) (string-append "bytes_at (bwd_table F) i b <-> word_below " size #" i /\ b = " entry)
			'(ax_mp tru (bitrd (La1i bwd_tableIs) (La1i (aneq2i bwd_caseIs)))))
		(define nat2 `(La1i ,(lia-nat 2)))
		(theorem F bwd_tableSeq ((F class)) (string-append "pNat (natv (list_len F)) -> seq_of (bwd_table F) " size " seq_univ")
			`(Lsyl (!! bwv_fnSeq i b c t bwd_tableAt bwd_tableAt
				(sylc sxd_ifSet (La1i ,Z) (Lsyl bwv_someSet (Lsyl ws_natSet (sylc pAddNat ,nat2 (Lsyl indNatCv anl))))) (!! bytes_cleanRel i b)) pSuccNat))
		(define table-seq `(Lsyl bwd_tableSeq ,len-nat))
		(theorem F bwd_tableHas ((F K class)) #"pNat K /\ (pNat (natv (list_len F)) /\ paLT K (natv (list_len F))) -> w32_hasAt (bwd_table F) (ms K) (w32_some (pAdd wb_3 K))"
			`(Lsyl (bi2i (!! bwv_hasIs i x)) ,(puts `((i (Lsyl ws_natSet (Lsyl pSuccNat anl))) (x (Lsyl bwv_someSet (Lsyl ws_natSet (sylc pAddNat (La1i bwv_3nat) anl)))))
				(λ (lf _) `(iand (iand ,(at 2 1) ,(at 2 2)) (Lsyl (bi2i bwd_tableIs) (iand
					(iand (Lsyl bwv_finOf ,(lf '(pNat i) '(Lsyl pSuccNat anl))) ,(lf '(paLT i V) '(Lsyl bwd_ltNext (iand (iand anl (Lsyl anl anr)) (Lsyl anr anr)))))
					(orrd (iand ,(lf '(not (= i Z)) '(Lsyl bwd_nextNz anl)) ,(lf '(= x (w32_some (pAdd V i))) '(Lsyl congr_w32_some (Lsyl bwd_nextRef anl))))))))))))
		(theorem F pub bwd_moduleMachine ((M F B class)) (string-append small #" /\ bytes_seq B (w32_len B) -> bwd_machine (bwd_module M F) B (bwd_table F) mz")
			(named `(iand (iand (Lsyl
					,(puts `((l (La1i (xSetN ,(lia-nat 16)))) (h (La1i (xSetN ,(lia-nat 65536))))) (λ (lf _) (lf '(and (w32_memLimits V l h) (w32_limitsOk l h))
						`(iand (mpbird (Lsyl congr_w32_memLimits ,(eqs 'bwd_moduleIs same same)) (Lsyl bwv_modMem bwv_wholeSets)) (La1i bwv_limitsOk)))))
					anl) anr)
				(iand (Lsyl ws_seqSet (Lsyl ,table-seq anl)) (La1i ,Z)))))

		# -- The functions

		(theorem F bwd_indexSet ((S I X class)) "w32_hasAt S I X -> ws_isSet I"
			`(Lsyl (!! eex i (!! eex x (mpbid (Lsyl ws_isSetCong ,(pth 'anl 'anl)) (La1i ,V)))) (bi1i (!! bwv_hasIs i x))))
		(define of-def #"((bwv_small M F /\ pNat K) /\ (ws_isSet Z /\ ws_isSet C)) /\ (w32_hasAt (bwd_funcs F) K (w32_defined J Z C) /\ w32_hasAt (bwd_types (natv M)) J (w32_sig P mz))")
		(define is-small (pth 'anl 'anl 'anl))
		(define nat-k (pth 'anl 'anl 'anr))
		(theorem F bwd_valueSet ((S I X class)) "w32_hasAt S I X -> ws_isSet X"
			`(Lsyl (!! eex i (!! eex x (mpbid (Lsyl ws_isSetCong ,(pth 'anl 'anr)) (La1i ,V)))) (bi1i (!! bwv_hasIs i x))))
		(theorem F bwd_typeNumberS ((j z c k set)) "w32_funcType (w32_defined j z c) k -> k = j"
			(named (alone (alts
				(ex '(m2 n2) `(xTag ,N1 ,Z ,(tag-ne 'u1 'mz) ,same anr))
				(ex '(l2 c2) `(opsSym ,(nth (parts-eq 'anr (list N1 V V V) (list N1 V V V)) 1)))))))
		(define sets #"((ws_isSet J /\ ws_isSet Z) /\ ws_isSet C)")
		(theorem F bwd_typeNumber ((J Z C class) (k set)) (string-append sets #" /\ w32_funcType (w32_defined J Z C) k -> k = J")
			`(!! opsUse j ,(pth 'anl 'anl 'anl) (!! opsUse z (Lsyl ,(pth 'anl 'anl 'anr) anl) (!! opsUse c (Lsyl ,(pth 'anl 'anr) ,(up 2)) (mEqTrd
				(Lsyl bwd_typeNumberS (mpbird (Lsyl congr_w32_funcType ,(eqs `(Lsyl congr_w32_defined ,(eqs (at 3 1) (at 3 2) (at 3 3))) same)) (Lsyl anr ,(up 3))))
				,(at 3 1))))))
		(theorem F bwd_definedType ((J Z C class)) (string-append sets " -> w32_funcType (w32_defined J Z C) J")
			(named `(orrd ,(puts `((l ,(pth 'anl 'anr)) (c anr)) (λ (lf _) (lf '(= V (w32_defined V l c)) same))))))
		(theorem F bwd_moduleFunc ((M F K J Z C P class)) (string-append of-def " -> w32_funcAt (bwd_module M F) (pAdd wb_3 K) (w32_defined J Z C) (w32_sig P mz)")
			`(mpbird (Lsyl congr_w32_funcAt ,(eqs `(Lsyl bwd_moduleIs ,is-small) same same same))
				(Lsyl bwv_modFunc (iand (iand (Lsyl bwv_wholeSets ,is-small) (Lsyl bwd_indexSet ,rest))
					(iand (iand (Lsyl bwv_fsHas (iand (iand (Lsyl ,funcs-vec ,is-small) ,nat-k) ,first))
						(Lsyl bwd_definedType (iand (iand (Lsyl bwd_indexSet ,rest) ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr)))) ,rest)))))
		(define types-vec `(Lsyl w32ex_vecOf (Lsyl bwv_typesSeq (Lsyl natvNat (Lsyl anl anl)))))
		(theorem F bwd_moduleOne ((M F K J Z C P class) (f y set))
			(string-append of-def #" -> w32_funcAt (bwd_module M F) (pAdd wb_3 K) f y -> f = w32_defined J Z C /\ y = w32_sig P mz")
			(lets ((old (λ (p) (pth 'anl p)))
					(one `(Lsyl bwd_hasOne (iand (Lsyl w32ex_vecOf (Lsyl bwv_fsSeq (Lsyl bwd_funcsVec (Lsyl (Lsyl anr anl) ,(old is-small)))))
						(iand ,(pth 'anr 'anl 'anl) (Lsyl bwv_fsHas (iand (iand (Lsyl ,funcs-vec ,(old is-small)) ,(old nat-k)) ,(old first)))))))
					(number `(Lsyl bwd_typeNumber (iand (iand (iand (Lsyl bwd_indexSet ,(old rest)) ,(pth 'anl 'anl 'anr 'anl)) ,(pth 'anl 'anl 'anr 'anr))
						(mpbid (Lsyl congr_w32_funcType ,(eqs one same)) ,(pth 'anr 'anl 'anr))))))
				`(exp (Lsyl ,(ex '(j) `(iand ,one (Lsyl bwd_hasOne (iand (Lsyl ,types-vec ,(old is-small))
						(iand (mpbid (Lsyl congr_w32_hasAt ,(eqs same number same)) ,rest) ,(old rest))))))
					(iand anl (Lsyl (!! bwd_funcIs j) (iand (Lsyl ,is-small anl) anr)))))))
		(theorem F pub bwd_moduleDef ((M F K J Z C P class)) (string-append of-def " -> bwd_def (bwd_module M F) (pAdd wb_3 K) P J Z C")
			(named `(iand (iand (iand (Lsyl ws_natSet (sylc pAddNat (La1i bwv_3nat) ,nat-k)) ,(pth 'anl 'anr 'anr)) bwd_moduleFunc) (!! iald f (!! iald y bwd_moduleOne)))))

		# -- The table

		(theorem F bwd_hereOne ((M F N Y Z class)) (string-append small #" /\ (w32_hasAt " types #" N Y /\ w32_typeAt (bwd_module M F) N Z) -> Z = Y")
			`(Lsyl bwd_hasOne (iand (Lsyl ,types-vec anl) (iand (Lsyl bwd_typeIs (iand anl ,rest)) ,first))))
		(theorem F bwd_storeTable ((B T H class) (m t g set)) #"(ws_isSet T /\ (ws_isSet B /\ ws_isSet H)) /\ w32_store B T H = w32_store m t g -> t = T"
			`(Lsyl ,first (Lsyl bwd_storeInj (iand (iand ,(pth 'anl 'anr 'anl) (iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anr))) anr))))
		(theorem F bwd_inTable ((M F K J Z C P class)) (string-append of-def #" -> paLT K (natv (list_len F))")
			`(Lsyl bwv_hasUnder (iand (Lsyl bwd_funcsVec (Lsyl (Lsyl anr anl) ,is-small)) ,first)))
		(define of-entry (string-append "(" of-def #") /\ (w32_hasAt (bwd_types (natv M)) N (w32_sig P mz) /\ (ws_isSet B /\ ws_isSet H))"))
		(define e-small `(Lsyl ,is-small anl))
		(define e-nat `(Lsyl ,nat-k anl))
		(define e-len `(Lsyl ,len-nat ,e-small))
		(define e-below '(Lsyl bwd_inTable anl))
		(define e-has `(Lsyl bwd_tableHas (iand ,e-nat (iand ,e-len ,e-below))))
		(define e-low `(Lsyl bwd_ltNext (iand (iand ,e-nat ,e-len) ,e-below)))
		(define e-seq `(Lsyl bwd_tableSeq ,e-len))
		(define ref-set `(Lsyl ws_natSet (sylc pAddNat (La1i bwv_3nat) ,e-nat)))
		(theorem F bwd_entryIs ((M F K J Z C P N B H class) (z set))
			(string-append of-entry #" -> w32_indirect (bwd_module M F) (w32_store B (bwd_table F) H) N (ms K) z -> z = w32_some (pAdd wb_3 K)")
			# in the context (E /\ the parts) /\ a case
			(lets ((old (λ (p) `(Lsyl ,p ,(up 2)))) (part (λ (i) (item (pth 'anl 'anr) i 4)))
					(table-is `(Lsyl bwd_storeTable (iand (iand (Lsyl ws_seqSet ,(old e-seq)) ,(old rest)) ,(part 0))))
					(found (λ (p) `(Lsyl bwd_hasOne (iand (Lsyl w32ex_vecOf ,(old e-seq)) (iand (mpbid (Lsyl congr_w32_hasAt ,(eqs table-is same same)) ,p) ,(old e-has))))))
					(type-is `(Lsyl bwd_hereOne (iand ,(old e-small) (iand ,(old first) ,(part 3)))))
					(func-is `(Lmpd (mpbid (Lsyl congr_w32_funcAt ,(eqs same `(Lsyl bwd_someInj (iand ,(found (item 'anr 1 4)) ,(old ref-set))) same same)) ,(item 'anr 2 4))
						(Lsyl bwd_moduleOne ,(old 'anl)))))
				(named `(exp ,(ex '(m2 t2 g2 n2 y2) `(Lsyl
					,(alts
						(into rest (alts
							`(sylc absurd anr (mpbird (Lsyl ordLtCongR (Lsyl bwd_sizeIs (iand ,(old e-small) ,(part 1)))) ,(old e-low)))
							`(sylc absurd (La1i (xPairNe ,Z)) (opsSym ,(found 'anr)))))
						(ex '(i2 f2 w2) `(Lsyl
							,(alts
								`(mEqTrd ,rest (Lsyl ,(found (item 'anr 1 4)) anl))
								`(sylc absurd ,first (Lsyl (mEqTrd (Lsyl anr ,func-is) (opsSym ,type-is)) anl)))
							(iand Lid ,(item 'anr 3 4)))))
					(iand (iand anl (Lsyl anl anr)) ,(item 'anr 4 5))))))))
		(theorem F bwd_entryI ((M F K J Z C P N B H class) (z set))
			(string-append of-entry #" -> z = w32_some (pAdd wb_3 K) -> w32_indirect (bwd_module M F) (w32_store B (bwd_table F) H) N (ms K) z")
			(lets ((old (λ (p) `(Lsyl ,p anl))) (whole-sets (old `(Lsyl bwv_wholeSets ,e-small))) (here `(Lsyl bwd_moduleIs ,(old e-small))) (sig-set (old `(Lsyl bwd_valueSet ,first))))
				(named `(exp ,(puts `((m ,(pth 'anl 'anr 'anr 'anl)) (t (Lsyl ws_seqSet ,(old e-seq))) (g ,(pth 'anl 'anr 'anr 'anr))
						(n (Lsyl ws_natSet (Lsyl pSuccNat ,(old e-len)))) (y ,sig-set))
					(λ (lf _) `(iand (iand (iand (iand
						,(lf '(= V (w32_store m t g)) same)
						,(lf '(w32_tableSize V n) `(mpbird (Lsyl congr_w32_tableSize (iand ,here ,same)) (Lsyl bwv_modTable ,whole-sets))))
						(mpbird (bitrd (Lsyl seq_ofCong ,(at 5 2)) (Lsyl seq_lenCong ,(at 5 4))) (Lsyl ,(old e-seq) ,(up 5))))
						,(lf '(w32_typeAt V V y) `(mpbird (Lsyl congr_w32_typeAt ,(eqs here same same)) (Lsyl bwv_modType (iand ,whole-sets ,(old first))))))
						(orrd ,(puts `((i (Lsyl ,(old ref-set) ,(up 5))) (f (Lsyl ,(old `(Lsyl bwd_valueSet (Lsyl ,first anl))) ,(up 5))) (w (Lsyl ,sig-set ,(up 5))))
							(λ (in _) (in '(and (and (and (paLT V V) (w32_hasAt V V (w32_some i))) (w32_funcAt V i f w)) (or (and (= w V) (= V (w32_some i))) V))
								`(iand (iand (iand ,(lf '(paLT V n) (old e-low)) ,(lf '(w32_hasAt t V V) (old e-has))) (Lsyl ,(old '(Lsyl bwd_moduleFunc anl)) ,(up 5)))
									(orld (iand ,(lf '(= V y) same) (Lsyl anr ,(up 5))))))))))))))))
		(theorem F pub bwd_moduleEntry ((M F K J Z C P N B H class))
			(string-append of-entry " -> bwd_entry (bwd_module M F) (w32_store B (bwd_table F) H) N (ms K) (pAdd wb_3 K)")
			(named `(iand (Lsyl bwd_indexSet ,first) (!! iald z (ibid bwd_entryIs bwd_entryI)))))
	))
