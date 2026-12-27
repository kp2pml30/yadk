# What the items of rank 1 are fits what the lowering of the objects asks for: its ops, accesses and names
(define-library (backend baseline proof upfits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend object proof tac)
		(only (backend object proof eval) equation)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof made) from on same sym with ands text)
		(prefix (only (backend baseline proof made) F) backend/baseline/proof/made:)
		(prefix (only (backend baseline proof terms) F) backend/baseline/proof/terms:)
		(prefix (only (backend object proof eqs) F) backend/object/proof/eqs:)
		(prefix (only (backend object proof newfits) F) backend/object/proof/newfits:)
		(prefix (only (bootstrap sx-compiler decode nat lsum) F) bootstrap/sx-compiler/decode/nat/lsum:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/upfits"))
		(import-unit F backend/baseline/proof/made:F)
		(import-unit F backend/baseline/proof/terms:F)
		(import-unit F backend/object/proof/eqs:F)
		(import-unit F backend/object/proof/newfits:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/lsum:F)
		(define str string-append)
		(define V 'xSetS)
		(define (symbol . parts) (string->symbol (foldr str "" parts)))
		(define (opened names first body) (with (car names) first (foldr (λ (x b) (with x 'anr b)) body (cdr names))))
		# the last fact, and the proof for each disjunct of `a \/ (b \/ (c ..`, which is the last fact there
		(define (last-fact . steps) (apply from (cons 0 (cons 'anr steps))))
		(define (choose ks) (if (null? (cdr ks)) `(exp ,(car ks)) `(eord (exp ,(car ks)) ,(choose (cdr ks)))))
		(define (choose-with ks last) (foldr (λ (k r) `(eord (exp ,k) ,r)) last ks))

		# --What the lowering says of each op
		(define letters '(A B C))
		(define bottom-ops
			'(("Const" 2) ("Addr" 1) ("Add" 3) ("Sub" 3) ("Mul" 3) ("Divu" 2) ("Remu" 2) ("And" 2) ("Or" 2) ("Xor" 2) ("ShlBy" 3) ("LshrBy" 3) ("AshrBy" 3) ("Divs" 3) ("Rems" 3)
				("Lts" 3) ("Eq" 2) ("Ltu" 2) ("Zext" 2) ("Trunc" 2) ("Shl" 3) ("Lshr" 2) ("Ashr" 3) ("Sext" 2) ("Mmap" 1) ("Read" 3) ("Write" 3)))
		(define object-ops '(("Addr" 1) ("ToAny" 1) ("Get" 2)))
		(define (applied head vs) (cons (string->symbol head) vs))
		(define (vars op) (take letters (cadr op)))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r))
				(append
					(map (λ (op) (list (symbol "blp_eqB_" (car op)) (vars op) '() `(ol_fits_let (sx_oB ,(applied (str "sx_b" (car op)) (vars op)))))) bottom-ops)
					(map (λ (op) (list (symbol "blp_eqO_" (car op)) (vars op) '() `(ol_fits_let ,(applied (str "sx_o" (car op)) (vars op))))) object-ops)
					'((blp_eqB_Load (A B) () (ol_fits_let (sx_oB (sx_bLoad A B)))) (blp_eqO_Load (A B C) () (ol_fits_let (sx_oLoad A B C)))
						(blp_eqO_Cast (A B) () (ol_fits_let (sx_oCast A B))) (blp_eqO_Empty () () (ol_fits_let (sx_oEmpty)))
						(blp_eqB_Store (A B C) () (ol_fits_do (sx_oB (sx_bStore A B C)))) (blp_eqB_Forget (A B) () (ol_fits_do (sx_oB (sx_bForget A B))))
						(blp_eqBelowNil () ((sx_isList (sxt_Nat) (sx_Nil))) (ol_below (sx_Nil)))
						(blp_eqO_Set (A B C)() (ol_fits_do (sx_oSet A B C))) (blp_eqO_Store (A B C E) () (ol_fits_do (sx_oStore A B C E))))))))

		# --An access has 1 or 8 octets
		(theorem F blp_ifEither ((P wff) (D class)) #"P \/ D = sx_True -> ws_if P sx_True D = sx_True" '(casesd (exp (Lsyl ws_ifT anr)) (exp (mEqTrd (Lsyl ws_ifF anr) (Lmpd anr anl)))))
		(theorem F blp_eqTrue ((A B class)) #"(sx_isNat A /\ sx_isNat B) /\ natv A = natv B -> nat_eq A B = sx_True"
			`(mpbird (sylc sxa_eqV ,(pth 'anl 'anl) ,(pth 'anl 'anr)) ,(mp* 'natvInj (pth 'anl 'anl) (pth 'anl 'anr) 'anr)))
		(theorem F blp_octets ((M N class)) #"(sx_isNat M /\ natv M = N) /\ blt_isSize N -> ol_octets M = sx_True"
			(let ((is (λ (k) `(Lsyl blp_eqTrue (iand (iand ,(from 1 'anl 'anl) (La1i ,(sxb-isnat k))) ,(tr (from 1 'anl 'anr) (tr 'anr (sym (sxb-natv k)))))))))
				`(Lsyl blp_ifEither (Lmpd anr (eord (exp (orld ,(is 1))) (exp (orrd ,(is 8))))))))

		# --So each op has a type and fits
		(def F blp_fitLet ((G class)) wff #"sx_isOOp G /\ ol_fits_let G = sx_True")
		(def F blp_fitDo ((G class)) wff #"sx_isOOp G /\ ol_fits_do G = sx_True")
		(theorem F blp_fitC ((A B class)) "A = B -> (blp_fitLet A <-> blp_fitLet B)" (proof (by congr)))
		(theorem F blp_fitBC ((A B class)) "A = B -> (blp_fitLet (sx_oB A) <-> blp_fitLet (sx_oB B))" (proof (by congr)))
		(theorem F blp_fitDoC ((A B class)) "A = B -> (blp_fitDo A <-> blp_fitDo B)" (proof (by congr)))
		(theorem F blp_fitDoBC ((A B class)) "A = B -> (blp_fitDo (sx_oB A) <-> blp_fitDo (sx_oB B))" (proof (by congr)))
		(define (arg i n) (apply on (append (map (λ (_) 'anr) (iota 0 1 i)) (if (= i (- n 1)) '() '(anl)))))
		(define (all-nats vs) (if (null? (cdr vs)) (str "sx_isNat " (symbol->string (car vs))) (str "(sx_isNat " (symbol->string (car vs)) #" /\ " (all-nats (cdr vs)) ")")))
		(define (joined vs) (foldr (λ (v s) (str " " (symbol->string v) s)) "" vs))
		(define (typed kind op) (apply mp* (cons (symbol "sx_is" kind (car op)) (map (λ (i) (arg i (cadr op))) (iota 0 1 (cadr op))))))
		(define F
			(fold (λ (F op) (add-theorem F (symbol "blp_fitB_" (car op)) `((,@(vars op) class)) (str (all-nats (vars op)) " -> blp_fitLet (sx_oB (sx_b" (car op) (joined (vars op)) "))")
					`(iand (Lsyl sx_isOOp_oB ,(typed "BOp_b" op)) (La1i ,(symbol "blp_eqB_" (car op))))))
				F bottom-ops))
		(define F
			(fold (λ (F op) (add-theorem F (symbol "blp_fitO_" (car op)) `((,@(vars op) class)) (str (all-nats (vars op)) " -> blp_fitLet (sx_o" (car op) (joined (vars op)) ")")
					`(iand ,(typed "OOp_o" op) (La1i ,(symbol "blp_eqO_" (car op))))))
				F object-ops))
		(define sized #"natv B = N) /\ blt_isSize N")
		(define (octets nat) `(Lsyl blp_octets (iand (iand ,nat (Lsyl anr anl)) anr)))
		(theorem F blp_fitB_Load ((A B N class)) (str #"((sx_isNat A /\ sx_isNat B) /\ " sized " -> blp_fitLet (sx_oB (sx_bLoad A B))")
			`(iand (Lsyl sx_isOOp_oB ,(mp* 'sx_isBOp_bLoad (pth 'anl 'anl 'anl) (pth 'anl 'anl 'anr))) ,(tr '(La1i blp_eqB_Load) (octets (pth 'anl 'anl 'anr)))))
		(theorem F blp_fitO_Load ((A B C N class)) (str #"((sx_isNat B /\ (sx_isNat A /\ sx_isNat C)) /\ " sized " -> blp_fitLet (sx_oLoad B A C)")
			`(iand ,(mp* 'sx_isOOp_oLoad (pth 'anl 'anl 'anl) (pth 'anl 'anl 'anr 'anl) (pth 'anl 'anl 'anr 'anr)) ,(tr '(La1i blp_eqO_Load) (octets (pth 'anl 'anl 'anl)))))
		(theorem F blp_fitO_Cast ((A B class)) #"sx_isList sxt_OTy A /\ sx_isNat B -> blp_fitLet (sx_oCast A B)" `(iand ,(mp* 'sx_isOOp_oCast 'anl 'anr) (La1i blp_eqO_Cast)))
		(theorem F blp_fitO_Empty () "T. -> blp_fitLet sx_oEmpty" '(La1i (ax_mp (iani sx_isOOp_oEmpty blp_eqO_Empty) Lid)))
		(theorem F blp_fitB_Store ((A B C N class)) (str #"((sx_isNat B /\ (sx_isNat A /\ sx_isNat C)) /\ " sized " -> blp_fitDo (sx_oB (sx_bStore A B C))")
			`(iand (Lsyl sx_isOOp_oB ,(mp* 'sx_isBOp_bStore (pth 'anl 'anl 'anr 'anl) (pth 'anl 'anl 'anl) (pth 'anl 'anl 'anr 'anr))) ,(tr '(La1i blp_eqB_Store) (octets (pth 'anl 'anl 'anl)))))
		(theorem F blp_fitB_Forget ((A B class)) #"sx_isNat A /\ sx_isNat B -> blp_fitDo (sx_oB (sx_bForget A B))"
			`(iand (Lsyl sx_isOOp_oB ,(mp* 'sx_isBOp_bForget 'anl 'anr)) (La1i blp_eqB_Forget)))
		(theorem F blp_fitO_Set ((A B C class)) #"sx_isNat A /\ (sx_isNat B /\ sx_isNat C) -> blp_fitDo (sx_oSet A B C)"
			`(iand ,(mp* 'sx_isOOp_oSet 'anl (pth 'anr 'anl) (pth 'anr 'anr)) (La1i blp_eqO_Set)))
		(theorem F blp_fitO_Store ((A B C E N class)) (str #"((sx_isNat B /\ (sx_isNat A /\ (sx_isNat C /\ sx_isNat E))) /\ " sized " -> blp_fitDo (sx_oStore B A C E)")
			`(iand ,(mp* 'sx_isOOp_oStore (pth 'anl 'anl 'anl) (pth 'anl 'anl 'anr 'anl) (pth 'anl 'anl 'anr 'anr 'anl) (pth 'anl 'anl 'anr 'anr 'anr)) ,(tr '(La1i blp_eqO_Store) (octets (pth 'anl 'anl 'anl)))))

		# --The ops of rank 0. G is OP at the arguments NATS, as G-IS says
		(define (leaf op g-is . nats) `(mpbird (Lsyl blp_fitBC ,g-is) (Lsyl ,(symbol "blp_fitB_" op) ,(ands nats))))
		(theorem F blp_fitNone ((I N B V G W class)) "blt_none I N B V G W -> blp_fitLet (sx_oB G)"
			(let ((m (from 1 'anr 'anl 'anl 'anl)) (k (from 1 'anr 'anl 'anr)) (g (last-fact 'anr 'anr 'anl)))
				(named (opened '(m k) 'Lid `(Lmpd (Lsyl anr anr) ,(choose (list (leaf "Const" g m k) (leaf "Addr" g k))))))))
		(define own (λ (i) (str "(" i #" = blc_op_addr \/ (" i #" = blc_op_to_word \/ " i " = blt_opCode))")))
		(theorem F blp_fitUnary ((D I N V Y G W class)) (str #"blt_unary D I N V Y G W /\ (sx_isNat Y /\ ~ " (own "I") ") -> blp_fitLet (sx_oB G)")
			(let ((m (from 1 'anr 'anl 'anl 'anl)) (k (from 1 'anr 'anl 'anr 'anl)) (y (from 3 'anr 'anl)) (g (last-fact 'anr 'anr 'anl)) (not-own (λ (p) `(sylc absurd ,(from 3 'anr 'anr) ,p))))
				(named (opened '(m k) 'anl `(Lmpd (Lsyl anr anr) ,(choose (list
					(leaf "Zext" g m y) (leaf "Trunc" g m y) (leaf "Shl" g m k y) (leaf "Lshr" (last-fact 'anr 'anr) k y) (leaf "Ashr" g m k y) (leaf "Sext" g m y)
					(not-own `(orrd (orld ,(last-fact 'anl)))) (not-own `(orrd (orrd ,(last-fact 'anl))))
					`(mpbird (Lsyl blp_fitBC ,g) (Lsyl blp_fitB_Load (iand (iand (iand ,y ,m) ,(from 1 'anr 'anl 'anl 'anr)) ,(last-fact 'anr 'anl))))
					(leaf "Mmap" (last-fact 'anr 'anl) y))))))))
		(theorem F blp_fitBinary ((D I N Y X G W class)) #"blt_binary D I N Y X G W /\ (sx_isNat Y /\ sx_isNat X) -> blp_fitLet (sx_oB G)"
			# the number, the operands and G behind D choices
			(let* ((m (λ (d) (from d 'anr 'anl 'anl))) (y (λ (d) (from (+ d 1) 'anr 'anl))) (x (λ (d) (from (+ d 1) 'anr 'anr)))
					(three (λ (op d . path) (leaf op (apply last-fact path) (m d) (y d) (x d)))) (two (λ (op d . path) (leaf op (apply last-fact path) (y d) (x d)))))
				(named (with 'm 'anl `(Lmpd (Lsyl anr anr) ,(choose-with
					(list (three "Add" 1 'anr 'anr 'anl) (three "Sub" 1 'anr 'anr 'anl) (three "Mul" 1 'anr 'anr 'anl) (two "Divu" 1 'anr 'anr) (two "Remu" 1 'anr 'anr)
						`(Lmpd ,(last-fact 'anr) ,(choose (list (two "And" 2 'anr) (two "Or" 2 'anr) (two "Xor" 2 'anr)))))
					`(eord (exp (Lmpd ,(last-fact 'anr) (eord
							(exp (Lmpd ,(last-fact 'anr) ,(choose (list (three "ShlBy" 3 'anr) (three "LshrBy" 3 'anr) (three "AshrBy" 3 'anr) (three "Divs" 3 'anr) (three "Rems" 3 'anr)))))
							(exp ,(three "Lts" 2 'anr 'anl)))))
						,(choose (list (two "Eq" 1 'anr 'anl) (two "Ltu" 1 'anr 'anl))))))))))
		(theorem F blp_fitTernary ((I Y X U G W class)) #"blt_ternary I Y X U G W /\ (sx_isNat Y /\ (sx_isNat X /\ sx_isNat U)) -> blp_fitLet (sx_oB G)"
			(let ((is (λ (op) (leaf op (last-fact 'anr) (from 1 'anr 'anl) (from 1 'anr 'anr 'anl) (from 1 'anr 'anr 'anr)))))
				`(Lmpd (Lsyl anl anl) ,(choose (list (is "Read") (is "Write"))))))
		(theorem F blp_ownC ((I J class)) (str "I = J -> (~ " (own "I") " <-> ~ " (own "J") ")") (proof (by congr)))
		(theorem F blp_split ((G A B C Q wff) (h #"(G /\ A) /\ B -> Q") (k #"(G /\ A) /\ C -> Q")) #"G /\ (A /\ (B \/ C)) -> Q"
			'(Lmpd (Lsyl anr anr) (Lsyl (eord (exp h) (exp k)) (iand anl (Lsyl anl anr)))))
		(theorem F blp_fitOps ((D S X G W class) (j n a b c e v set)) (str #"blt_let D S X G W /\ (S = blt_put j n a b c e v /\ ~ " (own "j") ") -> blp_fitLet (sx_oB G)")
			(let* ((tail (λ (k) (apply pS (map (λ (_) V) (iota 0 1 k)))))
					# behind the words there are 3 facts
					(op-is (sym (fst `(xInjD ,V ,(tail 6) ,V (xSetP ,V (xSetP sxd_natvSet ,(tail 4))) ,(tr (sym (from 9 'anr 'anl)) (from 3 'anr 'anl)))))))
				(named (opened '(i1 n1 b1 c1 d1 v1) 'anl `(blp_split (Lsyl blp_fitNone anr)
					,(with 'y1 'anr `(blp_split
						(Lsyl blp_fitUnary (iand anr (iand ,(from 1 'anr 'anl 'anl) (mpbird (Lsyl blp_ownC ,op-is) ,(from 9 'anr 'anr)))))
						,(with 'x1 'anr `(blp_split
							(Lsyl blp_fitBinary (iand anr (iand ,(from 3 'anr 'anl 'anl) ,(from 1 'anr 'anl 'anl))))
							,(with 'u1 'anr `(Lsyl blp_fitTernary (iand (Lsyl anr anr) (iand ,(from 4 'anr 'anl 'anl) (iand ,(from 2 'anr 'anl 'anl) ,(last-fact 'anl 'anl 'anl)))))))))))))))
		(theorem F blp_fitBottomDo ((F G class)) "blt_do F G -> blp_fitDo (sx_oB G)"
			(let ((y (from 1 'anr 'anl 'anl 'anr 'anl 'anl)) (x (from 1 'anr 'anl 'anl 'anr 'anr 'anl)) (m (λ (side) (from 1 'anr 'anl 'anr side))))
				(named (opened '(i n a d v m y x) 'Lid `(Lmpd (Lsyl anr anr) ,(choose (list
					`(mpbird (Lsyl blp_fitDoBC ,(last-fact 'anr 'anr)) (Lsyl blp_fitB_Store (iand (iand (iand ,(m 'anl) (iand ,y ,x)) ,(m 'anr)) ,(last-fact 'anr 'anl))))
					`(mpbird (Lsyl blp_fitDoBC ,(last-fact 'anr)) (Lsyl blp_fitB_Forget (iand ,y ,x))))))))))

		# --Those of rank 1
		(theorem F blp_nameFits ((X A class)) #"blz_name X A -> sx_isNat X /\ ~ natv X = mz"
			`(iand (Lsyl anl anl) (mtd ,(pth 'anl 'anr 'anr 'anl) (exp ,(tr (sym '(Lsyl anr anl)) 'anr)))))
		(define fact-name (last-fact 'anl 'anl))
		(define (nat-at . steps) (fst (apply last-fact steps)))
		(define (name-at . steps) (fst (fst (apply last-fact steps))))
		(define (made name lemma args) `(iand (Lsyl blp_nameFits ,name) (mpbird (Lsyl blp_fitC ,(last-fact 'anr 'anr)) (Lsyl ,lemma ,args))))
		(theorem F pub blp_letFits ((F X G class)) #"blz_let F X G -> (sx_isNat X /\ ~ natv X = mz) /\ blp_fitLet G"
			(let ((names (ands (list (name-at 'anl 'anr 'anl) (name-at 'anl 'anr 'anr)))) (row (λ (names name lemma args) (opened names 'anr (made name lemma args)))))
				(named `(Lmpd Lid ,(choose (list
					(row '(n a v m y) fact-name 'blp_fitB_Const `(iand ,(nat-at 'anl 'anr 'anl) ,(nat-at 'anl 'anr 'anr)))
					(row '(a b y) fact-name 'blp_fitO_ToAny (name-at 'anl 'anr))
					(row '(a b y) fact-name 'blp_fitO_Addr (nat-at 'anl 'anr))
					(row '(a b c y z) fact-name 'blp_fitB_Eq names)
					(row '(a b c y z) fact-name 'blp_fitO_Get names)
					(row '(n a b c m y z) fact-name 'blp_fitO_Load `(iand (iand (iand ,(nat-at 'anl 'anr 'anl 'anl) (iand ,(name-at 'anl 'anr 'anr 'anl) ,(name-at 'anl 'anr 'anr 'anr))) ,(last-fact 'anl 'anr 'anl 'anl 'anr)) ,(last-fact 'anl 'anr 'anl 'anr)))
					(row '(a b s y) fact-name 'blp_fitO_Cast `(iand ,(last-fact 'anl 'anr 'anr) ,(name-at 'anl 'anr 'anl)))
					(row '(a) (last-fact 'anl) 'blp_fitO_Empty '(La1i tru))
					(row '(n a b c d v i h o w) fact-name 'blp_fitOps `(iand ,(last-fact 'anl 'anr 'anl) (iand ,same ,(last-fact 'anl 'anr 'anr))))))))))
		(theorem F pub blp_doFits ((F G class)) "blz_do F G -> blp_fitDo G"
			(let ((names (λ steps (ands (list (apply name-at (append steps '(anl))) (apply name-at (append steps '(anr anl))) (apply name-at (append steps '(anr anr)))))))
					(is `(Lsyl blp_fitDoC ,(last-fact 'anr 'anr))))
				(named `(Lmpd Lid ,(choose (list
					(opened '(b c d y z u) 'anr `(mpbird ,is (Lsyl blp_fitO_Set ,(names 'anl))))
					(opened '(n b c d m y z u) 'anr `(mpbird ,is (Lsyl blp_fitO_Store (iand (iand (iand ,(nat-at 'anl 'anl 'anl) ,(names 'anl 'anr)) ,(last-fact 'anl 'anl 'anl 'anr)) ,(last-fact 'anl 'anl 'anr)))))
					(opened '(n a b c d v i o) 'anr `(mpbird ,is (Lsyl blp_fitBottomDo ,(last-fact 'anl))))))))))

		# --The names of a new object are below 4093
		(define (small-row l b x c) (str "(sx_isList sxt_Nat " b #" /\ " l " = list_append " b " (sx_Cons " x " " c ") -> sx_isNat " x #" /\ paLT (natv " x ") " (text 4093) ")"))
		(def F local blp_small((L class) (dummy b x c set)) wff (str "A. b A. x A. c " (small-row "L" "b" "x" "c")))
		(theorem F blp_smallC ((A B class)) "A = B -> (blp_small A <-> blp_small B)" (proof (by congr)))
		(theorem F blp_smallRowC ((L B X C class) (b x c set)) (str #"b = B /\ (x = X /\ c = C) -> (" (small-row "L" "b" "x" "c") " <-> " (small-row "L" "B" "X" "C") ")") (proof (by congr)))
		(theorem F blp_smallAt ((L B X C class) (bound b x c set) (hB "xSet B") (hX "xSet X") (hC "xSet C")) (str "blp_small L -> " (small-row "L" "B" "X" "C"))
			(named `(!! opsUse b (La1i hB) (!! opsUse x (La1i hX) (!! opsUse c (La1i hC) (mpbid (Lsyl blp_smallRowC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3))))
				(Lsyl (!! eal c) (Lsyl (!! eal x) (Lsyl (!! eal b) ,(from 3))))))))))
		(theorem F blp_consIsC ((A L M class)) "L = M -> sx_Cons A L = sx_Cons A M" '(sylc sx_Cons_eq (La1i mEqId) Lid))
		(define (cons-list a l) `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,a) ,l))
		(theorem F blp_appendCons ((A B R class)) #"(sx_isNat A /\ sx_isList sxt_Nat B) /\ ws_isSet R -> list_append (sx_Cons A B) R = sx_Cons A (list_append B R)"
			(let ((l (cons-list (pth 'anl 'anl) (pth 'anl 'anr))))
				`(Lsyl abs_appCons (iand (Lsyl (ax_mp sxt_NatSized sx_isListSized) ,l) (iand (Lsyl sx_indSet ,(pth 'anl 'anl)) (iand (Lsyl sx_indSet ,(pth 'anl 'anr)) anr))))))
		(define cons-set '(ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
		(theorem F blp_smallFirst ((A L class) (hA "xSet A") (hL "xSet L")) (str #"blp_small (sx_Cons A L) -> sx_isNat A /\ paLT (natv A) " (text 4093))
			(named '(Lmpd (La1i (iani sx_isList_Nil (ax_mp (ax_mp (ax_mp hL (ax_mp hA sx_Cons_set)) abs_appNilT) Teqcom))) (blp_smallAt sx_Nil_set hA hL))))
		(theorem F blp_smallRest ((A L class) (hA "xSet A")) #"sx_isNat A /\ blp_small (sx_Cons A L) -> blp_small L"
			(named `(!! iald b (!! iald x (!! ialda c (Lmpd (iand ,(cons-list (from 0 'anl 'anl) '(Lsyl anl anr))
					,(tr '(Lsyl blp_consIsC (Lsyl anr anr)) (sym `(Lsyl blp_appendCons (iand (iand ,(from 0 'anl 'anl) (Lsyl anl anr)) (La1i ,cons-set))))))
				(Lsyl (blp_smallAt (ax_mp ,V (ax_mp hA sx_Cons_set)) ,V ,V) ,(from 0 'anl 'anr))))))))
		(theorem F blp_belowMade ((A L class)) (str #"(sx_isNat A /\ sx_isList sxt_Nat L) /\ (paLT (natv A) " (text 4093) #" /\ ol_below L = sx_True) -> ol_below (sx_Cons A L) = sx_True")
			`(mEqTrd (Lsyl obq_belowCons ,(cons-list (pth 'anl 'anl) (pth 'anl 'anr))) (mEqTrd (Lsyl ws_ifT (mpbird (sylc sxa_ltV ,(pth 'anl 'anl) (La1i ,(sxb-isnat 4093))) (mpbird (Lsyl ordLtCongR ,(sxb-natv 4093)),(pth 'anr 'anl)))) ,(pth 'anr 'anr))))
		# a list is below if it is small, and so is one with t behind it
		(def F local blp_alls ((L class)) wff "blp_small L -> ol_below L = sx_True")
		(def F local blp_heading ((L class) (t set)) wff "blp_small (list_append L t) -> ol_below L = sx_True")
		(theorem F blp_allsC ((A B class)) "A = B -> (blp_alls A <-> blp_alls B)" (proof (by congr)))
		(theorem F blp_headingC ((A B class) (t set)) "A = B -> (blp_heading A t <-> blp_heading B t)" (proof (by congr)))
		(define below-nil '(ax_mp sx_isList_Nil blp_eqBelowNil))
		(define nat-l "((sx_isNat a /\\ sx_isList sxt_Nat l) /\\ ")
		(define (below-step small l-set)
			`(exp (Lsyl blp_belowMade (iand ,(pth 'anl 'anl) (iand (Lsyl anr (Lsyl (blp_smallFirst ,V ,l-set) ,small)) (Lmpd (Lsyl (blp_smallRest ,V) (iand ,(pth 'anl 'anl 'anl) ,small)) ,(pth 'anl 'anr)))))))
		(theorem F blp_allsStep ((a l set)) (str nat-l "blp_alls l) -> blp_alls (sx_Cons a l)") (below-step 'anr V))
		(theorem F blp_headingStep ((a l t set)) (str nat-l "blp_heading l t) -> blp_heading (sx_Cons a l) t")
			(below-step `(mpbid (Lsyl blp_smallC (Lsyl blp_appendCons (iand ,(pth 'anl 'anl) (La1i ,V)))) anr) `(ax_mp ,V (ax_mp ,V list_appendSet))))
		(define (induction congr step)
			`(imp (Lsyl (!! sx_abE w v ,congr) (!! sx_isListInd x l
				(ax_mp (ax_mp ,below-nil ax_1) (ax_mp sx_Nil_set (!! sx_abI w v ,congr)))
				(exp (exp (sylc (!! sx_abI w v ,congr) (La1i ,cons-set)
					(Lsyl ,step (iand (iand (Lsyl sx_isNat_elE (Lsyl sx_elOf anll)) anlr) (Lsyl (!! sx_abE w v ,congr) (Lsyl sx_elOf anr)))))))))))
		(theorem F blp_allBelow ((X class)) #"sx_isList sxt_Nat X /\ blp_small X -> ol_below X = sx_True" (named (induction 'blp_allsC 'blp_allsStep)))
		(theorem F blp_firstBelow ((X class) (t set)) #"sx_isList sxt_Nat X /\ blp_small (list_append X t) -> ol_below X = sx_True" (named (induction 'blp_headingC 'blp_headingStep)))
		(theorem F blp_appendC ((S T U class)) "T = U -> list_append S T = list_append S U" '(sylc list_appendEq (La1i mEqId) Lid))
		(theorem F blp_smallSecond ((s t set)) #"(sx_isList sxt_Nat s /\ sx_isList sxt_Nat t) /\ blp_small (list_append s t) -> blp_small t"
			(let ((s-list (from 0 'anl 'anl 'anl)))
				(named `(!! iald b (!! iald x (!! ialda c (Lmpd (iand ,(mp* 'list_appendTy s-list '(Lsyl anl anr) '(La1i sxt_NatSized))
						,(tr '(Lsyl blp_appendC (Lsyl anr anr)) (sym (mp* 'abs_appAss s-list '(Lsyl anl anr) `(La1i ,cons-set)))))
					(Lsyl (blp_smallAt (ax_mp ,V (ax_mp ,V list_appendSet)) ,V ,V) ,(from 0 'anl 'anr)))))))))

		# --Terms
		(def F blp_fitTerm ((T class)) wff #"sx_isOTerm T /\ ol_fits T = sx_True")
		(theorem F blp_fitTermC ((A B class)) "A = B -> (blp_fitTerm A <-> blp_fitTerm B)" (proof (by congr)))
		(theorem F blp_natvC ((A B class)) "A = B -> natv A = natv B" (proof (by congr)))
		(theorem F blp_headNot ((X class)) #"sx_isNat X /\ ~ natv X = mz -> ~ sx_head X = sym_Z"
			`(mtd anr (exp ,(tr `(Lsyl blp_natvC ,(mp* 'sxa_headZ '(Lsyl anl anl) 'anr)) '(La1i natv_Z)))))
		(define (evaluated typed lemma . ps) `(iand ,typed (mEqTrd (Lsyl ,lemma ,typed) ,(foldr (λ (p q) (if q `(mEqTrd ,p ,q) p)) #false ps))))
		(theorem F pub blp_fitTermLet ((X P K class)) #"((sx_isNat X /\ ~ natv X = mz) /\ blp_fitLet P) /\ blp_fitTerm K -> blp_fitTerm (sx_oLet X P K)"
			(evaluated (mp* 'sx_isOTerm_oLet (pth 'anl 'anl 'anl) (pth 'anl 'anr 'anl) (pth 'anr 'anl)) 'obq_fitsLet
				`(Lsyl ws_ifF (Lsyl blp_headNot ,(pth 'anl 'anl))) `(Lsyl ws_ifT ,(pth 'anl 'anr 'anr)) (pth 'anr 'anr)))
		(theorem F pub blp_fitTermDo ((P K class)) #"blp_fitDo P /\ blp_fitTerm K -> blp_fitTerm (sx_oDo P K)"
			(evaluated (mp* 'sx_isOTerm_oDo (pth 'anl 'anl) (pth 'anr 'anl)) 'obq_fitsDo `(Lsyl ws_ifT ,(pth 'anl 'anr)) (pth 'anr 'anr)))
		(theorem F pub blp_fitTermBranch ((X U V class)) #"sx_isNat X /\ (blp_fitTerm U /\ blp_fitTerm V) -> blp_fitTerm (sx_oBranch X U V)"
			(evaluated (mp* 'sx_isOTerm_oBranch 'anl (pth 'anr 'anl 'anl) (pth 'anr 'anr 'anl)) 'obq_fitsBranch `(Lsyl ws_ifT ,(pth 'anr 'anl 'anr)) (pth 'anr 'anr 'anr)))
		(theorem F blp_fitTermJump ((A B class)) #"sx_isNat A /\ sx_isList sxt_Nat B -> blp_fitTerm (sx_oJump A B)" `(iand ,(mp* 'sx_isOTerm_oJump 'anl 'anr) (Lsyl obq_fitsJump ,(mp* 'sx_isOTerm_oJump 'anl 'anr))))
		(theorem F blp_fitTermInd ((A B class)) #"sx_isNat A /\ sx_isList sxt_Nat B -> blp_fitTerm (sx_oJumpInd A B)" `(iand ,(mp* 'sx_isOTerm_oJumpInd 'anl 'anr) (Lsyl obq_fitsJumpInd ,(mp* 'sx_isOTerm_oJumpInd 'anl 'anr))))
		(theorem F blp_fitTermExit ((A class)) "sx_isNat A -> blp_fitTerm (sx_oExit A)" '(iand sx_isOTerm_oExit (Lsyl obq_fitsExit sx_isOTerm_oExit)))
		(theorem F blp_andTrue ((X Y class)) #"X = sx_True /\ Y = sx_True -> bool_and X Y = sx_True" '(mEqTrd (Lsyl ws_ifT (mEqTrd (Lsyl sx_headEq anl) (La1i sx_headNode))) anr))
		(define (low-name x) (str "(sx_isNat " x #" /\ paLT (natv " x ") " (text 4093) ")"))
		(theorem F blp_fitTermNew ((R B L D class) (s t set))
			(str "(" (low-name "R") #" /\ " (low-name "B") #") /\ ((sx_isNat L /\ sx_isNat D) /\ ((sx_isList sxt_Nat s /\ sx_isList sxt_Nat t) /\ blp_small (list_append s t))) -> blp_fitTerm (sx_oNew R B L s D t)")
			(let* ((s-list (pth 'anr 'anr 'anl 'anl)) (t-list (pth 'anr 'anr 'anl 'anr)) (r-nat (pth 'anl 'anl 'anl)) (b-nat (pth 'anl 'anr 'anl)) (small (pth 'anr 'anr 'anr)))
				(evaluated (mp* 'sx_isOTerm_oNew r-nat b-nat (pth 'anr 'anl 'anl) s-list (pth 'anr 'anl 'anr) t-list) 'obq_fitsNew
					`(Lsyl blp_andTrue (iand
						(Lsyl blp_belowMade (iand (iand ,r-nat ,(cons-list b-nat s-list)) (iand ,(pth 'anl 'anl 'anr)
							(Lsyl blp_belowMade (iand (iand ,b-nat ,s-list) (iand ,(pth 'anl 'anr 'anr) (Lsyl blp_firstBelow (iand ,s-list ,small))))))))
						(Lsyl blp_allBelow (iand ,t-list (Lsyl blp_smallSecond ,(pth 'anr 'anr)))))))))

		# --The ends of bodies
		(theorem F blp_namesSmall ((E X S class)) "blz_names E X S -> blp_small S"
			(named `(!! iald b (!! iald x (!! ialda c (Lsyl (anim2 (Lsyl anr anr)) (Lsyl anr (Lmpd (Lsyl anr anr) (Lsyl (!! eal c) (Lsyl (!! eal x) (Lsyl (!! eal b) ,(from 0 'anl 'anl 'anr))))))))))))
		(theorem F blp_lowC ((A B C class)) "A = B -> (paLT A C <-> paLT B C)" (proof (by congr)))
		(theorem F blp_lowName ((X A class)) (str "blz_name X A -> " (low-name "X")) `(iand (Lsyl anl anl) (mpbird (Lsyl blp_lowC anr),(pth 'anl 'anr 'anr 'anr))))
		(theorem F pub blp_endFits ((F E X G class)) "blz_end F E X G -> blp_fitTerm G"
			(let ((made (λ (names lemma args) (opened names 'anr `(mpbird (Lsyl blp_fitTermC ,(last-fact 'anr 'anr)) (Lsyl ,lemma ,args))))))
				(named `(Lmpd Lid ,(choose (list
					(made '(b s y) 'blp_fitTermJump `(iand ,(nat-at 'anl 'anl) ,(last-fact 'anl 'anr 'anl 'anl 'anl)))
					(made '(a b c d v k l s t y z) 'blp_fitTermNew `(iand (iand (Lsyl blp_lowName ,(last-fact 'anl 'anl 'anl)) (Lsyl blp_lowName ,(last-fact 'anl 'anl 'anr)))
						(iand (iand ,(nat-at 'anl 'anr 'anl 'anl) ,(nat-at 'anl 'anr 'anl 'anr)) (iand ,(last-fact 'anl 'anr 'anr 'anl 'anl) (Lsyl blp_namesSmall ,(last-fact 'anl 'anr 'anr 'anr))))))
					(made '(b s y) 'blp_fitTermInd `(iand ,(name-at 'anl 'anl) ,(last-fact 'anl 'anr 'anl 'anl 'anl)))
					(made '(b y) 'blp_fitTermExit (name-at 'anl))))))))
	))
