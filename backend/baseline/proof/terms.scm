# What the items of rank 1 mean: the bodies and the blocks of YAIR with objects that they are, as `shows` has it for rank 0 and its code
(define-library (backend baseline proof terms)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text def-text)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof items) wits ind-one ind-none)
		(prefix (only (backend baseline proof shows) F) backend/baseline/proof/shows:)
		(prefix (only (backend object proof dec) F) backend/object/proof/dec:))
	(export F str V conj or-of deep upper big hyp for-classes add-public)
	(begin
		(define F (unit "backend/baseline/proof/terms"))
		(import-unit F backend/baseline/proof/shows:F)
		(import-unit F backend/object/proof/dec:F)
		(define str string-append)
		(define V 'xSetS)
		(define (joined sep xs) (foldr (λ (x r) (if r (str x sep r) x)) #false xs))
		(define (conj xs) (foldr (λ (x r) (if r (str "(" x #" /\ " r ")") x)) #false xs))
		(define (add-public F name binders text proof)
			(put F 'decls (cons (list 'theorem name 'pub (assert-text "theorem" name binders text) (cons proof binders)) (get F 'decls '()))))

		# --A theorem on the sets NAMES, also for classes: those have the capitals as names
		(define (capital s) (list->string (map (λ (c) (if (and (>= c #\a) (<= c #\z)) (- c 32) c)) (string->list s))))
		(define (upper text names)
			(define words (map symbol->string names))
			(let loop ((cs (string->list text)) (word '()) (out ""))
				(define (done) (let ((w (list->string (reverse word)))) (str out (if (member w words) (capital w) w))))
				(cond ((null? cs) (done)) ((memv (car cs) '(#\space #\( #\))) (loop (cdr cs) '() (str (done) (list->string (list (car cs))))))
					(else (loop (cdr cs) (cons (car cs) word) out)))))
		(define (big x) (string->symbol (capital (symbol->string x))))
		(define (hyp x) (string->symbol (str "h" (symbol->string (big x)))))
		(define (for-classes F name params names text proof)
			(define (called s) (string->symbol (str (symbol->string name) s)))
			(define classes (append params (map big names)))
			(define count (length names))
			(define equal (conj (map (λ (x) (str (symbol->string x) " = " (symbol->string (big x)))) names)))
			(let* ((F (add-theorem F (called "S") `(,@(if (null? params) '() (list (append params '(class)))) ,(append '(bound) names '(set))) text proof))
					(F (add-theorem F (called "C") `(,(append classes '(class)) ,(append names '(set))) (str equal " -> ((" text ") <-> (" (upper text names) "))") '(:steps (by congr)))))
				(add-public F name (cons (append classes '(class)) (map (λ (x) (list (hyp x) (str "xSet " (symbol->string (big x))))) names)) (upper text names)
					`(ax_mp tru ,(wits (map (λ (x) (list x (hyp x))) names)
						`(mpbid (Lsyl ,(called "C") ,(foldr (λ (i r) (if r `(iand ,(at count i) ,r) (at count i))) #false (iota 1 1 (+ count 1)))) (La1i (!! ,(called "S") ,@names))))))))

		# --What 2 parts of a program have is a set, and so is 1 block
		(theorem F blz_andAt ((S T class) (t set)) #"t ec. blm_and S T -> t ec. S \/ t ec. T" (named '(bi1i (!! mBeta x (oreqd xClel xClel)))))
		(theorem F blz_inC ((A B class) (t set)) "A = B -> (t ec. A <-> t ec. B)" (named '(Lsyl (!! get x (bi1d (bieqd xClel xClel))) (bi1i (!! df_cleq x)))))
		(theorem F blz_inSet ((A class) (a t set)) #"a = A /\ t ec. A -> t es. a" '(Lsyl (bi1i mMember) (mpbird (Lsyl blz_inC anl) anr)))
		(theorem F blz_andSet ((A B class) (hA "xSet A") (hB "xSet B")) "xSet (blm_and A B)"
			(named `(ax_mp tru ,(wits '((a hA) (b hB)) `(!! opsUse u (La1i (! ws_hull2 a b u)) (Lsyl (!! bsSep s t) (!! iald t (exp (Lmpd (Lsyl blz_andAt anr) (eord
				(exp (sylc inclAt ,(fst (at 5 3)) (Lsyl blz_inSet (iand ,(at 5 1) anr))))
				(exp (sylc inclAt ,(snd (at 5 3)) (Lsyl blz_inSet (iand ,(at 5 2) anr))))))))))))))
		(define (union . sets) (foldr (λ (s r) (if r `(blz_andSet ,s ,r) s)) #false sets))
		(def F blz_block ((B K T class) (dummy z set)) class "{z | z = pr B (pr K T)}")
		(theorem F blz_blockAt ((B K T class) (t set)) "t ec. blz_block B K T <-> t = pr B (pr K T)" (named `(!! mBeta x (Lsyl Teqeq1 ,(eqs 'Lid)))))
		(theorem F blz_oneSet ((B K T class) (hB "xSet B") (hK "xSet K") (hT "xSet T")) "xSet (blz_block B K T)"
			(named `(ax_mp tru ,(wits `((a ,(pS 'hB 'hK 'hT))) `(!! opsUse u (La1i (! pairExists a a u)) (Lsyl (!! bsSep s t) (!! iald t (exp
				(sylc ax_8 (Lsyl (bi1i mSetEq) (mEqTrd ,(at 3 1) (opsSym (Lsyl (bi1i blz_blockAt) anr)))) (Lsyl upLeft ,(at 3 2)))))))))))
		# and that a program P has all of them
		(define has #"A. o A. k A. t (pr o (pr k t) e. G -> skv_is P o (pr (sxd_from1 (yod_ty k)) (yod_term t)))")
		(def F blz_has ((P G class) (dummy o k t set)) wff has)
		(theorem F blz_hasAll ((P G class) (bound o k t set)) (str "blz_has P G -> " has) 'Lid)
		(define (in-and side) (named `(Lsyl (bi2i (!! df_clel x)) (Lsyl (!! eximi x (anim2 (Lsyl blm_andAt ,side))) (bi1i (!! df_clel x))))))
		(theorem F blz_inLeft ((S T X class)) "X e. S -> X e. blm_and S T" (in-and 'orl))
		(theorem F blz_inRight ((S T X class)) "X e. T -> X e. blm_and S T" (in-and 'orr))
		(theorem F blz_hasPart ((P S T class) (bound o k t set)) #"blz_has P T /\ (pr o (pr k t) e. S -> pr o (pr k t) e. T) -> (pr o (pr k t) e. S -> skv_is P o (pr (sxd_from1 (yod_ty k)) (yod_term t)))"
			`(exp (Lmpd (Lmpd anr anlr) (Lsyl (!! eal t) (Lsyl (!! eal k) (Lsyl (!! eal o) (Lsyl (!! blz_hasAll o k t) anll)))))))
		(define (has-less lemma) (named `(!! iald o (!! iald k (!! iald t (Lsyl (!! blz_hasPart o k t) (iand Lid (La1i ,lemma))))))))
		(theorem F pub blz_hasLeft ((P S T class)) "blz_has P (blm_and S T) -> blz_has P S" (has-less 'blz_inLeft))
		(theorem F pub blz_hasRight ((P S T class)) "blz_has P (blm_and S T) -> blz_has P T" (has-less 'blz_inRight))
		(define F (for-classes F 'blz_hasMember '(P G) '(o k t) "blz_has P G -> pr o (pr k t) e. G -> skv_is P o (pr (sxd_from1 (yod_ty k)) (yod_term t))"
			'(Lsyl (!! eal t) (Lsyl (!! eal k) (Lsyl (!! eal o) (!! blz_hasAll o k t))))))
		(theorem F blz_inOne ((B K T class) (hB "xSet B") (hK "xSet K") (hT "xSet T")) "T. -> pr B (pr K T) e. blz_block B K T"
			(named `(Lsyl (bi2i (!! df_clel x)) (!! xPut x ,(pS 'hB 'hK 'hT) (iand anr (Lsyl (bi2i blz_blockAt) anr))))))
		(theorem F pub blz_hasOne ((P B K T class) (hB "xSet B") (hK "xSet K") (hT "xSet T")) "blz_has P (blz_block B K T) -> skv_is P B (pr (sxd_from1 (yod_ty K)) (yod_term T))"
			'(Lmpd (La1i (ax_mp tru (blz_inOne hB hK hT))) (blz_hasMember hB hK hT)))

		# --The ops of rank 1 that the rows of rank 2 push, a new one is 1 line here: its name, the words of its item, what these are, and the op
		(def F blz_num ((X N class)) wff #"sx_isNat X /\ natv X = N")
		# the lowering has 0 and the names from 4093 on for itself
		(define names-end "(Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))")
		(def F blz_isName ((N class)) wff (str #"pNat N /\ (~ N = mz /\ paLT N " names-end ")"))
		(theorem F blz_nameLia ((N class)) (str #"pNat N /\ paLT N " names-end " -> paLT N u1000") (proof (by lia :cert ((0 1)))))
		(theorem F pub blz_isOwn ((N class)) "blz_isName N -> bls_isName N" '(iand anl (Lsyl blz_nameLia (iand anl anrr))))
		(def F blz_name ((X N class)) wff #"(sx_isNat X /\ blz_isName N) /\ natv X = N")
		(def F blz_areNames ((X class) (dummy j w set)) wff #"A. j A. w (pr j w e. X -> pNat j /\ blz_isName w)")
		(theorem F blz_areNamesAt ((X class) (bound j w set)) #"blz_areNames X -> pr j w e. X -> pNat j /\ blz_isName w" (named '(Lsyl (!! eal w) (!! eal j))))
		(def F blz_names ((E X S class) (dummy b x c set)) wff
			(flat #"((sx_isList sxt_Nat S /\ natv (list_len S) = E) /\ A. b A. x A. c (S = list_append b (sx_Cons x c) -> pr (natv (list_len b)) (natv x) e. X /\ (sx_isNat x /\ blz_isName (natv x)))) /\ blz_areNames X"))
		(theorem F blz_namesAre ((E X S class)) "blz_names E X S -> blz_areNames X" (named 'anr))
		(theorem F pub blz_namesOwn ((E X S class)) "blz_names E X S -> blt_names E X S"
			(named '(Lsyl (ax_mp (!! alimi b (!! alimi x (!! alimi c (imim2i (ax_mp (ax_mp blz_isOwn anim2) anim2))))) anim2) anl)))
		(theorem F congr_natv ((X Y class)) "X = Y -> natv X = natv Y" 'natvEq)
		(theorem F congr_list_len ((X Y class)) "X = Y -> list_len X = list_len Y" 'list_lenEq)
		(define F
			(congr-lemmas F
				'((sx_bConst 2 #f) (sx_bEq 2 #f) (sx_oB 1 #f) (sx_oToAny 1 #f) (sx_oAddr 1 #f) (sx_oGet 2 #f) (sx_oSet 3 #f) (sx_oLoad 3 #f) (sx_oStore 4 #f) (sx_oCast 2 #f) (sx_oJump 2 #f) (sx_oJumpInd 2 #f)
					(sx_oExit 1 #f) (sx_oNew 6 #f) (list_append 2 #f) (blz_num 2 #t) (blz_isName 1 #t) (blz_name 2 #t) (blz_names 3 #t) (blt_isSize 1 #t) (blt_let 5 #t) (blt_do 2 #t))))
		(define all-names '(n a b c d v k l m s t y z u i h o w))
		(define (used names) (filter (λ (x) (memq x names)) all-names))
		(define (exists names text) (str (foldr (λ (x r) (str "E. " (symbol->string x) " " r)) "" names) "(" text ")"))
		(define (or-of xs) (foldr (λ (x r) (if r (str x #" \/ (" r ")") x)) #false xs))
		(define (deep i n p) (if (= i 0) (if (= n 1) p `(orld ,p)) `(orrd ,(deep (- i 1) (- n 1) p))))
		(define (words-text xs) (str "blt_put " (joined " " xs)))
		(define (add-def F name binders ret text) (put F 'decls (cons (list 'def name 'pub (def-text name binders ret text) #false) (get F 'decls '()))))
		# the table NAME of the item Fi, the classes OWN, which are small letters in the lines, and what the item is. A line is (NAME NAMES WORDS PARTS IS)
		(define (table F name own lines)
			(define all `(f ,@own g))
			(define (line-text l) (str (conj (list-ref l 3)) #" /\ (f = " (words-text (list-ref l 2)) #" /\ g = " (list-ref l 4) ")"))
			(define dummies (used (foldr append '() (map cadr lines))))
			(define said (joined " " (map symbol->string (cons name all))))
			(fold (λ (F at)
				(let* ((l (cdr at)) (names (used (cadr l))))
					(for-classes F (string->symbol (str "blz_" (car l))) '() (append all names) (str (line-text l) " -> " said) (named (deep (car at) (length lines) (ex names 'Lid))))))
				(congr-lemmas (add-def F name `((,@(map big all) class) (dummy ,@dummies set)) 'wff (upper (or-of (map (λ (l) (exists (used (cadr l)) (line-text l))) lines)) all))
					(list (list name (length all) #true)))
				(zip cons (iota 0 1 (length lines)) lines)))
		(define F (table F 'blz_let '(x)
			(list
				'("letConst" (n a v m y) ("blc_any_const" "n" "a" "mz" "mz" "mz" "v") ("blz_name x a" "blz_num m n" "blz_num y v") "sx_oB (sx_bConst m y)")
				'("letAny" (a b y) ("blc_any_to_any" "mz" "a" "b" "mz" "mz" "mz") ("blz_name x a" "blz_name y b") "sx_oToAny y")
				'("letAddr" (a b y) ("blc_any_addr" "mz" "a" "b" "mz" "mz" "mz") ("blz_name x a" "blz_num y b") "sx_oAddr y")
				'("letEq" (a b c y z) ("blc_any_eq" "mz" "a" "b" "c" "mz" "mz") ("blz_name x a" "blz_name y b" "blz_name z c") "sx_oB (sx_bEq y z)")
				'("letGet" (a b c y z) ("blc_op_get" "mz" "a" "b" "c" "mz" "mz") ("blz_name x a" "blz_name y b" "blz_name z c") "sx_oGet y z")
				'("letOctets" (n a b c m y z) ("blc_op_get_octets" "n" "a" "b" "c" "mz" "mz") ("blz_name x a" "(blz_num m n /\\ blt_isSize n)" "blz_name y b" "blz_name z c") "sx_oLoad m y z")
				# the types of the code aren't in the item
				'("letCast" (a b s y) ("(pAdd blc_up blt_opCode)" "mz" "a" "b" "mz" "mz" "mz") ("blz_name x a" "blz_name y b" "sx_isList sxt_OTy s") "sx_oCast s y")
				'("letEmpty" (a) ("blc_op_empty" "mz" "a" "mz" "mz" "mz" "mz") ("blz_name x a") "sx_oEmpty")
				# each other op of rank 0, with the widths h
				'("letOp" (n a b c d v i h o w) ("(pAdd blc_up i)" "n" "a" "b" "c" "d" "v")
					("blz_name x a" "blt_let h (blt_put i n a b c d v) x o w" "~ (i = blc_op_addr \\/ (i = blc_op_to_word \\/ i = blt_opCode))") "sx_oB o"))))
		(define F (table F 'blz_do '()
			(list
				'("doSet" (b c d y z u) ("blc_op_set" "mz" "mz" "b" "c" "d" "mz") ("blz_name y b" "blz_name z c" "blz_name u d") "sx_oSet y z u")
				'("doOctets" (n b c d m y z u) ("blc_op_put_octets" "n" "mz" "b" "c" "d" "mz") ("(blz_num m n /\\ blt_isSize n)" "blz_name y b" "blz_name z c" "blz_name u d") "sx_oStore m y z u")
				'("doOp" (n a b c d v i o) ("(pAdd blc_up i)" "n" "a" "b" "c" "d" "v") ("blt_do (blt_put i n a b c d v) o") "sx_oB o"))))
		(def F blz_branch ((Fi X class) (dummy b set)) wff #"E. b (blz_name X b /\ Fi = blt_put blc_any_branch mz mz b mz mz mz)")
		(define F (congr-lemmas F '((blz_branch 2 #t))))
		(define F (for-classes F 'blz_isBranch '() '(f x b) #"blz_name x b /\ f = blt_put blc_any_branch mz mz b mz mz mz -> blz_branch f x" (ex '(b) 'Lid)))
		# the end of a body, with the E words X: a new object goes to the block k with the names s, and to l with t where there is no room
		(define F (table F 'blz_end '(e x)
			(list
				'("endJump" (b y s) ("blc_any_jump" "mz" "mz" "b" "mz" "mz" "mz") ("blz_num y b" "blz_names e x s") "sx_oJump y s")
				'("endNew" (a b c d v y z k l s t) ("blc_op_new" "mz" "a" "b" "c" "d" "v")
					("(blz_name y a /\\ blz_name z b)" "(blz_num k c /\\ blz_num l d)" "((sx_isList sxt_Nat s /\\ sx_isList sxt_Nat t) /\\ natv (list_len s) = v)" "blz_names e x (list_append s t)")
					"sx_oNew y z k s l t")
				'("endInd" (b s y) ("(pAdd blc_up blc_op_jump_indirect)" "mz" "mz" "b" "mz" "mz" "mz") ("blz_name y b" "blz_names e x s") "sx_oJumpInd y s")
				'("endExit" (b y) ("(pAdd blc_up blc_op_exit)" "mz" "mz" "b" "mz" "mz" "mz") ("blz_name y b") "sx_oExit y"))))
		# a block, and its E parameters with the words X: a word of N bits, an address of code or an object
		(def F blz_starts ((Fi B class)) wff "Fi = blt_put blc_any_block mz mz B mz mz mz")
		(def F blz_kind ((T X class) (dummy n s set)) wff
			(flat #"(T = sx_oAny /\ X = blc_any_type) \/ (E. n ((blt_isWidth X /\ blz_num n X) /\ T = sx_oBv n) \/ E. s ((sx_isList sxt_OTy s /\ X = mz) /\ T = sx_oCodeOf s))"))
		(def F blz_kinds ((T E X class) (dummy b t c x set)) wff
			(flat #"(sx_isList sxt_OTy T /\ natv (list_len T) = E) /\ A. b A. t A. c (T = list_append b (sx_Cons t c) -> E. x (pr (natv (list_len b)) x e. X /\ blz_kind t x))"))
	))
