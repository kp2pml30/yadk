# The generator of links: from the forms of a program and its export, that the program of the forms, run by the source machine,
# gives what the exported function `main` says. It is not trusted: what it makes is proved
#   (sx-link NAME PROGRAM [PREFIX [DEP-PREFIXES [TEXT [PIECE]]]])   for `generate`, in a unit with the export of PROGRAM under
#                      PREFIX and (frontend sx link walk). TEXT is the program that is run, if it is another one with the same
#                      functions. With PIECE it makes only that: 'base, all but the lemmas of functions, then a dep or PROGRAM
#                      itself, those of its functions, in a unit that has the pieces of what they call, then 'main. It makes
#   NAME               the program, as `ex_program` gives it for the forms of TEXT and its deps (that a text has these is
#                      checked elsewhere): NAME_q<i> and NAME_b<i> the parameters and the body of function i, NAME_l<i> the
#                      functions from i on
#   NAME_table         the numbers of the constructors, and NAME_names: no 2 constructors have 1 number. PROGRAM has to declare
#                      those that input, output and `if` need: Z B0 B1 Nil Cons ok True False
#   NAME_k<k>          the numeral k in an expression gives k
#   NAME_r<i>          a call of function i gives the value of its exported function
#   NAME_gives         and so does the program, at the values of the type of the input
# A walk goes down an expression E of the text, its checked form C and its exported value V together. What it makes at a node is
# a proof of G -> .., G the facts of a context of (bootstrap sx export prove). HE proves that E is well formed. ENV is
# ((NUMBER . VALUE) ...), the last one first. S puts terms for the names of the export's formals
(define-library (frontend sx link gen)
	(import (owl toplevel)
		(mm0 env)
		(only (bootstrap sx lang sx) number->nat nat->number sx-program-deps sx-program-fns sx-fn-name sx-fn-params sx-fn-tvars sx-fn-body sx-fn-source
			sx-program-types sx-type-name sx-type-params sx-type-shapes)
		(only (bootstrap sx enc gen) sx-sym-ne-decls)
		(bootstrap sx export util)
		(bootstrap sx export prove)
		(bootstrap sx export export)
		(only (core mm1) with-dummies)
		(only (frontend sx text terms) nat suc ne num-set)
		(only (frontend sx text literal) num)
		(only (frontend sx source eval) from-list)
		(only (frontend sx text program) ex-program))
	(export sx-link)
	(begin
		(define refl '(La1i mEqId))
		(define (cut p rest) `(Lmpd ,p (exp ,rest)))
		(define (closed-fst p) `(ax_mp ,p anl))
		(define (closed-snd p) `(ax_mp ,p anr))
		# part J of N of what THM says of the parts of the whole, which HE proves well formed
		(define (part he thm j n)
			(let loop ((p `(ax_mp ,he ,thm)) (j j) (n n)) (cond ((= n 1) p) ((= j 1) (closed-fst p)) (else (loop (closed-snd p) (- j 1) (- n 1))))))
		(define (error* . l) (error "sx-link:" (string-concatenate (map (λ (x) (if (string? x) x (str x))) l))))
		(define (proved r what) (if (eq? (car r) 'ok) (cadr r) (error* what ": " (cadr r))))

		# -- What the text defines

		(define (octets-number l) (fold (λ (n c) (+ (* 256 n) c)) 0 l))
		(define (octets-of n) (let loop ((n n) (l '())) (if (= n 0) l (loop (quotient n 256) (cons (remainder n 256) l)))))
		(define (name-number s) (octets-number (string->bytes (symbol->string s))))
		(define (datum x)
			(cond ((number? x) (list 'dNumber (number->nat x))) ((symbol? x) (list 'dName (number->nat (name-number x))))
				(else (foldr (λ (x r) (list 'dPair (datum x) r)) 'dNil x))))
		(define (program-forms prog)
			(append-map
				(λ (p)
					(append
						(map
							(λ (t)
								(let ((name (sx-type-name t)) (vars (sx-type-params t)))
									(list 'define-type (if (null? vars) name (cons name vars))
										(cons 'or (map (λ (sh) (let ((h (list 'quote (car sh)))) (if (null? (cdr sh)) h (cons h (cdr sh))))) (sx-type-shapes t))))))
							(sx-program-types p))
						(map sx-fn-source (sx-program-fns p))))
				(append (sx-program-deps prog) (list prog))))
		(define (datums d) (if (eq? d 'dNil) '() (cons (cadr d) (datums (caddr d)))))
		(define (head-is? d s) (and (pair? d) (eq? (car d) 'dPair) (equal? (cadr d) (list 'dName (number->nat (name-number s))))))
		# the names of the functions, as numbers, in the order of the text
		(define (text-functions ds) (map (λ (d) (nat->number (cadr (cadr (cadr (caddr d)))))) (filter (λ (d) (head-is? d 'define-fn)) ds)))
		# the names of the constructors by their numbers from 0: those of input, output and `if`, then in the order of the text
		(define (text-constructors ds)
			(define (head sh) (let ((l (datums sh))) (if (eq? (car (car l)) 'dName) (nat->number (cadr (cadr l))) (head (car l)))))
			(fold (λ (acc sh) (let ((h (string->symbol (list->string (octets-of (head sh)))))) (if (memq h acc) acc (append acc (list h)))))
				'(Z B0 B1 Nil Cons ok True False)
				(append-map (λ (d) (cdr (datums (caddr (datums d))))) (filter (λ (d) (head-is? d 'define-type)) ds))))

		# -- Its program as terms, and that they are well formed

		(define (term d) (if (symbol? d) (list (sym "sx_" d)) (cons (sym "sx_" (car d)) (map term (cdr d)))))
		(define (num-term k) (cond ((= k 0) '(mz)) ((odd? k) (list 'Tb1 (num-term (quotient k 2)))) (else (list 'Tb0 (num-term (quotient k 2))))))
		(define shapes
			'((pAny SPat) (pNil SPat) (pVar SPat Nat) (pCon SPat Nat SPat) (pArg SPat SPat SPat) (eNil SExp) (eVar SExp Nat) (eLet SExp Nat SExp SExp)
				(eCon SExp Nat SExp) (eCall SExp Nat SExp) (eMatch SExp SExp Rows SExp) (eArg SExp SExp SExp) (row SRow SPat Nat)))
		# NUMBER proves the facts of a literal
		(define (formed number d)
			(define (all lemma ps) (fold (λ (acc p) `(ax_mp ,p ,acc)) lemma ps))
			(define (rows l) (if (symbol? l) 'sx_isList_Nil (all 'sx_isList_Cons (list `(ax_mp ,(go (cadr l)) sx_isSRow_el) (rows (caddr l))))))
			(define (go d)
				(let ((sh (assq (if (symbol? d) d (car d)) shapes)))
					(all (sym "sx_is" (cadr sh) "_" (car sh))
						(if (symbol? d) '()
							(mapn (λ (ty x) (case ty ((Nat) (closed-fst (number x))) ((Rows) (rows x)) (else (go x)))) (cddr sh) (cdr d))))))
			(go d))
		(define (numbers d)
			(if (symbol? d) '()
				(case (car d)
					((eVar pVar) (list (cadr d)))
					((eCon eCall pCon eLet) (cons (cadr d) (append-map numbers (cddr d))))
					((row) (cons (caddr d) (numbers (cadr d))))
					(else (append-map numbers (cdr d))))))
		(define (distinct l) (foldr (λ (x r) (if (member x r) r (cons x r))) '() l))

		(define (thm name binders stmt proof) (list 'local (list 'theorem name binders '() stmt) proof))
		(define (public item) (cons 'pub (cdr item)))
		(define (classes xs) (map (λ (x) (reg x 'class)) xs))
		(define (natv d) (list 'natv (term d)))

		# the symbols of a proof that start with P
		(define (uses p proof seen)
			(cond
				((pair? proof) (uses p (cdr proof) (uses p (car proof) seen)))
				((and (symbol? proof) (prefix? p (symbol->string proof)) (not (memq proof seen))) (cons proof seen))
				(else seen)))

		(define (digit? c) (and (<= 48 c) (<= c 57)))
		# (BINDERS HYPOTHESES)
		(define (env-thm-parts env name) (let ((t (env-thm env name))) (list (caddr t) (cadddr t))))

		(define (link-items env base ds source w0 table order fns number-of piece in-piece?)
			(define (nm . l) (apply sym (cons base l)))
			(define P (list (nm))) (define C (list (nm "_table"))) (define NAMES (nm "_names"))
			(define (number d) (nm "_n" (nat->number d)))
			(define (number-items l)
				(map (λ (d) (thm (number d) '() (list 'wa (list 'sx_isNat (term d)) (list 'wceq (natv d) (num-term (nat->number d)))) (num (nat->number d)))) l))
			(define (apart a b) (nm "_ne_" a "_" b))
			(define (digits->number s) (string->number (list->string s) 10))
			(define (apart-item s)
				(lets ((l (drop (string->list (symbol->string s)) (string-length (symbol->string (nm "_ne_"))))) (i (index-of 95 l))
						(a (digits->number (take l (- i 1)))) (b (digits->number (drop l i))) (da (number->nat a)) (db (number->nat b)))
					(thm s '() (list 'wn (list 'wceq (natv da) (natv db))) (list 'slk_apart (number da) (number db) (ne a b)))))

			# -- The program

			(define many (length source))
			(define (tail i) (if (= i many) '(sx_Nil) (if (= i 0) P (list (nm "_l" i)))))
			(define (tail-formed i) (if (= i many) 'sx_isList_Nil (if (= i 0) (nm "_formed") (nm "_wl" i))))
			(define (fun i) (list 'sx_fun (list (nm "_q" i)) (list (nm "_b" i))))
			(define program-items
				(append
					(append-map
						(λ (i)
							(lets ((f (list-ref source i)) (def (λ (t v) (list 'pub (list 'def (car t) '() '(class ()) '() v) #f))))
								(list (def (cadr (fun i)) (term (cadr f))) (def (caddr (fun i)) (term (caddr f)))
									(def (tail i) (list 'sx_Cons (fun i) (tail (+ i 1))))
									(thm (nm "_wq" i) '() (list 'sx_isSPat (cadr (fun i))) (formed number (cadr f)))
									(thm (nm "_wb" i) '() (list 'sx_isSExp (caddr (fun i))) (formed number (caddr f)))
									((if (= i 0) public self) (thm (tail-formed i) '() (list 'sx_isList '(sxt_SFun) (tail i))
										`(ax_mp ,(tail-formed (+ i 1))
											(ax_mp (ax_mp (ax_mp ,(nm "_wb" i) (ax_mp ,(nm "_wq" i) sx_isSFun_fun)) sx_isSFun_el) sx_isList_Cons)))))))
						(reverse (iota 0 1 many)))
					(map
						(λ (i)
							(thm (nm "_at" i) '() (list 'wcel (list 'pr (natv (number->nat i)) (list 'srd_fun (fun i))) (list 'srd_prog P))
								(let loop ((j (- i 1)) (k 0) (p `(slk_at0 ,(tail-formed i))))
									(if (< j 0) `(slk_atN ,(number (number->nat i)) ,p)
										(loop (- j 1) (+ k 1) `(slk_atS ,(tail-formed j) ,(num-set k) ,(suc k) ,p))))))
						(iota 0 1 many))))

			# -- The constructors: ((SYMBOL . NUMBER) ...)

			(define constructors (let ((names (text-constructors ds))) (mapn cons names (iota 0 1 (length names)))))
			(define (constructor d) (car (list-ref constructors (nat->number d))))
			(define (head s) (list (sym "sym_" (mm s))))
			(define (head-set s) `(ax_mp ,(sym "sym_" (mm s) "_nat") ws_natSet))
			(define (number-at s) (nm "_c_" (mm s)))
			(define (known-apart s t) ((cdr (assq 'ne w0)) (car (head s)) (car (head t))))
			(define (pair-name s t) (nm "_ne_" (mm s) "_" (mm t)))
			(define (heads-apart c d)
				(cond
					((known-apart (car c) (car d)) => (λ (p) p))
					((< (cdr c) (cdr d)) (pair-name (car c) (car d)))
					(else (list 'sxn_necom (pair-name (car d) (car c))))))
			(define constructor-items
				(append
					(append-map
						(λ (c)
							(append-map
								(λ (d)
									(if (and (< (cdr c) (cdr d)) (not (known-apart (car c) (car d))))
										(let ((it (car (sx-sym-ne-decls (list (list (car c) (car d)))))))
											(list (thm (pair-name (car c) (car d)) '() (list-ref (cadr it) 4) (caddr it))))
										'()))
								constructors))
						constructors)
					(list
						(list 'pub (list 'def (car C) '() '(class ()) '() (foldr (λ (c r) (list 'slk_name (head (car c)) (num-term (cdr c)) r)) '(slk_none) constructors)) #f)
						(public (thm NAMES '() (list 'slk_names C)
							(list 'slkOverNames (foldr (λ (c r) (list 'slk_overName (nat (cdr c)) (suc (cdr c)) r)) 'slk_overNone constructors)))))
					(map
						(λ (c)
							(let ((t-set `(ax_mp ,(nat (cdr c)) ws_natSet)) (hs (head-set (car c))))
								(thm (number-at (car c)) '() (list 'wceq (list 'sxb_ap C (head (car c))) (natv (number->nat (cdr c))))
									(list 'slk_nameNat (number (number->nat (cdr c)))
										(let loop ((l constructors))
											(if (eq? (car l) c) `(slkNameHere ,hs ,t-set) `(slk_nameTo ,hs ,t-set ,(heads-apart c (car l)) ,(loop (cdr l)))))))))
						constructors)))

			# -- Numerals in expressions, each once: NAME_kw<k>, its expression is well formed, and NAME_k<k>, it gives k

			(define (digit-of k) (cond ((= k 0) 0) ((odd? k) 2) (else 1)))
			(define (numeral-datum k)
				(list 'eCon (number->nat (digit-of k)) (if (= k 0) 'eNil (list 'eArg (numeral-datum (quotient k 2)) 'eNil))))
			# the number that E is the numeral of, or #f
			(define (numeral e)
				(and (pair? e) (eq? (car e) 'eCon)
					(let ((d (nat->number (cadr e))))
						(cond
							((= d 0) 0)
							((> d 2) #f)
							(else (let ((k (numeral (cadr (caddr e))))) (and k (or (= d 2) (> k 0)) (+ (* 2 k) (- d 1)))))))))
			(define (numeral-items k)
				(lets ((he (nm "_kw" k)) (half (quotient k 2)) (s (list-ref '(Z B0 B1) (digit-of k))) (e (term (numeral-datum k))))
					(list
						(thm he '() (list 'sx_isSExp e)
							`(ax_mp ,(if (= k 0) 'sx_isSExp_eNil `(ax_mp sx_isSExp_eNil (ax_mp ,(nm "_kw" half) sx_isSExp_eArg)))
								(ax_mp ,(closed-fst (number (number->nat (digit-of k)))) sx_isSExp_eCon)))
						(list 'local
							(list 'theorem (nm "_k" k) (list (reg 'G 'wff) (reg 'M 'class)) '((hg (xSet M)))
								(list 'wi 'G (list 'slk_gv C P e 'M (term (number->nat k)))))
							`(slk_gvCon ,NAMES ,he ,(head-set s) ,(number-at s) hg
								,(if (= k 0) '(slk_gvNil hg)
									`(slk_gvArg ,NAMES ,(part he 'slk_eConParts 2 2) hg (,(nm "_k" half) hg) (slk_gvNil hg))))))))
			# K and what it is made of
			(define (halves k) (if (= k 0) '(0) (cons k (halves (quotient k 2)))))

			# -- What the head of a value of a type says: NAME_d_K_S that it has the fields of S, NAME_f_K_S their types. K is the
			# name of a type's predicate without `sx_is`

			(define (fields n x) (foldr (λ (j r) (list 'ws_pr (list (sym "sx_arg" j) x) r)) '(mz) (iota1 n)))
			(define (fields-eq n p) (foldr (λ (j r) (list 'sylc 'ws_prEq (p j) r)) refl (iota1 n)))
			(define (arity-of s) (any (λ (i) (let ((sh (assq s (list-ref i 3)))) (and sh (length (cdr sh))))) (cdr (assq 'infos w0))))
			(define (head= x s) (list 'wceq (list 'sx_head x) (head s)))
			(define (case-of s ds)
				(find (λ (d) (if (nullary? d) (equal? (caddr d) (list (sym "sx_" (mm s)))) (equal? (caddr (cadr d)) (head s)))) ds))
			(define (nullary? d) (eq? (car d) 'wceq))
			(define (head-item info s)
				(lets ((key (cadr info)) (vars (param-names info)) (is (λ (x) (append (cons (car info) vars) (list x)))) (n (arity-of s))
						(inv ((cdr (assq 'inv w0)) (is 'X))) (mine (case-of s (cdr inv)))
						(cases (map
							(λ (d)
								(if (eq? d mine) 'anr
									(let ((t (if (nullary? d) '(mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode)) '(Lsyl anl anr)))
											(other (if (nullary? d) (sym "sym_" (list->string (drop (string->list (symbol->string (car (caddr d)))) 3))) (car (caddr (cadr d))))))
										`(sylc absurd (La1i ,((cdr (assq 'ne w0)) other (car (head s)))) (mEqTrd (opsSym ,t) (Lsyl anr anl))))))
							(cdr inv)))
						(types (nm "_f_" key "_" (mm s))) (whole (nm "_d_" key "_" (mm s)))
						(whole-is (list 'wi (is 'X) (list 'wi (head= 'X s) (list 'wceq 'X (list 'sx_node (head s) (fields n 'X)))))))
					(cons
						(thm types (classes (append vars '(X))) (list 'wi (is 'X) (list 'wi (head= 'X s) mine))
							(list 'exp (list 'Lmpd (list 'Lsyl (car inv) 'anl) (fold (λ (acc c) (list 'eord acc (list 'exp c))) (list 'exp (car cases)) (cdr cases)))))
						(if (= n 0) (list (thm whole (classes (append vars '(X))) whole-is types))
							(field-items info s n vars is whole whole-is)))))
			# that a value of the head S is one of its fields, by the induction of its type
			(define (field-items info s n vars is whole whole-is)
				(lets ((ind (env-thm-parts env (sym (car info) "Ind"))) (in (nm "_i_" (cadr info) "_" (mm s)))
						(field (λ (j) (list 'Lsyl (sym "sxx_arg" j "Eq") 'Lid)))
						(fits (list 'slk_cut 'y0 (head s) (fields n '(cv y0))))
						# all classes of the induction are this one, those of the lists of a type too, which nothing else would say
						(args (map (λ (b) (let ((x (cadr b))) (if (or (eq? (car b) 'bound) (eq? x 'X) (memq x vars)) x fits))) (car ind)))
						(case-proof
							(λ (h)
								(let loop ((f (cadr h)) (k 0))
									(if (eq? (car f) 'wi) (loop (caddr f) (+ k 1))
										(lets ((c (cadr f)) (other (car (find (λ (sh) (eq? (sym "sx_" (mm (car sh))) (car c))) (all-shapes))))
												(set (foldr (λ (_ r) `(ax_mp ws_setSet ,r)) (sym (car c) "_set") (cdr c)))
												(p (if (eq? other s)
														`(slk_cutIn ,set ,(fields-eq n (λ (j) (list 'mEqTrd (field j) (list 'La1i (sym "sx_arg" j "Node"))))))
														`(slk_cutNo ,set ,((cdr (assq 'ne w0)) (car (head other)) (car (head s))) ,(fields-eq n field)))))
											(fold (λ (p _) (list 'La1i p)) p (iota 0 1 k))))))))
					(list
						(thm in (append (classes vars) (list (reg 'X 'class) (list 'bound 'y0 'set '())))
							(list 'wi (is 'X) (list 'wcel 'X fits))
							`(! ,(sym (car info) "Ind") ,@args ,@(map case-proof (cadr ind))))
						(thm whole (classes (append vars '(X))) whole-is `(Lsyl (!! slk_cutAt y0 ,(fields-eq n field)) (!! ,in y0))))))
			(define (all-shapes) (append-map (λ (i) (list-ref i 3)) (cdr (assq 'infos w0))))
			(define (param-names info) (let ((ps (list-ref info 2))) (if (= (length ps) 1) '(T) (map (λ (k) (sym "T" k)) (iota1 (length ps))))))
			(define (head-items names)
				(append-map
					(λ (info)
						(append-map
							(λ (sh) (if (any (λ (l) (memq (nm "_" l "_" (cadr info) "_" (mm (car sh))) names)) '("d" "f")) (head-item info (car sh)) '()))
							(list-ref info 3)))
					(cdr (assq 'infos w0))))

			# -- Facts of a context

			(define (need x . l) (or x (apply error* l)))
			(define (hold ctx F pf) (list (cons (cons F pf) (car ctx)) (cadr ctx)))
			(define (typed w ctx t) (need (type-fact w ctx t) "no type for " t))
			(define (head-at w ctx t) (need (head-of w ctx t) "no head for " t))
			(define (symbol-at w ctx t) (let ((h (car (head-at w ctx t)))) (car (find (λ (c) (eq? h (car (head (car c))))) constructors))))
			(define (by-head l w ctx t s)
				(let ((f (typed w ctx t)))
					(list 'sylc (nm "_" l "_" (drop-is (car (car f))) "_" (mm s)) (cdr f) (cdr (head-at w ctx t)))))
			(define (drop-is s) (list->string (drop (string->list (symbol->string s)) 5)))
			# G -> slk_ok T, and G -> slk_oks of the fields of T, a value of S
			(define (fine w ctx t)
				(cond
					((ctx-fact ctx (list 'slk_ok t)) => (λ (p) p))
					((field-of t)
						=> (λ (j)
							(let ((u (cadr t)))
								(by-heads w ctx u (λ (ctx) (list 'Lsyl 'anl (nth-fine j (fine-fields w ctx u (symbol-at w ctx u)))))))))
					((and (pair? t) (eq? (car t) 'ws_if))
						(list 'slk_okIf (fine w (ctx-extend w ctx (cadr t) #t) (caddr t)) (fine w (ctx-extend w ctx (list 'wn (cadr t)) #t) (cadddr t))))
					(else (error* "not known to be of finite size: " t))))
			# K of a context where the head of T is known: of each that it can have
			(define (by-heads w ctx t k)
				(cond
					((head-of w ctx t) (k ctx))
					# a field has a type where the head of the whole is known
					((and (field-of t) (not (type-fact w ctx t)))
						(let ((u (cadr t)))
							(by-heads w ctx u
								(λ (ctx)
									(learn w (list 'pCon (number->nat (cdr (assq (symbol-at w ctx u) constructors))) 'pNil) u ctx
										(λ (ctx) (typed w ctx t) (by-heads w ctx t k)))))))
					(else
						(let loop ((shapes (list-ref (assq (car (car (typed w ctx t))) (cdr (assq 'infos w))) 3)) (ctx ctx))
							(cond
								# no case is split where none is left, as nothing would use its fact
								((contradiction w ctx) => (λ (p) p))
								((null? shapes) (nothing w ctx))
								(else
									(let ((F (head= t (car (car shapes)))))
										(if (eq? (car (eval-wff w ctx F)) 'f) (loop (cdr shapes) ctx)
											(either w ctx F (λ (ctx) (or (contradiction w ctx) (k ctx))) (λ (ctx) (loop (cdr shapes) ctx)))))))))))
			(define (field-of t) (and (pair? t) (index-of (car t)'(sx_arg1 sx_arg2 sx_arg3 sx_arg4 sx_arg5 sx_arg6 sx_arg7 sx_arg8))))
			(define (fine-fields w ctx t s) (list 'sylc 'slk_okArgs (by-head "d" w ctx t s) (fine w ctx t)))
			# the 1st of the list from J on, and the list behind it
			(define (nth-fine j p) (list 'Lsyl 'slk_oksPr (if (= j 1) p (list 'Lsyl 'anr (nth-fine (- j 1) p)))))
			# G -> T = the node of S with its fields, which are fine
			(define (whole w ctx t s) (list 'iand (by-head "d" w ctx t s) (fine-fields w ctx t s)))

			# -- Patterns. Q of the text in the checked form, without its variables' names

			(define (kids q) (if (symbol? q) '() (cons (cadr q) (kids (caddr q)))))
			(define (checked q)
				(case (if (symbol? q) q (car q)) ((pCon) (cons 'pcon (cons (constructor (cadr q)) (map checked (kids (caddr q)))))) (else '(pany))))
			(define (test q t) (pat-test (checked q) t))
			(define (variables q)
				(case (if (symbol? q) q (car q)) ((pVar) (list (nat->number (cadr q)))) ((pCon) (append-map variables (kids (caddr q)))) (else '())))
			(define (sub-terms t n) (map (λ (j) (list (sym "sx_arg" j) t)) (iota1 n)))
			# K of the context with the types of the fields where Q, which T fits, has constructors
			(define (learn w q t ctx k)
				(if (or (symbol? q) (not (eq? (car q) 'pCon))) (k ctx)
					(lets ((s (constructor (cadr q))) (qs (kids (caddr q))) (f (typed w ctx t)) (F (case-of s (cdr ((cdr (assq 'inv w)) (car f)))))
							(deeper (λ (ctx)
								(let loop ((qs qs) (ts (sub-terms t (length qs))) (ctx ctx))
									(if (null? qs) (k ctx) (learn w (car qs) (car ts) ctx (λ (ctx) (loop (cdr qs) (cdr ts) ctx))))))))
						(if (ctx-fact ctx F) (deeper ctx) (cut (by-head "f" w ctx t s) (deeper (ctx-extend w ctx F #f)))))))
			(define (pattern-parts hq) (closed-snd `(ax_mp ,hq slk_pConParts)))
			(define (env-set env) (foldr (λ (_ r) (list 'slk_envS r)) (num-set 0) env))
			# G -> PATH = T, a `ws_if` of paths by tests known in the context
			(define (same-path w ctx path t)
				(if (equal? path t) refl
					(let ((c (eval-wff w ctx (cadr t))))
						(case (car c)
							((t) `(mEqTrd ,(same-path w ctx path (caddr t)) (opsSym (Lsyl ws_ifT ,(cadr c)))))
							((f) `(mEqTrd ,(same-path w ctx path (cadddr t)) (opsSym (Lsyl ws_ifF ,(cadr c)))))
							(else (error* "a variable of an `or`: " t))))))
			# (values PROOF ENV), Q fits T; BINDS has the export's terms of the variables
			(define (fit w ctx q t hq env binds)
				(case (if (symbol? q) q (car q))
					((pAny) (values (list 'slk_fitAny (env-set env)) env))
					((pVar)
						(lets ((x (nat->number (cadr q))) (v (cdr (assv x binds))))
							(values
								(if (equal? v t) (list 'slk_fitVar hq (env-set env)) (list 'slk_fitVarAs hq (env-set env) (same-path w ctx t v)))
								(cons (cons x v) env))))
					(else
						(lets ((s (constructor (cadr q))) (ts (sub-terms t (length (kids (caddr q)))))
								(p after (fits w ctx (caddr q) ts (fine-fields w ctx t s) (pattern-parts hq) env binds)))
							(values (list 'slk_fitCon NAMES hq (head-set s) (number-at s) (env-set env) (env-set after) (whole w ctx t s) p) after)))))
			# a spine and a list of terms, which OKS proves fine
			(define (fits w ctx q ts oks hq env binds)
				(if (symbol? q) (values (list 'slk_fitNil (env-set env)) env)
					(lets ((one (list 'Lsyl 'slk_oksPr oks))
							(p mid (fit w ctx (cadr q) (car ts) (closed-fst `(ax_mp ,hq slk_pArgParts)) env binds))
							(r after (fits w ctx (caddr q) (cdr ts) (list 'Lsyl 'anr one) (closed-snd `(ax_mp ,hq slk_pArgParts)) mid binds)))
						(values (list 'slk_fitArg NAMES hq (env-set env) (env-set mid) (env-set after) (list 'Lsyl 'anl one) (list 'Lsyl 'anr one) p r) after))))
			(define (extend w ctx F) (ctx-extend w ctx F #t))
			(define (otherwise w ctx F) (ctx-extend w ctx (list 'wn F) #t))
			# anything, where the facts of the context exclude each other
			(define (nothing w ctx) (proved (solve w ctx (λ (cx) '(fail "the facts do not exclude each other"))) "a case that is not there"))
			# a proof that holds by F or without it
			(define (either w ctx F yes no) (list 'slk_either (yes (extend w ctx F)) (no (otherwise w ctx F))))
			(define (miss w ctx q t hq)
				(if (or (symbol? q) (eq? (car q) 'pVar)) (nothing w ctx)
					(lets ((s (constructor (cadr q))) (F (head= t s)) (e (eval-wff w ctx F))
							(no (λ (ctx) (list 'slk_noCon NAMES hq (head-set s) (number-at s) (fine w ctx t) (cadr (eval-wff w ctx (list 'wn F))))))
							(in (λ (ctx)
								(learn w (list 'pCon (cadr q) 'pNil) t ctx
									(λ (ctx)
										(list 'slk_noIn NAMES hq (head-set s) `(ax_mp (ax_mp ,(head-set s) (ax_mp ,NAMES ian)) slkNamesSet) (whole w ctx t s)
											(misses w ctx (caddr q) (sub-terms t (length (kids (caddr q)))) (λ (ctx) (fine-fields w ctx t s)) (pattern-parts hq))))))))
						(case (car e) ((t) (in ctx)) ((f) (no ctx)) (else (either w ctx F in no))))))
			# OKS makes the proof that the terms are fine in a context
			(define (misses w ctx q ts oks hq)
				(if (symbol? q) (nothing w ctx)
					(lets ((F (test (cadr q) (car ts))) (e (if (eq? F #t) '(t) (eval-wff w ctx F))) (one (λ (ctx) (list 'Lsyl 'slk_oksPr (oks ctx))))
							(at (λ (rule ctx p) (list rule NAMES hq (list 'Lsyl 'anl (one ctx)) (list 'Lsyl 'anr (one ctx)) p)))
							(here (λ (ctx) (at 'slk_noLeft ctx (miss w ctx (cadr q) (car ts) (closed-fst `(ax_mp ,hq slk_pArgParts))))))
							(on (λ (ctx) (at 'slk_noRight ctx (misses w ctx (caddr q) (cdr ts) (λ (ctx) (list 'Lsyl 'anr (one ctx))) (closed-snd `(ax_mp ,hq slk_pArgParts)))))))
						(case (car e) ((t) (on ctx)) ((f) (here ctx))
							(else (either w ctx F (λ (ctx) (learn w (cadr q) (car ts) ctx on)) here))))))

			# -- Expressions, in the world of a function with the HELPERS and NOTES of its export, PMAP the classes of its type
			# variables, SELF the proof of a call of itself or #f. K is the class of the value, #f where it is not known

			(define (call-lemma i) (nm "_r" i))
			# the calls through the graph of a recursive function are those of the function
			(define (direct f v)
				(cond
					((not (pair? v)) v)
					((and (eq? (car v) 'rec_app) (eq? (cadr v) 'R)) (cons (def-name f '()) (map (λ (x) (direct f x)) (unpack (caddr v) (length (value-params f))))))
					(else (cons (car v) (map (λ (x) (direct f x)) (cdr v))))))

			# the classes of the fields of a value of S in K
			(define (field-classes K s)
				(let ((i (and K (find (λ (i) (eq? (sym "sxt_" (cadr i)) (car K))) (cdr (assq 'infos w0))))))
					(if i
						(let ((sh (assq s (list-ref i 3))) (pmap (mapn cons (list-ref i 2) (cdr K))))
							(mapn (λ (ty kind) (if (pair? kind) (cons (sym "sxt_" (cadr kind)) (cdr K)) (type-class ty pmap))) (cdr sh) ((list-ref i 4) sh)))
						(map (λ (_) #f) (iota1 (arity-of s))))))
			# (values INFO SUB) of a call V, SUB the terms of the formals and the classes of the type variables
			(define (call-typing w ctx v K)
				(lets ((info (cdr (need (assq (car v) (cdr (assq 'tys w))) "no typing of " (car v)))) (vars (cadr info)) (hyps (cadddr info)) (formals (caddr info))
						(sub (infer-tvars w ctx hyps formals (cdr v) (or (and K (match-ty (list-ref info 4) K '() vars)) '()) vars)))
					(map (λ (T) (need (assq T sub) "a type variable of " v)) vars)
					(values info (append sub (mapn cons formals (cdr v))))))
			(define (argument-classes w info sub)
				(map
					(λ (x)
						(subst-term
							(any
								(λ (h) (if (eq? (car h) 'wcel) (and (eq? (cadr h) x) (caddr h)) (and (eq? (last h #f) x) ((cdr (assq 'class-of-pred w)) h))))
								(cadddr info))
							sub))
					(caddr info)))

			(define (walker w helpers notes pmap self)
				(define (unfold v)
					(let ((h (and (pair? v) (assq (car v) helpers)))) (if h (subst-term (caddr h) (mapn cons (cadr h) (cdr v))) v)))
				(define (noted c leaf?) (any (λ (n) (and (eq? (car n) c) (eq? leaf? (and (pair? (cdr n)) (pair? (cadr n)))) n)) notes))
				(define (put s t) (subst-term t s))
				(define (gv e c v K env ctx he s)
					(let ((n (noted c #t)) (k (numeral e)))
						(if k (list (nm "_k" k) (env-set env)) (if n (node e c (unfold v) K env ctx he (append (map (λ (p) (cons (car p) (put s (cdr p)))) (cdr n)) s)) (node e c v K env ctx he s)))))
				(define (node e c v K env ctx he s)
					(case (car e)
						((eVar)
							(let ((x (nat->number (cadr e))))
								(if (not (equal? v (cdr (need (assv x env) "no variable " c)))) (error* "the variable " c " is " (cdr (assv x env)) ", not " v))
								(list 'slk_gvVar he (env-set env) (fine w ctx v)
									(list 'La1i (let loop ((l env)) (if (= (car (car l)) x) 'slk_here (list 'slk_past (apart x (car (car l))) (loop (cdr l)))))))))
						((eLet)
							(let ((h (put s (cdr (noted c #f)))) (at (λ (j) (part he 'slk_eLetParts j 3))))
								(list 'slk_gvLetIn he (env-set env) (gv (caddr e) (list-ref c 3) (unfold h) (type-class (caddr c) pmap) env ctx (at 2) s)
									(gv (cadddr e) (list-ref c 4) v K (cons (cons (nat->number (cadr e)) h) env) (ctx-extend w ctx (list 'slk_ok h) #f) (at 3) s))))
						((eCon)
							(let ((s1 (cadr c)))
								(list 'slk_gvCon NAMES he (head-set s1) (number-at s1) (env-set env) (gvs (caddr e) (cddr c) (cdr v) (field-classes K s1) env ctx (part he 'slk_eConParts 2 2) s))))
						((eCall)
							(lets ((info sub (call-typing w ctx v K)))
								(list 'slk_gvCallTo he (env-set env)
									(gvs (caddr e) (cddr c) (cdr v) (argument-classes w info sub) env ctx (part he 'slk_eCallParts 2 2) s)
									(or (and self (self w ctx v)) (call w ctx (nat->number (cadr e)) info sub)))))
						((eMatch) (match-node e c v K env ctx he s))
						(else (error* "no expression: " e))))
				(define (gvs e cs vs Ks env ctx he s)
					(if (symbol? e) (list 'slk_gvNil (env-set env))
						(list 'slk_gvArg NAMES he (env-set env) (gv (cadr e) (car cs) (car vs) (car Ks) env ctx (part he 'slk_eArgParts 1 2) s)
							(gvs (caddr e) (cdr cs) (cdr vs) (cdr Ks) env ctx (part he 'slk_eArgParts 2 2) s))))
				# G -> the arguments are fine -> the run of a call of function I
				(define (call w ctx i info sub)
					(apply-hyps (call-lemma i) (map (λ (h) (let ((h (subst-term h sub))) (proved (solve w ctx (λ (cx) (prove-hyp w cx h))) (str h)))) (cadddr info))))

				(define (match-node e c v K env ctx he s)
					(lets ((at (λ (j) (part he 'slk_eMatchParts j 3))) (var? (eq? (car (cadr e)) 'eVar)) (if? (eq? (car c) 'if))
							(t (if if? (cadr (cadr v)) (put s (cdr (noted c #f)))))
							(T (if if? '(sxt_Bool) (type-class (caddr c) pmap)))
							(p (gv (cadr e) (cadr c) (if var? t (unfold t)) T env ctx (at 1) s))
							(arms (if if? (list (list '(pcon True) (caddr c)) (list '(pany) (cadddr c))) (cdddr c)))
							(rows (λ (ctx) (arm-rows (from-list (caddr e)) (at 2) arms 0 (bodies (cadddr e) (at 3)) v K t env ctx s)))
							(cases (λ (ctx)
								(if (type-fact w ctx t) (rows ctx)
									(cut (proved (solve w ctx (λ (cx) (tymem w cx t T))) (str "the type of " t)) (rows (ctx-extend w ctx (list 'wcel t T) #f)))))))
						(if var? (list 'slk_gvMatch he (env-set env) p (cases ctx))
							(list 'slk_gvMatchIn he (env-set env) p (cases (ctx-extend w ctx (list 'slk_ok t) #f))))))
				# J to (BODY HE NTH)
				(define (bodies b hb)
					(define (at j b hb)
						(if (= j 0) (list (cadr b) (part hb 'slk_eArgParts 1 2) (list 'slk_body0 hb))
							(lets ((r (at (- j 1) (caddr b) (part hb 'slk_eArgParts 2 2))) (n (λ (k) (closed-snd (number (number->nat k))))))
								(list (car r) (cadr r) (list 'slk_bodyS hb `(mEqTr (ax_mp ,(n (- j 1)) Tsuceq) (mEqTr ,(suc (- j 1)) (ax_mp ,(n j) Teqcom))) (caddr r))))))
					(λ (j) (at j b hb)))
				(define (arm-rows rows hr arms j body v K t env ctx s)
					(lets ((mine (filter (λ (r) (= (nat->number (caddr r)) j)) rows)) (p (car (car arms))) (last? (or (null? (cdr arms)) (eq? (pat-test p t) #t))))
						(cond
							((contradiction w ctx) => (λ (p) p))
							(last? (alternatives mine hr (car arms) (body j) v K t env ctx s))
							(else
								(list 'slk_selIf (alternatives mine hr (car arms) (body j) (caddr v) K t env (extend w ctx (cadr v)) s)
									(let ((ctx (otherwise w ctx (cadr v))))
										(let loop ((l mine) (hr hr))
											(if (null? l) (arm-rows (drop rows (length mine)) hr (cdr arms) (+ j 1) body (cadddr v) K t env ctx s)
												(past w ctx (car l) t hr env (λ (hr) (loop (cdr l) hr)))))))))))
				(define (past w ctx row t hr env k)
					(list 'slk_selMiss hr (env-set env) (miss w ctx (cadr row) t (row-pattern hr)) (k (closed-snd `(ax_mp ,hr slk_rowsParts)))))
				(define (row-pattern hr) (closed-fst `(ax_mp ,(closed-fst `(ax_mp ,hr slk_rowsParts)) slk_rowParts)))
				# the rows of 1 arm: one of them fits. Their body is proved once, where they agree on the environment
				(define (alternatives rows hr arm body v K t env ctx s)
					(lets ((binds (map (λ (b) (cons (name-number (car b)) (cdr b))) (pat-binds (car arm) t)))
							(after (λ (q) (append (reverse (map (λ (x) (assv x binds)) (variables q))) env)))
							(gives (λ (ctx env) (gv (car body) (cadr arm) v K env ctx (cadr body) s)))
							(env1 (after (cadr (car rows))))
							(env-term (λ (env) (foldr (λ (b r) (list 'yb_set r (natv (number->nat (car b))) (list 'slk_val C (cdr b)))) '(mz) env)))
							(F (list 'slk_gv C P (term (car body)) (env-term env1) v))
							(once? (and (pair? (cdr rows)) (all (λ (r) (equal? (map car (after (cadr r))) (map car env1))) rows)))
							(try (λ (ctx)
								(let loop ((l rows) (hr hr) (ctx ctx))
									(if (null? l) (nothing w ctx)
										(lets ((q (cadr (car l))) (T (test q t)) (e (if (eq? T #t) '(t) (eval-wff w ctx T)))
												(hit (λ (ctx)
													(learn w q t ctx
														(λ (ctx)
															(lets ((p env (fit w ctx q t (row-pattern hr) env binds)))
																(list 'slk_selHit hr (env-set env) (caddr body) p (or (ctx-fact ctx F) (gives ctx env))))))))
												(on (λ (ctx) (if (null? (cdr l)) (nothing w ctx) (past w ctx (car l) t hr env (λ (hr) (loop (cdr l) hr ctx)))))))
											(case (car e) ((t) (hit ctx)) ((f) (on ctx)) (else (either w ctx T hit on)))))))))
						(if once? (cut (gives ctx env1) (try (ctx-extend w ctx F #f))) (try ctx))))
				gv)

			# -- Functions

			(define (list-of xs) (foldr (λ (x r) (list 'ws_pr x r)) '(mz) xs))
			(define (run i xs v) (list 'slk_run C P (term (number->nat i)) (list-of xs) v))
			# facts H.. and that XS are fine, with each of the latter
			(define (start w hyps xs)
				(known-fine (ctx-of w (append hyps (list (list 'slk_oks (list-of xs))))) xs))
			(define (known-fine ctx xs)
				(let ((oks (ctx-fact ctx (list 'slk_oks (list-of xs)))))
					(fold (λ (ctx j) (hold ctx (list 'slk_ok (list-ref xs (- j 1))) (list 'Lsyl 'anl (nth-fine j oks)))) ctx (iota1 (length xs)))))
			# G -> the run of function I at XS, by its body, which GIVES proves in its environment
			(define (by-body w ctx i xs gives)
				(lets ((q (cadr (list-ref source i))) (oks (ctx-fact ctx (list 'slk_oks (list-of xs))))
						(p env (fits w ctx q xs oks (nm "_wq" i) '() (mapn cons (variables (list 'pCon 0 q)) xs))))
					(list 'slk_runFun (nm "_at" i) (env-set env) p (gives env))))
			(define (function-items c tys)
				(lets ((f (car c)) (i (number-of f)) (value helpers rec notes info tys (fn-exported (λ (m) (error* m)) env fns f (cdr c) tys))
						(w (cons (cons 'tys tys) (with-calls w0 tys (λ (w ctx E K) (call-goal tys w ctx E K)) (λ (w ctx E) (typeof-of tys w ctx E)))))
						(xs (caddr info)) (hyps (cadddr info)) (pmap (mapn cons (sx-fn-tvars f) (cadr info)))
						(direct-note (λ (t) (if (and (pair? t) (pair? (car t))) (map (λ (p) (cons (car p) (direct f (cdr p)))) t) (direct f t))))
						(walk (λ (self) (walker w helpers (map (λ (n) (cons (car n) (direct-note (cdr n)))) notes) pmap self)))
						(body-at (λ (xs ctx vars self v) ((walk self) (caddr (list-ref source i)) (sx-fn-body f) v (list-ref info 4) vars ctx (nm "_wb" i) (mapn cons (caddr info) xs))))
						(lemma (λ (prove)
							(thm (call-lemma i) (classes (append (cadr info) xs)) (implies hyps (list 'wi (list 'slk_oks (list-of xs)) (run i xs (cons (def-name f '()) xs))))
								(curry (+ 1 (length hyps)) (prove (start w hyps xs)))))))
					(values
						(cond
							((not (in-piece? f)) '())
							(rec (recursive-items f i value helpers info w lemma body-at))
							(else (list (lemma (λ (ctx) (by-body w ctx i xs (λ (vars) (body-at xs ctx vars #f value))))))))
						tys)))

			# ((GUARD . ARGUMENT) ...), the calls at x of a recursive function, from the value of its relation of calls, which has the
			# last one first
			(define (edge-sites rel)
				(let loop ((e (subst-term (caddr (cadddr rel)) (list (cons (list 'cv (caddr rel)) '(cv x))))) (l '()))
					(if (eq? (car e) 'rec_cs) (loop (cadddr e) (cons (cons (cadr e) (caddr e)) l)) l)))

			# A recursive function through its graph, on its N arguments packed, as (bootstrap sx export export) types it:
			# NAME_u<i>, its value by its body, and NAME_s<i>, a set X of which that is so with all that are less than it is one of
			# {Y | the parts of Y are of the types and fine -> the run at them}
			(define (recursive-items f i value helpers info w lemma body-at)
				(lets ((name (def-name f '())) (rname (sym name "__rc")) (graph (list (sym rname "_G"))) (xs (caddr info)) (n (length xs)) (hyps (cadddr info)) (cvars (cadr info))
						(no (λ (m) (error* m)))
						(table (fold (λ (t rule) (put t (car rule) (cdr rule))) table
							(append '((sx_sized sx_sizedEq c) (slk_run slk_runC - - - c c) (slk_oks slkOksC c))
								(map (λ (h) (cons (car h) (cons (sym (car h) "Eq") (map (λ (_) 'c) (cadr h))))) helpers))))
						(step (list-ref (env-term env (sym rname "_step")) 5)) (measured (cadr step))
						(at (λ (Y) (map (λ (j) (proj j n Y)) (iota1 n))))
						(put* (λ (e ts) (subst-term e (mapn cons xs ts))))
						(leaves (λ (ts) (map (λ (j) (cons (proj j n (pack ts)) (proj-pr j ts))) (iota1 n))))
						(conv (λ (ts e kind) (if (= n 1) (if (eq? kind 'w) 'biidd refl) (cong-walk no table (leaves ts) e kind 0))))
						(ty (λ (ts) (conj (append (map (λ (h) (put* h ts)) hyps) (list (list 'slk_oks (list-of ts)))))))
						(goal (λ (ts) (run i ts (cons name ts))))
						(Q (λ (Y) (list 'wi (ty (at Y)) (goal (at Y))))) (class-of (list 'cab 'y (Q '(cv y))))
						(cong (λ (pf) (cong-walk no table (list (cons '(cv y) pf)) (Q '(cv y)) 'w 0)))
						(unfolded (direct f value))
						(set-of (λ (ctx t) (list 'Lsyl 'anl (fine w ctx t))))
						(pack-set (λ (ctx ts) (let loop ((ss (map (λ (t) (set-of ctx t)) ts))) (if (null? (cdr ss)) (car ss) (list 'sylc 'ws_prSet (car ss) (loop (cdr ss)))))))
						# the run at TS, from the facts that make them one of the class, and P that then their pack is one
						(at-pack (λ (ctx ts p)
							(let* ((facts (append (map (λ (h) (let ((h (put* h ts))) (proved (solve w ctx (λ (cx) (prove-hyp w cx h))) (str h)))) hyps)
											(list (ctx-fact ctx (list 'slk_oks (list-of ts))))))
									(typed (fold (λ (acc p) (list 'iand acc p)) (car facts) (cdr facts))))
								`(mpbid ,(conv ts (goal (at (pack ts))) 'w) (Lmpd (mpbird ,(conv ts (ty (at (pack ts))) 'w) ,typed) ,p)))))
						(L (list (sym rname "_L"))) (IH (list 'wal 'z (list 'wi (list 'iterEdge 'z 'x L) (list 'welc 'z class-of))))
						(sites (edge-sites (list-ref (env-term env (car L)) 5))) (ns (length sites))
						(guard (λ (ctx s) (let ((e (eval-wff w ctx (car s)))) (and (eq? (car e) 't) (cadr e)))))
						(self (λ (w ctx v)
							(and (eq? (car v) name)
								(lets ((ts (cdr v)) (ctx (known-fine (ctx-extend w ctx (list 'slk_oks (list-of ts)) #f) ts)) (t (pack ts))
										(k (let loop ((ss sites) (k 1)) (cond ((null? ss) (error* "no call site of " v)) ((and (equal? (cdr (car ss)) t) (guard ctx (car ss))) k) (else (loop (cdr ss) (+ k 1))))))
										(sel (let loop ((j ns) (p (list 'sylc 'rec_csI1 (list 'Lsyl (guard ctx (list-ref sites (- k 1))) 'anl) 'anr))) (if (<= j k) p (loop (- j 1) (list 'Lsyl 'rec_csI2 p)))))
										(less (list 'exp (list 'Lsyl (list 'bi2i (list '! (sym rname "_Lat") 'w 'x)) sel))))
									(list 'exp (at-pack ctx ts (list 'Lsyl (list '!! 'sx_abE 'y 'v (cong 'Lid)) (list '!! 'sxx_ihAt 'z 'w (ctx-fact ctx IH) less (pack-set ctx ts)))))))))
						(x* (at '(cv x)))
						(less-cases (list 'Lsyl (fold (λ (p k) (list 'rec_csE (list '! (sym rname "_dec" k) 'x 'z) p)) 'rec_mzE (iota1 ns)) (list 'bi1i (list '! (sym rname "_Lat") 'z 'x)))))
					(list
						(thm (nm "_u" i) (classes xs) (implies (append (map (λ (x) (list 'ws_isSet x)) xs) (list (subst-term measured (list (cons 'X (pack xs)))))) (list 'wceq (cons name xs) unfolded))
							(curry (+ n 1)
								(list 'mEqTrd (apply-hyps (sym name "_eq") (map (λ (j) (acc (+ n 1) j)) (iota1 n)))
									(list 'mEqTrd (list 'Lsyl 'ws_ifT 'anr) (conv xs (subst-term (caddr step) (list (cons 'X (pack xs)) (cons 'R graph))) 'c)))))
						(thm (nm "_s" i) (append (classes cvars) (list (list 'bound 'x 'set '()) (list 'bound 'y 'set '()))) (list 'welc 'x class-of)
							(lets ((ctx (known-fine (ctx-of w (list IH (ty x*))) x*))
									(sized (cadr (eval-wff w ctx (subst-term measured '((X . (cv x))))))) (m (if (= n 1) sized (list 'mpbird (conv x* (subst-term measured (list (cons 'X (pack x*)))) 'w) sized))))
								(list '!! 'rec_ind 'x 'z less-cases (list '! (sym rname "_hM") 'x 'z)
									(list 'Lsyl (list 'bi2i (list '!! 'mBeta 'y (cong '(bi2i mSetEq))))
										(list 'exp
											(by-body w ctx i x*
												(λ (vars) (list 'slk_gvAs (apply-hyps (nm "_u" i) (append (map (λ (x) (set-of ctx x)) x*) (list m))) (body-at x* ctx vars self (put* unfolded x*))))))))))
						(lemma (λ (ctx)
							(at-pack ctx xs
								(list 'Lsyl (list '!! 'eex 'a (list 'Lsyl (list '!! 'sx_abE 'y 'v (cong 'Lid)) (list 'mpbid 'sxx_elEq (list 'La1i (list 'sx_elOf (append (cons '! (cons (nm "_s" i) cvars)) '(a y)))))))
									(pack-set ctx xs))))))))

			(define (main-items tys)
				(lets ((i (nat->number (cadr (caddr (car source))))) (f (find (λ (f) (eqv? (number-of f) i)) fns)) (info (cdr (assq (def-name f '()) tys)))
						(w (cons (cons 'tys tys) w0)) (hyp (car (cadddr info))) (at (λ (x) (subst-term hyp (list (cons 'X1 x))))) (main (λ (x) (list (def-name f '()) x)))
						(given (λ (x v) (list 'sxm_gives (list 'srd_prog P) (list 'slk_val C x) v)))
						(ctx (ctx-of w0 (list (at '(cv x))))))
					(list
						(thm (call-lemma 0) (classes '(X1)) (list 'wi hyp (list 'wi (list 'slk_oks (list-of '(X1))) (run 0 '(X1) (main 'X1))))
							(let ((ctx (start w (list hyp) '(X1))))
								(list 'exp (by-body w ctx 0 '(X1)
									(λ (vars) ((walker w '() '() '() #f) (caddr (car source)) '(call main (var x)) (main 'X1) (list-ref info 4) vars ctx (nm "_wb" 0) '()))))))
						(public (thm (nm "_gives") (list (reg 'x 'set) (reg 'v 'set))
							(list 'wi (at '(cv x)) (list 'wb (given '(cv x) '(cv v)) (list 'wceq '(cv v) (list 'slk_val C (main '(cv x))))))
							(let ((ok (list 'iand '(La1i ws_setSet) (need ((cdr (assq 'sized w0)) w0 ctx '(cv x)) "the input has no finite size"))))
								(list 'slk_givesIs (tail-formed 0)
									(list 'slk_gives NAMES ok (list 'Lmpd (list 'sylc 'slk_oksCons ok '(La1i slk_oksNil)) (call-lemma 0))))))))))

			(lets ((reached (filter (λ (c) (number-of (car c))) order))
					(functions tys
						(let loop ((cs reached) (out '()) (tys '()))
							(if (null? cs) (values out tys) (lets ((its tys (function-items (car cs) tys))) (loop (cdr cs) (append out its) tys)))))
					(walks (append functions (if (memq piece '(#f base main)) (main-items tys) '())))
					(proofs (map caddr walks)) (names (uses (symbol->string (nm "_")) proofs '()))
					# the NAMES that are P and a digit and more
					(numbered (λ (p)
						(let ((p (symbol->string (nm p)))) (filter (λ (s) (and (prefix? p (symbol->string s)) (digit? (string-ref (symbol->string s) (string-length p))))) names))))
					(number-behind (λ (p s) (digits->number (drop (string->list (symbol->string s)) (string-length (symbol->string (nm p)))))))
					(numerals (sort < (distinct (append-map (λ (s) (halves (number-behind "_k" s))) (numbered "_k")))))
					(literals (distinct (append (map (λ (c) (number->nat (cdr c))) constructors) (map number->nat (iota 0 1 many)) (append-map (λ (f) (append (numbers (cadr f)) (numbers (caddr f)))) source)))))
				(append (if (memq piece '(#f base)) (append (number-items literals) program-items constructor-items) '())
					# those that no piece before this one has made
					(remove (λ (item) (env-thm env (cadr (cadr item)))) (append (append-map numeral-items numerals) (map apart-item (numbered "_ne_")) (head-items names)))
					# 'base has walked them for the names alone
					(if (eq? piece 'base) '() walks))))

		(define (sx-link name prog . opts)
			(λ (env param)
				(call/cc (λ (no)
					(lets ((opt (λ (i default) (if (> (length opts) i) (list-ref opts i) default)))
							(fns order w0 table (sx-exported no env prog (opt 0 "") (opt 1 '())))
							(d (datum (program-forms (opt 2 prog)))) (ds (datums d))
							(source (from-list (cadr (ex-program d)))) (piece (opt 3 #f)) (names (text-functions ds))
							(own (append (append-map sx-program-fns (sx-program-deps prog)) (sx-program-fns prog)))
							# an exported function as PROG has it
							(mine (λ (f) (list-ref own (- (index-of f fns) 1)))))
						(link-items env name ds source w0 table order fns
							# its number, that of its name in the text
							(λ (f) (index-of (name-number (sx-fn-name (mine f))) names))
							piece (λ (f) (or (memq piece '(#f base)) (and (pair? piece) (memq (mine f) (sx-program-fns piece)))))))))))))
