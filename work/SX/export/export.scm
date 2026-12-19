# Export of a checked SX program (SX lisp sx) to MM0 declarations (ELABORATOR.md E6.1, SX-pilot.md):
#   (generate F (sx-export PROGRAM))   adds the program's declarations to unit F
#   (sx-export-items ENV PROGRAM)      ((VIS DECL PROOF) ...) to add after ENV, or a message
# A name already in ENV is taken when its declaration is the one made here, up to the names of
# variables, else the export fails: programs share symbols and types through the units they import.
# A dep's types and functions must be in ENV. Names (S a head, T a type, f a function, all mangled):
#   sym_S sx_S sym_S_nat sx_S_set sx_S_eq sym_S_ne_S'   (SX enc gen), heads of 1 type pairwise
#   sxr_T (T..)  sx_isT (T.. X)  sxt_T (T..)            rule, predicate, class of values
#   sxr_TAt (local)  sx_isT_S                           the rule at i y, an intro lemma per head
#   f (X1 .. Xn)  f_x  f_K                              a def, a let's value, the K-th match scrutinee
#   f__g                                                f with its function parameter at g
(define-library (SX export export)
	(import (owl toplevel)
		(mm0 env)
		(only (SX lisp sx) sx-mangle sx-program-deps sx-program-types sx-program-fns sx-program-instances
			sx-type-name sx-type-params sx-type-shapes sx-fn-name sx-fn-params sx-fn-fn-params sx-fn-body sx-reserved-prefixes)
		(only (SX enc gen) sx-symbol-decls sx-sym-ne-decls)
		(only (SX rec gen) rec-fn rec-cong-table rec-cong-add)
		(only (core mm1) with-dummies)
		(SX export util)
		(SX export prove))
	(export sx-export sx-export-items)
	(begin

		# --Equality up to the names of variables

		(define (alpha-expr? a b ren)
			(cond
				((symbol? a) (and (symbol? b) (eq? (cond ((assq a ren) => cdr) (else a)) b)))
				((and (pair? a) (pair? b) (eq? (car a) (car b)) (= (length a) (length b)))
					(all (λ (x) x) (mapn (λ (x y) (alpha-expr? x y ren)) (cdr a) (cdr b))))
				(else #f)))

		(define (alpha-binders as bs)
			(and (= (length as) (length bs))
				(let loop ((as as) (bs bs) (ren '()))
					(cond
						((null? as) ren)
						((and (eq? (car (car as)) (car (car bs))) (eq? (caddr (car as)) (caddr (car bs)))
								(equal? (map (λ (x) (cond ((assq x ren) => cdr) (else x))) (cadddr (car as))) (cadddr (car bs))))
							(loop (cdr as) (cdr bs) (cons (cons (cadr (car as)) (cadr (car bs))) ren)))
						(else #f)))))

		(define (alpha-decl? a b)
			(and (eq? (car a) (car b))
				(case (car a)
					((def)
						(let* ((ren (alpha-binders (caddr a) (caddr b)))
								(da (list-ref a 4)) (db (list-ref b 4))
								(ren (and ren (= (length da) (length db)) (all (λ (x) x) (mapn (λ (x y) (eq? (cadr x) (cadr y))) da db))
									(append (mapn (λ (x y) (cons (car x) (car y))) da db) ren))))
							(and ren (equal? (cadddr a) (cadddr b))
								(if (list-ref a 5) (and (list-ref b 5) (alpha-expr? (list-ref a 5) (list-ref b 5) ren)) (not (list-ref b 5))))))
					(else
						(let ((ren (alpha-binders (caddr a) (caddr b))))
							(and ren (= (length (cadddr a)) (length (cadddr b)))
								(all (λ (x) x) (mapn (λ (x y) (alpha-expr? (cadr x) (cadr y) ren)) (cadddr a) (cadddr b)))
								(alpha-expr? (list-ref a 4) (list-ref b 4) ren)))))))

		(define (env-decl env kind name) (if (eq? kind 'def) (env-term env name) (env-thm env name)))

		# items not in env yet; one there must be the same
		(define (fresh-items no env items)
			(let loop ((items items) (seen '()) (out '()))
				(if (null? items)
					(reverse out)
					(lets ((d (cadr (car items))) (name (cadr d)) (old (env-decl env (car d) name)))
						(cond
							((memq name seen) (fail no "generated twice: " name))
							((or (env-term env name) (env-thm env name))
								(if (and old (alpha-decl? d old))
									(loop (cdr items) (cons name seen) out)
									(fail no name " exists with another declaration")))
							(else (loop (cdr items) (cons name seen) (cons (car items) out))))))))

		# --Names

		(define mm0-words
			'(axiom coercion def delimiter free infixl infixr input max notation output prec prefix provable pure sort strict term theorem
				pub abstract local a b c d e f g h i p q x y T X))

		# names of binders the export uses, which no def may have
		(define (binder-like? s)
			(let ((cs (string->list (symbol->string s))))
				(and (memq (car cs) '(84 88)) (pair? (cdr cs)) (all (λ (c) (and (<= 48 c) (<= c 57))) (cdr cs)))))

		(define (check-name no what s)
			(let ((m (mm s)))
				(if (or (memq m mm0-words) (binder-like? m)) (fail no what " " s " has the MM0 name of a keyword or of a variable"))
				(if (any (λ (p) (prefix? p (symbol->string m))) sx-reserved-prefixes) (fail no what " " s " has a reserved prefix, with its program's"))
				m))

		# --Types: TYPES ((NAME PARAMS SHAPES) ...), deps' and own

		(define letters '(a b c d e f g h))
		(define max-arity 8)

		(define (param-vars params)
			(if (= (length params) 1) '(T) (map (λ (k) (sym "T" k)) (iota1 (length params)))))

		(define (type-class ty pmap)
			(cond
				((symbol? ty) (cond ((assq ty pmap) => cdr) (else (list (sym "sxt_" (mm ty))))))
				(else (cons (sym "sxt_" (mm (car ty))) (map (λ (t) (type-class t pmap)) (cdr ty))))))

		# the statement that X has type ty
		(define (type-pred ty x pmap)
			(cond
				((and (symbol? ty) (assq ty pmap)) (list 'wcel x (cdr (assq ty pmap))))
				((symbol? ty) (list (sym "sx_is" (mm ty)) x))
				(else (append (list (sym "sx_is" (mm (car ty)))) (map (λ (t) (type-class t pmap)) (cdr ty)) (list x)))))

		(define (type-names ty) (if (symbol? ty) (list ty) (cons (car ty) (append-map type-names (cdr ty)))))

		(define (subst-type ty sub)
			(cond ((symbol? ty) (cond ((assq ty sub) => cdr) (else ty))) (else (cons (car ty) (map (λ (t) (subst-type t sub)) (cdr ty))))))

		(define (constant? sh) (null? (cdr sh)))

		# the shapes in the order of the rule's disjuncts: constants first
		(define (rule-order shapes) (append (filter constant? shapes) (remove constant? shapes)))

		(define (canonical-b0? key sh) (and (eq? key 'Nat) (eq? (car sh) 'B0)))

		# --Recursive groups. The own types reachable from each other are 1 group, with 1 rule; a type of
		# the group nested in another type, as Ty in (IrList Ty), makes that instance a member too. A
		# MEMBER is (KEY TYPE SHAPES KINDS), KEY its name in MM0 names, TYPE its type at the group's
		# parameters, KINDS per shape per arg (rec KEY) | param | other. A group of more than 1 member
		# tells its members apart by their heads: sx_isK X is sx_ind R X /\ (sx_head X = sym_S \/ ..)

		(define (type-key ty) (if (symbol? ty) (mm ty) (apply sym (cons (type-key (car ty)) (append-map (λ (t) (list "__" (type-key t))) (cdr ty))))))

		# the own types in groups, callees first: ((NAME ...) ...)
		(define (type-groups mine)
			(lets ((names (map sx-type-name mine))
					(refs (λ (n) (filter (λ (m) (memq m (append-map (λ (sh) (append-map type-names (cdr sh))) (sx-type-shapes (find (λ (t) (eq? (sx-type-name t) n)) mine))))) names)))
					(reach (λ (n) (let loop ((todo (refs n)) (seen '())) (cond ((null? todo) seen) ((memq (car todo) seen) (loop (cdr todo) seen)) (else (loop (append (cdr todo) (refs (car todo))) (cons (car todo) seen)))))))
					(group-of (λ (n) (filter (λ (m) (or (eq? m n) (and (memq m (reach n)) (memq n (reach m))))) names)))
					(groups (fold (λ (acc n) (if (find (λ (g) (memq n g)) acc) acc (append acc (list (group-of n))))) '() names)))
				(let loop ((todo groups) (done '()))
					(if (null? todo)
						(reverse done)
						(let ((ready (find (λ (g) (all (λ (n) (all (λ (m) (or (memq m g) (find (λ (d) (memq m d)) done))) (refs n))) g)) todo)))
							(loop (remove (λ (g) (eq? g ready)) todo) (cons ready done)))))))

		# the members of a group of own types, tdecls ((NAME PARAMS SHAPES) ...) all the types
		(define (group-members no names tdecls)
			(lets ((decl (λ (n) (assq n tdecls)))
					(params (cadr (decl (car names)))))
				(for-each (λ (n) (if (not (equal? (cadr (decl n)) params)) (fail no "types " (car names) " and " n " of 1 recursive group with other parameters"))) names)
				(define selves (map (λ (n) (if (null? params) n (cons n params))) names))
				# an own type's key is its name, an instance's its type
				(define (key-of t) (if (member t selves) (mm (if (symbol? t) t (car t))) (type-key t)))
				(let loop ((todo selves) (members '()))
					(if (null? todo)
						(reverse members)
						(lets ((ty (car todo))
								(d (decl (if (symbol? ty) ty (car ty))))
								(shapes (map (λ (sh) (cons (car sh) (map (λ (t) (subst-type t (mapn cons (cadr d) (if (symbol? ty) '() (cdr ty))))) (cdr sh)))) (caddr d)))
								(known (append (map cadr members) todo))
								(kind (λ (t)
									(cond
										((member t known) (list 'rec (key-of t)))
										((find (λ (n) (memq n (type-names t))) names)
											(if (or (symbol? t) (memq (car t) names))
												(fail no "type " (car names) ": recursion at other parameters, " t)
												(list 'rec (key-of t))))
										((memq t params) 'param)
										(else 'other))))
								(kinds (map (λ (sh) (map kind (cdr sh))) shapes))
								(new (fold (λ (acc sh) (fold (λ (acc t) (if (or (member t known) (member t acc) (not (find (λ (n) (memq n (type-names t))) names))) acc (append acc (list t)))) acc (cdr sh))) '() shapes)))
							(loop (append (cdr todo) new) (cons (list (key-of ty) ty shapes kinds) members)))))))

		(define (heads-pred key members x)
			(disj (map (λ (sh) (list 'wceq (list 'sx_head x) (list (sym "sym_" (mm (car sh)))))) (caddr (assq key members)))))

		# a shape's disjunct over the dummies i y a ..
		(define (disjunct key sh kinds pmap members tagged)
			(let* ((as (take letters (length (cdr sh))))
					(conds (apply append (mapn (λ (a ty k)
								(cond
									((pair? k) (cons (list 'wel a 'i) (if tagged (list (heads-pred (cadr k) members (list 'cv a))) '())))
									((eq? k 'param) (list (list 'welc a (cdr (assq ty pmap)))))
									(else (list (type-pred ty (list 'cv a) pmap)))))
							as (cdr sh) kinds)))
					(conds (if (canonical-b0? key sh) (append conds (list '(wn (wceq (cv a) (sx_Z))))) conds))
					(eq (list 'wceq '(cv y) (cons (sym "sx_" (mm (car sh))) (map (λ (a) (list 'cv a)) as)))))
				(foldr (λ (a body) (list 'wex a body)) (foldr (λ (c body) (list 'wa c body)) eq conds) as)))

		# G -> (φ(p, q) <-> φ(i, y)) for G = p =s i /\ q =s y, or #f where φ has no i or y
		(define (congruence f)
			(case (car f)
				((or wa)
					(let ((l (congruence (cadr f))) (r (congruence (caddr f))))
						(cond
							((and l r) (list (if (eq? (car f) 'or) 'oreqd 'aneqd) l r))
							(l (if (eq? (car f) 'or) (list 'oreqd l '(La1i biid)) (list 'aneq1d l)))
							(r (if (eq? (car f) 'or) (list 'oreqd '(La1i biid) r) (list 'aneq2d r)))
							(else #f))))
				((wex) (let ((b (congruence (caddr f)))) (and b (list '!! 'exeqd (cadr f) b))))
				((wceq) (and (equal? (cadr f) '(cv y)) '(Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)))
				((wel) (and (eq? (caddr f) 'i) '(Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl)))
				(else #f)))

		# the intro lemma of shape sh: statement and proof
		(define (intro key pvars pmap sh kinds order members tagged gkey)
			(lets ((k (length (cdr sh))) (xs (map (λ (j) (sym "X" j)) (iota1 k)))
					(pred (λ (mkey x) (append (list (sym "sx_is" mkey)) pvars (list x))))
					(kind-of (λ (j) (let ((kd (list-ref kinds (- j 1)))) (if (pair? kd) 'rec kd))))
					(hyps (apply append
							(mapn
								(λ (x ty kd)
									(cons (if (pair? kd) (pred (cadr kd) x) (type-pred ty x pmap))
										(if (and (canonical-b0? key sh) (eq? x 'X1)) (list '(wn (wceq X1 (sx_Z)))) '())))
								xs (cdr sh) kinds)))
					(m (length hyps))
					(con (cons (sym "sx_" (mm (car sh))) xs))
					(stmt (implies hyps (pred key con)))
					# index of arg j's hypothesis
					(hyp-of (λ (j) (+ j (if (and (canonical-b0? key sh) (> j 1)) 1 0))))
					(g-hyp (λ (j) (acc m (hyp-of j))))
					# sx_ind R Xj of a rec arg's hypothesis
					(ind-of (λ (pf) (if tagged (list 'Lsyl 'anl pf) pf)))
					(recs (filter (λ (j) (eq? (kind-of j) 'rec)) (iota1 k)))
					(others (remove (λ (j) (memq j recs)) (iota1 k)))
					(r (length recs))
					(ap (λ (j) (list-ref letters (- j 1))))
					# the step's context: G, a = X per rec arg, y = Y, a es. i per rec arg, then 1 fact per other arg
					(n0 (+ 2 (* 2 r)))
					(n (+ n0 (length others)))
					(in-ctx (λ (i pf) (list 'Lsyl pf (acc n i))))
					(of-g (λ (pf) (in-ctx 1 pf)))
					(rec-pos (λ (j) (index-of j recs)))
					(other-pos (λ (j) (+ n0 (index-of j others))))
					(eq-of (λ (j)
						(case (kind-of j)
							((rec) (acc n (+ 1 (rec-pos j))))
							((param) (in-ctx (other-pos j) 'anl))
							(else (acc n (other-pos j))))))
					# Ctx -> (heads(a) <-> heads(Xj)) of member mkey
					(heads-cong (λ (j mkey)
						(let ((atom (list 'Lsyl 'Teqeq1 (list 'Lsyl 'sx_headEq (eq-of j)))))
							(fold (λ (pf _) (list 'oreqd pf atom)) atom (cdr (caddr (assq mkey members)))))))
					(conds-of (λ (j)
						(case (kind-of j)
							((rec)
								(cons (acc n (+ r 2 (rec-pos j)))
									(if tagged
										(list (list 'mpbird (heads-cong j (cadr (list-ref kinds (- j 1)))) (list 'Lsyl 'anr (of-g (g-hyp j)))))
										'())))
							((param) (list (in-ctx (other-pos j) 'anr)))
							(else (list (list 'mpbird (list 'Lsyl 'sx_indCong (eq-of j)) (of-g (g-hyp j))))))))
					(heq (apply-hyps (sym "sx_" (mm (car sh)) "_eq") (map (λ (j) (list 'Lsyl 'Teqcom (eq-of j))) (iota1 k))))
					(yeq (acc n (+ r 2)))
					(eqpf (if (= k 0) yeq (list 'mEqTrd yeq heq)))
					(conds (append (append-map conds-of (iota1 k))
							(if (canonical-b0? key sh) (list (list 'mtbird (list 'Lsyl 'Teqeq1 (eq-of 1)) (of-g (acc m 2)))) '())))
					(body (foldr (λ (c rest) (list 'iand c rest)) eqpf conds))
					# a rec arg's witness is free in the context; an other arg's comes from its hypothesis
					(witnessed
						(foldr
							(λ (j pf)
								(if (memq j recs)
									(list 'Lsyl (list '!! 'iex (ap j)) pf)
									(let ((h (list 'Lsyl (g-hyp j) (acc (- (other-pos j) 1) 1))))
										(list 'Lmpd
											(if (eq? (kind-of j) 'param)
												(list 'Lsyl (list 'bi1i (list '!! 'df_clel (ap j))) h)
												(list 'Lsyl 'sx_indSet h))
											(list '!! 'eximd (ap j) (list 'exp pf))))))
							body (iota1 k)))
					(at (cons '!! (cons (sym "sxr_" gkey "At") (take letters (apply max (cons 0 (map (λ (s) (length (cddr s))) order)))))))
					(edge (list 'Lsyl (list 'bi2i at) (inject (index-of (cons key sh) order) (length order) witnessed)))
					(step (case r
							((0) (list 'exp (list '!! 'iald 'i edge)))
							((1) (list 'exp (list 'exp (list '!! 'iald 'i (list 'exp edge)))))
							(else (list 'exp (list 'exp (list 'exp (list '!! 'iald 'i (list 'exp (list 'exp edge)))))))))
					(set-y (apply-hyps (sym "sx_" (mm (car sh)) "_set")
							(map (λ (j)
									(case (kind-of j)
										((param) (list 'Lsyl 'sxx_elSet (g-hyp j)))
										((rec) (list 'Lsyl 'sx_indSet (ind-of (g-hyp j))))
										(else (list 'Lsyl 'sx_indSet (g-hyp j)))))
								(iota1 k))))
					(typ (λ (j) (ind-of (g-hyp j))))
					(ind (case r
							((0) (list 'Lmpd set-y (list '!! 'sx_indI0c 'y step)))
							((1) (list 'Lmpd set-y (list 'Lmpd (typ (car recs)) (list '!! 'sx_indI1c (ap (car recs)) 'y step))))
							(else (list 'Lmpd set-y (list 'Lmpd (typ (cadr recs)) (list 'Lmpd (typ (car recs))
								(list '!! 'sx_indI2c (ap (car recs)) (ap (cadr recs)) 'y step)))))))
					(shapes (caddr (assq key members)))
					(main (if tagged (list 'iand ind (inject (index-of sh shapes) (length shapes) '(La1i sx_headNode))) ind)))
				(list 'pub
					(list 'theorem (sym "sx_is" key "_" (mm (car sh))) (append (map (λ (v) (reg v 'class)) pvars) (map (λ (x) (reg x 'class)) xs)) '() stmt)
					(if (= m 0) (list 'ax_mp (sym "sx_" (mm (car sh)) "_set") main) (curry m main)))))

		# induction over the values of a 1-member type, cases in rule order: sxt_KPAt (local) and sx_isKInd
		(define (induction key pvars pmap shapes member-kinds-of order)
			(lets ((kinds-of (λ (sh) (map (λ (k) (if (pair? k) 'rec k)) (member-kinds-of sh))))
					(is (sym "sx_is" key)) (pat (sym "sxt_" key "PAt"))
					(pargs (map (λ (v) (reg v 'class)) pvars))
					(arity (apply max (cons 0 (map (λ (s) (length (cdr s))) shapes))))
					(bound (take letters (max arity 1)))
					(isk (λ (x) (append (cons is pvars) (list x))))
					(hname (λ (sh) (sym "h_" (mm (car sh)))))
					# a shape's hypotheses over the letters: per arg, then Nat's ~ a = sx_Z
					(hyps-of (λ (sh)
						(append
							(apply append (mapn (λ (a ty k)
									(case k
										((rec) (list (isk (list 'cv a)) (list 'welc a 'P)))
										((param) (list (list 'welc a (cdr (assq ty pmap)))))
										(else (list (type-pred ty (list 'cv a) pmap)))))
								(take letters (length (cdr sh))) (cdr sh) (kinds-of sh)))
							(if (canonical-b0? key sh) (list '(wn (wceq (cv a) (sx_Z)))) '()))))
					(con (λ (sh) (cons (sym "sx_" (mm (car sh))) (map (λ (a) (list 'cv a)) (take letters (length (cdr sh)))))))
					(hyps (map (λ (sh) (list (hname sh) (implies (hyps-of sh) (list 'wcel (con sh) 'P)))) order))
					# the case of a shape: G -> disjunct -> isK y /\ y ec. P, G = H /\ edge, ctx = G /\ body
					(case-of (λ (sh)
						(lets ((k (length (cdr sh))) (as (take letters k)) (kinds (kinds-of sh))
								(m (+ k (if (canonical-b0? key sh) 1 0)))
								(c (λ (j) (conj-at j (+ m 1) 'anr)))
								(yeq (c (+ m 1)))
								(xp (λ (j) (list 'Lsyl (list 'bi1i (list '!! pat 'w)) (list 'sylc 'sx_hypAt '(Lsyl anl anl) (c j)))))
								(arg-pfs (λ (j for-intro)
									(case (list-ref kinds (- j 1))
										((rec) (if for-intro (list (list 'Lsyl 'anl (xp j))) (list (list 'Lsyl 'anl (xp j)) (list 'Lsyl 'anr (xp j)))))
										((param) (list (if for-intro (list 'Lsyl 'sx_elOf (c j)) (c j))))
										(else (list (c j))))))
								(b0 (if (canonical-b0? key sh) (list (c m)) '()))
								(intro-pfs (append (append-map (λ (j) (arg-pfs j #t)) (iota1 k)) b0))
								(hyp-pfs (append (append-map (λ (j) (arg-pfs j #f)) (iota1 k)) b0))
								(isn (list 'mpbird (list 'Lsyl 'sx_indCong yeq) (apply-hyps (sym "sx_is" key "_" (mm (car sh))) intro-pfs)))
								(yep (list 'sylc 'sx_elEq yeq (apply-hyps (hname sh) hyp-pfs))))
							(foldr (λ (a pf) (list 'Lcom12 (list '!! 'eex a (list 'Lcom12 pf)))) (list 'exp (list 'iand isn yep)) as))))
					(cases (map case-of order))
					(tree (fold (λ (acc c) (list 'eord acc c)) (car cases) (cdr cases)))
					(step (list 'exp (list 'Lsyl (list 'bi2i (list '!! pat 'w))
						(list 'Lmpd (list 'Lsyl (list 'bi1i (cons '!! (cons (sym "sxr_" key "At") (take letters arity)))) 'anr) tree)))))
				(list
					(list 'local
						(list 'theorem pat (append pargs (list (reg 'P 'class) (reg 't 'set) (list 'bound 'w 'set '()))) '()
							(list 'wb (list 'welc 't (list 'cab 'w (list 'wa (isk '(cv w)) '(welc w P)))) (list 'wa (isk '(cv t)) '(welc t P))))
						(list '!! 'mBeta 'w (list 'aneqd '(Lsyl sx_indCong (bi2i mSetEq)) 'ws_elCong)))
					(list 'pub
						(list 'theorem (sym "sx_is" key "Ind") (append pargs (list (reg 'P 'class) (reg 'X 'class)) (map (λ (a) (list 'bound a 'set '())) bound))
							hyps (list 'wi (isk 'X) '(wcel X P)))
						(list 'Lsyl (list '!! 'eximi 'v (list 'iand 'anl (list 'Lsyl 'anr (list 'Lsyl (list 'bi1i (list '!! pat 'w)) 'anr))))
							(list '!! 'sx_indInd2 'i 'y 'z step))))))

		# a shape's conditions in the rule's disjunct, in order: (rec J) (heads J) (param J) (other J) (b0)
		(define (cond-tags key sh kinds tagged)
			(append
				(apply append
					(mapn (λ (j kd) (cond ((pair? kd) (if tagged (list (list 'rec j) (list 'heads j)) (list (list 'rec j)))) ((eq? kd 'param) (list (list 'param j))) (else (list (list 'other j)))))
						(iota1 (length (cdr sh))) kinds))
				(if (canonical-b0? key sh) '((b0)) '())))

		(define (el-names key) (cons (sym "sx_is" key "_el") (sym "sx_is" key "_elE")))

		# X e. sxt_K and back, per member
		(define (el-items key pvars members tagged)
			(lets ((pargs (map (λ (v) (reg v 'class)) pvars))
					(pred (append (cons (sym "sx_is" key) pvars) '(X)))
					(cl (cons (sym "sxt_" key) pvars))
					(hc (λ (key) (fold (λ (pf _) (list 'oreqd pf '(Lsyl Teqeq1 sx_headEq))) '(Lsyl Teqeq1 sx_headEq) (cdr (caddr (assq key members))))))
					(cong (if tagged (list 'aneqd 'sx_indCong (hc key)) 'sx_indCong)))
				(list
					(list 'pub (list 'theorem (car (el-names key)) (append pargs (list (reg 'X 'class))) '() (list 'wi pred (list 'wcel 'X cl)))
						(list 'sylc (list '!! 'sx_abI 'x 'v cong) (if tagged '(Lsyl sx_indSet anl) 'sx_indSet) 'Lid))
					(list 'pub (list 'theorem (cdr (el-names key)) (append pargs (list (reg 'X 'class))) '() (list 'wi (list 'wcel 'X cl) pred))
						(list '!! 'sx_abE 'x 'v cong)))))

		(define (type-key-of ty) (mm (if (symbol? ty) ty (car ty))))

		# 1 disjunct's step from i to a larger j; KS (KEY SHAPE KINDS)
		(define (mono-case ks tagged)
			(lets ((sh (cadr ks)) (as (take letters (length (cdr sh))))
					(tags (cond-tags (car ks) sh (caddr ks) tagged)) (m (length tags))
					(comp (λ (j) (conj-at j (+ m 1) 'anr)))
					(parts (append (mapn (λ (t j) (if (eq? (car t) 'rec) (list 'sylc 'inclAt '(Lsyl anl anl) (comp j)) (comp j))) tags (iota1 m))
							(list (comp (+ m 1)))))
					(rebuild (foldr (λ (p acc) (list 'iand p acc)) (last parts #f) (take parts m))))
				(if (null? as)
					'(La1i Lid)
					(foldr (λ (a pf) (list '!! 'eximd a pf)) (list 'exp rebuild) as))))

		# the rule keeps its edges on larger sets; ORDER ((KEY SHAPE KINDS) ...) as the rule's disjuncts
		(define (mono-item gkey pvars order tagged arity)
			(lets ((at (cons '!! (cons (sym "sxr_" gkey "At") (take letters arity))))
					(cases (map (λ (ks) (mono-case ks tagged)) order))
					(tree (fold (λ (acc c) (list 'orimd acc c)) (car cases) (cdr cases))))
				(list 'pub
					(list 'theorem (sym "sxr_" gkey "Mono") (map (λ (v) (reg v 'class)) pvars) '() (list 'sx_mono (cons (sym "sxr_" gkey) pvars)))
					(with-dummies (z)
						(list '!! 'ax_gen 'i (list '!! 'ax_gen 'j (list '!! 'iald 'y
							(list 'exp (list 'Lsyl (list 'bi2i at) (list 'Lmpd (list 'Lsyl (list 'bi1i at) 'anr) tree))))))))))

		# the disjuncts of sx_isKInv at X: X = sx_S, or sx_head X = sym_S /\ facts of its arguments
		(define (inv-disjuncts key pvars pmap shapes kinds-of X)
			(map (λ (sh)
					(if (constant? sh)
						(list 'wceq X (list (sym "sx_" (mm (car sh)))))
						(rconj (append
							(cons (list 'wceq (list 'sx_head X) (list (sym "sym_" (mm (car sh)))))
								(mapn (λ (j ty kd)
										(let ((a (list (sym "sx_arg" j) X)))
											(cond
												((pair? kd) (append (cons (sym "sx_is" key) pvars) (list a)))
												((eq? kd 'param) (list 'wcel a (cdr (assq ty pmap))))
												(else (type-pred ty a pmap)))))
									(iota1 (length (cdr sh))) (cdr sh) (kinds-of sh)))
							(if (canonical-b0? key sh) (list (list 'wn (list 'wceq (list 'sx_arg1 X) '(sx_Z)))) '())))))
				(rule-order shapes)))

		# sx_isK T.. X -> D1 \/ .., through the monotone rule, for a 1-member group
		(define (inv-item key pvars pmap shapes kinds-of arity)
			(lets ((order (rule-order shapes)) (n (length order))
					(pred (append (cons (sym "sx_is" key) pvars) '(X)))
					(xx '(Lsyl Teqcom (Lsyl anl anl)))
					(case-of (λ (d sh)
						(lets ((as (take letters (length (cdr sh))))
								(tags (cond-tags key sh (kinds-of sh) #f)) (m (length tags))
								(comp (λ (j) (conj-at j (+ m 1) 'anr)))
								(xeq (if (null? as) (list 'mEqTrd xx 'anr) (list 'mEqTrd xx (comp (+ m 1)))))
								(head (list 'mEqTrd (list 'Lsyl 'sx_headEq xeq) '(La1i sx_headNode)))
								(argeq (λ (j) (list 'mEqTrd (list 'Lsyl (sym "sxx_arg" j "Eq") xeq) (list 'La1i (sym "sx_arg" j "Node")))))
								(pos (λ (tag) (index-of tag tags)))
								(facts (mapn (λ (j ty kd)
											(cond
												((pair? kd)
													(list 'mpbird (list 'Lsyl 'sx_indCong (argeq j))
														(list 'sylc 'sx_allAt '(Lsyl anl (Lsyl anr anl)) (comp (pos (list 'rec j))))))
												((eq? kd 'param) (list 'mpbird (list 'Lsyl 'sxx_elEq (argeq j)) (list 'Lsyl 'sx_elOf (comp (pos (list 'param j))))))
												(else
													(let ((el (el-names (type-key-of ty))))
														(list 'Lsyl (cdr el) (list 'mpbird (list 'Lsyl 'sxx_elEq (argeq j)) (list 'Lsyl (car el) (comp (pos (list 'other j))))))))))
										(iota1 (length (cdr sh))) (cdr sh) (kinds-of sh)))
								(b0 (if (canonical-b0? key sh) (list (list 'mtbird (list 'Lsyl 'Teqeq1 (argeq 1)) (comp (pos '(b0))))) '()))
								(all (cons head (append facts b0)))
								(body (inject d n (if (null? as) xeq (foldr (λ (p acc) (list 'iand p acc)) (last all #f) (take all (- (length all) 1)))))))
							(foldr (λ (a pf) (list 'Lcom12 (list '!! 'eex a (list 'Lcom12 pf)))) (list 'exp body) as))))
					(cases (mapn case-of (iota1 n) order))
					(tree (fold (λ (acc c) (list 'eord acc c)) (car cases) (cdr cases)))
					(at (cons '!! (cons (sym "sxr_" key "At") (take letters arity)))))
				(list 'pub
					(list 'theorem (sym "sx_is" key "Inv") (append (map (λ (v) (reg v 'class)) pvars) (list (reg 'X 'class))) '()
						(list 'wi pred (disj (inv-disjuncts key pvars pmap shapes kinds-of 'X))))
					(list 'Lsyl
						(list '!! 'eex 'x (list 'imp (list 'Lcom12 (list '!! 'eex 'j (list 'Lcom12 (list 'exp
							(list 'Lmpd (list 'Lsyl (list 'bi1i at) '(Lsyl anr anr)) tree)))))))
						(list 'sylc (list '!! 'sx_indInv 'x 'j 'z) (list 'La1i (sym "sxr_" key "Mono")) 'Lid)))))

		# the declarations of 1 group, names its own types, tdecls all the types
		(define (type-items no env names tdecls)
			(lets ((members (group-members no names tdecls))
					(params (cadr (assq (car names) tdecls)))
					(pvars (param-vars params)) (pmap (mapn cons params pvars))
					(tagged (pair? (cdr members)))
					(gkey (car (car members)))
					(order (append-map (λ (m) (map (λ (sh) (cons (car m) sh)) (rule-order (caddr m)))) members))
					(kinds-of (λ (m sh) (list-ref (cadddr m) (- (index-of sh (caddr m)) 1))))
					(arity (apply max (cons 0 (map (λ (s) (length (cddr s))) order))))
					(phi (disj (map (λ (ks) (let ((m (assq (car ks) members))) (disjunct (car m) (cdr ks) (kinds-of m (cdr ks)) pmap members tagged))) order)))
					(rule (sym "sxr_" gkey))
					(pargs (map (λ (v) (reg v 'class)) pvars))
					(heads (append-map (λ (m) (map car (caddr m))) members)))
				(if (> arity max-arity) (fail no "type " (car names) ": a shape of more than " max-arity " arguments"))
				(cond ((and tagged (duplicate heads)) => (λ (h) (fail no "head " h " in 2 types of the recursive group of " (car names)))))
				(for-each
					(λ (m) (for-each
						(λ (sh) (if (> (length (filter pair? (kinds-of m sh))) 2) (fail no "type " (car m) ": shape " (car sh) " recurs more than twice")))
						(caddr m)))
					members)
				(append
					(list
						(list 'pub (list 'def rule pargs '(class ()) (map (λ (v) (list v 'set)) (append '(i y) (take letters arity))) (list 'relationClass 'i 'y phi)) #f))
					(append-map
						(λ (m)
							(let* ((is (sym "sx_is" (car m))) (ind (list 'sx_ind (cons rule pvars) 'X)))
								(list
									(list 'pub (list 'def is (append pargs (list (reg 'X 'class))) '(wff ()) '()
										(if tagged (list 'wa ind (heads-pred (car m) members 'X)) ind)) #f)
									(list 'pub (list 'def (sym "sxt_" (car m)) pargs '(class ()) '((x set)) (list 'cab 'x (append (cons is pvars) '((cv x))))) #f))))
						members)
					(list
						(list 'local
							(list 'theorem (sym rule "At") (append pargs (list (reg 'i 'set) (reg 'y 'set)) (map (λ (a) (list 'bound a 'set '())) (take letters arity))) '()
								(list 'wb (list 'iterEdge 'i 'y (cons rule pvars)) phi))
							(list '!! 'relationAt 'p 'q (list 'exp (congruence phi)))))
					(append-map (λ (m) (map (λ (sh) (intro (car m) pvars pmap sh (kinds-of m sh) order members tagged gkey)) (caddr m))) members)
					(append-map (λ (m) (el-items (car m) pvars members tagged)) members)
					(list (mono-item gkey pvars (map (λ (ks) (let ((m (assq (car ks) members))) (list (car ks) (cdr ks) (kinds-of m (cdr ks))))) order) tagged arity))
					(let ((m (car members)))
						(if tagged '() (list (inv-item gkey pvars pmap (caddr m) (λ (sh) (kinds-of m sh)) arity))))
					# a type made in an imported unit gets its induction there
					(let ((m (car members)))
						(if (or tagged (env-term env (sym "sx_is" gkey)))
							'()
							(induction gkey pvars pmap (caddr m) (λ (sh) (kinds-of m sh)) (rule-order (caddr m))))))))

		# --Symbols of the own types, and their distinctness within each type

		(define (symbol-items no env types)
			(lets ((heads (fold (λ (acc t) (fold (λ (acc sh) (if (assq (car sh) acc) acc (append acc (list (cons (car sh) (length (cdr sh))))))) acc (sx-type-shapes t))) '() types))
					(made (sx-symbol-decls (map (λ (h) (list (car h) (cdr h))) heads)))
					(pairs (append-map
							(λ (t)
								(let loop ((hs (map car (sx-type-shapes t))) (out '()))
									(if (null? hs) (reverse out)
										(loop (cdr hs) (append (reverse (map (λ (h) (list (car hs) h)) (cdr hs))) out)))))
							types))
					(pairs (fold (λ (acc p) (if (or (member p acc) (member (list (cadr p) (car p)) acc)) acc (append acc (list p)))) '() pairs))
					(pairs (remove (λ (p) (env-thm env (sym "sym_" (mm (cadr p)) "_ne_" (mm (car p))))) pairs)))
				(if (string? made) (fail no made))
				(append made (sx-sym-ne-decls pairs))))

		# --Functions

		(define (fn-of fns name) (or (find (λ (f) (eq? (sx-fn-name f) name)) fns) (error "sx-export: no function" name)))

		# the def of f with its function parameters at fpmap ((FP . G) ...), in f's order
		(define (def-name f fpmap)
			(apply sym (cons (mm (sx-fn-name f)) (append-map (λ (p) (list "__" (mm (cdr (assq p fpmap))))) (sx-fn-fn-params f)))))

		(define (value-params f) (remove (λ (p) (memq (car p) (sx-fn-fn-params f))) (sx-fn-params f)))

		# a call's target: (G . FPMAP) of (call g ARG ...) under fpmap
		(define (call-target fns g args fpmap)
			(let ((gf (fn-of fns g)))
				(cons gf
					(filter pair?
						(mapn (λ (p a)
								(and (memq (car p) (sx-fn-fn-params gf))
									(cons (car p) (if (eq? (car a) 'fn) (cadr a) (cdr (assq (cadr a) fpmap))))))
							(sx-fn-params gf) args)))))

		(define (value-args gf args) (filter pair? (mapn (λ (p a) (and (not (memq (car p) (sx-fn-fn-params gf))) a)) (sx-fn-params gf) args)))

		(define (body-calls fns body fpmap)
			(case (car body)
				((call) (cons (call-target fns (cadr body) (cddr body) fpmap)
					(append-map (λ (a) (body-calls fns a fpmap)) (value-args (fn-of fns (cadr body)) (cddr body)))))
				((pcall) (cons (cons (fn-of fns (cdr (assq (cadr body) fpmap))) '()) (append-map (λ (a) (body-calls fns a fpmap)) (cddr body))))
				((con) (append-map (λ (a) (body-calls fns a fpmap)) (cddr body)))
				((let) (append (body-calls fns (list-ref body 3) fpmap) (body-calls fns (list-ref body 4) fpmap)))
				((if equal) (append-map (λ (a) (body-calls fns a fpmap)) (cdr body)))
				((match) (append (body-calls fns (cadr body) fpmap) (append-map (λ (arm) (body-calls fns (cadr arm) fpmap)) (cdddr body))))
				(else '())))

		# a pattern's test at term t, #t when it always matches
		(define (pat-test p t)
			(case (car p)
				((pcon)
					(let ((fs (filter (λ (f) (not (eq? f #t)))
								(cons (list 'wceq (list 'sx_head t) (list (sym "sym_" (mm (cadr p)))))
									(mapn (λ (q j) (pat-test q (list (sym "sx_arg" j) t))) (cddr p) (iota1 (length (cddr p))))))))
						(conj fs)))
				((por) (let ((ts (map (λ (q) (pat-test q t)) (cdr p)))) (if (memq #t ts) #t (disj ts))))
				(else #t)))

		(define (pat-vars p)
			(case (car p) ((pvar) (list (cadr p))) ((pcon) (append-map pat-vars (cddr p))) ((por) (pat-vars (cadr p))) (else '())))

		# the variables of a pattern at t: ((X . TERM) ...)
		(define (pat-binds p t)
			(case (car p)
				((pvar) (list (cons (cadr p) t)))
				((pcon) (apply append (mapn (λ (q j) (pat-binds q (list (sym "sx_arg" j) t))) (cddr p) (iota1 (length (cddr p))))))
				((por)
					(map
						(λ (x)
							(let loop ((alts (cdr p)))
								(let ((here (cdr (assq x (pat-binds (car alts) t)))) (test (pat-test (car alts) t)))
									(cond
										((or (null? (cdr alts)) (eq? test #t)) (cons x here))
										((all (λ (q) (equal? (cdr (assq x (pat-binds q t))) here)) (cdr alts)) (cons x here))
										(else (cons x (list 'ws_if test here (cdr (loop (cdr alts))))))))))
						(pat-vars p)))
				(else '())))

		# the def of 1 function, with its helpers: ITEMS in order
		(define (fn-items no fns f fpmap)
			(lets ((name (def-name f fpmap))
					(xs (map (λ (j) (sym "X" j)) (iota1 (length (value-params f)))))
					(binders (map (λ (x) (reg x 'class)) xs)))
				# ST (HELPERS . K): the helper defs so far, newest first, and the scrutinees named
				(define (helper hname value st)
					(values (cons hname xs) (cons (cons (list 'pub (list 'def hname binders '(class ()) '() value) #f) (car st)) (cdr st))))
				(define (tr-list es env st)
					(if (null? es) (values '() st)
						(lets ((a st (tr (car es) env st)) (rest st (tr-list (cdr es) env st))) (values (cons a rest) st))))
				(define (tr e env st)
					(case (car e)
						((var) (values (cdr (assq (cadr e) env)) st))
						((con) (lets ((as st (tr-list (cddr e) env st))) (values (cons (sym "sx_" (mm (cadr e))) as) st)))
						((call)
							(lets ((target (call-target fns (cadr e) (cddr e) fpmap))
									(as st (tr-list (value-args (car target) (cddr e)) env st)))
								(values (cons (def-name (car target) (cdr target)) as) st)))
						((pcall) (lets ((as st (tr-list (cddr e) env st))) (values (cons (mm (cdr (assq (cadr e) fpmap))) as) st)))
						((let)
							(lets ((v st (tr (list-ref e 3) env st)) (h st (helper (sym name "_" (mm (cadr e))) v st)))
								(tr (list-ref e 4) (cons (cons (cadr e) h) env) st)))
						((if)
							(lets ((c st (cond-of (cadr e) env st)) (bs st (tr-list (cddr e) env st)))
								(values (list 'ws_if c (car bs) (cadr bs)) st)))
						((equal)
							(lets ((c st (cond-of e env st))) (values (list 'ws_if c '(sx_True) '(sx_False)) st)))
						((match)
							(lets ((t st (if (eq? (car (cadr e)) 'var)
										(tr (cadr e) env st)
										(lets ((v st (tr (cadr e) env st)) (k (+ (cdr st) 1)))
											(helper (sym name "_" k) v (cons (car st) k))))))
								(let arms ((as (cdddr e)) (st st))
									(lets ((test (pat-test (car (car as)) t))
											(body st (tr (cadr (car as)) (append (pat-binds (car (car as)) t) env) st)))
										(if (or (null? (cdr as)) (eq? test #t))
											(values body st)
											(lets ((rest st (arms (cdr as) st))) (values (list 'ws_if test body rest) st)))))))
						(else (error "sx-export: not a body" e))))
				# the wff of a Bool condition: A = B for an equality, else C = sx_True
				(define (cond-of e env st)
					(if (eq? (car e) 'equal)
						(lets ((ab st (tr-list (cdr e) env st))) (values (cons 'wceq ab) st))
						(lets ((c st (tr e env st))) (values (list 'wceq c '(sx_True)) st))))
				(check-name no "function" (sx-fn-name f))
				(lets ((value st (tr (sx-fn-body f) (mapn (λ (p x) (cons (car p) x)) (value-params f) xs) (cons '() 0))))
					(reverse (cons (list 'pub (list 'def name binders '(class ()) '() value) #f) (car st))))))

		# the defs to make: ((F . FPMAP) ...), callees first; recursion is refused until track C's shape
		(define (fn-order no fns own roots)
			(let loop ((todo roots) (done '()) (path '()))
				(cond
					((null? todo) done)
					((member (car todo) done) (loop (cdr todo) done path))
					# a dep's function without function parameters is the dep's
					((and (null? (cdr (car todo))) (not (memq (car (car todo)) own))) (loop (cdr todo) done path))
					(else
						(let* ((f (car (car todo))) (fpmap (cdr (car todo))) (here (cons (def-name f fpmap) path))
								(callees (body-calls fns (sx-fn-body f) fpmap)))
							(cond
								((find (λ (c) (equal? c (car todo))) callees)
									(fail no "recursive function " (sx-fn-name f) ": waits for track C's shape"))
								((find (λ (c) (memq (def-name (car c) (cdr c)) here)) callees)
									=> (λ (c) (fail no "mutual recursion of " (sx-fn-name f) " and " (sx-fn-name (car c)))))
								(else
									(let ((done (loop callees done here)))
										(loop (cdr todo) (if (member (car todo) done) done (append done (list (car todo)))) path)))))))))

		# --The program

		# --Prefixes: a program's types and functions renamed PREFIX NAME, its symbols left as they are

		(define (in? c lo hi) (and (<= lo c) (<= c hi)))
		(define (prefix-ok? p)
			(let ((cs (string->list p)))
				(or (null? cs)
					(and (or (in? (car cs) 65 90) (in? (car cs) 97 122))
						(all (λ (c) (or (in? c 48 57) (in? c 65 90) (in? c 97 122) (= c 95))) cs)
						# __ is the mangling's
						(not (let loop ((cs cs)) (and (pair? cs) (pair? (cdr cs)) (or (and (= (car cs) 95) (= (cadr cs) 95)) (loop (cdr cs))))))))))

		# PROG with its names and its deps' renamed: PROG's by PREFIX, a dep's by its entry in DEP-PREFIXES
		# ((PROGRAM . PREFIX) ...), else not
		(define (renamed no prog prefix dep-prefixes)
			(lets ((prefix-of (λ (p) (cond ((eq? p prog) prefix) ((assq p dep-prefixes) => cdr) (else ""))))
					(all-progs (append (sx-program-deps prog) (list prog)))
					(table (append-map
							(λ (p)
								(let ((px (prefix-of p)))
									(if (or (not (prefix-ok? px)) (any (λ (e) (prefix? e px)) (cons "sx" sx-reserved-prefixes)))
										(fail no "the prefix " px " is no MM0 name or one of the encoding's"))
									(if (and (not (equal? px "")) (find (λ (t) (eq? (sx-type-name t) 'Nat)) (sx-program-types p)))
										(fail no "Nat is shared: the program that declares it has no prefix"))
									# the SX spelling of the prefix, _ as -, so that it mangles back
									(map (λ (n) (cons n (string->symbol (string-append (list->string (map (λ (c) (if (= c 95) 45 c)) (string->list px))) (symbol->string n)))))
										(append (map sx-type-name (sx-program-types p)) (map sx-fn-name (sx-program-fns p))))))
							all-progs))
					(rn (λ (s) (cond ((assq s table) => cdr) (else s)))))
				(define (ty t)
					(cond ((symbol? t) (rn t)) ((eq? (car t) '->) (cons '-> (map ty (cdr t)))) (else (cons (rn (car t)) (map ty (cdr t))))))
				(define (body e)
					(case (car e)
						((call) (cons 'call (cons (rn (cadr e)) (map (λ (a) (if (eq? (car a) 'fn) (list 'fn (rn (cadr a))) (body a))) (cddr e)))))
						((pcall con) (cons (car e) (cons (cadr e) (map body (cddr e)))))
						((let) (list 'let (cadr e) (ty (caddr e)) (body (list-ref e 3)) (body (list-ref e 4))))
						((if equal) (cons (car e) (map body (cdr e))))
						((match) (cons 'match (cons (body (cadr e)) (cons (ty (caddr e)) (map (λ (arm) (list (car arm) (body (cadr arm)))) (cdddr e))))))
						(else e)))
				(define (prog-of p)
					(list 'sx-program '()
						(map (λ (t) (list 'type (rn (sx-type-name t)) (sx-type-params t)
								(map (λ (sh) (cons (car sh) (map ty (cdr sh)))) (sx-type-shapes t))))
							(sx-program-types p))
						(map (λ (f) (list 'fn (rn (sx-fn-name f)) (list-ref f 2) (map (λ (x) (list (car x) (ty (cadr x)))) (sx-fn-params f))
								(ty (list-ref f 4)) (sx-fn-fn-params f) (body (sx-fn-body f)) (list-ref f 7)))
							(sx-program-fns p))
						(map (λ (i) (list 'instance (rn (cadr i)) (map (λ (b) (cons (car b) (rn (cdr b)))) (caddr i))))
							(sx-program-instances p))))
				(let ((mine (prog-of prog)))
					(list 'sx-program (map prog-of (sx-program-deps prog)) (list-ref mine 2) (list-ref mine 3) (list-ref mine 4)))))

		(define (sx-export-items env prog . opts)
			(call/cc
				(λ (no)
					(lets ((prog (renamed no prog (if (pair? opts) (car opts) "") (if (and (pair? opts) (pair? (cdr opts))) (cadr opts) '())))
							(deps (sx-program-deps prog))
							(theirs (append-map sx-program-types deps))
							(mine (sx-program-types prog))
							(fns (append (append-map sx-program-fns deps) (sx-program-fns prog)))
							(own (sx-program-fns prog)))
						(for-each
							(λ (t) (if (not (env-term env (sym "sx_is" (mm (sx-type-name t))))) (fail no "type " (sx-type-name t) " of a dep is not exported in the imports")))
							theirs)
						(for-each
							(λ (f) (if (and (null? (sx-fn-fn-params f)) (not (env-term env (mm (sx-fn-name f)))))
								(fail no "function " (sx-fn-name f) " of a dep is not exported in the imports")))
							(append-map sx-program-fns deps))
						(for-each (λ (t) (check-name no "type" (sx-type-name t))) mine)
						(let* ((tdecls (map (λ (t) (list (sx-type-name t) (sx-type-params t) (sx-type-shapes t))) (append theirs mine)))
								(types (append-map (λ (g) (type-items no env g tdecls)) (type-groups mine)))
								(roots (append
										(map (λ (f) (cons f '())) (filter (λ (f) (null? (sx-fn-fn-params f))) own))
										(map (λ (i) (cons (fn-of fns (cadr i)) (caddr i))) (sx-program-instances prog))))
								(order (fn-order no fns own roots))
								(defs (append-map (λ (c) (fn-items no fns (car c) (cdr c))) order)))
							(fresh-items no env (append (symbol-items no env mine) types defs)))))))

		(define (sx-export prog . opts) (λ (env param) (apply sx-export-items (cons env (cons prog opts)))))))
