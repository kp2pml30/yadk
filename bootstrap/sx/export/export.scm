# Export of a checked SX program (bootstrap sx lang sx) to MM0 declarations (ELABORATOR.md E6.1, SX-pilot.md):
#   (generate F (sx-export PROGRAM [PREFIX [DEP-PREFIXES [TYPING]]]))   adds the program's declarations to F
#   (sx-export-items ENV PROGRAM ..)   ((VIS DECL PROOF) ...) to add after ENV, or a message
# TYPING (default #t) makes the typing theorems, refusing a function it cannot type; 'best leaves such a
# function, and so its callers, untyped; 'drops returns those ((NAME . WHY) ...) in place of the items. A name already in ENV
# is taken when its declaration is the one made here, up to the names of variables, else the export
# fails: programs share symbols and types through the units they import. A dep's defs must be in ENV as
# its export makes them. Names (S a head, T a type, f a function, all mangled):
#   sym_S sx_S sym_S_nat sx_S_set sx_S_eq sym_S_ne_S'   (bootstrap sx enc gen), heads of 1 type pairwise
#   sxr_T (T..)  sx_isT (T.. X)  sxt_T (T..)            rule, predicate, class of values
#   sxr_TAt (local)  sx_isT_S  sx_isT_el(E)  sxr_TMono  sx_isTInv  sx_isTInd   rule at i y, intros, ..
#   sx_isTSized  sxt_TSized                             its values sized, given its parameters' are
#   sym_S_ne_S'__at_T                                   heads of 2 deps' types in T's recursive group
#   f (X1 .. Xn)  f_x  f__K                             a def, a let's value, the K-th scrutinee or leaf
#   f__at_g ..  f_x__at_g ..  f__K__at_g ..             f with its function parameters at g ..
#   fEq  fTy  fNz                                       congruence, typing, non-zero for Nat+ (hTy local)
#   f__rc (X)  f__rc_step ..  f_eq                      recursive f on its packed arguments by (bootstrap sx rec gen)
(define-library (bootstrap sx export export)
	(import (owl toplevel)
		(mm0 env)
		(only (bootstrap sx lang sx) sx-mangle sx-program-deps sx-program-types sx-program-fns sx-program-instances
			sx-type-name sx-type-params sx-type-shapes sx-fn-name sx-fn-tvars sx-fn-params sx-fn-result sx-fn-fn-params sx-fn-body
			sx-reserved-prefixes)
		(only (bootstrap sx enc gen) sx-symbol-decls sx-sym-ne-decls)
		(only (bootstrap sx rec gen) rec-fn-try rec-cong-table rec-cong-add rec-set-rules)
		(only (core mm1) with-dummies)
		(bootstrap sx export util)
		(bootstrap sx export prove))
	(export sx-export sx-export-items sx-exported fn-exported class-pred type-class with-calls call-goal typeof-of set-of-fact pat-test pat-binds
		def-name value-params subst-term proj pack unpack rec-sites infer-tvars match-ty cong-walk proj-pr rec-calls rec-typing-items)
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
		# the binders of (bootstrap sx rec gen)'s declarations and the export's own, which name no function
		(define rec-words '(R r s w z zz x1 z1 t P Y))

		# names of binders the export uses, which no def may have
		(define (binder-like? s)
			(let ((cs (string->list (symbol->string s))))
				(and (memq (car cs) '(67 84 88 89)) (pair? (cdr cs)) (all (λ (c) (and (<= 48 c) (<= c 57))) (cdr cs)))))

		(define (check-name no what s)
			(let ((m (mm s)))
				(if (or (memq m mm0-words) (binder-like? m) (and (equal? what "function") (memq m rec-words)))
					(fail no what " " s " has the MM0 name of a keyword or of a variable"))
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

		# B0's argument is non-zero only in the Nat of the encoding, which keeps its name: no prefix (sx-export)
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

		(define (el-names key) (cons (sym "sx_is" key "_el") (sym "sx_is" key "_elE")))
		(define (strip-n s k) (string->symbol (list->string (drop (string->list (symbol->string s)) k))))
		(define (type-key-of ty) (mm (if (symbol? ty) ty (car ty))))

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
							# through X e. sxt_T: a tagged type's sx_isT is no bare sx_ind
							(else
								(let ((el (el-names (type-key-of (list-ref (cdr sh) (- j 1))))))
									(list (list 'Lsyl (cdr el) (list 'mpbird (list 'Lsyl 'sxx_elEq (eq-of j)) (list 'Lsyl (car el) (of-g (g-hyp j)))))))))))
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
												(list 'Lsyl 'sxx_elSet (list 'Lsyl (car (el-names (type-key-of (list-ref (cdr sh) (- j 1))))) h)))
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
										# a tagged type's sx_isT is no bare sx_ind
										(else (list 'Lsyl 'sxx_elSet (list 'Lsyl (car (el-names (type-key-of (list-ref (cdr sh) (- j 1))))) (g-hyp j))))))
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

		# X = Y -> (heads of KEY at X <-> at Y)
		(define (heads-cong key members)
			(fold (λ (pf _) (list 'oreqd pf '(Lsyl Teqeq1 sx_headEq))) '(Lsyl Teqeq1 sx_headEq) (cdr (caddr (assq key members)))))

		# induction over a group of N > 1 members, P1..PN per member: sxt_GQAt and sxr_GInd (local), sx_isKInd per
		# member; Q holds at w when per member its heads at w give sx_isK w /\ w ec. Pk. NE S T proves ~ sym_S = sym_T
		(define (group-induction gkey members pvars pmap order kinds-of arity ne)
			(lets ((nm (length members))
					(keys (map car members))
					(ps (map (λ (k) (sym "P" k)) (iota1 nm)))
					(p-of (λ (key) (list-ref ps (- (index-of key keys) 1))))
					(hargs (append (map (λ (v) (reg v 'class)) pvars) (map (λ (p) (reg p 'class)) ps)))
					(isk (λ (key x) (append (cons (sym "sx_is" key) pvars) (list x))))
					(q-of (λ (v) (rconj (map (λ (key) (list 'wi (heads-pred key members (list 'cv v)) (list 'wa (isk key (list 'cv v)) (list 'welc v (p-of key))))) keys))))
					(rconj-pf (λ (pfs f) (foldr (λ (a b) (list f a b)) (last pfs #f) (take pfs (- (length pfs) 1)))))
					(pat (sym "sxt_" gkey "QAt"))
					(core (sym "sxr_" gkey "Ind"))
					(bound (take letters (max arity 1)))
					(hname (λ (sh) (sym "h_" (mm (car sh)))))
					(hyps-of (λ (key sh)
						(append
							(apply append (mapn (λ (a ty kd)
									(cond
										((pair? kd) (list (isk (cadr kd) (list 'cv a)) (list 'welc a (p-of (cadr kd)))))
										((eq? kd 'param) (list (list 'welc a (cdr (assq ty pmap)))))
										(else (list (type-pred ty (list 'cv a) pmap)))))
								(take letters (length (cdr sh))) (cdr sh) (kinds-of (assq key members) sh)))
							(if (canonical-b0? key sh) (list '(wn (wceq (cv a) (sx_Z)))) '()))))
					(con (λ (sh) (cons (sym "sx_" (mm (car sh))) (map (λ (a) (list 'cv a)) (take letters (length (cdr sh)))))))
					(hyps (map (λ (ks) (list (hname (cdr ks)) (implies (hyps-of (car ks) (cdr ks)) (list 'wcel (con (cdr ks)) (p-of (car ks)))))) order))
					# the case of member KI's shape: G -> disjunct -> Q y, G = IH /\ edge, ctx = G /\ body
					(case-of (λ (ki sh)
						(lets ((kinds (kinds-of (assq ki members) sh)) (k (length (cdr sh))) (as (take letters k))
								(tags (cond-tags ki sh kinds #t)) (mt (length tags))
								(c (λ (j) (conj-at j (+ mt 1) 'anr)))
								(pos (λ (tag) (index-of tag tags)))
								(yeq (c (+ mt 1)))
								# ctx -> sx_isKJ a /\ a ec. PKJ for rec arg J of member KJ
								(full (λ (j kj)
									(let ((qa (list 'Lsyl (list 'bi1i (list '!! pat 'w)) (list 'sylc 'sx_hypAt '(Lsyl anl anl) (c (pos (list 'rec j)))))))
										(list 'Lmpd (c (pos (list 'heads j))) (conj-at (index-of kj keys) nm qa)))))
								(arg-pfs (λ (j for-intro)
									(let ((kd (list-ref kinds (- j 1))))
										(cond
											((pair? kd) (let ((f (full j (cadr kd)))) (if for-intro (list (list 'Lsyl 'anl f)) (list (list 'Lsyl 'anl f) (list 'Lsyl 'anr f)))))
											((eq? kd 'param) (let ((p (c (pos (list 'param j))))) (list (if for-intro (list 'Lsyl 'sx_elOf p) p))))
											(else (list (c (pos (list 'other j)))))))))
								(b0 (if (canonical-b0? ki sh) (list (c (pos '(b0)))) '()))
								(intro-pfs (append (append-map (λ (j) (arg-pfs j #t)) (iota1 k)) b0))
								(hyp-pfs (append (append-map (λ (j) (arg-pfs j #f)) (iota1 k)) b0))
								(isn (list 'mpbird (list 'Lsyl (list 'aneqd 'sx_indCong (heads-cong ki members)) yeq)
									(apply-hyps (sym "sx_is" ki "_" (mm (car sh))) intro-pfs)))
								(yep (list 'sylc 'sx_elEq yeq (apply-hyps (hname sh) hyp-pfs)))
								(hy (list 'mEqTrd (list 'Lsyl 'sx_headEq yeq) '(La1i sx_headNode)))
								# another member's heads at y contradict sx_head y = sym_S
								(part (λ (kk)
									(if (eq? kk ki)
										(list 'exp (list 'Lsyl (list 'iand isn yep) 'anl))
										(let ((refs (map (λ (t)
														(list 'exp (list 'sylc 'absurd (list 'Lsyl (list 'mtbird (list 'Lsyl 'Teqeq1 hy) (list 'La1i (ne (car sh) (car t)))) 'anl) 'anr)))
													(caddr (assq kk members)))))
											(fold (λ (acc r) (list 'eord acc r)) (car refs) (cdr refs)))))))
							(foldr (λ (a pf) (list 'Lcom12 (list '!! 'eex a (list 'Lcom12 pf)))) (list 'exp (rconj-pf (map part keys) 'iand)) as))))
					(cases (map (λ (ks) (case-of (car ks) (cdr ks))) order))
					(tree (fold (λ (acc c) (list 'eord acc c)) (car cases) (cdr cases)))
					(at (cons '!! (cons (sym "sxr_" gkey "At") (take letters arity))))
					(step (list 'exp (list 'Lsyl (list 'bi2i (list '!! pat 'w)) (list 'Lmpd (list 'Lsyl (list 'bi1i at) 'anr) tree))))
					(ceq '(bi2i mSetEq))
					(qcong (rconj-pf
							(map (λ (key)
									(let ((hc (heads-cong key members)))
										(list 'imeqd (list 'Lsyl hc ceq) (list 'aneqd (list 'Lsyl (list 'aneqd 'sx_indCong hc) ceq) 'ws_elCong))))
								keys)
							'aneqd))
					(bnd (map (λ (a) (list 'bound a 'set '())) bound))
					(core-app (cons '!! (cons core (append bound '(w) (map (λ (ks) (hname (cdr ks))) order))))))
				(append
					(list
						(list 'local
							(list 'theorem pat (append hargs (list (reg 't 'set) (list 'bound 'w 'set '()))) '()
								(list 'wb (list 'welc 't (list 'cab 'w (q-of 'w))) (q-of 't)))
							(list '!! 'mBeta 'w qcong))
						(list 'local
							(list 'theorem core (append hargs (list (reg 'X 'class)) bnd (list (list 'bound 'w 'set '())))
								hyps (list 'wi (list 'sx_ind (cons (sym "sxr_" gkey) pvars) 'X) (list 'wcel 'X (list 'cab 'w (q-of 'w)))))
							(list '!! 'sx_indInd2 'i 'y 'z step)))
					(map
						(λ (key)
							(let* ((qv (list 'Lsyl (list 'bi1i (list '!! pat 'w)) '(Lsyl anr anr)))
									(hv (list 'mpbird (list 'Lsyl (heads-cong key members) '(Lsyl anl anr)) '(Lsyl anr anl)))
									(st (list 'exp (list 'iand '(Lsyl anl anr) (list 'Lsyl 'anr (list 'Lmpd hv (conj-at (index-of key keys) nm qv)))))))
								(list 'pub
									(list 'theorem (sym "sx_is" key "Ind") (append hargs (list (reg 'X 'class)) bnd) hyps
										(list 'wi (isk key 'X) (list 'wcel 'X (p-of key))))
									(list 'Lmpd (list 'Lsyl core-app 'anl) (list '!! 'eximd 'v st)))))
						keys))))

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
												((pair? kd) (append (cons (sym "sx_is" (cadr kd)) pvars) (list a)))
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

		# G -> (F(A) <-> F(B)) from EQ: G -> A = B, F an atom of a disjunct at A: =, e. or a type's predicate
		(define (atom-cong f eq)
			(case (car f)
				((wceq) (list 'Lsyl 'Teqeq1 eq))
				((wcel) (list 'Lsyl 'sxx_elEq eq))
				(else
					(lets ((el (el-names (strip-n (car f) 5))) (mem (list 'Lsyl (list 'Lsyl 'sxx_elEq eq) 'anl)))
						(list 'ibid
							(list 'exp (list 'Lsyl (cdr el) (list 'mpbid mem (list 'Lsyl (car el) 'anr))))
							(list 'exp (list 'Lsyl (cdr el) (list 'mpbird mem (list 'Lsyl (car el) 'anr)))))))))

		# sx_isKInv per member K of a group of more than 1, by the group's induction at Pj = {x | Dj(x)}, Dj
		# member j's disjuncts
		(define (member-invs no gkey members pvars pmap order kinds-of arity)
			(lets ((disj-of (λ (key X) (let ((m (assq key members))) (disj (inv-disjuncts key pvars pmap (caddr m) (λ (sh) (kinds-of m sh)) X)))))
					# x = A -> (F(x) <-> F(A)), F a disjunction at x
					(cong (λ (f)
						(let walk ((f f))
							(case (car f)
								((or) (list 'oreqd (walk (cadr f)) (walk (caddr f))))
								((wa) (list 'aneqd (walk (cadr f)) (walk (caddr f))))
								((wn) (list 'noteqd (walk (cadr f))))
								(else
									(let ((t (if (memq (car f) '(wceq wcel)) (cadr f) (last f #f))))
										(atom-cong f
											(cond
												((equal? t '(cv x)) 'Lid)
												((eq? (car t) 'sx_head) 'sx_headEq)
												(else (sym "sxx_" (strip-n (car t) 3) "Eq"))))))))))
					(ab (λ (thm key) (list '!! thm 'x 'v (cong (disj-of key '(cv x))))))
					(bound (take letters (max arity 1)))
					# hypothesis of a shape of member KEY: its args' facts give its own disjunct at sx_S a ..
					(hyp-pf (λ (key sh)
						(lets ((m (assq key members)) (kinds (kinds-of m sh)) (as (take letters (length (cdr sh))))
								(rec? (λ (kd) (pair? kd)))
								(firsts (let loop ((ks kinds) (j 1) (out '()))
									(if (null? ks) (reverse out) (loop (cdr ks) (+ j (if (rec? (car ks)) 2 1)) (cons j out)))))
								(nh (+ (fold + 0 (map (λ (kd) (if (rec? kd) 2 1)) kinds)) (if (canonical-b0? key sh) 1 0)))
								(con (cons (sym "sx_" (mm (car sh))) (map (λ (a) (list 'cv a)) as)))
								(argeq (λ (j) (list 'La1i (sym "sx_arg" j "Node"))))
								(shapes (rule-order (caddr m)))
								(d (index-of sh shapes))
								(atoms (if (constant? sh) '() (cdr (let loop ((f (list-ref (inv-disjuncts key pvars pmap (caddr m) (λ (sh) (kinds-of m sh)) con) (- d 1))) (out '()))
									(if (and (pair? f) (eq? (car f) 'wa)) (loop (caddr f) (cons (cadr f) out)) (reverse (cons f out)))))))
								(facts (mapn (λ (j kd k f)
										(if (eq? kd 'param)
											(list 'mpbird (list 'Lsyl 'sxx_elEq (argeq j)) (list 'Lsyl 'sx_elOf (acc nh k)))
											(list 'mpbird (atom-cong f (argeq j)) (acc nh k))))
									(iota1 (length as)) kinds firsts (take atoms (length as))))
								(b0 (if (canonical-b0? key sh) (list (list 'mtbird (list 'Lsyl 'Teqeq1 (argeq 1)) (acc nh nh))) '()))
								(all (cons '(La1i sx_headNode) (append facts b0)))
								(dpf (if (constant? sh) '(La1i mEqId) (foldr (λ (p acc) (list 'iand p acc)) (last all #f) (take all (- (length all) 1)))))
								(s-set (list 'ax_mp (sym "sym_" (mm (car sh)) "_nat") 'ws_natSet))
								(arg-set (foldr (λ (_ s) (list 'ws_prSet 'ws_setSet s)) 'sx_nilSet as))
								(pf (list 'sylc (ab 'sx_abI key) (list 'La1i (list 'sx_nodeSet s-set arg-set)) (inject d (length shapes) dpf))))
							(if (= nh 0) (list 'ax_mp 'tru pf) (curry nh pf)))))
					(hyps (map (λ (ks) (hyp-pf (car ks) (cdr ks))) order)))
				(append-map (λ (m)
					(let ((at (λ (X) (append (cons (sym "sx_is" (car m)) pvars) (list X)))))
						(list
							(list 'pub
								(list 'theorem (sym "sx_is" (car m) "Cong") (append (map (λ (v) (reg v 'class)) pvars) (list (reg 'X 'class) (reg 'Y 'class))) '()
									(list 'wi '(wceq X Y) (list 'wb (at 'X) (at 'Y))))
								(atom-cong (at 'X) 'Lid))
							(list 'pub
								(list 'theorem (sym "sx_is" (car m) "Inv") (append (map (λ (v) (reg v 'class)) pvars) (list (reg 'X 'class))) '()
									(list 'wi (at 'X) (disj-of (car m) 'X)))
								(list 'Lsyl (ab 'sx_abE (car m)) (cons '!! (cons (sym "sx_is" (car m) "Ind") (append bound hyps))))))))
					members)))

		# --Sizes: every value of a type is sized when its parameters' values are
		(define (best? typing) (memq typing '(best drops)))

		(define (sized-prem T) (list 'sxx_allSized T))
		# a typing INFO with sxx_allSized of each type variable after its hypotheses
		(define (with-prems i) (list (car i) (cadr i) (caddr i) (append (cadddr i) (map sized-prem (cadr i))) (list-ref i 4) (list-ref i 5)))
		(define (has-prem? e) (and (pair? e) (or (eq? (car e) 'sxx_allSized) (any has-prem? e))))

		# G -> A. x (x ec. K -> sx_sized x), K a type's class; PREM T proves it for a parameter T, or is #f
		(define (class-sized K prem)
			(cond
				((symbol? K) (prem K))
				((prefix? "sxt_" (symbol->string (car K)))
					(let ((pfs (map (λ (c) (class-sized c prem)) (cdr K))))
						(and (all (λ (p) p) pfs) (apply-hyps (sym (car K) "Sized") pfs))))
				(else #f)))

		# G -> sx_sized E from PF: G -> F, F = (sx_isK ARGS .. E), or #f
		(define (fact-sized F pf prem)
			(let ((pfs (map (λ (c) (class-sized c prem)) (take (cdr F) (- (length F) 2)))))
				(and (all (λ (p) p) pfs) (apply-hyps (sym (car F) "Sized") (append pfs (list pf))))))

		# per member K: sx_isKSized, PREMS -> sx_isK X -> sx_sized X, PREMS per parameter A. x (x ec. T -> sx_sized x),
		# and sxt_KSized, PREMS -> A. x (x ec. sxt_K .. -> sx_sized x); by C's rec_sizedK for a type of the encoding,
		# else by the induction at P = {x | G -> sx_sized x}, G the premises
		(define (sized-items no env gkey members pvars pmap order kinds-of arity)
			(lets ((n (length pvars))
					(G (conj (map sized-prem pvars)))
					(P (list 'cab 'x (if (= n 0) '(sx_sized (cv x)) (list 'wi G '(sx_sized (cv x))))))
					(pcong (if (= n 0) 'sx_sizedEq '(imeq2d sx_sizedEq)))
					(abE (list '!! 'sx_abE 'x 'v pcong))
					(abI (list '!! 'sx_abI 'x 'v pcong))
					(bound (take letters (max arity 1)))
					(pargs (map (λ (v) (reg v 'class)) pvars))
					(prems (map sized-prem pvars))
					(rec? (λ (kd) (or (pair? kd) (eq? kd 'rec))))
					# the hypothesis of a shape in the induction: its args sized give its value sized
					(hyp-pf (λ (key sh)
						(lets ((kinds (kinds-of (assq key members) sh)) (as (take letters (length (cdr sh))))
								(firsts (let loop ((ks kinds) (j 1) (out '()))
									(if (null? ks) (reverse out) (loop (cdr ks) (+ j (if (rec? (car ks)) 2 1)) (cons j out)))))
								(m (+ (fold + 0 (map (λ (kd) (if (rec? kd) 2 1)) kinds)) (if (canonical-b0? key sh) 1 0)))
								# the context: H1 /\ .. /\ Hm, then /\ G
								(h (λ (j) (if (= n 0) (acc m j) (list 'Lsyl (acc m j) 'anl))))
								(prem (λ (T) (and (memq T pvars) (list 'Lsyl (acc n (index-of T pvars)) 'anr))))
								(sized-arg (λ (a ty kd j)
									(cond
										((rec? kd)
											(let ((e (list 'Lsyl abE (list 'Lsyl 'sx_elOf (h (+ j 1)))))) (if (= n 0) e (list 'Lmpd 'anr e))))
										((eq? kd 'param)
											(let ((p (prem (cdr (assq ty pmap))))) (list 'Lmpd (h j) (list 'Lsyl '(!! sxx_inT x) p))))
										(else (fact-sized (type-pred ty (list 'cv a) pmap) (h j) prem)))))
								(szs (mapn sized-arg as (cdr sh) kinds firsts))
								(_ (if (not (all (λ (p) p) szs)) (fail no "type " gkey ": an argument of " (car sh) " not known sized")))
								(arg-set (λ (as) (foldr (λ (_ s) (list 'ws_prSet 'ws_setSet s)) 'sx_nilSet as)))
								(lsized (let loop ((ps szs) (as as))
									(if (null? ps) '(La1i sx_lsizedZ)
										(list 'Lsyl 'anl (apply-hyps 'sx_lsizedCons (list '(La1i ws_setSet) (list 'La1i (arg-set (cdr as))) (car ps) (loop (cdr ps) (cdr as))))))))
								(s-set (list 'ax_mp (sym "sym_" (mm (car sh)) "_nat") 'ws_natSet))
								(node (list 'Lsyl 'anl (apply-hyps 'sx_sizedNode (list (list 'La1i s-set) (list 'La1i (arg-set as)) lsized))))
								(pf (list 'sylc abI (list 'La1i (list 'sx_nodeSet s-set (arg-set as))) (if (= n 0) node (list 'exp node)))))
							(if (= m 0) (list 'ax_mp 'tru pf) (curry m pf)))))
					(item (λ (m)
						(lets ((key (car m)) (is (append (cons (sym "sx_is" key) pvars) '(X)))
								(thm (sym "sx_is" key "Sized"))
								(isb (append pargs (list (reg 'X 'class))))
								(c-sized (env-thm env (sym "rec_sized" key)))
								(ind-pf (λ ()
									(let* ((ind (cons '!! (cons (sym "sx_is" key "Ind") (append bound (map (λ (ks) (hyp-pf (car ks) (cdr ks))) order)))))
											(e (list 'Lsyl abE ind)))
										(if (= n 0) e (curry (+ n 1) (list 'sylc e 'anr 'anl))))))
								(cls (cons (sym "sxt_" key) pvars))
								(mem (list 'Lsyl (cdr (el-names key)) (if (= n 0) 'sx_elOf '(Lsyl sx_elOf anr))))
								(gen (if (= n 0)
									(list '!! 'ax_gen 'x (list 'Lsyl thm mem))
									(curry n (list '!! 'iald 'x (list 'exp (apply-hyps thm (append (map (λ (i) (list 'Lsyl (acc n i) 'anl)) (iota1 n)) (list mem)))))))))
							(list
								(list 'pub (list 'theorem thm isb '() (implies (append prems (list is)) '(sx_sized X)))
									(cond
										(c-sized
											(cons '!! (cons (sym "rec_sized" key) (map binder-name (filter (λ (b) (eq? (binder-kind b) 'bound)) (caddr c-sized))))))
										((or (env-thm env (sym "sx_is" key "Ind")) (not (env-term env (sym "sx_is" key)))) (ind-pf))
										(else (fail no "type " key ": no induction to size it by"))))
								(list 'pub (list 'theorem (sym "sxt_" key "Sized") pargs '() (implies prems (sized-prem cls))) gen))))))
				(append-map item members)))

		# the declarations of 1 group, names its own types, tdecls all the types
		# heads of different members of a group of own types, pairwise
		(define (cross-pairs no names tdecls)
			(let loop ((ms (group-members no names tdecls)) (out '()))
				(if (null? ms)
					out
					(loop (cdr ms)
						# a head in 2 members is refused with the group's types
						(append out (append-map (λ (m) (append-map (λ (s) (map (λ (t) (list s t)) (remove (λ (t) (eq? s t)) (map car (caddr m))))) (map car (caddr (car ms))))) (cdr ms)))))))

		(define (type-items no env names tdecls ne)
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
						(cond
							((env-term env (sym "sx_is" gkey)) '())
							(tagged (append (group-induction gkey members pvars pmap order kinds-of arity ne)
								(member-invs no gkey members pvars pmap order kinds-of arity)))
							(else (induction gkey pvars pmap (caddr m) (λ (sh) (kinds-of m sh)) (rule-order (caddr m))))))
					# sizes are for recursion: a unit importing bootstrap/sx/export/rec
					(if (env-term env 'sxx_allSized) (sized-items no env gkey members pvars pmap order kinds-of arity) '()))))

		# --Symbols of the own types, their distinctness within each type and across a group's members (CROSS)

		# the head pairs (S T) whose sym_S_ne_T this export makes
		(define (ne-pairs env types cross)
			(lets ((pairs (append-map
							(λ (t)
								(let loop ((hs (map car (sx-type-shapes t))) (out '()))
									(if (null? hs) (reverse out)
										(loop (cdr hs) (append (reverse (map (λ (h) (list (car hs) h)) (cdr hs))) out)))))
							types))
					(pairs (fold (λ (acc p) (if (or (member p acc) (member (list (cadr p) (car p)) acc)) acc (append acc (list p)))) '() (append pairs cross))))
				(remove (λ (p) (or (env-thm env (sym "sym_" (mm (car p)) "_ne_" (mm (cadr p)))) (env-thm env (sym "sym_" (mm (cadr p)) "_ne_" (mm (car p))))))
					pairs)))

		(define (symbol-items no types pairs)
			(lets ((heads (fold (λ (acc t) (fold (λ (acc sh) (if (assq (car sh) acc) acc (append acc (list (cons (car sh) (length (cdr sh))))))) acc (sx-type-shapes t))) '() types))
					(made (sx-symbol-decls (map (λ (h) (list (car h) (cdr h))) heads))))
				(if (string? made) (fail no made))
				(let ((nes (sx-sym-ne-decls pairs))) (if (string? nes) (fail no nes)) (append made nes))))

		# --Functions

		(define (fn-of fns name) (or (find (λ (f) (eq? (sx-fn-name f) name)) fns) (error "sx-export: no function" name)))

		# the def of f with its function parameters at fpmap ((FP . G) ...), in f's order: f__at_G..; mangled
		# names have __ only before p or t, so __at_ and __K parse back
		(define (instance-suffix f fpmap)
			(apply string-append (map (λ (p) (string-append "__at_" (symbol->string (mm (cdr (assq p fpmap)))))) (sx-fn-fn-params f))))
		(define (def-name f fpmap) (sym (mm (sx-fn-name f)) (instance-suffix f fpmap)))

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

		(define (occurs? x e) (or (eq? x e) (and (pair? e) (any (λ (a) (occurs? x a)) (cdr e)))))
		(define (subst-term e m) (cond ((assoc e m) => cdr) ((pair? e) (cons (car e) (map (λ (a) (subst-term a m)) (cdr e)))) (else e)))

		# a recursive function's 1 argument: its N arguments packed, and the Jth of them
		(define (pack ts) (if (null? (cdr ts)) (car ts) (list 'ws_pr (car ts) (pack (cdr ts)))))
		(define (unpack t n) (if (= n 1) (list t) (cons (cadr t) (unpack (caddr t) (- n 1)))))
		# a run makes each recursive call it gets to; the value of F says nothing of one it does not use, which may not end
		(define (fail-unused no f arg)
			(fail no "function " (sx-fn-name f) ": a run makes the recursive call "
				(cons (sx-fn-name f) (unpack arg (length (value-params f)))) ", but its value does not use it"))
		(define (proj j n X) (cond ((= n 1) X) ((= j 1) (list 'ws_fst X)) (else (proj (- j 1) (- n 1) (list 'ws_snd X)))))
		# G -> proj A = proj B from G -> A = B; G -> proj (pack ts) = t_j
		(define (proj-cong j n pf) (cond ((= n 1) pf) ((= j 1) (list 'Lsyl 'ws_fstEq pf)) (else (proj-cong (- j 1) (- n 1) (list 'Lsyl 'ws_sndEq pf)))))
		(define (proj-pr j ts)
			(cond
				((null? (cdr ts)) '(La1i mEqId))
				((= j 1) '(La1i ws_fstPr))
				(else (list 'mEqTrd (proj-cong (- j 1) (- (length ts) 1) '(La1i ws_sndPr)) (proj-pr (- j 1) (cdr ts))))))

		# --Congruence: G_d -> e = e' (kind c) or (e <-> e') (w) along leaves ((TERM . PROOF at G_0) ...), with
		# the rules TABLE of (bootstrap sx rec gen), d the conditions of ws_if pushed

		(define wff-cong '((wceq Teqeqd c c) (wn noteqd w) (wa aneqd w w) (or oreqd w w) (wi imeqd w w) (wb bieqd w w)))
		(define (has-leaf? e leaves) (or (and (assoc e leaves) #t) (and (pair? e) (any (λ (a) (has-leaf? a leaves)) (cdr e)))))
		(define (down d) (if (= d 0) 'Lid (fold (λ (p _) (list 'Lsyl p 'anl)) 'anl (iota1 (- d 1)))))
		(define (at d p) (if (= d 0) p (list 'Lsyl p (down d))))
		(define (chain lem ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl lem (car ps)) (cdr ps)))
		(define (cong-walk no table leaves e kind d)
			(define (args as kinds)
				(apply append
					(mapn (λ (a k)
							(cond
								((not (eq? k '-)) (list (cong-walk no table leaves a k d)))
								((has-leaf? a leaves) (fail no "a fixed argument varies: " a))
								(else '())))
						as kinds)))
			(cond
				((assoc e leaves) => (λ (l) (at d (cdr l))))
				((not (has-leaf? e leaves)) (if (eq? kind 'w) 'biidd '(La1i mEqId)))
				((eq? (car e) 'ws_if)
					(list 'sxx_ifCd (cong-walk no table leaves (cadr e) 'w d)
						(cong-walk no table leaves (caddr e) 'c (+ d 1)) (cong-walk no table leaves (cadddr e) 'c (+ d 1))))
				((assq (car e) wff-cong) => (λ (h) (cons (cadr h) (args (cdr e) (cddr h)))))
				((get table (car e) #f) => (λ (r) (chain (car r) (args (cdr e) (cdr r)))))
				(else (fail no "no congruence for " (car e)))))

		(define (close-hyps n pf) (if (= n 0) (list 'ax_mp 'tru pf) (curry n pf)))

		# --Sethood: G -> ws_isSet E by rules (HEAD LEMMA K ...), K s (a set premise) or - (none); a def's
		# NAMESet is in TABLE under that name, whose key no term has
		(define set-rules (append '((ws_fst sxx_fstSet s) (ws_snd sxx_sndSet s) (ws_if sxx_ifSet - s s)) rec-set-rules))
		(define (env-set-rule env h)
			(let ((t (env-term env h)))
				(and t
					(any
						(λ (nm)
							(let ((s (env-thm env nm)))
								(and s (null? (cadddr s)) (= (length (caddr s)) (length (term-args t)))
									(let count ((c (list-ref s 4)) (k 0))
										(if (and (pair? c) (eq? (car c) 'wi))
											(count (caddr c) (+ k 1))
											(and (or (= k 0) (= k (length (term-args t))))
												(cons h (cons nm (map (λ (_) (if (= k 0) '- 's)) (term-args t))))))))))
						(list (sym h "_set") (sym h "Set"))))))
		(define (env-unfold env e)
			(let ((d (env-term env (car e))))
				(and d (eq? (car d) 'def) (list-ref d 5) (null? (list-ref d 4)) (all (λ (b) (eq? (binder-kind b) 'reg)) (caddr d))
					(subst-term (list-ref d 5) (mapn cons (map binder-name (caddr d)) (cdr e))))))
		# LEAVES ((TERM . PROOF) ...), the proofs of G -> ws_isSet TERM; #false when no rule applies
		# REC (G . LEMMA): rec_app G T by LEMMA T, ws_isSet (rec_app G T)
		(define (set-walk env table leaves e . rec)
			(let go ((e e))
				(cond
					((assoc e leaves) => cdr)
					((not (pair? e)) #f)
					((and (pair? rec) (eq? (car e) 'rec_app) (equal? (cadr e) (caar rec))) (list 'La1i (list '! (cdar rec) (caddr e))))
					((or (let ((r (get table (sym (car e) "Set") #f))) (and r (cons (car e) r))) (assq (car e) set-rules) (env-set-rule env (car e)))
						=> (λ (r)
							(and (= (length (cdr e)) (length (cddr r)))
								(let ((ps (mapn (λ (a k) (if (eq? k 's) (go a) 'none)) (cdr e) (cddr r))))
									(and (all (λ (p) p) ps) (apply-hyps (cadr r) (filter (λ (p) (not (eq? p 'none))) ps)))))))
					((env-unfold env e) => go)
					(else #f))))
		# TABLE with the sethood H_set of each def H in ITEMS
		(define (register-sets table items)
			(fold
				(λ (table it)
					(let ((d (cadr it)))
						(if (and (eq? (car d) 'theorem) (null? (cadddr d)) (pair? (list-ref d 4)) (memq (car (list-ref d 4)) '(wi ws_isSet)))
							(let count ((c (list-ref d 4)) (k 0))
								(cond
									((eq? (car c) 'wi) (count (caddr c) (+ k 1)))
									((and (pair? (cadr c)) (eq? (sym (car (cadr c)) "_set") (cadr d)) (or (= k 0) (= k (length (cdr (cadr c))))))
										(put table (sym (car (cadr c)) "Set") (cons (cadr d) (map (λ (_) (if (= k 0) '- 's)) (cdr (cadr c))))))
									(else table)))
							table)))
				table items))
		# NAMESet (FORMALS): ws_isSet X1 -> .. -> ws_isSet (NAME FORMALS), when the walk proves it; (values ITEMS TABLE)
		(define (set-items env table name formals value)
			(lets ((n (length formals))
					(pf (set-walk env table (mapn (λ (x j) (cons x (acc n j))) formals (iota1 n)) value)))
				(if (not pf)
					(values '() table)
					(values
						(list (list 'pub (list 'theorem (sym name "Set") (map (λ (x) (reg x 'class)) formals) '()
								(implies (map (λ (x) (list 'ws_isSet x)) formals) (list 'ws_isSet (cons name formals))))
							(close-hyps n pf)))
						(put table (sym name "Set") (cons (sym name "Set") (map (λ (_) 's) formals)))))))

		# def NAME, its congruence NAMEEq when it has arguments, and its sethood NAMESet; (values ITEMS TABLE)
		(define (def-items no env table name formals value)
			(lets ((d (list 'pub (list 'def name (map (λ (x) (reg x 'class)) formals) '(class ()) '() value) #f)) (n (length formals))
					(its table
						(if (= n 0)
							(values (list d) table)
							(lets ((ys (map (λ (j) (sym "Y" j)) (iota1 n)))
									(eq (sym name "Eq"))
									(stmt (implies (mapn (λ (x y) (list 'wceq x y)) formals ys) (list 'wceq (cons name formals) (cons name ys))))
									(pf (curry n (cong-walk no table (mapn (λ (x j) (cons x (acc n j))) formals (iota1 n)) value 'c 0))))
								(values (list d (list 'pub (list 'theorem eq (map (λ (x) (reg x 'class)) (append formals ys)) '() stmt) pf))
									(put table name (cons eq (map (λ (_) 'c) formals)))))))
					(sits table (set-items env table name formals value)))
				(values (append its sits) table)))

		# --Translation: a body as MM0 terms over X1 .., (values VALUE HELPERS REC? NOTES), HELPERS ((NAME
		# FORMALS VALUE TYPE) ...) in order, TYPE an SX type or #f, NOTES ((NODE . TERM) ...) the term of a let's value, of a
		# match's scrutinee and, for a leaf with a helper, ((C . CALL) ...). A recursive body is a spine of conditions
		# without recursive calls; a part with calls is a helper of the calls' results C1 .. (a leaf), applied
		# to (rec_app R ARGS)

		(define (translate no fns f fpmap)
			(lets ((name (def-name f fpmap))
					(xs (map (λ (j) (sym "X" j)) (iota1 (length (value-params f)))))
					(self (cons f fpmap)))
				(define (self? e) (and (eq? (car e) 'call) (equal? (call-target fns (cadr e) (cddr e) fpmap) self)))
				(define (has-self? e)
					(case (car e)
						((call) (or (self? e) (any has-self? (value-args (fn-of fns (cadr e)) (cddr e)))))
						((pcall con) (any has-self? (cddr e)))
						((let) (or (has-self? (list-ref e 3)) (has-self? (list-ref e 4))))
						((if equal) (any has-self? (cdr e)))
						((match) (or (has-self? (cadr e)) (any (λ (arm) (has-self? (cadr arm))) (cdddr e))))
						(else #f)))
				(define (mentions? e vars)
					(case (car e)
						((var) (and (memq (cadr e) vars) #t))
						((call pcall con) (any (λ (a) (and (pair? a) (not (eq? (car a) 'fn)) (mentions? a vars))) (cddr e)))
						((let) (or (mentions? (list-ref e 3) vars) (mentions? (list-ref e 4) (remove (λ (v) (eq? v (cadr e))) vars))))
						((if equal) (any (λ (a) (mentions? a vars)) (cdr e)))
						((match)
							(or (mentions? (cadr e) vars)
								(any (λ (arm) (mentions? (cadr arm) (remove (λ (v) (memq v (pat-vars (car arm)))) vars))) (cdddr e))))
						(else #f)))
				# the recursive calls of a leaf in order, BOUND the variables bound in it
				(define (self-calls e bound)
					(case (car e)
						((call)
							(if (self? e)
								(let ((as (value-args f (cddr e))))
									(cond
										((any has-self? as) (fail no "function " (sx-fn-name f) ": a recursive call in a recursive call's argument"))
										((any (λ (a) (mentions? a bound)) as)
											(fail no "function " (sx-fn-name f) ": a recursive call's argument uses a value bound after a recursive call"))
										(else (list e))))
								(append-map (λ (a) (self-calls a bound)) (value-args (fn-of fns (cadr e)) (cddr e)))))
						((pcall con) (append-map (λ (a) (self-calls a bound)) (cddr e)))
						((let) (append (self-calls (list-ref e 3) bound) (self-calls (list-ref e 4) (cons (cadr e) bound))))
						((if equal) (append-map (λ (a) (self-calls a bound)) (cdr e)))
						((match) (append (self-calls (cadr e) bound) (append-map (λ (arm) (self-calls (cadr arm) (append (pat-vars (car arm)) bound))) (cdddr e))))
						(else '())))
				# ST (HELPERS-NEWEST-FIRST K NOTES)
				(define (note e x st) (list (car st) (cadr st) (cons (cons e x) (caddr st))))
				# a helper of the formals its value uses
				(define (helper hname fs value ty st)
					(let ((fs (filter (λ (x) (occurs? x value)) fs)))
						(values (cons hname fs) (list (cons (list hname fs value ty) (car st)) (cadr st) (caddr st)))))
				# a let's helper f_x (the checker refuses a let name twice in 1 function), a scrutinee's or leaf's
				# f__K; at an instance, f_x__at_G .. and f__K__at_G ..
				(define (let-name x st) (values (sym (mm (sx-fn-name f)) "_" (mm x) (instance-suffix f fpmap)) st))
				(define (num-name st)
					(values (sym (mm (sx-fn-name f)) "__" (+ (cadr st) 1) (instance-suffix f fpmap)) (list (car st) (+ (cadr st) 1) (caddr st))))
				(define (tr-list es env fs calls st)
					(if (null? es) (values '() st)
						(lets ((a st (tr (car es) env fs calls st)) (rest st (tr-list (cdr es) env fs calls st))) (values (cons a rest) st))))
				(define (tr e env fs calls st)
					(case (car e)
						((var) (values (cdr (assq (cadr e) env)) st))
						((con) (lets ((as st (tr-list (cddr e) env fs calls st))) (values (cons (sym "sx_" (mm (cadr e))) as) st)))
						((call)
							(cond
								((assoc e calls) => (λ (c) (values (cdr c) st)))
								(else
									(lets ((target (call-target fns (cadr e) (cddr e) fpmap))
											(as st (tr-list (value-args (car target) (cddr e)) env fs calls st)))
										(values (cons (def-name (car target) (cdr target)) as) st)))))
						((pcall) (lets ((as st (tr-list (cddr e) env fs calls st))) (values (cons (mm (cdr (assq (cadr e) fpmap))) as) st)))
						((let)
							(lets ((v st (tr (list-ref e 3) env fs calls st)) (hname st (let-name (cadr e) st))
									(h st (helper hname fs v (caddr e) st)) (st (note e h st)))
								(tr (list-ref e 4) (cons (cons (cadr e) h) env) fs calls st)))
						((if)
							(lets ((c st (cond-of (cadr e) env fs calls st)) (bs st (tr-list (cddr e) env fs calls st)))
								(values (list 'ws_if c (car bs) (cadr bs)) st)))
						((equal) (lets ((c st (cond-of e env fs calls st))) (values (list 'ws_if c '(sx_True) '(sx_False)) st)))
						((match) (tr-match e env fs calls st (λ (b env st) (tr b env fs calls st))))
						(else (error "sx-export: not a body" e))))
				(define (tr-match e env fs calls st arm-tr)
					(lets ((v st (tr (cadr e) env fs calls st))
							(t st (if (or (eq? (car (cadr e)) 'var) (symbol? v))
									(values v st)
									(lets ((hname st (num-name st))) (helper hname fs v (caddr e) st))))
							(st (note e t st)))
						(let arms ((as (cdddr e)) (st st))
							(lets ((test (pat-test (car (car as)) t))
									(body st (arm-tr (cadr (car as)) (append (pat-binds (car (car as)) t) env) st)))
								(if (or (null? (cdr as)) (eq? test #t))
									(values body st)
									(lets ((rest st (arms (cdr as) st))) (values (list 'ws_if test body rest) st)))))))
				# the wff of a Bool condition: A = B for an equality, else C = sx_True
				(define (cond-of e env fs calls st)
					(if (eq? (car e) 'equal)
						(lets ((ab st (tr-list (cdr e) env fs calls st))) (values (cons 'wceq ab) st))
						(lets ((c st (tr e env fs calls st))) (values (list 'wceq c '(sx_True)) st))))
				(define (pure? e)
					(case (car e)
						((var) #t)
						((con pcall) (all pure? (cddr e)))
						((call) (all pure? (value-args (fn-of fns (cadr e)) (cddr e))))
						(else #f)))
				# a term of calls and constructors takes its recursive calls in place, else a helper of their results
				(define (leaf e env st)
					(let ((calls (fold (λ (acc c) (if (member c acc) acc (append acc (list c)))) '() (self-calls e '()))))
						(let loop ((cl calls) (ts '()) (st st))
							(if (pair? cl)
								(lets ((as st (tr-list (value-args f (cddr (car cl))) env xs '() st)))
									(loop (cdr cl) (cons (list 'rec_app 'R (pack as)) ts) st))
								(let ((ts (reverse ts)))
									(if (or (null? calls) (pure? e))
										(tr e env xs (mapn cons calls ts) st)
										(lets ((cs (map (λ (j) (sym "C" j)) (iota1 (length calls))))
												(v st (tr e env (append xs cs) (mapn cons calls cs) st))
												(hname st (num-name st))
												(app st (helper hname (append xs cs) v #f st))
												(st (note e (mapn cons cs ts) st))
												(lost (find (λ (c) (not (memq (car c) app))) (zip cons cs ts)))
												(_ (if lost (fail-unused no f (caddr (cdr lost))))))
											(values (subst-term app (mapn cons cs ts)) st))))))))
				(define (spine e env st)
					(if (not (has-self? e))
						(tr e env xs '() st)
						(case (car e)
							((if)
								(if (has-self? (cadr e))
									(leaf e env st)
									(lets ((c st (cond-of (cadr e) env xs '() st)) (a st (spine (caddr e) env st)) (b st (spine (cadddr e) env st)))
										(values (list 'ws_if c a b) st))))
							((let)
								(if (has-self? (list-ref e 3))
									(leaf e env st)
									(lets ((v st (tr (list-ref e 3) env xs '() st)) (hname st (let-name (cadr e) st))
											(h st (helper hname xs v (caddr e) st)) (st (note e h st)))
										(spine (list-ref e 4) (cons (cons (cadr e) h) env) st))))
							((match) (if (has-self? (cadr e)) (leaf e env st) (tr-match e env xs '() st spine)))
							(else (leaf e env st)))))
				(check-name no "function" (sx-fn-name f))
				(lets ((rec (has-self? (sx-fn-body f)))
						(env0 (mapn (λ (p x) (cons (car p) x)) (value-params f) xs))
						(st0 (list '() 0 '())))
					(if (and rec (null? xs)) (fail no "recursive function " (sx-fn-name f) " without arguments"))
					(lets ((v st (if rec (spine (sx-fn-body f) env0 st0) (tr (sx-fn-body f) env0 xs '() st0))))
						(values v (reverse (car st)) rec (caddr st))))))

		# --Recursive functions through (bootstrap sx rec gen): the measure natv of a Nat parameter that every call
		# takes to an sx_arg1 chain of it, f_step guarded by that parameter's type

		(define (ok? r) (eq? (car r) 'ok))

		# the recursive calls of a step body in (bootstrap sx rec gen)'s order: ((GUARD . ARG) ...)
		# as (bootstrap sx rec gen) finds them: ENV's defs applied to an argument with R unfolded, a condition with R in it
		# no guard
		(define (has-R? e) (or (eq? e 'R) (and (pair? e) (any has-R? (cdr e)))))
		(define (rec-inline env e)
			(if (pair? e)
				(let ((e (cons (car e) (map (λ (a) (rec-inline env a)) (cdr e)))))
					(cond ((and (any has-R? (cdr e)) (env-unfold env e)) => (λ (u) (rec-inline env u))) (else e)))
				e))
		# where E has them, with nothing unfolded: the calls that a run makes
		(define (rec-calls e g)
			(let walk ((e e) (g g))
				(cond
					((not (pair? e)) '())
					((and (eq? (car e) 'rec_app) (eq? (cadr e) 'R)) (list (cons g (caddr e))))
					((eq? (car e) 'ws_if)
						(append (walk (cadr e) g)
							(if (has-R? (cadr e))
								(append (walk (caddr e) g) (walk (cadddr e) g))
								(append (walk (caddr e) (list 'wa g (cadr e))) (walk (cadddr e) (list 'wa g (list 'wn (cadr e))))))))
					(else (append-map (λ (a) (walk a g)) (cdr e))))))
		(define (rec-sites env e g) (rec-calls (rec-inline env e) g))
		# SITE is what is left of CALL: the same argument, under the same guard or more
		(define (site-of? call site)
			(and (equal? (cdr call) (cdr site))
				(let loop ((g (car site))) (or (equal? g (car call)) (and (pair? g) (eq? (car g) 'wa) (loop (cadr g)))))))

		# K where T is sx_arg1^K P, K > 0, else #f
		(define (arg1-depth T P) (let loop ((T T) (k 0)) (cond ((equal? T P) (and (> k 0) k)) ((and (pair? T) (eq? (car T) 'sx_arg1)) (loop (cadr T) (+ k 1))) (else #f))))

		(define (b0-b1 h) (cond ((eq? h 'sym_B0) 0) ((eq? h 'sym_B1) 1) (else #f)))

		# G -> sx_isNat Q, from the facts or from Q's parent and its head
		(define (nat-fact w ctx Q)
			(or (ctx-fact ctx (list 'sx_isNat Q))
				(and (pair? Q) (eq? (car Q) 'sx_arg1)
					(let ((h (head-of w ctx (cadr Q))) (n (nat-fact w ctx (cadr Q))))
						(and h n (b0-b1 (car h)) (list 'sylc (list '!! (sym "sxx_natArg" (b0-b1 (car h))) 'a) n (cdr h)))))))

		# G -> pNat (natv A) /\ paLT (natv A) (natv P), A sx_arg1^K P
		(define (natv-lt w ctx P k)
			(let loop ((i 1) (Q P) (prev #f))
				(if (> i k)
					(list 'ok prev)
					(let ((h (head-of w ctx Q)) (nq (nat-fact w ctx Q)))
						(cond
							((not nq) (list 'fail (str "no Nat fact for " Q)))
							((not h) (list 'need Q))
							((b0-b1 (car h))
								(let ((step (list 'sylc (list '!! (sym "rec_natvArg" (b0-b1 (car h))) 'a) nq (cdr h))))
									(loop (+ i 1) (list 'sx_arg1 Q) (if prev (list 'sylc 'sxx_ltTr step prev) step))))
							(else (list 'fail (str "the measure does not decrease at " Q ", of head " (car h)))))))))

		# the parameter J every call takes to an argument sx_argK of, measured by sx_size; #f when none
		(define arg-heads '(sx_arg1 sx_arg2 sx_arg3 sx_arg4 sx_arg5 sx_arg6 sx_arg7 sx_arg8))
		(define (size-measure sites n)
			(find
				(λ (j)
					(all (λ (s)
							(let loop ((t (list-ref (unpack (cdr s) n) (- j 1))))
								(and (pair? t) (memq (car t) arg-heads) (pair? (cdr t)) (null? (cddr t))
									(or (equal? (cadr t) (proj j n 'X)) (loop (cadr t))))))
						sites))
				(iota1 n)))

		(define (subterm? a e) (or (equal? a e) (and (pair? e) (any (λ (x) (subterm? a x)) (cdr e)))))
		# the natv measure parameter J and per call its depth, with PRED? also pred for nat_pred P under P /= Z (C's
		# decrease): (J K ...), or #f
		(define (natv-measure f sites n pred?)
			(let ((nats (filter (λ (j) (eq? (cadr (list-ref (value-params f) (- j 1))) 'Nat)) (iota1 n))))
				(any (λ (j)
						(let ((ks (map (λ (s)
										(let ((t (list-ref (unpack (cdr s) n) (- j 1))) (P (proj j n 'X)))
											(if (and pred? (equal? t (list 'nat_pred P))
													(or (subterm? (list 'wn (list 'wceq (list 'sx_head P) '(sym_Z))) (car s))
														(subterm? (list 'wn (list 'wceq P '(sx_Z))) (car s))))
												'pred
												(arg1-depth t P))))
									sites)))
							(and (all (λ (k) k) ks) (cons j ks))))
					nats)))
		# the same in every unit: ('natv J K ..) by depths, else ('size . J), else ('natv J ..) with pred, or #f
		(define (rec-measure f sites n)
			(cond
				((natv-measure f sites n #f) => (λ (m) (cons 'natv m)))
				((size-measure sites n) => (λ (j) (cons 'size j)))
				((natv-measure f sites n #t) => (λ (m) (cons 'natv m)))
				(else #f)))

		# f_dec<i>: GUARD /\ z = ARG -> pNat M[z] /\ paLT M[z] M[x]
		(define (dec-proof no w name site j n k)
			(lets ((cx '((X . (cv x))))
					(g (subst-term (car site) cx)) (t (subst-term (cdr site) cx))
					(P (proj j n '(cv x)))
					(zt (list 'wceq '(cv z) t))
					(r (solve w (ctx-of w (list (list 'wa g zt)))
						(λ (ctx)
							(let ((core (natv-lt w ctx P k)))
								(if (ok? core)
									(list 'ok (apply-hyps 'rec_mdT
										(list (list 'Lsyl 'natvEq (list 'mEqTrd (proj-cong j n (ctx-fact ctx zt)) (proj-pr j (unpack t n))))
											'(La1i mEqId) (cadr core))))
									core))))))
				(if (ok? r) (cadr r) (fail no "function " name ": a recursive call that does not decrease: " (cadr r)))))

		# --Typing: fTy (T.. X..): <parameter types> -> <result type> (f X..), fNz: .. -> ~ f X.. = sx_Z for a
		# Nat+ result; local hTy (hNz) per helper h. A function's INFO (LEMMA CVARS FORMALS HYPS K NZ): K the
		# result's class, sxx_natP for Nat+, a type variable's class variable or (sxt_T ..); NZ fNz or #f

		(define natP '(sxx_natP))

		# the wff E e. K as the type's predicate
		(define (class-pred K E)
			(cond
				((equal? K natP) (list 'sx_isNat E))
				((symbol? K) (list 'wcel E K))
				(else (append (cons (sym "sx_is" (strip-n (car K) 4)) (cdr K)) (list E)))))

		# G -> class-pred K E from G -> E e. K
		(define (from-mem K pf)
			(cond ((equal? K natP) (list 'Lsyl 'sxx_natPE1 pf)) ((symbol? K) pf) (else (list 'Lsyl (cdr (el-names (strip-n (car K) 4))) pf))))

		# G -> ws_isSet E from G -> H, H a type fact of E
		(define (set-of-fact w h pf)
			(cond
				((eq? (car h) 'wcel) (list 'Lsyl 'sxx_elSet pf))
				((assq (car h) (cdr (assq 'infos w))) => (λ (i) (list 'Lsyl 'sx_indSet (if (list-ref i 5) (list 'Lsyl 'anl pf) pf))))
				(else (error "sx-export: no sethood of" h))))

		# G -> (H[A] <-> H[B]) from G -> A = B, H a type fact of 1 term
		(define (fact-cong no w h pf)
			(cond
				((eq? (car h) 'wcel) (list 'Lsyl 'sxx_elEq pf))
				((assq (car h) (cdr (assq 'infos w))) => (λ (i) (list 'Lsyl (if (list-ref i 5) (sym (car h) "Cong") 'sx_indCong) pf)))
				(else (fail no "typing: no congruence of " (car h)))))

		(define (match-ty pat ty sub vars)
			(cond
				((not sub) #f)
				((memq pat vars) (let ((b (assq pat sub))) (cond ((not b) (cons (cons pat ty) sub)) ((equal? (cdr b) ty) sub) (else #f))))
				((symbol? pat) (and (eq? pat ty) sub))
				((and (pair? ty) (eq? (car pat) (car ty)) (= (length pat) (length ty))) (fold (λ (s pt) (match-ty (car pt) (cdr pt) s vars)) sub (zip cons (cdr pat) (cdr ty))))
				(else #f)))

		(define (plain-ty ty) (if (eq? ty 'Nat+) 'Nat ty))

		# the type variables an instance's function arguments fix: ((TVAR . TYPE) ...)
		(define (instance-sub no fns f fpmap)
			(fold
				(λ (sub b)
					(lets ((pty (cadr (assq (car b) (sx-fn-params f)))) (g (fn-of fns (cdr b)))
							(gty (append (map cadr (value-params g)) (list (plain-ty (sx-fn-result g))))))
						(if (or (pair? (sx-fn-tvars g)) (pair? (sx-fn-fn-params g)))
							(fail no "typing of " (sx-fn-name f) ": the function argument " (sx-fn-name g) " is polymorphic or takes functions"))
						(or (match-ty (cons '-> (map plain-ty (cdr pty))) (cons '-> gty) sub (sx-fn-tvars f))
							(fail no "typing of " (sx-fn-name f) ": the function argument " (sx-fn-name g) " does not fit " pty))))
				'() fpmap))

		# (INFO PMAP SUB) of f at fpmap
		(define (fn-info no fns f fpmap)
			(lets ((name (def-name f fpmap))
					(sub (instance-sub no fns f fpmap))
					(tvs (remove (λ (t) (assq t sub)) (sx-fn-tvars f)))
					(cvars (if (null? tvs) '() (param-vars tvs)))
					(pmap (mapn cons tvs cvars))
					(xs (map (λ (j) (sym "X" j)) (iota1 (length (value-params f)))))
					(hyps (mapn (λ (p x) (type-pred (subst-type (cadr p) sub) x pmap)) (value-params f) xs))
					(K (if (eq? (sx-fn-result f) 'Nat+) natP (type-class (subst-type (sx-fn-result f) sub) pmap))))
				(list (list (sym name "Ty") cvars xs hyps K (and (equal? K natP) (sym name "Nz"))) pmap sub)))

		# G -> E e. K' from G -> E e. K, or #f
		(define (subsume K K2 pf)
			(cond
				((equal? K K2) pf)
				((and (equal? K natP) (equal? K2 '(sxt_Nat))) (list 'Lsyl 'sx_isNat_el (list 'Lsyl 'sxx_natPE1 pf)))
				((and (equal? K natP) (eq? K2 'nz)) (list 'Lsyl 'sxx_natPE2 pf))
				(else #f)))

		# the class of a term by a fact of CTX or its call's typing, or #f
		(define (known-class w ctx E)
			(or
				(any (λ (f)
						(let ((F (car f)))
							(and (pair? F) (pair? (cdr F)) (equal? (last F #f) E)
								(if (eq? (car F) 'wcel) (caddr F) ((cdr (assq 'class-of-pred w)) F)))))
					(car ctx))
				((cdr (assq 'typeof w)) w ctx E)))

		# TSUB with the type variables of the hypotheses HYPS of FORMALS at ARGS, by the arguments' classes
		(define (infer-tvars w ctx hyps formals args tsub cvars)
			(fold
				(λ (sub hx)
					(lets ((h (car hx)) (x (cdr hx)) (a (cdr (assq x (mapn cons formals args))))
							(pat (if (eq? (car h) 'wcel) (caddr h) ((cdr (assq 'class-of-pred w)) h)))
							(kn (and pat (any (λ (v) (and (not (assq v sub)) (occurs? v pat))) cvars) (known-class w ctx a))))
						(or (and kn (match-ty pat kn sub cvars)) sub)))
				tsub
				(map (λ (h) (cons h (last h #f))) (filter (λ (h) (and (pair? h) (memq (last h #f) formals))) hyps))))

		# the world's call: E a call of a function or helper with INFO in TYS
		(define (call-goal tys w ctx E K)
			(let ((info (and (pair? E) (symbol? (car E)) (assq (car E) tys))))
				(cond
					((not info) #f)
					((eq? (cadr info) 'inline) (tymem w ctx (subst-term (list-ref info 3) (mapn cons (list-ref info 2) (cdr E))) K))
					(else
					(lets ((info (cdr info)) (lemma (car info)) (cvars (cadr info)) (kres (list-ref info 4)) (nz (list-ref info 5))
							(tsub (cond ((equal? kres natP) '()) ((or (eq? K 'nz) (equal? K natP)) #f) (else (match-ty kres K '() cvars))))
							(tsub (and tsub (infer-tvars w ctx (cadddr info) (caddr info) (cdr E) tsub cvars))))
						(and tsub
							(lets ((sub (append tsub (mapn cons (caddr info) (cdr E))))
									(hyps (map (λ (h) (subst-term h sub)) (cadddr info))))
								(if (any (λ (v) (and (not (assq v tsub)) (any (λ (h) (occurs? v h)) hyps))) cvars)
									# an argument's class may come from a split
									(let ((p (let need-in ((as (cdr E)))
												(any (λ (a) (and (not (known-class w ctx a)) (or (need-path w ctx a) (and (pair? a) (need-in (cdr a)))))) as))))
										(if p (list 'need p) (list 'fail (str "typing: the type variables of " (car E) " are not determined"))))
									(seq (map (λ (h) (prove-hyp w ctx h)) hyps)
										(λ (pfs)
											(let ((ty (apply-hyps lemma pfs)))
												(cond
													((not (equal? kres natP)) (list 'ok (if (symbol? kres) ty (list 'Lsyl (car (el-names (strip-n (car kres) 4))) ty))))
													((equal? K natP) (list 'ok (list 'sylc 'sxx_natPI ty (apply-hyps nz pfs))))
													((eq? K 'nz) (list 'ok (apply-hyps nz pfs)))
													((equal? K '(sxt_Nat)) (list 'ok (list 'Lsyl 'sx_isNat_el ty)))
													(else (list 'fail (str "typing: " (car E) " is a Nat+, not of " K)))))))))))))))

		# the class of a call E by its INFO in TYS, its type variables by its arguments', or #f
		(define (typeof-of tys w ctx E)
			(let ((t (and (pair? E) (symbol? (car E)) (assq (car E) tys))))
				(and t
					(lets ((info (cdr t)))
						(if (eq? (car info) 'inline)
							(list-ref info 3)
							(lets ((cvars (cadr info)) (K (list-ref info 4))
									(sub (infer-tvars w ctx (cadddr info) (caddr info) (cdr E) '() cvars)))
								(and (not (any (λ (v) (and (not (assq v sub)) (occurs? v K))) cvars))
									(subst-term K sub))))))))

		(define (with-calls w tys call typeof)
			(cons (cons 'call call) (cons (cons 'typeof typeof) w)))

		(define (thm-binders cvars xs) (append (map (λ (v) (reg v 'class)) cvars) (map (λ (x) (reg x 'class)) xs)))

		# G -> φ of the hypotheses' context to h1 -> .. -> φ
		(define (hyps-ctx w hyps) (ctx-of w (if (null? hyps) '((wtru)) hyps)))

		(define (typing-thms name info vis pf)
			(lets ((cvars (cadr info)) (formals (caddr info)) (hyps (cadddr info)) (K (list-ref info 4)) (E (cons name formals)))
				(cons (list vis (list 'theorem (car info) (thm-binders cvars formals) '() (implies hyps (class-pred K E))) (close-hyps (length hyps) (from-mem K pf)))
					(if (list-ref info 5)
						(list (list vis (list 'theorem (list-ref info 5) (thm-binders cvars formals) '() (implies hyps (list 'wn (list 'wceq E '(sx_Z)))))
							(close-hyps (length hyps) (list 'Lsyl 'sxx_natPE2 pf))))
						'()))))

		# fTy (and fNz) of the def NAME FORMALS = VALUE, or a message
		(define (typing-items w tys name info value vis)
			(lets ((cvars (cadr info)) (formals (caddr info)) (hyps (cadddr info)) (K (list-ref info 4))
					(w (with-calls w tys (λ (w ctx E K) (call-goal tys w ctx E K)) (λ (w ctx E) (typeof-of tys w ctx E))))
					(r (solve w (hyps-ctx w hyps) (λ (cx) (tymem w cx value K)))))
				(if (not (eq? (car r) 'ok))
					(str (cadr r))
					(typing-thms name info vis (cadr r)))))

		# the typing of a recursive f (n arguments packed, unary def RNAME): local RNAMETyP (T..) {x y}:
		# x ec. {y | TY(y) -> RNAME y e. K} by rec_ind, then fTy from it
		(define (rec-typing-items no w table tys name rname info body sites)
			(lets ((cvars (cadr info)) (xs (caddr info)) (hyps (cadddr info)) (K (list-ref info 4)) (n (length xs))
					(thyps (take hyps n)) (prems (drop hyps n))
					(ty-of (λ (Y) (conj (append (mapn (λ (h j) (subst-term h (list (cons (list-ref xs (- j 1)) (proj j n Y))))) thyps (iota1 n)) prems))))
					(Q (λ (Y) (list 'wi (ty-of Y) (list 'wcel (list rname Y) K))))
					(P (list 'cab 'y (Q '(cv y))))
					(tyP (sym rname "TyP"))
					(cong (λ (pf) (cong-walk no table (list (cons '(cv y) pf)) (Q '(cv y)) 'w 0)))
					(fL (list (sym rname "_L")))
					(IH (list 'wal 'z (list 'wi (list 'iterEdge 'z 'x fL) (list 'welc 'z P))))
					(ns (length sites))
					(xsites (map (λ (s) (cons (subst-term (car s) '((X . (cv x)))) (subst-term (cdr s) '((X . (cv x)))))) sites))
					# a type fact of each argument at TS, then TY(pack TS) and its sethood
					(ty-at (λ (w ctx ts k)
						(seq (append (mapn (λ (h x t) (prove-hyp w ctx (subst-term h (list (cons x t))))) thyps xs ts) (map (λ (h) (prove-hyp w ctx h)) prems))
							(λ (all-pfs)
								(lets ((pfs (take all-pfs n))
										(facts (mapn (λ (h x t) (subst-term h (list (cons x t)))) thyps xs ts))
										(sets (mapn (λ (h pf) (set-of-fact w h pf)) facts pfs))
										(ty (if (= n 1) (car pfs)
											(let ((ps (mapn (λ (h pf j) (list 'mpbird (fact-cong no w h (proj-pr j ts)) pf)) facts pfs (iota1 n))))
												(fold (λ (acc p) (list 'iand acc p)) (car ps) (cdr ps)))))
										(ty (fold (λ (acc p) (list 'iand acc p)) ty (drop all-pfs n)))
										(set (let loop ((ss sets)) (if (null? (cdr ss)) (car ss) (list 'sylc 'ws_prSet (car ss) (loop (cdr ss)))))))
									(k ty set))))))
					(rec-call (λ (w ctx E K2)
						(and (pair? E) (eq? (car E) 'rec_app) (equal? (cadr E) (list (sym rname "_G")))
							(lets ((t (caddr E))
									(i (let loop ((ss xsites) (i 1))
										(cond ((null? ss) #f) ((and (equal? (cdr (car ss)) t) (eq? (car (eval-wff w ctx (car (car ss)))) 't)) i) (else (loop (cdr ss) (+ i 1)))))))
								(if (not i)
									(list 'fail (str "typing: no call site of " rname " at " t))
									(lets ((guard (cadr (eval-wff w ctx (car (list-ref xsites (- i 1))))))
											(sel (let loop ((k ns) (p (list 'sylc 'rec_csI1 (list 'Lsyl guard 'anl) 'anr))) (if (<= k i) p (loop (- k 1) (list 'Lsyl 'rec_csI2 p)))))
											(h2 (list 'exp (list 'Lsyl (list 'bi2i (list '! (sym rname "_Lat") 'w 'x)) sel))))
										(ty-at w ctx (unpack t n)
											(λ (ty set)
												(let* ((ihat (list '!! 'sxx_ihAt 'z 'w (ctx-fact ctx IH) h2 set))
														(res (list 'Lmpd ty (list 'Lsyl (list '!! 'sx_abE 'y 'v (cong 'Lid)) ihat)))
														(pf (subsume K K2 res)))
													(if pf (list 'ok pf) #f))))))))))
					(w2 (with-calls w tys
						(λ (w ctx E K2) (or (rec-call w ctx E K2) (call-goal tys w ctx E K2)))
						(λ (w ctx E) (if (and (pair? E) (eq? (car E) 'rec_app) (equal? (cadr E) (list (sym rname "_G")))) K (typeof-of tys w ctx E)))))
					(body (subst-term body (list (cons 'X '(cv x)) (cons 'R (list (sym rname "_G"))))))
					(bty (solve w2 (ctx-of w2 (list IH (ty-of '(cv x)))) (λ (cx) (tymem w2 cx body K)))))
				(if (not (eq? (car bty) 'ok))
					(str (cadr bty))
					(lets ((bty (cadr bty))
							(feq (list 'sylc (sym rname "_eq") '(La1i ws_setSet) (list 'Lsyl 'sxx_elSet bty)))
							(main (list 'mpbird (list 'Lsyl 'sxx_elEq feq) bty))
							(hw (list 'Lsyl (fold (λ (p i) (list 'rec_csE (list '! (sym rname "_dec" i) 'x 'z) p)) 'rec_mzE (iota1 ns))
								(list 'bi1i (list '! (sym rname "_Lat") 'z 'x))))
							(h (list 'Lsyl (list 'bi2i (list '!! 'mBeta 'y (cong '(bi2i mSetEq)))) (list 'exp main)))
							(typ (list 'local (list 'theorem tyP (append (map (λ (v) (reg v 'class)) cvars) (list (list 'bound 'x 'set '()) (list 'bound 'y 'set '())))
									'() (list 'welc 'x P))
								(list '!! 'rec_ind 'x 'z hw (list '! (sym rname "_hM") 'x 'z) h)))
							(Y (pack xs))
							(ctx (hyps-ctx w hyps))
							(r (ty-at w ctx xs
								(λ (ty set)
									(let ((ha (list 'Lsyl (list '!! 'sx_abE 'y 'v (cong 'Lid))
												(list 'mpbid 'sxx_elEq (list 'La1i (list 'sx_elOf (append (cons '! (cons tyP cvars)) '(a y))))))))
										(list 'ok (list 'Lmpd ty (list 'Lsyl (list '!! 'eex 'a ha) set))))))))
						(if (not (eq? (car r) 'ok))
							(str (cadr r))
							(cons typ (typing-thms name info 'pub (cadr r))))))))

		# INFO of fn-info for a polymorphic f that recurses on a size or calls one that needs it: with sxx_allSized of each type variable
		(define (sized-info env fns f fpmap value rec info tys)
			(lets ((n (length (value-params f))) (xs (map (λ (j) (sym "X" j)) (iota1 n))))
				(if (and info (pair? (cadr info))
						(or (and rec (let ((m (rec-measure f (rec-sites env (subst-term value (mapn (λ (x j) (cons x (proj j n 'X))) xs (iota1 n))) '(wtru)) n)))
									(and m (eq? (car m) 'size))))
							(any (λ (c) (let ((t (assq (def-name (car c) (cdr c)) tys))) (and t (has-prem? (list-ref (cdr t) 3)))))
								(body-calls fns (sx-fn-body f) fpmap))))
					(with-prems info)
					info)))
		# the class of helper H of f with INFO, and its info at a class: its formals' types, the let's or scrutinee's type, a leaf's f's
		(define (helper-info h info pmap sub)
			(lets ((hname (car h)) (fs (cadr h)) (xs (caddr info))
					(hyps (append-map
						(λ (x)
							(let ((j (index-of x xs)))
								(if j
									(list (list-ref (cadddr info) (- j 1)))
									(let ((c (class-pred (list-ref info 4) x)))
										(if (list-ref info 5) (list c (list 'wn (list 'wceq x '(sx_Z)))) (list c))))))
						fs))
					(K (if (cadddr h) (type-class (subst-type (cadddr h) sub) pmap) (list-ref info 4)))
					# the premises of the type variables a call can fix
					(hprems (filter (λ (p) (any (λ (h) (occurs? (cadr p) h)) (cons K hyps))) (drop (cadddr info) (length xs))))
					(hvars (filter (λ (v) (any (λ (h) (occurs? v h)) (cons K hyps))) (cadr info))))
				(values K (λ (K) (list (sym hname "Ty") hvars fs (append hyps hprems) K (and (equal? K natP) (sym hname "Nz")))))))

		# the items of 1 function and its helpers; TABLE with their congruences, TYS with their typing:
		# (values ITEMS TABLE TYS); DEP? only the defs a dep's export makes here, a recursive one's step for (bootstrap sx rec gen)'s
		(define (fn-decls no env w fns f fpmap table tys typing dep?)
			(lets ((name (def-name f fpmap))
					(n (length (value-params f)))
					(xs (map (λ (j) (sym "X" j)) (iota1 n)))
					(value helpers rec _ (translate no fns f fpmap))
					(fi (if typing (fn-info no fns f fpmap) (list #f '() '())))
					(pmap (cadr fi)) (sub (caddr fi))
					(info (sized-info env fns f fpmap value rec (car fi) tys))
					(typed (λ (r what) (if (string? r) (fail no "typing of " what ": " r) r))))
				# a helper's typing, a Nat as Nat+ if it is one
				(define (helper-typing h tys)
					(lets ((hname (car h)) (fs (cadr h)) (K hinfo (helper-info h info pmap sub))
							(nz (and (equal? K '(sxt_Nat)) (typing-items w tys hname (hinfo natP) (caddr h) 'local)))
							(its (if (pair? nz) nz (typing-items w tys hname (hinfo K) (caddr h) 'local))))
						# a helper needing its caller's facts, as a head its arm tested, is typed inline at each call
						(if (string? its)
							(values '() (cons (list hname 'inline fs (caddr h) K) tys))
							(values its (cons (cons hname (hinfo (if (pair? nz) natP K))) tys)))))
				(let loop ((hs helpers) (items '()) (table table) (tys tys))
					(if (pair? hs)
						(lets ((h (car hs)) (its table (def-items no env table (car h) (cadr h) (caddr h)))
								(tits tys (if typing (helper-typing h tys) (values '() tys))))
							(loop (cdr hs) (append items its tits) table tys))
						(if (not rec)
							(lets ((its table (def-items no env table name xs value))
									(tits (if typing (typed (typing-items w tys name info value 'pub) (sx-fn-name f)) '())))
								(values (append items its tits) table (if typing (cons (cons name info) tys) tys)))
							# (bootstrap sx rec gen)'s f__rc_.. names: no let helper f_x or instance has __r
							(lets ((rname (sym name "__rc"))
									(px (mapn (λ (x j) (cons x (proj j n 'X))) xs (iota1 n)))
									(sites (rec-sites env (subst-term value px) '(wtru)))
									(calls (rec-calls value '(wtru)))
									(packed (λ (c) (cons (subst-term (car c) px) (subst-term (cdr c) px))))
									(lost (find (λ (c) (not (any (λ (s) (site-of? (packed c) s)) sites))) calls))
									(_ (if lost (fail-unused no f (cdr lost))))
									# natv of a Nat parameter, else sx_size of any, C's decreases picked by 'auto
									(rm (or (and (rec-measure f (map packed calls) n) (rec-measure f sites n))
										(fail no "function " (sx-fn-name f) ": no parameter that every recursive call takes to a part of it, "
											"sx_arg1^K or nat_pred of a Nat, sx_argK of sx_argK .. of any")))
									(m (and (eq? (car rm) 'natv) (cdr rm)))
									(j (if m (car m) (cdr rm)))
									(P (proj j n 'X))
									(body (list 'ws_if (list (if m 'sx_isNat 'sx_sized) P) (subst-term value px) '(mz)))
									(sites (rec-sites env body '(wtru)))
									(decs (cond (dep? '()) (m (mapn (λ (s k) (if (eq? k 'pred) 'auto (dec-proof no w (sx-fn-name f) s j n k))) sites (cdr m))) (else 'auto)))
									(its (if dep?
											(list (list 'pub (list 'def (sym rname "_step") (list (reg 'R 'class) (reg 'X 'class)) '(class ()) '() body) #f))
											(let ((r (rec-fn-try env table rname body (list (if m 'natv 'sx_size) P) decs)))
												(if (and (pair? r) (eq? (car r) 'rec-refused)) (fail no "function " (sx-fn-name f) ": " (cdr r)) r))))
									(step-set (sym rname "_stepSet"))
									# C's walk does not see the helpers of this export
									(its (if (or dep? (any (λ (it) (eq? (cadr (cadr it)) step-set)) its))
											its
											(let ((pf (set-walk env table '((X . Lid)) (subst-term body (list (cons 'R (list (sym rname "_G")))))
														(cons (list (sym rname "_G")) (sym rname "_set")))))
												(if pf
													(append its
														(list (list 'pub (list 'theorem step-set (list (reg 'X 'class)) '()
																(list 'wi '(ws_isSet X) (list 'ws_isSet (list (sym rname "_step") (list (sym rname "_G")) 'X))))
															pf)))
													its))))
									(has-step-set (any (λ (it) (eq? (cadr (cadr it)) step-set)) its))
									# a call through the graph folded back, for the evaluator
									(its (if dep? its
											(append its
												(list (list 'pub (list 'theorem (sym rname "_app") (list (reg 'X 'class)) '()
														(list 'wceq (list 'rec_app (list (sym rname "_G")) 'X) (list rname 'X)))
													'mEqId)))))
									(table (put (put table rname (list (sym rname "Eq") 'c)) (sym rname "Set") (list (sym rname "_set") '-)))
									(wrap table
										(lets ((wrap table (def-items no env table name xs (list rname (pack xs))))
												(st (list (sym rname "_step") (list (sym rname "_G")) (pack xs)))
												(m (if has-step-set n (+ n 1)))
												(set-of (λ (k) (acc m k)))
												(pset (let loop ((k 1)) (if (= k n) (set-of n) (list 'sylc 'ws_prSet (set-of k) (loop (+ k 1)))))))
											(values
												(append wrap
													(list (list 'pub
														(list 'theorem (sym name "_eq") (map (λ (x) (reg x 'class)) xs) '()
															(implies (append (map (λ (x) (list 'ws_isSet x)) xs) (if has-step-set '() (list (list 'ws_isSet st))))
																(list 'wceq (cons name xs) st)))
														(curry m (list 'sylc (sym rname "_eq") pset (if has-step-set (list 'Lsyl step-set pset) (set-of m)))))))
												table)))
									(tits (if typing (typed (rec-typing-items no w table tys name rname info body sites) (sx-fn-name f)) '())))
								(values (append items its wrap tits) table (if typing (cons (cons name info) tys) tys))))))))

		# F as an export into ENV has it: (values VALUE HELPERS REC? NOTES INFO TYS), TYS with the typings of F and its helpers
		(define (fn-exported no env fns f fpmap tys)
			(lets ((value helpers rec notes (translate no fns f fpmap))
					(fi (fn-info no fns f fpmap))
					(info (sized-info env fns f fpmap value rec (car fi) tys))
					(tys (fold
							(λ (tys h)
								(lets ((K hinfo (helper-info h info (cadr fi) (caddr fi))) (there? (λ (end) (env-thm env (sym (car h) end)))))
									(cons
										(cond ((there? "Nz") (cons (car h) (hinfo natP))) ((there? "Ty") (cons (car h) (hinfo K)))
											(else (list (car h) 'inline (cadr h) (caddr h) K)))
										tys)))
							tys helpers)))
				(values value helpers rec notes info (cons (cons (def-name f fpmap) info) tys))))

		# the defs to make: ((F . FPMAP) ...), callees first; a function may call itself, not 2 each other
		(define (fn-order no fns own roots theirs)
			(let loop ((todo roots) (done '()) (path '()))
				(cond
					((null? todo) done)
					((member (car todo) done) (loop (cdr todo) done path))
					# a dep's function without function parameters, or a dep's instance, is the dep's
					((or (and (null? (cdr (car todo))) (not (memq (car (car todo)) own))) (member (car todo) theirs)) (loop (cdr todo) done path))
					(else
						(let* ((f (car (car todo))) (fpmap (cdr (car todo))) (here (cons (def-name f fpmap) path))
								(callees (remove (λ (c) (equal? c (car todo))) (body-calls fns (sx-fn-body f) fpmap))))
							(cond
								((find (λ (c) (memq (def-name (car c) (cdr c)) here)) callees)
									=> (λ (c) (fail no "mutual recursion of " (sx-fn-name f) " and " (sx-fn-name (car c)))))
								(else
									(let ((done (loop callees done here)))
										(loop (cdr todo) (if (member (car todo) done) done (append done (list (car todo)))) path)))))))))

		# --Bridges of a group's nested member M, as IrList__Ty, and its instance, (IrList Ty): sx_isMInst
		# M to the instance by the group's induction, sx_isMMem back by the instance's type's; each case by W

		# a member's TYPE when it is nested, an instance of a type outside the group NAMES, else #f
		(define (nested-type m names) (let ((t (cadr m))) (and (pair? t) (not (memq (car t) names)) t)))

		# G -> C of an induction's hypothesis H1 -> .. -> Hm -> C, C: con e. P
		(define (bridge-hyp no w h)
			(let loop ((h h) (hs '()))
				(if (eq? (car h) 'wi)
					(loop (caddr h) (cons (cadr h) hs))
					(lets ((hs (reverse hs)) (r (solve w (hyps-ctx w hs) (λ (cx) (tymem w cx (cadr h) (caddr h))))))
						(if (eq? (car r) 'ok) (close-hyps (length hs) (cadr r)) (fail no "bridge of a nested member: " (cadr r)))))))

		(define (bridge-items no env w names tdecls made)
			(lets ((members (group-members no names tdecls))
					(params (cadr (assq (car names) tdecls)))
					(pvars (param-vars params)) (pmap (mapn cons params pvars))
					(pargs (append (map (λ (v) (reg v 'class)) pvars) (list (reg 'X 'class))))
					(decl (λ (n) (or (any (λ (it) (and (eq? (cadr (cadr it)) n) (cadr it))) made) (env-thm env n) (fail no "no induction " n))))
					(own-class (λ (m) (if (nested-type m names) (type-class (cadr m) pmap) (cons (sym "sxt_" (car m)) pvars))))
					# IND's proof of its conclusion at SUB, its class binders to classes
					(by-ind (λ (ind sub)
						(let ((d (decl ind)))
							(cons '!! (cons ind (append (map binder-name (filter (λ (b) (eq? (binder-kind b) 'bound)) (caddr d)))
								(map (λ (h) (bridge-hyp no w (subst-term (cadr h) sub))) (cadddr d)))))))))
				(append-map
					(λ (m)
						(lets ((key (car m)) (J (car (cadr m))) (Kg (own-class m)) (Km (cons (sym "sxt_" key) pvars))
								(is (append (cons (sym "sx_is" key) pvars) '(X)))
								(jd (decl (sym "sx_is" (mm J) "Ind")))
								(jps (param-vars (cadr (assq J tdecls))))
								(_ (if (not (any (λ (b) (eq? (binder-name b) 'P)) (caddr jd))) (fail no "type " J ": its instance " key " in a group of 2 recursive groups"))))
							(list
								(list 'pub (list 'theorem (sym "sx_is" key "Inst") pargs '() (list 'wi is (class-pred Kg 'X)))
									(from-mem Kg (by-ind (sym "sx_is" key "Ind") (mapn (λ (m k) (cons (sym "P" k) (own-class m))) members (iota1 (length members))))))
								(list 'pub (list 'theorem (sym "sx_is" key "Mem") pargs '() (list 'wi (class-pred Kg 'X) is))
									(from-mem Km (by-ind (sym "sx_is" (mm J) "Ind") (cons (cons 'P Km) (mapn cons jps (cdr Kg)))))))))
					(filter (λ (m) (nested-type m names)) members))))

		# --The prover's world (bootstrap sx export prove) over all the types; KNOWN? tells a theorem in the unit

		(define (strip-sym s) (let ((cs (string->list (symbol->string s)))) (string->symbol (list->string (drop cs 4)))))

		(define (make-world no tdecls type-objs known?)
			(lets ((infos (append-map
						(λ (g)
							(let* ((members (group-members no g tdecls)) (tagged (pair? (cdr members))))
								(map (λ (m)
										(let ((key (car m)) (params (cadr (assq (car g) tdecls))))
											(list (sym "sx_is" key) key params (caddr m) (λ (sh) (list-ref (cadddr m) (- (index-of sh (caddr m)) 1))) tagged (nested-type m g))))
									members)))
						(type-groups type-objs)))
					(info-of (λ (key) (find (λ (i) (eq? (cadr i) key)) infos)))
					(class-info (λ (K) (and (pair? K) (find (λ (i) (eq? (car K) (sym "sxt_" (cadr i)))) infos))))
					(cons-of (append-map (λ (i) (map (λ (sh) (cons (sym "sx_" (mm (car sh))) (sym "sym_" (mm (car sh))))) (list-ref i 3))) infos)))
				(list
					(cons 'infos infos)
					(cons 'inv
						(λ (F)
							(let ((i (and (pair? F) (assq (car F) infos))))
								(and i (or (not (list-ref i 5)) (known? (sym (car F) "Inv"))) (= (length (cdr F)) (+ (length (list-ref i 2)) 1))
									(let ((as (take (cdr F) (length (list-ref i 2)))))
										(cons (sym (car F) "Inv")
											(inv-disjuncts (cadr i) as (mapn cons (list-ref i 2) as) (list-ref i 3) (list-ref i 4) (last F #f))))))))
					(cons 'ne
						(λ (s t)
							(let ((a (sym s "_ne_" (strip-sym t))) (b (sym t "_ne_" (strip-sym s))))
								(cond ((known? a) a) ((known? b) (list 'sxn_necom b)) (else #f)))))
					(cons 'con (λ (h) (cond ((assq h cons-of) => cdr) (else #f))))
					(cons 'derive
						(λ (F)
							(cond
								((and (pair? F) (eq? (car F) 'wcel) (equal? (caddr F) '(sxx_natP)))
									(list (cons (list 'sx_isNat (cadr F)) 'sxx_natPE1) (cons (list 'wn (list 'wceq (cadr F) '(sx_Z))) 'sxx_natPE2)))
								((and (pair? F) (eq? (car F) 'wcel) (class-info (caddr F)))
									=> (λ (i) (list (cons (append (cons (car i) (cdr (caddr F))) (list (cadr F))) (cdr (el-names (cadr i)))))))
								((and (pair? F) (eq? (car F) 'welc)) (list (cons (list 'wcel (list 'cv (cadr F)) (caddr F)) 'sx_elOf)))
								(else '()))))
					(cons 'class
						(λ (K)
							(let ((i (class-info K)))
								(and i (let ((el (el-names (cadr i)))) (list (λ (E) (append (cons (car i) (cdr K)) (list E))) (car el) (cdr el)))))))
					(cons 'class-of-pred
						(λ (h)
							(let ((i (and (pair? h) (assq (car h) infos))))
								(and i (cons (sym "sxt_" (cadr i)) (take (cdr h) (length (list-ref i 2))))))))
					(cons 'intro
						(λ (K E)
							(lets ((i (class-info K))
									(sh (and i (pair? E) (find (λ (sh) (eq? (sym "sx_" (mm (car sh))) (car E))) (list-ref i 3)))))
								(and sh
									(lets ((pmap (mapn cons (list-ref i 2) (cdr K))) (lemma (sym (car i) "_" (mm (car sh)))))
										# a constant's type parameters, which no premise fixes when the goal does not
										(cons (if (and (null? (cdr E)) (pair? (cdr K))) (cons '! (cons lemma (cdr K))) lemma)
											(apply append
												(mapn (λ (a ty kd j)
														(cons (if (pair? kd) (append (cons (sym "sx_is" (cadr kd)) (cdr K)) (list a)) (type-pred ty a pmap))
															(if (and (canonical-b0? (cadr i) sh) (= j 1)) (list (list 'wn (list 'wceq a '(sx_Z)))) '())))
													(cdr E) (cdr sh) ((list-ref i 4) sh) (iota1 (length (cdr E)))))))))))
					(cons 'call (λ (w ctx E K) #f))
					(cons 'typeof (λ (w ctx E) #f))
					(cons 'sized
						(λ (w ctx E)
							(let ((prem (λ (T) (ctx-fact ctx (sized-prem T)))))
								(any (λ (f) (and (pair? (car f)) (assq (car (car f)) infos) (equal? (last (car f) #f) E) (fact-sized (car f) (cdr f) prem)))
									(car ctx)))))
					(cons 'all-sized (λ (w ctx K) (class-sized K (λ (T) (ctx-fact ctx (sized-prem T))))))
					# a nested member's class and its instance's: the other's predicate and the lemma from it
					(cons 'twin
						(λ (K)
							(let ((i (class-info K)))
								(if (and i (pair? (list-ref i 6)))
									(let ((gen (type-class (list-ref i 6) (mapn cons (list-ref i 2) (cdr K)))) (l (sym (car i) "Mem")))
										(and (known? l) (cons (λ (E) (class-pred gen E)) l)))
									(any (λ (i)
											(lets ((ps (list-ref i 2)) (l (sym (car i) "Inst"))
													(sub (and (pair? (list-ref i 6)) (known? l) (match-ty (type-class (list-ref i 6) (map (λ (p) (cons p p)) ps)) K '() ps))))
												(and sub (all (λ (p) (assq p sub)) ps)
													(cons (λ (E) (append (cons (car i) (map (λ (p) (cdr (assq p sub))) ps)) (list E))) l))))
										infos))))))))

		# the congruence rules of the encoding, the types and the deps' functions and instances ((F . FPMAP) ...)
		(define (base-table env w tdecls dep-fns)
			(rec-cong-add rec-cong-table
				(append
					'((sx_head sx_headEq c) (natv natvEq c) (wcel sxx_elEq c -))
					(map (λ (k) (list (sym "sx_arg" k) (sym "sxx_arg" k "Eq") 'c)) (iota1 max-arity))
					(map (λ (i) (append (list (car i) (if (list-ref i 5) (sym (car i) "Cong") 'sx_indCong)) (map (λ (_) '-) (list-ref i 2)) '(c)))
						(cdr (assq 'infos w)))
					(append-map (λ (t) (map (λ (sh) (cons (sym "sx_" (mm (car sh))) (cons (sym "sx_" (mm (car sh)) "_eq") (map (λ (_) 'c) (cdr sh)))))
							(filter (λ (sh) (pair? (cdr sh))) (caddr t))))
						tdecls)
					(map (λ (c) (let ((d (def-name (car c) (cdr c)))) (cons d (cons (sym d "Eq") (map (λ (_) 'c) (value-params (car c)))))))
						(filter (λ (c) (and (pair? (value-params (car c))) (env-thm env (sym (def-name (car c) (cdr c)) "Eq")))) dep-fns)))))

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
				# a name of 2 programs is 1 type or function in the export: refused before and after renaming
				(for-each
					(λ (c) (cond ((duplicate (cdr c)) => (λ (n) (fail no "2 " (car c) " of the program and its deps are named " n)))))
					(list (cons "types or functions" (map car table))
						(cons "types or functions, after the prefixes," (map cdr table))))
				# a type's free names renamed, not its type parameters or variables VS
				(define (ty t vs)
					(cond
						((symbol? t) (if (memq t vs) t (rn t)))
						((eq? (car t) '->) (cons '-> (map (λ (u) (ty u vs)) (cdr t))))
						(else (cons (rn (car t)) (map (λ (u) (ty u vs)) (cdr t))))))
				(define (body e vs)
					(case (car e)
						((call) (cons 'call (cons (rn (cadr e)) (map (λ (a) (if (eq? (car a) 'fn) (list 'fn (rn (cadr a))) (body a vs))) (cddr e)))))
						((pcall con) (cons (car e) (cons (cadr e) (map (λ (a) (body a vs)) (cddr e)))))
						((let) (list 'let (cadr e) (ty (caddr e) vs) (body (list-ref e 3) vs) (body (list-ref e 4) vs)))
						((if equal) (cons (car e) (map (λ (a) (body a vs)) (cdr e))))
						((match) (cons 'match (cons (body (cadr e) vs) (cons (ty (caddr e) vs) (map (λ (arm) (list (car arm) (body (cadr arm) vs))) (cdddr e))))))
						(else e)))
				(define (prog-of p)
					(list 'sx-program '()
						(map (λ (t) (list 'type (rn (sx-type-name t)) (sx-type-params t)
								(map (λ (sh) (cons (car sh) (map (λ (u) (ty u (sx-type-params t))) (cdr sh)))) (sx-type-shapes t))))
							(sx-program-types p))
						(map (λ (f)
								(let ((vs (sx-fn-tvars f)))
									(list 'fn (rn (sx-fn-name f)) vs (map (λ (x) (list (car x) (ty (cadr x) vs))) (sx-fn-params f))
										(ty (list-ref f 4) vs) (sx-fn-fn-params f) (body (sx-fn-body f) vs) (list-ref f 7))))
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
							(own (sx-program-fns prog))
							(typing (or (< (length opts) 3) (caddr opts))))
						(for-each
							(λ (t) (if (not (env-term env (sym "sx_is" (mm (sx-type-name t))))) (fail no "type " (sx-type-name t) " of a dep is not exported in the imports")))
							theirs)
						(for-each
							(λ (f) (if (and (null? (sx-fn-fn-params f)) (not (env-term env (mm (sx-fn-name f)))))
								(fail no "function " (sx-fn-name f) " of a dep is not exported in the imports")))
							(append-map sx-program-fns deps))
						(for-each (λ (t) (check-name no "type" (sx-type-name t))) mine)
						(let* ((tdecls (map (λ (t) (list (sx-type-name t) (sx-type-params t) (sx-type-shapes t))) (append theirs mine)))
								(own-heads (append-map (λ (t) (map car (sx-type-shapes t))) mine))
								(in-env? (λ (p) (or (env-thm env (sym "sym_" (mm (car p)) "_ne_" (mm (cadr p)))) (env-thm env (sym "sym_" (mm (cadr p)) "_ne_" (mm (car p)))))))
								# a cross pair of 2 deps' heads is named also by the group, sym_S_ne_T__at_G (no mangled head has
								# __a): another program may make the same pair
								(foreign (append-map
										(λ (g)
											(let ((ps (remove (λ (p) (or (memq (car p) own-heads) (memq (cadr p) own-heads) (in-env? p))) (cross-pairs no g tdecls)))
													(gkey (car (car (group-members no g tdecls)))))
												(map (λ (p) (cons p (sym "sym_" (mm (car p)) "_ne_" (mm (cadr p)) "__at_" gkey))) ps)))
										(type-groups mine)))
								(pairs (ne-pairs env mine (remove (λ (p) (assoc p foreign)) (append-map (λ (g) (cross-pairs no g tdecls)) (type-groups mine)))))
								(ne (λ (s t)
										(let ((a (sym "sym_" (mm s) "_ne_" (mm t))) (b (sym "sym_" (mm t) "_ne_" (mm s)))
												(known? (λ (s t) (or (env-thm env (sym "sym_" (mm s) "_ne_" (mm t))) (member (list s t) pairs)))))
											(cond
												((assoc (list s t) foreign) => cdr)
												((assoc (list t s) foreign) => (λ (e) (list 'sxn_necom (cdr e))))
												((known? s t) a)
												((known? t s) (list 'sxn_necom b))
												(else (fail no "no lemma " a))))))
								(types (append-map (λ (g) (type-items no env g tdecls ne)) (type-groups mine)))
								(insts (λ (p) (map (λ (i) (cons (fn-of fns (cadr i)) (caddr i))) (sx-program-instances p))))
								(dep-insts (append-map insts deps))
								(roots (append
										(map (λ (f) (cons f '())) (filter (λ (f) (null? (sx-fn-fn-params f))) own))
										(insts prog)))
								(order (fn-order no fns own roots dep-insts))
								(syms (append (symbol-items no mine pairs)
										(map (λ (e) (let ((it (car (sx-sym-ne-decls (list (car e))))))
												(list (car it) (cons 'theorem (cons (cdr e) (cddr (cadr it)))) (caddr it))))
											foreign)))
								(names (map (λ (it) (cadr (cadr it))) (append syms types)))
								(w (make-world no tdecls (append theirs mine) (λ (s) (or (env-thm env s) (memq s names)))))
								(bridges (append-map (λ (g) (bridge-items no env w g tdecls types)) (type-groups mine)))
								(types (append types bridges))
								(names (append names (map (λ (it) (cadr (cadr it))) bridges)))
								(w (make-world no tdecls (append theirs mine) (λ (s) (or (env-thm env s) (memq s names)))))
								(dep-fns (filter (λ (f) (null? (sx-fn-fn-params f))) (append-map sx-program-fns deps)))
								# the deps' defs in ENV are the ones their export makes
								(_ (let* ((titems (append-map (λ (g) (type-items no env g tdecls ne)) (type-groups theirs)))
											(dfns (append-map sx-program-fns deps))
											(fitems (let loop ((cs (fn-order no fns dfns (append (map (λ (f) (cons f '())) dep-fns) dep-insts) '())) (items '()) (table (base-table env w tdecls '())))
													(if (null? cs)
														items
														(lets ((its table _ (fn-decls no env w fns (car (car cs)) (cdr (car cs)) table '() #f #t)))
															(loop (cdr cs) (append items its) table))))))
										(for-each
											(λ (it)
												(let ((d (cadr it)))
													(if (and (eq? (car d) 'def) (not (let ((old (env-term env (cadr d)))) (and old (alpha-decl? d old)))))
														(fail no "def " (cadr d) " of a dep is not in the imports as the dep's export makes it"))))
											(append titems fitems))))
								# 'best: what NO would refuse in a typed run, a string
								(attempt (λ (run) (call/cc (λ (k) (run (λ (m) (k m)))))))
								(tys (if typing
										(append-map
											(λ (c)
												(lets ((f fpmap c) (info (λ (no) (car (fn-info no fns f fpmap))))
														(i (if (best? typing) (attempt info) (info no))))
													(cond
														((not (and (pair? i) (env-thm env (car i)))) '())
														((has-prem? (env-thm env (car i))) (list (cons (def-name f fpmap) (with-prems i))))
														(else (list (cons (def-name f fpmap) i))))))
											(append (map (λ (f) (cons f '())) dep-fns) dep-insts))
										'()))
								(decls (λ (no f table tys typing)
										(lets ((its table tys (fn-decls no env w fns (car f) (cdr f) table tys typing #f))) (list its table tys))))
								# (ITEMS . DROPS), DROPS ((NAME . why it is untyped) ...) under 'best
								(defs (let loop ((cs order) (items '()) (table (register-sets (base-table env w tdecls (append (map (λ (f) (cons f '())) dep-fns) dep-insts)) (append syms types))) (tys tys) (drops '()))
										(if (null? cs)
											(cons items (reverse drops))
											(lets ((r why (if (best? typing)
														(let ((r (attempt (λ (no2) (decls no2 (car cs) table tys #t)))))
															(if (string? r) (values (decls no (car cs) table tys #f) r) (values r #f)))
														(values (decls no (car cs) table tys typing) #f))))
												(loop (cdr cs) (append items (car r)) (cadr r) (caddr r)
													(if why (cons (cons (def-name (car (car cs)) (cdr (car cs))) why) drops) drops)))))))
							(if (eq? typing 'drops) (cdr defs) (fresh-items no env (append syms types (car defs)))))))))

		# the world of an export of PROG with PREFIX that is in ENV: (values FNS ORDER W TABLE), ORDER the functions, its deps' too,
		# callees first, TABLE the congruences of cong-walk
		(define (sx-exported no env prog prefix dep-prefixes)
			(lets ((prog (renamed no prog prefix dep-prefixes))
					(all-progs (append (sx-program-deps prog) (list prog)))
					(types (append-map sx-program-types all-progs))
					(fns (append-map sx-program-fns all-progs))
					(roots (append (map (λ (f) (cons f '())) (filter (λ (f) (null? (sx-fn-fn-params f))) fns))
							(append-map (λ (p) (map (λ (i) (cons (fn-of fns (cadr i)) (caddr i))) (sx-program-instances p))) all-progs))))
				(lets ((tdecls (map (λ (t) (list (sx-type-name t) (sx-type-params t) (sx-type-shapes t))) types)) (order (fn-order no fns fns roots '()))
						(w (make-world no tdecls types (λ (s) (env-thm env s)))))
					(values fns order w (base-table env w tdecls order)))))

		(define (sx-export prog . opts) (λ (env param) (apply sx-export-items (cons env (cons prog opts)))))))
