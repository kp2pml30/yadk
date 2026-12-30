# `(by taut H ..)` proves a goal that follows from the statements of the hypotheses or steps H .. by propositional logic alone:
# what is no `→ ∧ ∨ ↔ ¬` is an atom. An H may be data too, `(F A ..)`, for a definition F without dummies: it is `F A .. ↔ VALUE`.
# `(by inst H a ..)` proves `G → P'` from H of `G0 → ∀ x .. P`, or of `∀ x .. P`, where
# P' is P with the set variables a .. for x .., and G0 follows from G as for `taut`; `(by exi H a ..)` proves `G → ∃ x .. P`
# from H of `G → P'`. A definition whose value is the `∀` or `∃` stands for it. For H of `inst` a statement too, as data: `(F A)`
# is short for a step of `F A → F A`. `(by subst)` proves `x = a ∧ .. → (P ↔ P')` for set variables, P' being P with a .. for x ..
(define-library (logic relation tactic)
	(import (owl toplevel)
		(core file)
		(mm0 env)
		(only (logic nat peano logic cong) congr-name)
		(prefix (only (logic algebra operation) F) logic/algebra/operation:)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:))
	(export F)
	(begin
		(define F (unit "logic/relation/tactic"))
		(import-unit F logic/algebra/operation:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(theorem F tc_weq ((G wff) (a b c d set) (h #"G → a = b") (k #"G → c = d")) #"G → (a =s c ↔ b =s d)"
			'(eqeqd (Lsyl (bi1i mSetEq) h) (Lsyl (bi1i mSetEq) k)))
		(theorem F tc_wel ((G wff) (a b c d set) (h #"G → a = b") (k #"G → c = d")) #"G → (a ∈_set c ↔ b ∈_set d)"
			'(bitrd (Lsyl elem_eq (Lsyl (bi1i mSetEq) h)) (Lsyl flip (Lsyl (bi1i mSetEq) k))))
		(theorem F tc_welc ((G wff) (a b set) (C D class) (h #"G → a = b") (k #"G → C = D")) #"G → (a ∈_class C ↔ b ∈_class D)"
			'(bitrd (Lsyl mem_at (Lsyl (bi1i mSetEq) h)) (Lsyl bCEval k)))
		(theorem F tc_wcel ((G wff) (A B C D class) (h #"G → A = B") (k #"G → C = D")) #"G → (A ∈ C ↔ B ∈ D)"
			'(!! exeqd x (aneqd (Lsyl Teqeq2 h) (Lsyl bCEval k))))
		(theorem F tc_inst ((bound x set) (a set) (G (wff x)) (q wff) (p (wff x)) (c #"x = a → (p ↔ q)") (h #"G → ∀ x p")) #"G → q"
			'(Lsyl (!! get x (Lsyl Lbi1 (Lsyl c (bi2i mSetEq)))) h))
		(theorem F tc_exi ((bound x set) (a set) (G (wff x)) (q wff) (p (wff x)) (c #"x = a → (p ↔ q)") (h #"G → q")) #"G → ∃ x p"
			'(Lsyl (!! put x (Lsyl Lbi2 (Lsyl c (bi2i mSetEq)))) h))

		(define (form? x head) (and (pair? x) (eq? (car x) head)))
		(define (statement ctx name) (let ((h (assq name (get ctx 'hyps '())))) (and h (cadr h))))
		# --Taut

		# What is known of e where each atom of `known`, ((ATOM TRUE? . PROOF) ..), is: (#true . PROOF) of `C → e`,
		# (#false . PROOF) of `C → ¬ e`, or (split . ATOM) for an atom that decides more
		(define (eval e known)
			(define (split? r) (eq? (car r) 'split))
			(cond
				((form? e 'wtru) '(#t La1i tru))
				((form? e 'wn)
					(let ((a (eval (cadr e) known)))
						(cond ((split? a) a) ((car a) (cons #f `(Lsyl notnot1 ,(cdr a)))) (else (cons #t (cdr a))))))
				((form? e 'wi)
					(lets ((a (eval (cadr e) known)) (b (eval (caddr e) known)))
						(cond
							((eq? (car a) #f) (cons #t `(Lsyl absurd ,(cdr a))))
							((eq? (car b) #t) (cons #t `(a1d ,(cdr b))))
							((split? a) a)
							((split? b) b)
							(else (cons #f `(Lmpd ,(cdr b) (Lsyl (Lsyl con3 Lmpcom) ,(cdr a))))))))
				((form? e 'wa)
					(lets ((a (eval (cadr e) known)) (b (eval (caddr e) known)))
						(cond
							((eq? (car a) #f) (cons #f `(Lsyl (con3 anl) ,(cdr a))))
							((eq? (car b) #f) (cons #f `(Lsyl (con3 anr) ,(cdr b))))
							((split? a) a)
							((split? b) b)
							(else (cons #t `(iand ,(cdr a) ,(cdr b)))))))
				((form? e 'or)
					(lets ((a (eval (cadr e) known)) (b (eval (caddr e) known)))
						(cond
							((eq? (car a) #t) (cons #t `(orld ,(cdr a))))
							((eq? (car b) #t) (cons #t `(orrd ,(cdr b))))
							((split? a) a)
							((split? b) b)
							(else (cons #f `(sylibr notor (iand ,(cdr a) ,(cdr b))))))))
				((form? e 'wb)
					(lets ((a (eval (cadr e) known)) (b (eval (caddr e) known)))
						(cond
							((split? a) a)
							((split? b) b)
							((and (car a) (car b)) (cons #t `(sylc bith ,(cdr a) ,(cdr b))))
							((car a) (cons #f `(Lmpd ,(cdr b) (Lsyl (Lsyl con3 (Lcom12 Lbi1)) ,(cdr a)))))
							((car b) (cons #f `(Lmpd ,(cdr a) (Lsyl (Lsyl con3 (Lcom12 Lbi2)) ,(cdr b)))))
							(else (cons #t `(sylc binth ,(cdr a) ,(cdr b)))))))
				((assoc e known) => cdr)
				(else (cons 'split e))))
		# (#true . PROOF) of `C → e`, or (#false ATOM ..), the atoms that are true where e is not; and how many more splits it may do. Without any left the 1st
		# value is (out)
		(define (decide e known left)
			(let ((r (eval e known)))
				(cond
					((eq? (car r) #t) (values r left))
					((eq? (car r) #f) (values (cons #f (map car (filter cadr known))) left))
					((= left 0) (values '(out) 0))
					(else
						(lets ((deeper (map (λ (k) (cons (car k) (cons (cadr k) `(anwl ,(cddr k))))) known))
								(yes left (decide e (cons (cons (cdr r) '(#t . anr)) deeper) (- left 1))))
							(if (eq? (car yes) #t)
								(lets ((no left (decide e (cons (cons (cdr r) '(#f . anr)) deeper) left)))
									(values (if (eq? (car no) #t) (cons #t `(! casesda _ ,(cdr r) ,e ,(cdr yes) ,(cdr no))) no) left))
								(values yes left)))))))

		# The same for a formula that takes more splits: `¬ e` is assumed, and each fact gives what follows from it. A fact is (e TRUE? N . PROOF) in the context of N
		# assumptions, where `anwl` lifts it to more of them. A large proof of a fact becomes an assumption by `tc_cut`, so it is there once
		(define most-nodes 12)
		(define (small? p left) (if (pair? p) (let ((l (small? (car p) left))) (and l (small? (cdr p) l))) (and (< 0 left) (if (null? p) left (- left 1)))))
		(define (lifted f n) (let loop ((k (caddr f)) (p (cdddr f))) (if (= k n) p (loop (+ k 1) `(anwl ,p)))))
		(define (fact e true? n p) (cons e (cons true? (cons n p))))
		# the facts that the fact f gives with what is known, or #false
		(define (consequences f known n)
			(lets ((e (car f)) (true? (cadr f)) (p (lifted f n)))
				(define (one x v . how) (list (fact x v n (append how (list p)))))
				(define (with side other table)
					(let ((r (eval side known)))
						(and (not (eq? (car r) 'split))
							(let ((h (assq (car r) table))) (if (cdr h) (list (fact other (cadr h) n (list (caddr h) p (cdr r)))) '())))))
				(define (either x to-b y to-a) (or (with x y to-b) (with y x to-a)))
				(cond
					((form? e 'wtru) '())
					((form? e 'wn) (if true? (list (fact (cadr e) #f n p)) (one (cadr e) #t 'tc_not_not)))
					((form? e 'wa)
						(if true? (append (one (cadr e) #t 'tc_and_1) (one (caddr e) #t 'tc_and_2))
							(either (cadr e) '((#t #f tc_nand_1) (#f . #f)) (caddr e) '((#t #f tc_nand_2) (#f . #f)))))
					((form? e 'or)
						(if true? (either (cadr e) '((#t . #f) (#f #t tc_or_1)) (caddr e) '((#t . #f) (#f #t tc_or_2)))
							(append (one (cadr e) #f 'tc_nor_1) (one (caddr e) #f 'tc_nor_2))))
					((form? e 'wi)
						(if true? (either (cadr e) '((#t #t tc_if_1) (#f . #f)) (caddr e) '((#t . #f) (#f #f tc_if_2)))
							(append (one (cadr e) #t 'tc_not_if_1) (one (caddr e) #f 'tc_not_if_2))))
					((form? e 'wb)
						(if true? (either (cadr e) '((#t #t tc_iff_1) (#f #f tc_iff_2)) (caddr e) '((#t #t tc_iff_3) (#f #f tc_iff_4)))
							(either (cadr e) '((#t #f tc_niff_1) (#f #t tc_niff_2)) (caddr e) '((#t #f tc_niff_3) (#f #t tc_niff_4)))))
					(else #f))))
		(define (atom? e) (not (and (pair? e) (memq (car e) '(wtru wn wa or wi wb)))))
		# (#true . PROOF) of `C → goal` from the facts of QUEUE, those of `waiting`, which gave nothing yet, and the atoms that are KNOWN; or as `decide`
		(define (refute goal n known waiting queue)
			(define (assume e true?) (refute goal (+ n 1) known waiting (cons (fact e true? (+ n 1) 'anr) queue)))
			(define (here) (map (λ (k) (cons (car k) (cons (cadr k) (lifted k n)))) known))
			(if (null? queue)
				(let ((now (here)))
					# `seen` are the facts before `left` that give nothing now either
					(let loop ((left waiting) (seen '()))
						(cond
							((pair? left)
								(let ((new (consequences (car left) now n)))
									(if new (refute goal n known (append (reverse seen) (cdr left)) new) (loop (cdr left) (cons (car left) seen)))))
							((null? waiting) (cons #f (map car (filter cadr known))))
							(else
								(lets ((a (cdr (eval (car (car waiting)) now))) (yes (assume a #t)))
									(if (car yes)
										(let ((no (assume a #f))) (if (car no) (cons #t `(! casesda _ ,a ,goal ,(cdr yes) ,(cdr no))) no))
										yes))))))
				(lets ((f (car queue)) (queue (cdr queue)) (e (car f)) (true? (cadr f)) (p (lifted f n)) (old (assoc e known)))
					(cond
						((and old (eq? (cadr old) true?)) (refute goal n known waiting queue))
						(old (cons #t (if true? `(tc_conflict ,p ,(lifted old n)) `(tc_conflict ,(lifted old n) ,p))))
						((not (small? p most-nodes))
							(let ((r (refute goal (+ n 1) known waiting (cons (fact e true? (+ n 1) 'anr) queue))))
								(if (car r) (cons #t `(! tc_cut _ ,(if true? e (list 'wn e)) ,goal ,(cdr r) ,p)) r)))
						((atom? e) (refute goal n (cons f known) waiting queue))
						(else
							(let ((new (consequences f (here) n)))
								(if new (refute goal n known waiting (append new queue)) (refute goal n known (cons f waiting) queue))))))))
		(define most-splits 256)
		(define (prove e)
			(lets ((r left (decide e '() most-splits)))
				(if (eq? (car r) 'out)
					(let ((r (refute e 1 '() '() (list (fact e #f 1 'anr))))) (if (car r) (cons #t `(tc_refute ,(cdr r))) r))
					r)))
		# a proof of e, or #false
		(define (tautology e) (let ((r (prove e))) (and (car r) `(ax_mp tru ,(cdr r)))))
		# --Inst

		(define (subst e sub)
			(if (pair? e) (cons (car e) (map (λ (y) (subst y sub)) (cdr e))) (let ((v (assq e sub))) (if v (cdr v) e))))
		(define (def-of env e) (let ((d (and (pair? e) (env-term env (car e))))) (and d (eq? (decl-kind d) 'def) (list-ref d 5) d)))
		# the value of the application e of the definition d, its dummies named PREFIX and a number from n on
		(define (unfold d e prefix n)
			(subst (list-ref d 5)
				(append (zip (λ (b v) (cons (binder-name b) v)) (term-args d) (cdr e))
					(zip (λ (v i) (cons (car v) (string->symbol (string-append prefix (number->string (+ n i))))))
						(list-ref d 4) (iota 0 1 (length (list-ref d 4)))))))
		# a term given as data, where a constant may be a name alone, and so may a set variable as a class
		(define (data ctx e)
			(define env (get ctx 'env #f))
			(define (set? x) (let ((b (and (symbol? x) (find (λ (b) (eq? (binder-name b) x)) (get ctx 'vars '()))))) (and b (eq? (binder-sort b) 'set))))
			(define (walk e)
				(cond
					((and (pair? e) (env-term env (car e)))
						=> (λ (d)
							(if (= (length (term-args d)) (length (cdr e)))
								(cons (car e) (zip (λ (b x) (if (and (eq? (binder-sort b) 'class) (set? x)) (list 'cv x) (walk x))) (term-args d) (cdr e)))
								e)))
					((and (symbol? e) (not (set? e)) (env-term env e)) => (λ (d) (if (null? (term-args d)) (list e) e)))
					(else e)))
			(walk e))
		# (STATEMENT . PROOF) of an argument of `taut`, or #false
		(define (given ctx a)
			(if (pair? a)
				(lets ((a (data ctx a)) (d (def-of (get ctx 'env #f) a)))
					(and d (null? (list-ref d 4)) (cons (list 'wb a (unfold d a "" 0)) `(! Lbiid ,a))))
				(let ((s (statement ctx a))) (and s (cons s a)))))
		(tactic F taut
			(λ (goal ctx args cert)
				(let ((hs (map (λ (a) (given ctx a)) args)))
					(if (all self hs)
						(let ((r (prove (foldr (λ (h e) (list 'wi (car h) e)) goal hs))))
							(if (car r)
								(values
									(cdr (fold (λ (t h) (let ((rest (caddr (car t)))) (cons rest `(! ax_mp ,(car h) ,rest ,(cdr h) ,(cdr t)))))
										(cons (foldr (λ (h e) (list 'wi (car h) e)) goal hs) `(ax_mp tru ,(cdr r))) hs))
									#f)
								(values #f (str "it does not follow where only these hold: " (cdr r)))))
						(values #f (str (find (λ (a) (not (given ctx a))) args) " is no hypothesis, no step that was proved and no definition without dummies"))))))
		(theorem F tc_refute ((G a wff) (h #"G ∧ ¬ a → a")) #"G → a" (proof (by taut h)))
		(theorem F tc_cut ((G a b wff) (h #"G ∧ a → b") (k #"G → a")) #"G → b" (proof (by taut h k)))
		(theorem F tc_conflict ((G a b wff) (h #"G → a") (k #"G → ¬ a")) #"G → b" (proof (by taut h k)))
		(theorem F tc_not_not ((G a wff) (h #"G → ¬ ¬ a")) #"G → a" (proof (by taut h)))
		(theorem F tc_and_1 ((G a b wff) (h #"G → a ∧ b")) #"G → a" (proof (by taut h)))
		(theorem F tc_and_2 ((G a b wff) (h #"G → a ∧ b")) #"G → b" (proof (by taut h)))
		(theorem F tc_nand_1 ((G a b wff) (h #"G → ¬ (a ∧ b)") (k #"G → a")) #"G → ¬ b" (proof (by taut h k)))
		(theorem F tc_nand_2 ((G a b wff) (h #"G → ¬ (a ∧ b)") (k #"G → b")) #"G → ¬ a" (proof (by taut h k)))
		(theorem F tc_or_1 ((G a b wff) (h #"G → a ∨ b") (k #"G → ¬ a")) #"G → b" (proof (by taut h k)))
		(theorem F tc_or_2 ((G a b wff) (h #"G → a ∨ b") (k #"G → ¬ b")) #"G → a" (proof (by taut h k)))
		(theorem F tc_nor_1 ((G a b wff) (h #"G → ¬ (a ∨ b)")) #"G → ¬ a" (proof (by taut h)))
		(theorem F tc_nor_2 ((G a b wff) (h #"G → ¬ (a ∨ b)")) #"G → ¬ b" (proof (by taut h)))
		(theorem F tc_if_1 ((G a b wff) (h #"G → (a → b)") (k #"G → a")) #"G → b" (proof (by taut h k)))
		(theorem F tc_if_2 ((G a b wff) (h #"G → (a → b)") (k #"G → ¬ b")) #"G → ¬ a" (proof (by taut h k)))
		(theorem F tc_not_if_1 ((G a b wff) (h #"G → ¬ (a → b)")) #"G → a" (proof (by taut h)))
		(theorem F tc_not_if_2 ((G a b wff) (h #"G → ¬ (a → b)")) #"G → ¬ b" (proof (by taut h)))
		(theorem F tc_iff_1 ((G a b wff) (h #"G → (a ↔ b)") (k #"G → a")) #"G → b" (proof (by taut h k)))
		(theorem F tc_iff_2 ((G a b wff) (h #"G → (a ↔ b)") (k #"G → ¬ a")) #"G → ¬ b" (proof (by taut h k)))
		(theorem F tc_iff_3 ((G a b wff) (h #"G → (a ↔ b)") (k #"G → b")) #"G → a" (proof (by taut h k)))
		(theorem F tc_iff_4 ((G a b wff) (h #"G → (a ↔ b)") (k #"G → ¬ b")) #"G → ¬ a" (proof (by taut h k)))
		(theorem F tc_niff_1 ((G a b wff) (h #"G → ¬ (a ↔ b)") (k #"G → a")) #"G → ¬ b" (proof (by taut h k)))
		(theorem F tc_niff_2 ((G a b wff) (h #"G → ¬ (a ↔ b)") (k #"G → ¬ a")) #"G → b" (proof (by taut h k)))
		(theorem F tc_niff_3 ((G a b wff) (h #"G → ¬ (a ↔ b)") (k #"G → b")) #"G → ¬ a" (proof (by taut h k)))
		(theorem F tc_niff_4 ((G a b wff) (h #"G → ¬ (a ↔ b)") (k #"G → ¬ b")) #"G → a" (proof (by taut h k)))
		# whether the head of the application e binds x
		(define (binds? env x e)
			(let ((d (env-term env (car e)))) (and d (any self (zip (λ (b v) (and (eq? (binder-kind b) 'bound) (eq? v x))) (term-args d) (cdr e))))))
		# e with a for the free x
		(define (replace env x a e)
			(cond
				((not (pair? e)) (if (eq? e x) a e))
				((binds? env x e) e)
				(else (cons (car e) (map (λ (y) (replace env x a y)) (cdr e))))))
		# whether an x that is free in e is where a is bound, so that a can't stand for it
		(define (captured? env x a e)
			(and (pair? e) (not (binds? env x e))
				(or (and (binds? env a e) (not (equal? (replace env x "" e) e))) (any (λ (y) (captured? env x a y)) (cdr e)))))
		(define connectives
			'((wa aneqd . #f) (or oreqd . #f) (wi imeqd . #f) (wb bieqd . #f) (wn noteqd . #f) (wceq Teqeqd . #t) (wcel tc_wcel . #t)))
		(define quantifiers '((wex . exeqd) (wal . aleqd) (cab . mAbsCond)))
		# e with a for the free x, for each (x a . PROOF) of subs
		(define (replace-all env subs e) (fold (λ (e s) (replace env (car s) (cadr s) e)) e subs))
		# a proof of `G → (e ↔ e')`, e' being e with a for x, for each (x a . PROOF) of subs, PROOF of `G → x = a`; or #false
		(define (same-all env subs e)
			(define (var v) (let ((s (assq v subs))) (if s (cddr s) `(La1i (! mEqId (cv ,v))))))
			(define (walk e n class?)
				(cond
					((equal? (replace-all env subs e) e) `(La1i (! ,(if class? 'mEqId 'Lbiid) ,e)))
					((and (form? e 'cv) (assq (cadr e) subs)) => cddr)
					((assq (car e) connectives)
						=> (λ (c) (let ((ps (map (λ (y) (walk y n (cddr c))) (cdr e)))) (and (all self ps) (cons (cadr c) ps)))))
					((assq (car e) quantifiers)
						=> (λ (c) (let ((p (walk (caddr e) n #f))) (and p (list '!! (cdr c) (cadr e) p)))))
					((eq? (car e) 'weq) (list 'tc_weq (var (cadr e)) (var (caddr e))))
					((eq? (car e) 'wel) (list 'tc_wel (var (cadr e)) (var (caddr e))))
					((eq? (car e) 'welc) (let ((p (walk (caddr e) n #t))) (and p (list 'tc_welc (var (cadr e)) p))))
					# by the lemma of `congr-lemmas`, if there is one
					((and (env-thm env (congr-name (car e))) (all (λ (b) (eq? (binder-sort b) 'class)) (term-args (env-term env (car e)))))
						(let ((ps (map (λ (y) (walk y n #t)) (cdr e))))
							(and (all self ps) (list 'Lsyl (congr-name (car e)) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps)))))
					((def-of env e) => (λ (d) (walk (unfold d e "_s" n) (+ n (length (list-ref d 4))) class?)))
					(else #f)))
			(walk e 0 #f))
		(define (same env x a e) (same-all env (list (cons x (cons a 'Lid))) e))
		# ((x a . PROOF) ..) of the conjuncts `x = a` of g, both set variables, each PROOF of `g → x = a` where `at` is one of g
		(define (equalities g at)
			(cond
				((form? g 'wa)
					(append (equalities (cadr g) (if (eq? at 'Lid) 'anl `(Lsyl anl ,at))) (equalities (caddr g) (if (eq? at 'Lid) 'anr `(Lsyl anr ,at)))))
				((and (form? g 'wceq) (form? (cadr g) 'cv) (form? (caddr g) 'cv)) (list (cons (cadr (cadr g)) (cons (cadr (caddr g)) at))))
				(else '())))
		(tactic F subst
			(λ (goal ctx args cert)
				(let ((p (and (form? goal 'wi) (form? (caddr goal) 'wb)
						(same-all (get ctx 'env #f) (equalities (cadr goal) 'Lid) (cadr (caddr goal))))))
					(if p (values p #f) (values #f "it takes a goal `x = a ∧ .. → (P ↔ P')` and congruences for all of `P`")))))
		# e, or its value where that has the head and e does not
		(define (opened env e head n)
			(let ((d (and (not (form? e head)) (def-of env e))))
				(let ((v (and d (opened env (unfold d e "_q" n) head (+ n (length (list-ref d 4))))))) (if (form? v head) v e))))
		(define (dummy? x) (and (symbol? x) (let ((s (symbol->string x))) (and (> (string-length s) 2) (string=? (substring s 0 2) "_q")))))
		# the names that x has where pattern has the dummies of `opened`, as an association list, or #false
		(define (match pattern x sub)
			(cond
				((not sub) #f)
				((dummy? pattern)
					(let ((old (assq pattern sub))) (cond ((not old) (cons (cons pattern x) sub)) ((equal? (cdr old) x) sub) (else #f))))
				((and (pair? pattern) (pair? x)) (match (cdr pattern) (cdr x) (match (car pattern) (car x) sub)))
				((equal? pattern x) sub)
				(else #f)))
		# term with the dummies named as in x, which is to be what body is
		(define (named term body x) (let ((sub (match body x '()))) (if sub (subst term sub) term)))
		(tactic F inst
			(λ (goal ctx args cert)
				(lets ((env (get ctx 'env #f)) (g (and (form? goal 'wi) (cadr goal)))
						(args (if (and (pair? args) (pair? (car args))) (cons (data ctx (car args)) (cdr args)) args))
						(h (and (pair? args) (if (pair? (car args)) (list 'wi (car args) (car args)) (statement ctx (car args)))))
						(name (and (pair? args) (if (pair? (car args)) `(! Lid ,(car args)) (car args))))
						(bare? (not (form? h 'wi)))
						(term
							(cond
								((not (and g h)) #f)
								(bare? `(La1i ,name))
								((equal? (cadr h) g) name)
								((tautology (list 'wi g (cadr h))) => (λ (given) `(Lsyl ,name ,given)))
								(else #f))))
					(if term
						(let loop ((body (if bare? h (caddr h))) (term term) (vs (cdr args)) (n 0))
							(if (null? vs) (values (named term body (caddr goal)) #f)
								(let ((body (opened env body 'wal n)))
									(if (form? body 'wal)
										(lets ((x (cadr body)) (p (caddr body)) (a (car vs)))
											(cond
												((eq? x a) (loop p `(Lsyl (! eal ,x ,p) ,term) (cdr vs) (+ n 8)))
												((captured? env x a p) (values #f (str a " is bound where it would stand for " x)))
												((same env x a p) =>
													(λ (c) (let ((q (replace env x a p))) (loop q `(! tc_inst ,x ,a ,g ,q ,p ,c ,term) (cdr vs) (+ n 8)))))
												(else (values #f "no congruence for a part of the statement"))))
										(values #f "more variables than quantifiers")))))
						(values #f "it takes a hypothesis, a step or a statement that the `G` of a goal `G → ..` gives")))))
		(tactic F exi
			(λ (goal ctx args cert)
				(lets ((env (get ctx 'env #f)) (g (and (form? goal 'wi) (cadr goal))) (h (and (pair? args) (statement ctx (car args)))))
					# (TERM . BODY), body what the step is to state
					(define (build body vs n)
						(if (null? vs) (cons (car args) body)
							(let ((body (opened env body 'wex n)))
								(and (form? body 'wex)
									(lets ((x (cadr body)) (p (caddr body)) (a (car vs)) (q (replace env x a p))
											(c (or (eq? x a) (and (not (captured? env x a p)) (same env x a p)))) (inner (and c (build q (cdr vs) (+ n 8)))))
										(and inner
											(cons (if (eq? x a) `(Lsyl (! iex ,x ,p) ,(car inner)) `(! tc_exi ,x ,a ,g ,q ,p ,c ,(car inner))) (cdr inner))))))))
					(let ((p (and g (form? h 'wi) (build (caddr goal) (cdr args) 0))))
						(if p (values (named (car p) (cdr p) (caddr h)) #f)
							(values #f "it takes a step `G → ..` and a variable for each `∃` of a goal `G → ∃ ..`"))))))))
