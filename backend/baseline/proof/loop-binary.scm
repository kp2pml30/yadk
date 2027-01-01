# An op on 2 names with its width in the record: what the record at `next` says, as SX numbers, and its SX form
#
#   lc_read_NAME               the record of NAME at `next`: what follows from its names and words follows
#   lc_form_NAME               `rbe_letOp` of the form
#   lc_width_at                the width that the SX form has for a name is that in the types
(define-library (backend baseline proof loop-binary)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend baseline proof log) lemma)
		(only (backend baseline proof formulas) add-decls)
		(only (backend baseline proof loop-words) record-words)
		(only (backend baseline proof loop-kinds) small at-sets is here word-at words-theorems let-theorem kinds-classes small-reading let-body is-nat lift nats-2 Q1 Q2 R0)
		(prefix (only (backend amd64-baseline proof opstate) F) backend/amd64-baseline/proof/opstate:)
		(prefix (only (backend baseline proof loop-slots) F) backend/baseline/proof/loop-slots:))
	(export F binaries at-binary at-binary-in)
	(begin
		(define F (unit "backend/baseline/proof/loop-binary"))
		(import-unit F backend/baseline/proof/loop-slots:F)
		(import-unit F backend/amd64-baseline/proof/opstate:F)
		(define cat string-append)
		(define (sym . s) (string->symbol (apply cat s)))
		# number, name, and the name of the form
		(define binaries '((3 "add" "Add") (4 "sub" "Sub") (23 "mul" "Mul")))
		(define name-of cadr)
		(define (form-of o) (list-ref o 2))

		# --The record: of M at In and p, the names y, a, b and the width w, and h behind it
		(define bv "(yb_bv (natv w))")
		(define (op-of o) (cat "(yb_" (name-of o) " (natv a) (natv b))"))
		(define (at-binary-in o arms) # with the open arms and their number
			(cat "(((sx_isNat y ∧ sx_isNat w) ∧ (sx_isNat a ∧ sx_isNat b)) ∧ (((" (word-at R0 24) " = natv y ∧ " (word-at R0 8) " = natv w) ∧ (" (word-at R0 32) " = natv a ∧ " (word-at R0 40) " = natv b)) ∧ " (word-at R0 16) " = mz)) ∧ "
				"(((pr (natv a) " bv " ∈ g ∧ pr (natv b) " bv " ∈ g) ∧ k = yb_let (natv y) " (op-of o) " h) ∧ (lc_body O W Y F " arms " h (yb_set g (natv y) " bv ") u d ∧ (u = pAdd p #64 ∧ ¬ paLT Stop (pAdd " R0 " #64))))"))
		(define (at-binary o) (at-binary-in o "V N"))
		(define (facts-of o) (cat "(((f = yb_" (name-of o) " nb nc ∧ nn = z6) ∧ ((pr nb (yb_bv z6) ∈ g ∧ pr nc (yb_bv z6) ∈ g) ∧ (x = na ∧ t = yb_bv z6))))"))
		(define z20 '(z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20))
		(define (words o) (car (words-theorems (name-of o) (car o) (sym "lc_reads_" (name-of o)) (cat "∃ z6 " (facts-of o)))))
		(define (words-goal o) (cat "∃ z6 " (facts-of o) " ∧ " (small record-words)))
		(define (down k) (if (= k 1) 'anl (list 'Lsyl 'anl (down (- k 1)))))
		(define (read-theorem o)
			(define found (cat "(" Q2 " ∧ " (facts-of o) ")"))
			(define numbers '(("y" "na") ("w" "nn") ("a" "nb") ("b" "nc")))
			(define (under k) (if (= k 0) found (let ((v (list-ref numbers (- k 1)))) (cat "(" (under (- k 1)) " ∧ " (is-nat (car v) (cadr v)) ")"))))
			(define Q6 (under 4))
			(define (out k)
				(define v (list-ref numbers (- k 1)))
				(define tag (number->string k))
				(list (list (sym "ex" tag) (cat (under (- k 1)) " → ∃ " (car v) " " (is-nat (car v) (cadr v)) " → R") (list '!! 'opsElim (sym (car v)) (list 'exp (sym "go" tag))))
					(list (sym "nt" tag) (cat "pNat " (cadr v) " → ∃ " (car v) " " (is-nat (car v) (cadr v))) (list '!! 'abl_natOf (sym (car v))))
					(list (sym "go" (number->string (- k 1))) (cat (under (- k 1)) " → R") (list 'by 'taut (sym "ex" tag) (sym "nt" tag)))))
			(define (word-step tag offset v n) (list tag (cat (word-at R0 offset) " = " n " ∧ natv " v " = " n " → " (word-at R0 offset) " = natv " v) '(mEqTrd anl (opsSym anr))))
			(define sets '(x f r t nj nn na nb nc nd nv))
			(apply lemma
				(append
					(list (sym "lc_read_" (name-of o)) 'local
						(append (list '(Q R wff) kinds-classes at-sets (append '(bound) (append sets (append '(y w a b h u) (append z20 '(set))))))
							(append small-reading (list '(bd "Q → lc_body O W Y F V N k g p d") (list 'at (cat "Q → " here " = #" (number->string (car o)))) (list 'to (cat "Q ∧ (" (at-binary o) ") → R")))))
						"Q → R")
					(append
						(list (list 'l0 "Q → lc_reads_let O W Y F V N k g p d" (list '!! (sym "lc_is_" (name-of o)) 'nj 'nn 'src 'o 'i0 'rd 'np 'bd 'at))
							(list 'le (cat "lc_reads_let O W Y F V N k g p d → ∃ x ∃ f ∃ h ∃ r ∃ t ∃ u (" let-body ")") 'Lid)
							(list 'rs (cat "br_record O p r mz u → ∃ nj ∃ nn ∃ na ∃ nb ∃ nc ∃ nd ∃ nv (" is " ∧ (" nats-2 "))") '(!! lc_record_some nj nn na nb nc nd nv))
							(let ((l (words o))) (list 'ws (cat Q2 " → " (words-goal o)) (ilist '!! (cadr l)(append z20 (list 'src 'o 'i0 (lift 2 'rd) (lift 2 'np) '(Lsyl (Lsyl anl (Lsyl anr anl)) (yz_lift anr)) '(Lsyl (Lsyl anr (Lsyl anr anl)) (yz_lift anr)) '(Lsyl anl anr) (lift 2 'at))))))
							(word-step 'b1 24 "y" "na") (word-step 'b2 8 "w" "nn") (word-step 'b3 32 "a" "nb") (word-step 'b4 40 "b" "nc") '(b5 "x = na ∧ natv y = na → x = natv y" (mEqTrd anl (opsSym anr)))
							'(wz "nn = z6 ∧ natv w = nn → z6 = natv w" (mEqTrd (opsSym anl) (opsSym anr))) '(az "natv a = nb ∧ (nn = z6 ∧ natv w = nn) → nb = natv a" (opsSym anl)) '(aw "natv a = nb ∧ (nn = z6 ∧ natv w = nn) → z6 = natv w" (Lsyl wz anr))
							'(bz "natv b = nc ∧ (nn = z6 ∧ natv w = nn) → nc = natv b" (opsSym anl)) '(bw "natv b = nc ∧ (nn = z6 ∧ natv w = nn) → z6 = natv w" (Lsyl wz anr))
							(list 'g1 (cat "natv a = nb ∧ (nn = z6 ∧ natv w = nn) → (pr nb (yb_bv z6) ∈ g ↔ pr (natv a) " bv " ∈ g)") '(by congr az aw))
							(list 'g2 (cat "natv b = nc ∧ (nn = z6 ∧ natv w = nn) → (pr nc (yb_bv z6) ∈ g ↔ pr (natv b) " bv " ∈ g)") '(by congr bz bw))
							(list 'f1 (cat "natv a = nb ∧ natv b = nc → (f = yb_" (name-of o) " nb nc ↔ f = " (op-of o) ")") '(by congr (opsSym anl) (opsSym anr)))
							(list 't1 (cat "nn = z6 ∧ natv w = nn → (t = yb_bv z6 ↔ t = " bv ")") '(by congr wz))
							(list 'k1 (cat "x = natv y ∧ f = " (op-of o) " → (k = yb_let x f h ↔ k = yb_let (natv y) " (op-of o) " h)") '(by congr))
							(list 'k2 (cat "x = natv y ∧ t = " bv " → (lc_body O W Y F V N h (yb_set g x t) u d ↔ lc_body O W Y F V N h (yb_set g (natv y) " bv ") u d)") '(by congr))
							(list 'p1 (cat Q6 " → ((sx_isNat y ∧ sx_isNat w) ∧ (sx_isNat a ∧ sx_isNat b)) ∧ (((" (word-at R0 24) " = natv y ∧ " (word-at R0 8) " = natv w) ∧ (" (word-at R0 32) " = natv a ∧ " (word-at R0 40) " = natv b)) ∧ " (word-at R0 16) " = mz)") '(by taut ws b1 b2 b3 b4))
							(list 'p2 (cat Q6 " → (pr (natv a) " bv " ∈ g ∧ pr (natv b) " bv " ∈ g) ∧ (x = natv y ∧ (f = " (op-of o) " ∧ t = " bv "))") '(by taut b5 g1 g2 f1 t1))
							(list 'p3 (cat Q6 " → " (at-binary o)) '(by taut p1 p2 k1 k2 ws)) (list 'go4 (cat Q6 " → R") (list 'Lsyl 'to (list 'iand (down 7) 'p3))))
						(append (out 4) (append (out 3) (append (out 2) (append (out 1)
							(list (list 'e5 (cat Q2 " → ∃ z6 " (facts-of o) " → R") '(!! opsElim z6 (exp go0))) (list 'e6 (cat Q2 " → R") '(by taut e5 ws))
								(list 'e7 (cat Q1 " → ∃ nj ∃ nn ∃ na ∃ nb ∃ nc ∃ nd ∃ nv (" is " ∧ (" nats-2 ")) → R") (foldr (λ (z s) (list '!! 'opsElim z s)) '(exp e6) '(nj nn na nb nc nd nv)))
								(list 'e8 (cat Q1 " → R") '(by taut e7 rs)) (list 'e9 (cat "Q → ∃ x ∃ f ∃ h ∃ r ∃ t ∃ u (" let-body ") → R") (foldr (λ (z s) (list '!! 'opsElim z s)) '(exp e8) '(x f h r t u)))
								'(by taut l0 le e9))))))))))

		# --The form
		(define (word-facts x) (cat "sx_isNat " x " ∧ (paLT mz (natv " x ") ∧ ¬ paLT u40 (natv " x "))"))
		(define (form-theorem o)
			(define f (cat "(sx_b" (form-of o) " N Y B)"))
			(define g (cat "(yb_" (name-of o) " (natv Y) (natv B))"))
			(define tag (cat "sym_b" (form-of o)))
			(define names "(bool_and (ab_name Y) (ab_name B))")
			(lemma (sym "lc_form_" (name-of o)) 'local '((W L Ls Z X N Y B class)) (cat "((rbe_name Y ∧ rbe_name B) ∧ (" (word-facts "N") ")) ∧ (sx_isList sxt_Bind X ∧ natv N = natv (ab_width X Y)) → rbe_letOp W L Ls Z X " f " " g)
				(list 'ft (cat "ab_fits_op " f " Z X = bool_and (ab_as N X Y) " names) (sym "abs_fop" (form-of o)))
				'(nm "rbe_name Y → sx_isNat Y ∧ paLT (natv Y) u1000" Lid) '(nb "rbe_name B → sx_isNat B ∧ paLT (natv B) u1000" Lid)
				(list 'a1 (cat "((" (word-facts "N") ") ∧ (sx_isList sxt_Bind X ∧ sx_isNat Y)) ∧ natv N = natv (ab_width X Y) → ab_as N X Y = sx_True") 'lc_as_yes) (list 'a2 (cat "rbe_name Y ∧ rbe_name B → " names " = sx_True") 'lc_names_yes)
				(list 'an (cat "ab_as N X Y = sx_True ∧ " names " = sx_True → bool_and (ab_as N X Y) " names " = sx_True") 'lc_and_yes) (list 'fe (cat "bool_and (ab_as N X Y) " names " = sx_True → ab_fits_op " f " Z X = sx_True") '(mEqTrd (La1i ft) Lid))
				(list 'bo (cat "sx_isNat N → sx_isNat Y → sx_isNat B → sx_isBOp " f) (sym "sx_isBOp_b" (form-of o))) (list 'fi (cat "sx_isBOp " f " ∧ ab_fits_op " f " Z X = sx_True → rbe_fit Z X " f) 'Lid)
				(list 'op (cat g " = sxd_op " f) (list 'Teqcom (sym "sxd_op" (form-of o)))) (list 'hd (cat "sx_head " f " = " tag) 'sx_headNode)
				(list 'pl (cat "sx_head " f " = " tag " → rbe_plain (sx_head " f ")") (list 'by 'taut (list 'rbe_plain (list 'sx_head (list (sym "sx_b" (form-of o)) 'N 'Y 'B)))))
				(list 'lp (cat "rbe_fit Z X " f " ∧ (" g " = sxd_op " f " ∧ rbe_plain (sx_head " f ")) → rbe_letOp W L Ls Z X " f " " g) 'lc_plain_form)
				'(by taut nm nb a1 a2 an fe bo fi op hd pl lp)))
		(define about "(t = yb_bv (natv (ab_width X n)) ∨ (∃ s t = yb_code s ∧ natv (ab_width X n) = mz))")
		(define F
			(add-decls F
				(append
					(list
						# --Types
						(lemma 'lc_bv_one 'local '((Q wff) (A B class) (bound v c set) (sa "Q → is_set A") (sb "Q → is_set B")) "Q → yb_bv A = yb_bv B → A = B"
							'(c1 "v = A ∧ c = B → (yb_bv v = yb_bv c ↔ yb_bv A = yb_bv B)" (by congr anl anr)) '(c2 "v = A ∧ c = B → (v = c ↔ A = B)" (by congr anl anr)) '(ez "is_set mz" (ax_mp pZeroNat yn_number))
							'(in "pr mz v = pr mz c → mz = mz ∧ v = c" (xInjD ez xSetS ez xSetS Lid)) '(i2 "yb_bv v = yb_bv c → mz = mz ∧ v = c" in) '(gg "(Q ∧ v = A) ∧ c = B → yb_bv A = yb_bv B → A = B" (by taut c1 c2 i2))
							'(!! lc_use v sa (!! lc_use c (yz_lift sb) gg)))
						(lemma 'lc_bv_code 'local '((Q wff) (A class) (s set) (bound v set) (sa "Q → is_set A")) "Q → ¬ yb_bv A = yb_code s"
							'(c1 "v = A → (yb_bv v = yb_code s ↔ yb_bv A = yb_code s)" (by congr)) '(ez "is_set mz" (ax_mp pZeroNat yn_number)) (list 'eo "is_set u1" (list 'ax_mp (bkM-nat 1) 'yn_number))
							'(in "pr mz v = pr u1 s → mz = u1 ∧ v = s" (xInjD ez xSetS eo xSetS Lid)) '(i2 "yb_bv v = yb_code s → mz = u1 ∧ v = s" in) '(no "¬ mz = u1" (by lia)) '(gg "Q ∧ v = A → ¬ yb_bv A = yb_code s" (by taut c1 i2 no))
							'(!! lc_use v sa gg))
						(lemma 'lc_width_at 'local '((Q wff) (G X class) (y w set) (bound n t s v c e set) (tt "Q → lc_types G X") (nw "Q → sx_isNat y ∧ sx_isNat w") (at "Q → pr (natv y) (yb_bv (natv w)) ∈ G")) "Q → natv w = natv (ab_width X y)"
							(list 'o1 (cat "lc_types G X → sx_isList sxt_Bind X ∧ ∀ n ∀ t (sx_isNat n ∧ pr (natv n) t ∈ G → " about ")") 'Lid) (list 'o2 (cat "Q → ∀ n ∀ t (sx_isNat n ∧ pr (natv n) t ∈ G → " about ")") '(Lsyl anr (Lsyl o1 tt)))
							'(o3 "Q → (sx_isNat y ∧ pr (natv y) e ∈ G → (e = yb_bv (natv (ab_width X y)) ∨ (∃ s e = yb_code s ∧ natv (ab_width X y) = mz)))" (by inst o2 y e))
							'(c1 "e = yb_bv (natv w) → (pr (natv y) e ∈ G ↔ pr (natv y) (yb_bv (natv w)) ∈ G)" (by congr)) '(c2 "e = yb_bv (natv w) → (e = yb_bv (natv (ab_width X y)) ↔ yb_bv (natv w) = yb_bv (natv (ab_width X y)))" (by congr)) '(c3 "e = yb_bv (natv w) → (e = yb_code s ↔ yb_bv (natv w) = yb_code s)" (by congr))
							'(s1 "Q → is_set (natv w)" (Lsyl yn_number (Lsyl natvNat (Lsyl anr nw)))) '(no "Q → ¬ yb_bv (natv w) = yb_code s" (!! lc_bv_code v s1)) '(n1 "e = yb_code s → ¬ (Q ∧ e = yb_bv (natv w))" (by taut no c3)) '(n2 "∃ s e = yb_code s → ¬ (Q ∧ e = yb_bv (natv w))" (!! eex s n1))
							'(wt "sx_isList sxt_Bind X → sx_isNat y → sx_isNat (ab_width X y)" ab_widthTy) '(wn "sx_isNat (ab_width X y) → pNat (natv (ab_width X y))" natvNat) '(s2 "Q → is_set (natv (ab_width X y))" (Lsyl yn_number (by taut tt o1 wt wn nw)))
							'(eq "Q → yb_bv (natv w) = yb_bv (natv (ab_width X y)) → natv w = natv (ab_width X y)" (!! lc_bv_one v c s1 s2)) '(gg "Q ∧ e = yb_bv (natv w) → natv w = natv (ab_width X y)" (by taut o3 nw at c1 c2 n2 eq))
							'(!! lc_use e (La1i ym_pair_set) gg)))
					(append (map (λ (o) (let-theorem (name-of o) (car o))) binaries) (append (map words binaries) (append (map read-theorem binaries) (map form-theorem binaries)))))))
		))
