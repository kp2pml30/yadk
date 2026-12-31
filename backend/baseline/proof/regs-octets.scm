# Octets of the output as those of the old compiler's lists
(define-library (backend baseline proof regs-octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof octets) F) backend/baseline/proof/octets:)
		(prefix (only (backend amd64-bootstrap proof sx bcat) F) backend/amd64-bootstrap/proof/sx/bcat:)
		(prefix (only (backend amd64-bootstrap proof sx ocode) F) backend/amd64-bootstrap/proof/sx/ocode:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/regs-octets"))
		(import-unit F backend/baseline/proof/octets:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/bcat:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/ocode:F)
		(define cat string-append)

		(define (says m p o) (cat "(pr i b ∈ sxd_bytes " o " → pAdd " p " i ∈ R ∨ pr (pAdd " p " i) b ∈ " m ")"))
		(def F rl_octets ((R M P O class) (dummy i b set)) wff (cat "(pNat P ∧ sx_isList abs_byte O) ∧ ∀ i ∀ b " (says "M" "P" "O")))
		(theorem F rl_octets_open ((R M P O class) (bound i b set)) (cat "rl_octets R M P O → (pNat P ∧ sx_isList abs_byte O) ∧ ∀ i ∀ b " (says "M" "P" "O")) (proof Lid))
		(theorem F rl_octets_at_1 ((R M P O class) (i b set) (bound x y set)) (cat "rl_octets R M P O → " (says "M" "P" "O"))
			(proof
				(o #"rl_octets R M P O → ∀ x ∀ y (pr x y ∈ sxd_bytes O → pAdd P x ∈ R ∨ pr (pAdd P x) y ∈ M)" (yz_right (!! rl_octets_open x y)))
				(by inst o i b)))
		(theorem F rl_octets_at ((R M P O class) (i b set)) (cat "rl_octets R M P O → " (says "M" "P" "O")) (with-dummies (x y) 'rl_octets_at_1))
		(theorem F rl_octets_list ((R M P O class)) #"rl_octets R M P O → pNat P ∧ sx_isList abs_byte O" (with-dummies (i b) '(yz_left rl_octets_open)))
		(theorem F rl_octets_of ((Q wff) (R M P O class) (bound i b set) (n #"Q → pNat P ∧ sx_isList abs_byte O") (h #"Q → pr i b ∈ sxd_bytes O → pAdd P i ∈ R ∨ pr (pAdd P i) b ∈ M")) #"Q → rl_octets R M P O"
			`(:steps (a ,(cat "Q → ∀ i ∀ b " (says "M" "P" "O")) (!! iald i (!! iald b h))) (iand n a)))
		# an octet of a list is at a number below its length
		(theorem F rl_byte_in ((O class) (bound i b set)) #"sx_isList abs_byte O → pr i b ∈ sxd_bytes O → word_below (natv (list_len O)) i"
			(proof
				(s #"sx_isList abs_byte O → sx_isList sxt_Nat O ∧ bytes_seq (sxd_bytes O) (natv (list_len O))" abs_octSeq)
				(l #"bytes_seq (sxd_bytes O) (natv (list_len O)) → bytes_at (sxd_bytes O) i b → word_below (natv (list_len O)) i ∧ word_below word_mod8 b" bytes_bound)
				(e #"bytes_at (sxd_bytes O) i b ↔ pr i b ∈ sxd_bytes O" xEdge)
				(by taut s l e)))
		(theorem F rl_none_at ((i b set)) #"¬ pr i b ∈ sxd_bytes sx_Nil"
			(proof
				(e #"sxd_bytes sx_Nil = bytes_empty" sxd_bytesNil)
				(c #"sxd_bytes sx_Nil = bytes_empty → (pr i b ∈ sxd_bytes sx_Nil ↔ pr i b ∈ bytes_empty)" (by congr))
				(n #"¬ bytes_at bytes_empty i b" bytes_emptyAt)
				(x #"bytes_at bytes_empty i b ↔ pr i b ∈ bytes_empty" xEdge)
				(by taut e c n x)))
		(theorem F rl_octets_none_at ((R M P class) (bound i b set)) #"pNat P → rl_octets R M P sx_Nil"
			(proof
				(l #"sx_isList abs_byte sx_Nil" sx_isList_Nil)
				(n #"¬ pr i b ∈ sxd_bytes sx_Nil" rl_none_at)
				(a #"pNat P → pNat P ∧ sx_isList abs_byte sx_Nil" (by taut l))
				(h #"pNat P → pr i b ∈ sxd_bytes sx_Nil → pAdd P i ∈ R ∨ pr (pAdd P i) b ∈ M" (by taut n))
				(!! rl_octets_of i b a h)))
		(theorem F pub rl_octets_none ((R M P class)) #"pNat P → rl_octets R M P sx_Nil" (with-dummies (i b) 'rl_octets_none_at))

		# --2 lists
		(theorem F rl_behind ((P N I J class)) #"(pNat P ∧ (pNat N ∧ pNat J)) ∧ pAdd N J = I → pAdd (pAdd P N) J = pAdd P I" (proof (by lia :cert ((0 1)))))
		(define both "(rl_octets R M P A ∧ rl_octets R M (pAdd P (natv (list_len A))) B)")
		(define len "(natv (list_len A))")
		(theorem F rl_octets_then_at ((R M P A B class) (bound i b j set)) (cat both " → rl_octets R M P (list_append A B)")
			`(:steps
				(la #"rl_octets R M P A → pNat P ∧ sx_isList abs_byte A" rl_octets_list)
				(lb ,(cat "rl_octets R M (pAdd P " len ") B → pNat (pAdd P " len ") ∧ sx_isList abs_byte B") rl_octets_list)
				(z #"sxx_allSized abs_byte" abs_byteSized)
				(t #"sx_isList abs_byte A → sx_isList abs_byte B → sxx_allSized abs_byte → sx_isList abs_byte (list_append A B)" list_appendTy)
				(e ,(cat "sx_isList abs_byte A → sx_isList abs_byte B → sxd_bytes (list_append A B) = bytes_cat (sxd_bytes A) " len " (sxd_bytes B)") abs_bytesApp)
				(c ,(cat "sxd_bytes (list_append A B) = bytes_cat (sxd_bytes A) " len " (sxd_bytes B) → (pr i b ∈ sxd_bytes (list_append A B) ↔ pr i b ∈ bytes_cat (sxd_bytes A) " len " (sxd_bytes B))") (by congr))
				(m ,(cat "pr i b ∈ bytes_cat (sxd_bytes A) " len " (sxd_bytes B) ↔ bytes_at (sxd_bytes A) i b ∨ ∃ j (bytes_at (sxd_bytes B) j b ∧ pAdd " len " j = i)") (by member))
				(xa #"bytes_at (sxd_bytes A) i b ↔ pr i b ∈ sxd_bytes A" xEdge)
				(xb #"bytes_at (sxd_bytes B) j b ↔ pr j b ∈ sxd_bytes B" xEdge)
				(ha #"rl_octets R M P A → pr i b ∈ sxd_bytes A → pAdd P i ∈ R ∨ pr (pAdd P i) b ∈ M" rl_octets_at)
				(hb ,(cat "rl_octets R M (pAdd P " len ") B → pr j b ∈ sxd_bytes B → pAdd (pAdd P " len ") j ∈ R ∨ pr (pAdd (pAdd P " len ") j) b ∈ M") rl_octets_at)
				(s #"sx_isList abs_byte A → sx_isList sxt_Nat A ∧ bytes_seq (sxd_bytes A) (natv (list_len A))" abs_octSeq)
				(sn #"bytes_seq (sxd_bytes A) (natv (list_len A)) → pNat (natv (list_len A))" bytes_nat)
				(bj #"sx_isList abs_byte B → pr j b ∈ sxd_bytes B → word_below (natv (list_len B)) j" (!! rl_byte_in j b))
				(nj #"word_below (natv (list_len B)) j → pNat j" (word_belowNat Lid))
				(as ,(cat "(pNat P ∧ (pNat " len " ∧ pNat j)) ∧ pAdd " len " j = i → pAdd (pAdd P " len ") j = pAdd P i") rl_behind)
				(c1 ,(cat "pAdd (pAdd P " len ") j = pAdd P i → ((pAdd (pAdd P " len ") j ∈ R ∨ pr (pAdd (pAdd P " len ") j) b ∈ M) ↔ (pAdd P i ∈ R ∨ pr (pAdd P i) b ∈ M))") (by congr))
				(k1 ,(cat "bytes_at (sxd_bytes B) j b ∧ pAdd " len " j = i → " both " → pAdd P i ∈ R ∨ pr (pAdd P i) b ∈ M") (by taut la lb xb hb s sn bj nj as c1))
				(k2 ,(cat "(∃ j (bytes_at (sxd_bytes B) j b ∧ pAdd " len " j = i)) → " both " → pAdd P i ∈ R ∨ pr (pAdd P i) b ∈ M") (!! eex j k1))
				(n ,(cat both " → pNat P ∧ sx_isList abs_byte (list_append A B)") (by taut la lb z t))
				(h ,(cat both " → " (says "M" "P" "(list_append A B)")) (by taut la lb e c m xa ha k2))
				(!! rl_octets_of i b n h)))
		(theorem F pub rl_octets_then ((R M P A B class)) (cat both " → rl_octets R M P (list_append A B)") (with-dummies (i b j) 'rl_octets_then_at))

		# --Writes elsewhere
		(define stays "(rl_octets R M P O ∧ (ya_same_but M N S ∧ ya_out S P (natv (list_len O))))")
		(theorem F rl_octets_same_at ((R M N S P O class) (bound i b a j set)) (cat stays " → rl_octets R N P O")
			`(:steps
				(l #"rl_octets R M P O → pNat P ∧ sx_isList abs_byte O" rl_octets_list)
				(h0 #"rl_octets R M P O → pr i b ∈ sxd_bytes O → pAdd P i ∈ R ∨ pr (pAdd P i) b ∈ M" rl_octets_at)
				(w #"sx_isList abs_byte O → pr i b ∈ sxd_bytes O → word_below (natv (list_len O)) i" (!! rl_byte_in i b))
				(s #"(ya_same_but M N S ∧ ya_out S P (natv (list_len O))) ∧ (pNat P ∧ word_below (natv (list_len O)) i) → (pr (pAdd P i) b ∈ N ↔ pr (pAdd P i) b ∈ M)" (!! yz_same_octet a j))
				(n ,(cat stays " → pNat P ∧ sx_isList abs_byte O") (by taut l))
				(h ,(cat stays " → " (says "N" "P" "O")) (by taut l h0 w s))
				(!! rl_octets_of i b n h)))
		(theorem F pub rl_octets_same ((R M N S P O class)) (cat stays " → rl_octets R N P O") (with-dummies (i b a j) 'rl_octets_same_at))
))
