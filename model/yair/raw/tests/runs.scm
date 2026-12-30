(define-library (model yair raw tests runs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model yair raw tests io) F) model/yair/raw/tests/io:)
		(prefix (only (model memory litmus eval) F) model/memory/litmus/eval:)
		(only (model memory litmus eval) litmus-graph)
		(only (model memory litmus graph) add-theorem named app numeral set-of each-event ev lit ne not-related related-proof in? g-relation)
		(only (model yair raw tests events) put-sets))
	(export F labelled add-fits chain-cases)
	(begin
		(define F (unit "model/yair/raw/tests/runs"))
		(import-unit F model/yair/raw/tests/io:F)
		(import-unit F model/memory/litmus/eval:F)
		# --The actions of a thread and its events
		(theorem F rr_seq_none ((V class)) #"seq_of empty_class mz V"
			(proof
				(z1 #"x ∈ empty_class ↔ x ∈_class empty_class" set_mem)
				(z2 #"x ∈ mz ↔ x ∈_class mz" set_mem)
				(z3 #"¬ x ∈ empty_class" in_empty)
				(z4 #"¬ x ∈_class mz" mNoBits)
				(z5 #"T. → (x ∈ mz ↔ x ∈ empty_class)" (by taut z2 z3 z4))
				(z6 #"mz = empty_class" (ax_mp tru (!! eq_of_mem x z5)))
				(s0 #"seq_of mz mz V" seq_emptySeq)
				(s1 #"mz = empty_class → (seq_of mz mz V ↔ seq_of empty_class mz V)" (by congr))
				(by taut z6 s0 s1)))
		(theorem F rr_seq_put ((S N M E V class) (hn #"pNat N") (m #"pAdd N u1 = M") (hp #"raw_pairs S") (hs #"seq_of S N V") (h #"E ∈ V"))
			#"seq_of (adjoin_class S (pair N E)) M V"
			(proof
				(q #"e ∈ V ↔ e ∈_class V" set_mem)
				(o #"e ∈_class V → seq_of (bytes_one e) (ms mz) V" seq_oneSeq)
				(c #"seq_of S N V → seq_of (bytes_one e) (ms mz) V → seq_of (bytes_cat S N (bytes_one e)) (pAdd N (ms mz)) V" seq_catSeq)
				(c1 #"e = E → (e ∈ V ↔ E ∈ V)" (by congr))
				(c2 #"e = E → (seq_of (bytes_cat S N (bytes_one e)) (pAdd N (ms mz)) V ↔ seq_of (bytes_cat S N (bytes_one E)) (pAdd N (ms mz)) V)" (by congr))
				(k #"e = E → seq_of (bytes_cat S N (bytes_one E)) (pAdd N (ms mz)) V" (by taut q o c c1 c2 h hs))
				(he #"is_set E" (ax_mp h mem_is_set))
				(k2 #"seq_of (bytes_cat S N (bytes_one E)) (pAdd N (ms mz)) V" (ax_mp he (!! eex e k)))
				(b #"bytes_cat S N (bytes_one E) = adjoin_class S (pair N E)" (raw_cat_one hn he hp))
				(u #"ms mz = u1" (by lia))
				(m0 #"T. → pAdd N (ms mz) = pAdd N u1" (by congr))
				(m1 #"pAdd N (ms mz) = M" (ax_mp tru (mEqTrd m0 (La1i m))))
				(d #"bytes_cat S N (bytes_one E) = adjoin_class S (pair N E) ∧ pAdd N (ms mz) = M → (seq_of (bytes_cat S N (bytes_one E)) (pAdd N (ms mz)) V ↔ seq_of (adjoin_class S (pair N E)) M V)" (by congr))
				(by taut k2 b m1 d)))
		(theorem F rr_in_thread ((G A T K L O V X class) (he #"le_event G A T K L O V X")) #"A ∈ ex_thread G T"
			(proof
				(m #"x ∈ ex_thread G T ↔ x ∈ ex_E G ∧ ex_tid G x = T" in_ex_thread)
				(e #"x = A → x ∈ ex_E G" (le_E he))
				(t #"x = A → ex_tid G x = T" (le_tid he))
				(c #"x = A → (x ∈ ex_thread G T ↔ A ∈ ex_thread G T)" (by congr))
				(k #"x = A → A ∈ ex_thread G T" (by taut m e t c))
				(d #"A ∈ ex_E G" (by taut he (le_event G A T K L O V X)))
				(ax_mp (ax_mp d mem_is_set) (!! eex x k))))
		(theorem F rr_num_yes ((G T F N A class) (a set) (bound i set) (hn #"is_set N") (h #"pair N A ∈ F")) #"a = A → ex_tid G a = T → ∃ i bytes_at F i a"
			(proof
				(s #"bytes_at F i a ↔ pair i a ∈ F" raw_at_pair)
				(c #"i = N ∧ a = A → (pair i a ∈ F ↔ pair N A ∈ F)" (by congr))
				(k #"i = N → a = A → bytes_at F i a" (by taut s c h))
				(r #"a = A → ∃ i bytes_at F i a" (!! rg_has i hn k))
				(by taut r)))
		(theorem F rr_num_no ((G A T K L O V X T2 class) (a set) (p wff) (he #"le_event G A T K L O V X") (n #"¬ T = T2")) #"a = A → ex_tid G a = T2 → p"
			(proof (m #"a = A → ¬ ex_tid G a = T2" (le_tid_not he n)) (by taut m)))
		# `P` of 2 events is that `po` orders them as their numbers are
		(theorem F rr_po ((G I A J B class) (i a j b set) (h #"paLT I J ↔ related (ex_po G) A B")) #"j = J ∧ b = B → i = I ∧ a = A → (paLT i j ↔ related (ex_po G) a b)"
			(proof
				(c1 #"i = I ∧ j = J → (paLT i j ↔ paLT I J)" (by congr))
				(c2 #"a = A ∧ b = B → (related (ex_po G) a b ↔ related (ex_po G) A B)" (by congr))
				(by taut h c1 c2)))
		(theorem F rr_both ((p q wff) (h1 #"p") (h2 #"q")) #"p ↔ q" (proof (by taut h1 h2)))
		(theorem F rr_neither ((p q wff) (h1 #"¬ p") (h2 #"¬ q")) #"p ↔ q" (proof (by taut h1 h2)))
		(theorem F rr_no_addr ((R class) (i j a set) (p q wff) (e #"R = empty_class")) #"p → q → (related R j a ↔ i ∈ empty_class)"
			(proof
				(n #"¬ related R j a" (rg_none e))
				(m #"¬ i ∈ empty_class" in_empty)
				(by taut n m)))
		(def F local rr_fit ((G F S class) (i a set) (dummy z l d q c j b set)) wff
			#"∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → ((related (imm_data G) b a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) b a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) b a ↔ j ∈ q) ∧ (related (imm_ctrl G) b a ↔ j ∈ c)))")
		(theorem F rr_event0 ((G F S I A T K L O V X Q class) (i a z l o q set) (bound j b set) (he #"le_event G A T K L O V X")
				(hs #"pair I (ym_action (pair K (pair L (pair O (pair V X)))) empty_class Q empty_class) ∈ S")
				(hd #"imm_data G = empty_class") (hc #"imm_casdep G = empty_class") (ht #"imm_ctrl G = empty_class")
				(ha #"related F j b → a = A → (related (imm_addr G) b a ↔ j ∈ Q)"))
			#"z = ym_action (pair K (pair L (pair O (pair V X)))) empty_class Q empty_class → l = pair K (pair L (pair O (pair V X))) → o = empty_class → q = Q → i = I ∧ a = A → rr_fit G F S i a"
			(proof
				(e0 #"(l = pair K (pair L (pair O (pair V X))) ∧ o = empty_class) ∧ q = Q → ym_action l o q o = ym_action (pair K (pair L (pair O (pair V X)))) empty_class Q empty_class" (by congr))
				(e2 #"z = ym_action (pair K (pair L (pair O (pair V X)))) empty_class Q empty_class → ym_action l o q o = ym_action (pair K (pair L (pair O (pair V X)))) empty_class Q empty_class → z = ym_action l o q o" (exp (mEqTrd anl (opsSym anr))))
				(s1 #"bytes_at S i z ↔ pair i z ∈ S" raw_at_pair)
				(s2 #"i = I ∧ z = ym_action (pair K (pair L (pair O (pair V X)))) empty_class Q empty_class → (pair i z ∈ S ↔ pair I (ym_action (pair K (pair L (pair O (pair V X)))) empty_class Q empty_class) ∈ S)" (by congr))
				(g0 #"((ex_kind G A = K ∧ ex_loc G A = L) ∧ (ex_ord G A = O ∧ ex_val G A = V)) ∧ ex_excl G A = X → pair (ex_kind G A) (pair (ex_loc G A) (pair (ex_ord G A) (pair (ex_val G A) (ex_excl G A)))) = pair K (pair L (pair O (pair V X)))" (by congr))
				(g1 #"((ex_kind G A = K ∧ ex_loc G A = L) ∧ (ex_ord G A = O ∧ ex_val G A = V)) ∧ ex_excl G A = X → ex_label G A = pair K (pair L (pair O (pair V X)))" g0)
				(g2 #"a = A → ex_label G a = ex_label G A" (by congr))
				(g3 #"ex_label G a = ex_label G A → ex_label G A = pair K (pair L (pair O (pair V X))) → ex_label G a = pair K (pair L (pair O (pair V X)))" Teqtr)
				(g4 #"l = pair K (pair L (pair O (pair V X))) → ex_label G a = pair K (pair L (pair O (pair V X))) → l = ex_label G a" (exp (mEqTrd anl (opsSym anr))))
				(n1 #"¬ related (imm_data G) b a" (rg_none hd))
				(n2 #"¬ related (imm_casdep G) b a" (rg_none hc))
				(n3 #"¬ related (imm_ctrl G) b a" (rg_none ht))
				(m1 #"o = empty_class → (j ∈ o ↔ j ∈ empty_class)" (by congr))
				(m2 #"¬ j ∈ empty_class" in_empty)
				(m3 #"q = Q → (j ∈ q ↔ j ∈ Q)" (by congr))
				(s3 #"bytes_at F j b ↔ pair j b ∈ F" raw_at_pair)
				(s4 #"related F j b ↔ pair j b ∈ F" Lbiid)
				(d #"(o = empty_class ∧ q = Q) ∧ a = A → (bytes_at F j b → ((related (imm_data G) b a ↔ j ∈ o ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) b a ↔ j ∈ o ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) b a ↔ j ∈ q) ∧ (related (imm_ctrl G) b a ↔ j ∈ o))" (by taut n1 n2 n3 m1 m2 m3 s3 s4 ha))
				(d2 #"(o = empty_class ∧ q = Q) ∧ a = A → ∀ j ∀ b (bytes_at F j b → ((related (imm_data G) b a ↔ j ∈ o ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) b a ↔ j ∈ o ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) b a ↔ j ∈ q) ∧ (related (imm_ctrl G) b a ↔ j ∈ o))" (!! iald j (!! iald b d)))
				(k #"((z = ym_action (pair K (pair L (pair O (pair V X)))) empty_class Q empty_class ∧ l = pair K (pair L (pair O (pair V X)))) ∧ (o = empty_class ∧ q = Q)) ∧ (i = I ∧ a = A) → (bytes_at S i z ∧ z = ym_action l o q o) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → ((related (imm_data G) b a ↔ j ∈ o ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) b a ↔ j ∈ o ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) b a ↔ j ∈ q) ∧ (related (imm_ctrl G) b a ↔ j ∈ o))"
					(by taut e0 e2 s1 s2 hs g1 g2 g3 g4 he d2 (le_event G A T K L O V X)))
				(k2 #"((z = ym_action (pair K (pair L (pair O (pair V X)))) empty_class Q empty_class ∧ l = pair K (pair L (pair O (pair V X)))) ∧ (o = empty_class ∧ q = Q)) ∧ (i = I ∧ a = A) → ∃ z1 ∃ l1 ∃ d1 ∃ q1 ∃ c1 ((bytes_at S i z1 ∧ z1 = ym_action l1 d1 q1 c1) ∧ l1 = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → ((related (imm_data G) b a ↔ j ∈ d1 ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) b a ↔ j ∈ d1 ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) b a ↔ j ∈ q1) ∧ (related (imm_ctrl G) b a ↔ j ∈ c1)))" (by exi k z l o q o))
				(k3 #"((z = ym_action (pair K (pair L (pair O (pair V X)))) empty_class Q empty_class ∧ l = pair K (pair L (pair O (pair V X)))) ∧ (o = empty_class ∧ q = Q)) ∧ (i = I ∧ a = A) → rr_fit G F S i a" k2)
				(by taut k3)))
		# The event `A`, which has the number `I`, and the action `I`: all the dependencies but `addr` are empty
		(theorem F rr_event ((G F S I A T K L O V X Q class) (i a set) (bound j b set) (he #"le_event G A T K L O V X") (hq #"is_set Q")
				(hs #"pair I (ym_action (pair K (pair L (pair O (pair V X)))) empty_class Q empty_class) ∈ S")
				(hd #"imm_data G = empty_class") (hc #"imm_casdep G = empty_class") (ht #"imm_ctrl G = empty_class")
				(ha #"related F j b → a = A → (related (imm_addr G) b a ↔ j ∈ Q)"))
			#"i = I ∧ a = A → rr_fit G F S i a"
			(put-sets '((z . ym_action_set) (l . ym_pair_set) (o . empty_is_set) (q . hq)) '(!! rr_event0 j b he hs hd hc ht ha)))
		(theorem F rr_fits ((G T S N F class) (bound a b i j z l d q c set) (h1 #"seq_of F N (ex_thread G T)")
				(h2 #"a ∈ ex_E G → ex_tid G a = T → ∃ i bytes_at F i a") (h3 #"related F i a → related F j b → (paLT i j ↔ related (ex_po G) a b)")
				(h4 #"related F i a → rr_fit G F S i a"))
			#"ym_fits G T S N F"
			(proof
				(m #"a ∈ ex_thread G T ↔ a ∈ ex_E G ∧ ex_tid G a = T" in_ex_thread)
				(sa #"bytes_at F i a ↔ pair i a ∈ F" raw_at_pair)
				(ra #"related F i a ↔ pair i a ∈ F" Lbiid)
				(sb #"bytes_at F j b ↔ pair j b ∈ F" raw_at_pair)
				(rb #"related F j b ↔ pair j b ∈ F" Lbiid)
				(q2 #"a ∈ ex_thread G T → ∃ i bytes_at F i a" (by taut m h2))
				(q3 #"bytes_at F i a ∧ bytes_at F j b → (paLT i j ↔ related (ex_po G) a b)" (by taut sa ra sb rb h3))
				(u #"rr_fit G F S i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → ((related (imm_data G) b a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) b a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) b a ↔ j ∈ q) ∧ (related (imm_ctrl G) b a ↔ j ∈ c)))" Lid)
				(q4 #"bytes_at F i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → ((related (imm_data G) b a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) b a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) b a ↔ j ∈ q) ∧ (related (imm_ctrl G) b a ↔ j ∈ c)))" (by taut sa ra h4 u))
				(r2 #"∀ a (a ∈ ex_thread G T → ∃ i bytes_at F i a)" (!! ax_gen a q2))
				(r3 #"∀ i ∀ j ∀ a ∀ b (bytes_at F i a ∧ bytes_at F j b → (paLT i j ↔ related (ex_po G) a b))" (!! ax_gen i (!! ax_gen j (!! ax_gen a (!! ax_gen b q3)))))
				(r4 #"∀ i ∀ a (bytes_at F i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → ((related (imm_data G) b a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) b a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) b a ↔ j ∈ q) ∧ (related (imm_ctrl G) b a ↔ j ∈ c))))" (!! ax_gen i (!! ax_gen a q4)))
				(r #"seq_of F N (ex_thread G T) ∧ ∀ a (a ∈ ex_thread G T → ∃ i bytes_at F i a) ∧ ∀ i ∀ j ∀ a ∀ b (bytes_at F i a ∧ bytes_at F j b → (paLT i j ↔ related (ex_po G) a b)) ∧ ∀ i ∀ a (bytes_at F i a → ∃ z ∃ l ∃ d ∃ q ∃ c ((bytes_at S i z ∧ z = ym_action l d q c) ∧ l = ex_label G a ∧ ∀ j ∀ b (bytes_at F j b → ((related (imm_data G) b a ↔ j ∈ d ∧ ¬ a ∈ ex_R G) ∧ (related (imm_casdep G) b a ↔ j ∈ d ∧ a ∈ ex_R G)) ∧ (related (imm_addr G) b a ↔ j ∈ q) ∧ (related (imm_ctrl G) b a ↔ j ∈ c)))) → ym_fits G T S N F" Lid)
				(ax_mp (iani (iani (iani h1 r2) r3) r4) r)))
		# --The init writes, the threads and the run
		(def F local rr_first ((M L class) (v set) (dummy a k i b set)) wff
			#"∃ a (L = ym_octet a ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ word_below word_mod8 v))) ∨ ∃ a ∃ k (L = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ ∀ i ∀ b (word_below k i ∧ pair (pAdd a i) b ∈ M → word_octet v i b)) ∨ (L = ym_space ∧ v = ym_domain M) ∨ (L = ym_io ∧ v = mz)")
		(theorem F rr_first_at ((M L L2 class) (v set)) #"L = L2 → (rr_first M L v ↔ rr_first M L2 v)"
			(proof
				(c #"L = L2 → (∃ a (L = ym_octet a ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ word_below word_mod8 v))) ∨ ∃ a ∃ k (L = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ ∀ i ∀ b (word_below k i ∧ pair (pAdd a i) b ∈ M → word_octet v i b)) ∨ (L = ym_space ∧ v = ym_domain M) ∨ (L = ym_io ∧ v = mz) ↔ ∃ a (L2 = ym_octet a ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ word_below word_mod8 v))) ∨ ∃ a ∃ k (L2 = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ ∀ i ∀ b (word_below k i ∧ pair (pAdd a i) b ∈ M → word_octet v i b)) ∨ (L2 = ym_space ∧ v = ym_domain M) ∨ (L2 = ym_io ∧ v = mz))" (by congr))
				c))
		(theorem F rr_init_yes ((G M A T K L O V X class) (x set) (bound v set) (he #"le_event G A T K L O V X") (hv #"is_set V") (h #"v = V → rr_first M L v"))
			#"x = A → x ∈ ex_init G → ∃ v (ex_val G x = v ∧ rr_first M (ex_loc G x) v)"
			(proof
				(c1 #"x = A → (ex_val G x = v ↔ ex_val G A = v)" (by congr))
				(c2 #"x = A → ex_loc G x = ex_loc G A" (by congr))
				(t #"ex_loc G x = ex_loc G A → ex_loc G A = L → ex_loc G x = L" Teqtr)
				(c3 #"ex_loc G x = L → (rr_first M (ex_loc G x) v ↔ rr_first M L v)" rr_first_at)
				(c4 #"ex_val G A = V → v = V → ex_val G A = v" (exp (mEqTrd anl (opsSym anr))))
				(k #"v = V → x = A → ex_val G x = v ∧ rr_first M (ex_loc G x) v" (by taut he h c1 c2 c3 c4 t (le_event G A T K L O V X)))
				(r #"x = A → ∃ v (ex_val G x = v ∧ rr_first M (ex_loc G x) v)" (!! rg_has v hv k))
				(by taut r)))
		(theorem F rr_init_no ((a b c wff) (h #"a → ¬ b")) #"a → b → c" (proof (by taut h)))
		(theorem F rr_init ((G M class) (bound x v set) (h #"x ∈ ex_E G → x ∈ ex_init G → ∃ v (ex_val G x = v ∧ rr_first M (ex_loc G x) v)")) #"ym_init G M"
			(proof
				(m #"x ∈ ex_init G ↔ x ∈ ex_E G ∧ ex_tid G x = tid_init" in_ex_init)
				(k #"x ∈ ex_init G → ∃ v (ex_val G x = v ∧ rr_first M (ex_loc G x) v)" (by taut h m))
				(g #"∀ x (x ∈ ex_init G → ∃ v (ex_val G x = v ∧ rr_first M (ex_loc G x) v))" (!! ax_gen x k))
				(d #"∀ x (x ∈ ex_init G → ∃ v (ex_val G x = v ∧ rr_first M (ex_loc G x) v)) → ym_init G M" Lid)
				(ax_mp g d)))
		(theorem F rr_first_io ((M class) (v set)) #"v = mz → rr_first M ym_io v"
			(proof
				(e #"ym_io = ym_io" mEqId)
				(f #"v = mz → ∃ a (ym_io = ym_octet a ∧ (bytes_at M a v ∨ (¬ value_defined M a ∧ word_below word_mod8 v))) ∨ ∃ a ∃ k (ym_io = ym_word a k ∧ yb_bits (pMul u8 k) v ∧ ∀ i ∀ b (word_below k i ∧ pair (pAdd a i) b ∈ M → word_octet v i b)) ∨ (ym_io = ym_space ∧ v = ym_domain M) ∨ (ym_io = ym_io ∧ v = mz)" (by taut e))
				f))
		(theorem F rr_loc_not ((G A T K L O V X L2 class) (x set) (he #"le_event G A T K L O V X") (n #"¬ L = L2")) #"x = A → ¬ ex_loc G x = L2"
			(proof
				(c #"x = A → ex_loc G x = ex_loc G A" (by congr))
				(t #"ex_loc G x = ex_loc G A → ex_loc G A = L → ex_loc G x = L" Teqtr)
				(t2 #"ex_loc G x = L → ex_loc G x = L2 → L = L2" Teqtr3)
				(by taut he n c t t2 (le_event G A T K L O V X))))
		(theorem F rr_ever ((G M class) (bound x set) (h #"x ∈ ex_E G → ¬ ex_loc G x = ym_space")) #"ym_ever G M = M"
			(proof
				(w #"x ∈ ex_W G ↔ x ∈ ex_E G ∧ ex_kind G x = kind_write" in_ex_W)
				(k #"x ∈ ex_W G → ¬ ex_loc G x = ym_space" (by taut w h))
				(ax_mp (!! ax_gen x k) (!! ym_ever_same x))))
		(theorem F rr_thread_init ((G A K L O V X class) (x t set) (p wff) (he #"le_event G A tid_init K L O V X")) #"x = A → ex_tid G x = t → ¬ t = tid_init → p"
			(proof
				(m #"x = A → ex_tid G x = tid_init" (le_tid he))
				(e #"ex_tid G x = t → ex_tid G x = tid_init → t = tid_init" Teqtr3)
				(by taut m e)))
		(theorem F rr_thread_has ((G A T2 K L O V X T B class) (x t set) (bound b set) (he #"le_event G A T2 K L O V X") (hb #"is_set B") (h #"pair T2 B ∈ T"))
			#"x = A → ex_tid G x = t → ¬ t = tid_init → ∃ b pair t b ∈ T"
			(proof
				(m #"x = A → ex_tid G x = T2" (le_tid he))
				(e #"ex_tid G x = t → ex_tid G x = T2 → t = T2" Teqtr3)
				(c #"t = T2 ∧ b = B → (pair t b ∈ T ↔ pair T2 B ∈ T)" (by congr))
				(k #"b = B → t = T2 → pair t b ∈ T" (by taut c h))
				(r #"t = T2 → ∃ b pair t b ∈ T" (!! rg_has b hb k))
				(by taut m e r)))
		(theorem F rr_thread ((P L M G T1 B class) (t b set) (bound s set) (n #"¬ T1 = tid_init") (h #"∃ s ym_thread_at P L M G T1 B s"))
			#"t = T1 ∧ b = B → ¬ t = tid_init ∧ ∃ s ym_thread_at P L M G t b s"
			(proof
				(c #"t = T1 ∧ b = B → (∃ s ym_thread_at P L M G t b s ↔ ∃ s ym_thread_at P L M G T1 B s)" (by congr))
				(d #"t = T1 → ¬ t = tid_init" (rg_differ n))
				(by taut c d h)))
		(theorem F rr_end ((P L M B G T G2 D C E S N K I class) (bound s set) (h #"raw_here P L M B G2 D C E S N K") (f #"ym_fits G T S N I")
				(hg #"is_set G2") (hd #"is_set D") (hc #"is_set C") (he #"is_set E") (hw #"is_set S") (hn #"is_set N") (hk #"is_set K") (hf #"is_set I"))
			#"∃ s ym_thread_at P L M G T B s"
			(proof
				(d #"raw_here P L M B G2 D C E S N K → ∃ s (s = ym_state G2 D C E S N K ∧ ym_at P L M B s)" Lid)
				(t #"s = ym_state G2 D C E S N K ∧ ym_at P L M B s → ym_thread_at P L M G T B s" (rg_thread hg hd hc he hw hn hk hf f))
				(k #"∃ s (s = ym_state G2 D C E S N K ∧ ym_at P L M B s) → ∃ s ym_thread_at P L M G T B s" (!! eximi s t))
				(by taut h d k)))
		(theorem F rr_runs ((P L T M G class) (bound t x b s set) (h1 #"raw_consistent G") (h2 #"ym_init G M") (h3 #"imm_Wstrong G = empty_class")
				(h4 #"x ∈ ex_E G → ex_tid G x = t → ¬ t = tid_init → ∃ b pair t b ∈ T")
				(h5 #"related T t b → ¬ t = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G t b s"))
			#"ym_runs P L T M G"
			(proof
				(u #"ym_no_strong G" h3)
				(m #"x ∈ ex_thread G t ↔ x ∈ ex_E G ∧ ex_tid G x = t" in_ex_thread)
				(a1 #"x ∈ ex_thread G t → ¬ t = tid_init → ∃ b pair t b ∈ T" (by taut m h4))
				(a2 #"∃ x x ∈ ex_thread G t → ¬ t = tid_init → ∃ b pair t b ∈ T" (!! eex x a1))
				(a3 #"¬ t = tid_init ∧ (∃ x x ∈ ex_thread G t) → ∃ b pair t b ∈ T" (by taut a2))
				(a4 #"∀ t (¬ t = tid_init ∧ (∃ x x ∈ ex_thread G t) → ∃ b pair t b ∈ T)" (!! ax_gen t a3))
				(b1 #"pair t b ∈ T → ¬ t = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G t b s" h5)
				(b2 #"∀ t ∀ b (pair t b ∈ T → ¬ t = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G t b s)" (!! ax_gen t (!! ax_gen b b1)))
				(r #"(raw_consistent G ∧ ym_init G M) ∧ ym_no_strong G ∧ ∀ t (¬ t = tid_init ∧ (∃ x x ∈ ex_thread G t) → ∃ b pair t b ∈ T) ∧ ∀ t ∀ b (pair t b ∈ T → ¬ t = tid_init ∧ ∃ s ym_thread_at P L (ym_ever G M) G t b s) → ym_runs P L T M G" Lid)
				(ax_mp (iani (iani (iani (iani h1 h2) u) a4) b2) r)))
		(theorem F rr_same_ever ((P L G M N B T class) (bound s set) (e #"M = N") (h #"∃ s ym_thread_at P L N G T B s")) #"∃ s ym_thread_at P L M G T B s"
			(proof (c #"M = N → (∃ s ym_thread_at P L M G T B s ↔ ∃ s ym_thread_at P L N G T B s)" (by congr)) (by taut e h c)))
		(theorem F rr_no_mem ((K class) (hk #"is_set K")) #"ym_wf (raw_prog K) raw_threads empty_class"
			(proof
				(n #"¬ p ∈ empty_class" in_empty)
				(h #"p ∈ empty_class → ∃ a ∃ v (p = pair a v ∧ word_below word_mod64 a ∧ word_below word_mod8 v ∧ value_defined empty_class a)" (by taut n))
				(!! rg_wf_mem p a v hk h)))
		# --The proofs of a run, written from the description of its graph for `litmus-graph`
		# `litmus-graph` with other locations and values than numbers: LABELS are (NUMBER TEXT . PROOF), 2 to the 20th up to the 23th
		# with the class each stands for and that it is a set, APART the proofs (NUMBER NUMBER . PROOF) that 2 of them differ
		(define (labelled u g labels apart)
			(lets ((before (get u 'decls '())) (v (litmus-graph u g)) (all (get v 'decls '())) (new (take all (- (length all) (length before))))
					(stand (map car labels)) (numbers (append stand (fold append '() (map (λ (e) (list (car e) (cadr e) (list-ref e 3) (list-ref e 4))) (caddr g)))))
					(others (fold append '() (map (λ (a) (fold append '() (map (λ (b) (list (ne g a b) (ne g b a))) numbers))) stand)))
					(proofs (map (λ (p) (cons (ne g (car p) (cadr p)) (cddr p))) apart))
					(sets (map (λ (l) (cons (set-of (car l)) (cddr l))) labels))
					(in-text (λ (s) (fold (λ (s l) (str-replace s (numeral (car l)) (cadr l))) s labels)))
					(in-proof
						(λ (p)
							(let loop ((p p))
								(cond
									((not (pair? p)) p)
									((and (eq? (car p) 'lg_nat_set) (assoc p sets)) => cdr)
									(else (cons (loop (car p)) (loop (cdr p)))))))))
				(put u 'decls
					(foldr
						(λ (d out)
							(lets ((name (cadr d)) (p (list-ref d 4)) (known (assq name proofs)))
								(cond
									((and (memq name others) (not known)) out)
									(else (cons (list (car d) name (caddr d) (in-text (list-ref d 3)) (cons (if known (cdr known) (in-proof (car p))) (cdr p))) out)))))
						before new))))
		# from (CASE . PAIR) of `x = A ∧ y = B → p` for each (A . B) of PAIRS, a written out class, a proof of `related PAIRS x y → p`
		(define (chain-cases pairs case)
			(fold (λ (t p) `(lg_all_put ,(set-of (car p)) ,(set-of (cdr p)) ,t ,(case p))) 'lg_all_none pairs))
		(define (in-chain k n) (fold (λ (t i) `(lg_still ,t)) '(lg_last ym_pair_set) (iota (+ k 1) 1 n)))
		(define (at-most g k) (string->symbol (string-append "rr_" g (number->string k))))
		(define (less i j) (at-most (string-append "lt" (number->string i) "_") j))
		(define F
			(fold
				(λ (u i)
					(fold
						(λ (u j) (add-theorem u (less i j) '() (string-append (if (< i j) "" "¬ ") "paLT " (numeral i) " " (numeral j)) '(:steps (by lia))))
						(add-theorem u (at-most "add" i) '() (string-append "pAdd " (numeral i) " u1 = " (numeral (+ i 1))) '(:steps (by lia)))
						(iota 0 1 5)))
				F (iota 0 1 5)))
		# NAME: `ym_fits G T ACTIONS N ..` for the events IDS of the thread T of the graph g; ADDR gives for some the numbers of the loads that
		# their address depends on: (ID TEXT . PROOF of the case)
		(define (add-fits u g name t actions ids addr)
			(lets ((n (length ids)) (graph (car g)) (nums (iota 0 1 n)) (pairs (zip cons nums ids))
					(f (fold (λ (s p) (app "adjoin_class" s (app "pair" (numeral (car p)) (numeral (cdr p))))) "empty_class" pairs))
					(field (λ (n) (named g "_f" n)))
					(seq
						(fold
							(λ (t p) `(rr_seq_put ,(cadr (set-of (car p))) ,(at-most "add" (car p))
								,(fold (λ (t q) `(raw_pairs_adjoin ,(set-of (car q)) ,(set-of (cdr q)) ,t)) 'raw_pairs_none (take pairs (car p)))
								,t (rr_in_thread ,(ev g (cdr p)))))
							'rr_seq_none pairs))
					(nums-of
						(each-event g
							(λ (id)
								(let ((p (find (λ (p) (= (cdr p) id)) pairs)))
									(if p `(!! rr_num_yes i ,(set-of (car p)) ,(in-chain (car p) n)) `(rr_num_no ,(ev g id) ,(ne g (cadr (find (λ (e) (= (car e) id)) (caddr g))) t)))))))
					(order
						(chain-cases pairs
							(λ (p)
								`(lg_com
									,(chain-cases pairs
										(λ (q)
											`(rr_po
												,(if (in? g 6 (cdr p) (cdr q)) `(rr_both ,(less (car p) (car q)) ,(related-proof g 6 (cdr p) (cdr q)))
													`(rr_neither ,(less (car p) (car q)) ,(not-related g 6 (cdr p) (cdr q)))))))))))
					(fit
						(chain-cases pairs
							(λ (p)
								(let ((d (assv (cdr p) addr)))
									`(!! rr_event j b ,(ev g (cdr p)) ,(if d 'raw_single_set 'empty_is_set) ,(in-chain (car p) n) ,(field 11) ,(field 14) ,(field 13)
										,(if d (chain-cases pairs (cdr d)) `(rr_no_addr ,(field 12)))))))))
				(add-theorem u name '() (app "ym_fits" graph (numeral t) actions (numeral n) f) `(!! rr_fits a b i j z l d q c ,seq ,nums-of ,order ,fit))))
		# --The program that only exits
		(def F pub raw_halt_block () class #"yb_let mz (yb_const u40 mz) (linux_amd64_exit mz)")
		(def F pub raw_halt_graph () class
			#"put_rmw (put_mo (put_rf (put_po (put_po (put_po (put_node (put_node (put_node empty_class mz tid_init kind_write ym_io ord_rlx mz excl_no) u1 u1 kind_read ym_io ord_rlx mz excl_yes) u2 u1 kind_write ym_io ord_rlx (pr (linux_amd64_exitEvent mz) mz) excl_yes) mz u1) mz u2) u1 u2) mz u1) mz u2) u1 u2")
		(define halt '("raw_halt_graph" "rrh" ((0 0 w 1048576 0) (1 1 r 1048576 0 rlx x) (2 1 w 1048576 2097152 rlx x)) ((0 1) (0 2) (1 2)) ((0 1)) ((0 2)) ((1 2)) () () ()))
		(define F (labelled F halt '((1048576 "ym_io" . ym_pair_set) (2097152 "(pr (linux_amd64_exitEvent mz) mz)" . raw_pr_set)) '()))
		(def F local rr_halt_names () class #"adjoin_class empty_class (pair mz (pr (yb_bv u40) mz))")
		(def F local rr_halt_actions () class
			#"adjoin_class (adjoin_class empty_class (pair mz (ym_action (ym_label_ex kind_read ym_io ord_rlx mz) empty_class empty_class empty_class))) (pair u1 (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr (linux_amd64_exitEvent mz) mz)) empty_class empty_class empty_class))")
		(define F (add-fits F halt 'rrh_fits 1 "rr_halt_actions" '(1 2) '()))
		(theorem F rr_exits0 ((G S N N2 S2 A V Y class) (c v y u set) (n #"pAdd N u2 = N2") (a #"yb_at G A (yb_bv u40) V") (r #"ym_running Y")
				(w #"bytes_cat S N (ym_emit Y (linux_amd64_exitEvent V) empty_class empty_class) = S2"))
			#"c = A → v = V → y = Y → u = ym_state G empty_class empty_class mz S2 N2 mz → ym_exit_step G empty_class empty_class mz S N (linux_amd64_exit A) u"
			(proof
				(o #"c = A → linux_amd64_exit c = linux_amd64_exit A" (by congr))
				(o1 #"linux_amd64_exit c = linux_amd64_exit A → linux_amd64_exit A = linux_amd64_exit c" Teqcom)
				(a1 #"c = A ∧ v = V → (yb_at G c (yb_bv u40) v ↔ yb_at G A (yb_bv u40) V)" (by congr))
				(g #"y = Y → (ym_running y ↔ ym_running Y)" (by congr))
				(d #"ym_deps empty_class c = empty_class" raw_no_deps)
				(s #"v = V ∧ y = Y → ym_state G empty_class empty_class mz (bytes_cat S N (ym_emit y (linux_amd64_exitEvent v) (ym_deps empty_class c) empty_class)) (pAdd N u2) mz = ym_state G empty_class empty_class mz (bytes_cat S N (ym_emit Y (linux_amd64_exitEvent V) empty_class empty_class)) N2 mz" (by congr))
				(s1 #"T. → ym_state G empty_class empty_class mz (bytes_cat S N (ym_emit Y (linux_amd64_exitEvent V) empty_class empty_class)) N2 mz = ym_state G empty_class empty_class mz S2 N2 mz" (by congr))
				(s2 #"v = V ∧ y = Y → ym_state G empty_class empty_class mz (bytes_cat S N (ym_emit y (linux_amd64_exitEvent v) (ym_deps empty_class c) empty_class)) (pAdd N u2) mz = ym_state G empty_class empty_class mz S2 N2 mz" (mEqTrd s (La1i (ax_mp tru s1))))
				(t #"u = ym_state G empty_class empty_class mz S2 N2 mz → ym_state G empty_class empty_class mz (bytes_cat S N (ym_emit y (linux_amd64_exitEvent v) (ym_deps empty_class c) empty_class)) (pAdd N u2) mz = ym_state G empty_class empty_class mz S2 N2 mz → u = ym_state G empty_class empty_class mz (bytes_cat S N (ym_emit y (linux_amd64_exitEvent v) (ym_deps empty_class c) empty_class)) (pAdd N u2) mz" (exp (mEqTrd anl (opsSym anr))))
				(k #"((c = A ∧ v = V) ∧ y = Y) ∧ u = ym_state G empty_class empty_class mz S2 N2 mz → (linux_amd64_exit A = linux_amd64_exit c ∧ yb_at G c (yb_bv u40) v) ∧ ym_running y ∧ u = ym_state G empty_class empty_class mz (bytes_cat S N (ym_emit y (linux_amd64_exitEvent v) (ym_deps empty_class c) empty_class)) (pAdd N u2) mz" (by taut o o1 a a1 g r s2 t))
				(e #"((c = A ∧ v = V) ∧ y = Y) ∧ u = ym_state G empty_class empty_class mz S2 N2 mz → ym_exit_step G empty_class empty_class mz S N (linux_amd64_exit A) u" (by exi k c v y))
				(by taut e)))
		(theorem F rr_halt_names_set () #"is_set rr_halt_names" '(ax_mp empty_is_set ym_adjoin_set))
		(theorem F rr_halt_ends ((P L M B class)) #"pr B (pr mz raw_halt_block) ∈ P → raw_here P L M B rr_halt_names empty_class empty_class mz rr_halt_actions u2 mz"
			(proof
				(a #"pr B (pr mz raw_halt_block) ∈ P → raw_here P L M B empty_class empty_class empty_class mz empty_class mz raw_halt_block" (raw_here_start raw_pr_set))
				(a2 #"raw_here P L M B empty_class empty_class empty_class mz empty_class mz raw_halt_block → raw_here P L M B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u40 mz) (linux_amd64_exit mz))" Lid)
				(p1 #"ym_pure P L (yb_const u40 mz) empty_class empty_class (pr (yb_bv u40) mz) empty_class" (ax_mp io_bits_zero (raw_const raw_set40 raw_set0)))
				(e1 #"yb_set empty_class mz (pr (yb_bv u40) mz) = rr_halt_names" (raw_set_new raw_set0 raw_pr_set raw_pairs_none raw_absent_none))
				(d1 #"ym_deps_set empty_class mz empty_class = empty_class" (raw_deps_none raw_pairs_none raw_absent_none))
				(b #"raw_here P L M B empty_class empty_class empty_class mz empty_class mz (yb_let mz (yb_const u40 mz) (linux_amd64_exit mz)) → raw_here P L M B rr_halt_names empty_class empty_class mz empty_class mz (linux_amd64_exit mz)"
					(raw_here_pure empty_is_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_set0 raw_pr_set raw_pr_set raw_pr_set empty_is_set e1 d1 p1))
				(v0 #"pr mz (pr (yb_bv u40) mz) ∈ rr_halt_names" (raw_last ym_pair_set))
				(v1 #"yb_at rr_halt_names mz (yb_bv u40) mz" v0)
				(n #"pAdd mz u2 = u2" (by lia))
				(w0 #"bytes_cat empty_class mz (ym_two (ym_action (ym_label_ex kind_read ym_io ord_rlx mz) empty_class empty_class empty_class) (ym_action (ym_label_ex kind_write ym_io ord_rlx (pr (linux_amd64_exitEvent mz) mz)) empty_class empty_class empty_class)) = rr_halt_actions" (at_cat_two pZeroNat (by lia) raw_set1 ym_action_set ym_action_set raw_pairs_none))
				(w #"bytes_cat empty_class mz (ym_emit mz (linux_amd64_exitEvent mz) empty_class empty_class) = rr_halt_actions" w0)
				(e0 #"c = mz → v = mz → y = mz → u = ym_state rr_halt_names empty_class empty_class mz rr_halt_actions u2 mz → ym_exit_step rr_halt_names empty_class empty_class mz empty_class mz (linux_amd64_exit mz) u" (rr_exits0 n v1 io_runs_none w))
				(e #"u = ym_state rr_halt_names empty_class empty_class mz rr_halt_actions u2 mz → ym_exit_step rr_halt_names empty_class empty_class mz empty_class mz (linux_amd64_exit mz) u" (ax_mp raw_set0 (!! eex y (ax_mp raw_set0 (!! eex v (ax_mp raw_set0 (!! eex c e0)))))))
				(f #"ym_exit_step rr_halt_names empty_class empty_class mz empty_class mz (linux_amd64_exit mz) u → raw_case P L M rr_halt_names empty_class empty_class mz empty_class mz (linux_amd64_exit mz) u" raw_case_exit)
				(h #"u = ym_state rr_halt_names empty_class empty_class mz rr_halt_actions u2 mz → T. → raw_case P L M rr_halt_names empty_class empty_class mz empty_class mz (linux_amd64_exit mz) u" (by taut e f))
				(d #"raw_here P L M B rr_halt_names empty_class empty_class mz empty_class mz (linux_amd64_exit mz) → T. → raw_here P L M B rr_halt_names empty_class empty_class mz rr_halt_actions u2 mz" (!! raw_here_next u rr_halt_names_set empty_is_set empty_is_set raw_set0 empty_is_set raw_set0 raw_pr_set h))
				(by taut a a2 b d)))
		(theorem F rr_io_no_space () #"¬ ym_io = ym_space"
			(proof (n #"¬ ms (ms (ms mz)) = ms (ms mz)" (by lia)) (k #"¬ pair (ms (ms (ms mz))) mz = ym_space" (rg_no_space n)) k))
		(theorem F rr_halt_ever () #"ym_ever raw_halt_graph empty_class = empty_class" `(!! rr_ever x ,(each-event halt (λ (id) `(rr_loc_not ,(ev halt id) rr_io_no_space)))))
		(theorem F rr_halt_init () #"ym_init raw_halt_graph empty_class"
			`(!! rr_init x v ,(each-event halt (λ (id) (if (= id 0) `(!! rr_init_yes v ,(ev halt 0) raw_set0 rr_first_io) `(rr_init_no ,(lit halt "init" id)))))))
		(theorem F pub raw_halt_wf () #"ym_wf (raw_prog raw_halt_block) raw_threads empty_class" '(rr_no_mem raw_pr_set))
		(theorem F rr_halt_thread ((bound s set)) #"∃ s ym_thread_at (raw_prog raw_halt_block) raw_layout empty_class raw_halt_graph u1 mz s"
			'(!! rr_end s (ax_mp rg_prog_has rr_halt_ends) rrh_fits rr_halt_names_set empty_is_set empty_is_set raw_set0 (ax_mp (ax_mp empty_is_set ym_adjoin_set) ym_adjoin_set) raw_set2 raw_set0
				(ax_mp (ax_mp empty_is_set ym_adjoin_set) ym_adjoin_set)))
		(theorem F pub raw_halt_run () #"ym_runs (raw_prog raw_halt_block) raw_layout raw_threads empty_class raw_halt_graph"
			`(!! rr_runs t x b s rrh_consistent rr_halt_init rrh_f15
				,(each-event halt (λ (id) (if (= id 0) `(rr_thread_init ,(ev halt 0)) `(!! rr_thread_has b ,(ev halt id) raw_set0 (lg_last ym_pair_set)))))
				,(chain-cases '((1 . 0)) (λ (p) '(!! rr_thread s rg_ne10 (!! rr_same_ever s rr_halt_ever (!! rr_halt_thread s)))))))
		(theorem F rr_last ((A B C class) (x y set) (n #"¬ C = A")) #"x = C ∧ y = B → ¬ x = A"
			(proof
				(e #"x = C → x = A → C = A" Teqtr3)
				(by taut e n)))
		(theorem F rr_trace ((G A T O V X class) (bound x y set) (he #"le_event G A T kind_write ym_io O V X") (h #"related (ex_mo G) x y → ¬ x = A")) #"ym_trace G V"
			(proof
				(w #"x = A → x ∈ ex_W G" (le_both in_ex_W (le_E he) (le_kind he)))
				(c1 #"x = A → ex_loc G x = ex_loc G A" (by congr))
				(c2 #"x = A → ex_val G x = ex_val G A" (by congr))
				(t1 #"ex_loc G x = ex_loc G A → ex_loc G A = ym_io → ex_loc G x = ym_io" Teqtr)
				(t2 #"ex_val G x = ex_val G A → ex_val G A = V → ex_val G x = V" Teqtr)
				(n0 #"related (ex_mo G) x y → ¬ x = A" h)
				(n1 #"∃ y related (ex_mo G) x y → ¬ x = A" (!! eex y n0))
				(k #"x = A → T. → (x ∈ ex_W G ∧ ex_loc G x = ym_io) ∧ ex_val G x = V ∧ ¬ ∃ y related (ex_mo G) x y" (by taut he w c1 c2 t1 t2 n1 (le_event G A T kind_write ym_io O V X)))
				(d #"A ∈ ex_E G" (by taut he (le_event G A T kind_write ym_io O V X)))
				(k2 #"T. → ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_io) ∧ ex_val G x = V ∧ ¬ ∃ y related (ex_mo G) x y)" (!! rg_has x (ax_mp d mem_is_set) k))
				(r #"(V = mz ∧ ¬ ∃ x (x ∈ ex_W G ∧ ex_loc G x = ym_io)) ∨ ∃ x ((x ∈ ex_W G ∧ ex_loc G x = ym_io) ∧ ex_val G x = V ∧ ¬ ∃ y related (ex_mo G) x y) → ym_trace G V" Lid)
				(by taut k2 r)))
		(theorem F rr_traces ((P T M L G H class) (hl #"is_set L") (hg #"is_set G") (hh #"is_set H") (y #"yb_layout P L") (r #"ym_runs P L T M G") (t #"ym_trace G H")) #"H ∈ ym_traces P T M"
			(proof
				(c1 #"l = L → (yb_layout P l ↔ yb_layout P L)" (by congr))
				(c2 #"l = L ∧ g = G → (ym_runs P l T M g ↔ ym_runs P L T M G)" (by congr))
				(c3 #"g = G ∧ h = H → (ym_trace g h ↔ ym_trace G H)" (by congr))
				(k #"g = G → l = L ∧ h = H → (yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h" (by taut y r t c1 c2 c3))
				(k1 #"l = L ∧ h = H → ∃ g ((yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h)" (!! rg_has g hg k))
				(k2 #"l = L → h = H → ∃ g ((yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h)" (by taut k1))
				(k3 #"h = H → ∃ l ∃ g ((yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h)" (!! rg_has l hl k2))
				(c #"h1 = h → (∃ l ∃ g ((yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h1) ↔ ∃ l ∃ g ((yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h))" (by congr))
				(m #"h ∈ ym_traces P T M ↔ ∃ l ∃ g ((yb_layout P l ∧ ym_runs P l T M g) ∧ ym_trace g h)" (!! in_abs h1 c))
				(q #"h = H → (h ∈ ym_traces P T M ↔ H ∈ ym_traces P T M)" (by congr))
				(z #"h = H → H ∈ ym_traces P T M" (by taut k3 m q))
				(ax_mp hh (!! eex h z))))
		(theorem F pub raw_halt_trace () #"pr (linux_amd64_exitEvent mz) mz ∈ ym_traces (raw_prog raw_halt_block) raw_threads empty_class"
			`(rr_traces rg_layout_set rrh_set raw_pr_set raw_prog_layout raw_halt_run
				(!! rr_trace x y ,(ev halt 2) (lg_all_eq rrh_f8 ,(chain-cases '((0 . 2)) (λ (p) `(rr_last ,(ne halt 0 2)))))))))
	)
