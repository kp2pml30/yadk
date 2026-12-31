# Jumps to a word, and the calls of Linux
(define-library (backend baseline proof calls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-suc)
		(only (model yair raw area) pow2-num)
		(prefix (only (backend baseline proof lists) F) backend/baseline/proof/lists:)
		(prefix (only (backend baseline proof bounds) F) backend/baseline/proof/bounds:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/calls"))
		(import-unit F backend/baseline/proof/lists:F)
		(import-unit F backend/baseline/proof/bounds:F)

		# --The block of a word
		(def F yw_target ((P L S B W class) (dummy c j set)) wff #"(yb_bits u40 W ∧ yi_block P L S W) ∧ ∀ c ∀ j (pr c W ∈ L ∧ pr c (pr S j) ∈ P → c = B)")
		(def F yw_alone ((L class) (dummy b c w set)) wff #"∀ b ∀ c ∀ w (pr b w ∈ L ∧ pr c w ∈ L → b = c)")
		(theorem F yw_alone_at ((L class) (b c w set)) #"yw_alone L → pr b w ∈ L ∧ pr c w ∈ L → b = c"
			(proof (h #"yw_alone L → ∀ x ∀ y ∀ z (pr x z ∈ L ∧ pr y z ∈ L → x = y)" Lid) (by inst h b c w)))
		(theorem F yw_alone_word ((L C W class) (b set) (hc #"is_set C")) #"is_set W → yw_alone L → pr b W ∈ L ∧ pr C W ∈ L → b = C"
			(proof
				(a #"yw_alone L → pr b w ∈ L ∧ pr c w ∈ L → b = c" yw_alone_at)
				(c1 #"w = W → (pr b w ∈ L ↔ pr b W ∈ L)" (by congr))
				(c2 #"c = C ∧ w = W → (pr c w ∈ L ↔ pr C W ∈ L)" (by congr))
				(c3 #"c = C → (b = c ↔ b = C)" (by congr))
				(k1 #"w = W → c = C → yw_alone L → pr b W ∈ L ∧ pr C W ∈ L → b = C" (by taut a c1 c2 c3))
				(k2 #"is_set W → c = C → yw_alone L → pr b W ∈ L ∧ pr C W ∈ L → b = C" (!! yi_val0 w k1))
				(k3 #"c = C → is_set W → yw_alone L → pr b W ∈ L ∧ pr C W ∈ L → b = C" (by taut k2))
				(ax_mp hc (!! yi_val0 c k3))))
		(theorem F yw_block_some ((P L S W B K class) (hb #"is_set B") (hk #"is_set K")) #"pr B W ∈ L ∧ pr B (pr S K) ∈ P → yi_block P L S W"
			(proof
				(d0 #"pr b W ∈ L ∧ pr b (pr S k) ∈ P → pr b W ∈ L ∧ pr b (pr S k) ∈ P" Lid)
				(d1 #"pr b W ∈ L ∧ pr b (pr S k) ∈ P → ∃ b (pr b W ∈ L ∧ pr b (pr S k) ∈ P)" (by exi d0 b))
				(d2 #"pr b W ∈ L ∧ pr b (pr S k) ∈ P → yb_blockAt P L S W k" d1)
				(d3 #"pr b W ∈ L ∧ pr b (pr S k) ∈ P → ∃ k yb_blockAt P L S W k" (by exi d2 k))
				(d4 #"pr b W ∈ L ∧ pr b (pr S k) ∈ P → yi_block P L S W" d3)
				(c1 #"b = B → (pr b W ∈ L ↔ pr B W ∈ L)" (by congr))
				(c2 #"b = B ∧ k = K → (pr b (pr S k) ∈ P ↔ pr B (pr S K) ∈ P)" (by congr))
				(k1 #"b = B → k = K → pr B W ∈ L ∧ pr B (pr S K) ∈ P → yi_block P L S W" (by taut d4 c1 c2))
				(k2 #"k = K → pr B W ∈ L ∧ pr B (pr S K) ∈ P → yi_block P L S W" (ax_mp hb (!! yi_val0 b k1)))
				(ax_mp hk (!! yi_val0 k k2))))
		(theorem F yw_target_of ((G wff) (P L S B W class) (bound c j set) (b #"G → yb_bits u40 W ∧ yi_block P L S W") (h #"G → pr c W ∈ L ∧ pr c (pr S j) ∈ P → c = B")) #"G → yw_target P L S B W"
			(proof
				(k #"G → ∀ c ∀ j (pr c W ∈ L ∧ pr c (pr S j) ∈ P → c = B)" (!! iald c (!! iald j h)))
				(e #"G → (yb_bits u40 W ∧ yi_block P L S W) ∧ ∀ c ∀ j (pr c W ∈ L ∧ pr c (pr S j) ∈ P → c = B)" (iand b k))
				e))
		(theorem F yw_target_at ((P L S B W class) (c j set)) #"yw_target P L S B W → pr c W ∈ L ∧ pr c (pr S j) ∈ P → c = B"
			(proof
				(d #"yw_target P L S B W → (yb_bits u40 W ∧ yi_block P L S W) ∧ ∀ x ∀ y (pr x W ∈ L ∧ pr x (pr S y) ∈ P → x = B)" Lid)
				(h #"yw_target P L S B W → ∀ x ∀ y (pr x W ∈ L ∧ pr x (pr S y) ∈ P → x = B)" (by taut d))
				(by inst h c j)))
		(theorem F yw_target_is ((P L S B W class)) #"yw_target P L S B W → yb_bits u40 W ∧ yi_block P L S W"
			(proof
				(d #"yw_target P L S B W → (yb_bits u40 W ∧ yi_block P L S W) ∧ ∀ x ∀ y (pr x W ∈ L ∧ pr x (pr S y) ∈ P → x = B)" Lid)
				(by taut d)))
		(theorem F pub yw_target_word ((P L S B K class) (hb #"is_set B") (hk #"is_set K")) #"(yw_links P L ∧ yw_alone L) ∧ pr B (pr S K) ∈ P → yw_target P L S B (yw_word L B)"
			(proof
				(a #"yw_links P L ∧ pr B (pr S K) ∈ P → yb_bits u40 (yw_word L B) ∧ pr B (yw_word L B) ∈ L" (yw_word_is hb ym_pair_set))
				(s #"yb_bits u40 (yw_word L B) → (is_set u40 ∧ is_set (yw_word L B)) ∧ (pNat u40 ∧ pNat (yw_word L B))" yz_sets)
				(o #"is_set (yw_word L B) → yw_alone L → pr c (yw_word L B) ∈ L ∧ pr B (yw_word L B) ∈ L → c = B" (yw_alone_word hb))
				(e #"pr B (yw_word L B) ∈ L ∧ pr B (pr S K) ∈ P → yi_block P L S (yw_word L B)" (yw_block_some hb hk))
				(b #"(yw_links P L ∧ yw_alone L) ∧ pr B (pr S K) ∈ P → yb_bits u40 (yw_word L B) ∧ yi_block P L S (yw_word L B)" (by taut a e))
				(h #"(yw_links P L ∧ yw_alone L) ∧ pr B (pr S K) ∈ P → pr c (yw_word L B) ∈ L ∧ pr c (pr S j) ∈ P → c = B" (by taut a s o))
				(!! yw_target_of c j b h)))
		(theorem F pub yz_ptr_code ((Q wff) (P L I F X J A G M H S B W class) (hx #"is_set X") (hj #"is_set J") (ha #"is_set A") (hs #"is_set S") (a #"Q → yz_is G A u40 W")
				(t #"Q → yw_target P L S B W") (h #"Q → yi_body P L I F (yb_set G X (pr (yb_code S) W)) J M H"))
			#"Q → yi_body P L I F G (yb_let X (code_ptr_code S A) J) M H"
			(proof
				(r #"is_set S ∧ is_set W → yb_at G A (yb_bv u40) W ∧ yi_block P L S W → yi_body P L I F (yb_set G X (pr (yb_code S) W)) J M H → yi_body P L I F G (yb_let X (code_ptr_code S A) J) M H" (yi_ptr_code hx hj ha))
				(s #"yb_bits u40 W → (is_set u40 ∧ is_set W) ∧ (pNat u40 ∧ pNat W)" yz_sets)
				(d #"yw_target P L S B W → yb_bits u40 W ∧ yi_block P L S W" yw_target_is)
				(by taut r s d hs a t h (yz_is G A u40 W))))
		(theorem F pub yz_set_jump_ind ((X A class)) #"is_set (yb_jumpInd X A)" (proof ym_pair_set))
		(theorem F pub yz_jump_ind ((Q wff) (P L I F X A G M H S B V W class) (hx #"is_set X") (ha #"is_set A") (x #"Q → yz_code G X S W") (t #"Q → yw_target P L S B W")
				(v #"Q → yz_vals G A V S") (h #"Q → pair B (pair V (pair M H)) ∈ I"))
			#"Q → yi_body P L I F G (yb_jumpInd X A) M H"
			(proof
				(r #"is_set W → ((yb_argsOk G A ∧ yb_at G X (yb_code (yb_types (yb_args G A))) W) ∧ yi_block P L (yb_types (yb_args G A)) W → ∀ b ∀ j (pr b W ∈ L ∧ pr b (pr (yb_types (yb_args G A)) j) ∈ P → pair b (pair (yb_args G A) (pair M H)) ∈ I) → yi_body P L I F G (yb_jumpInd X A) M H)"
					(!! yi_jump_ind b j hx ha))
				(s #"yb_bits u40 W → (is_set u40 ∧ is_set W) ∧ (pNat u40 ∧ pNat W)" yz_sets)
				(d #"yw_target P L S B W → yb_bits u40 W ∧ yi_block P L S W" yw_target_is)
				(o #"yw_target P L S B W → pr b W ∈ L ∧ pr b (pr S j) ∈ P → b = B" yw_target_at)
				(c1 #"yb_args G A = V → yb_types (yb_args G A) = yb_types V" (by congr))
				(c2 #"yb_types (yb_args G A) = yb_types V ∧ yb_types V = S → yb_types (yb_args G A) = S" (mEqTrd anl anr))
				(c3 #"yb_types (yb_args G A) = S → (yb_at G X (yb_code (yb_types (yb_args G A))) W ↔ yb_at G X (yb_code S) W)" (by congr))
				(c4 #"yb_types (yb_args G A) = S → (yi_block P L (yb_types (yb_args G A)) W ↔ yi_block P L S W)" (by congr))
				(c5 #"yb_types (yb_args G A) = S → (pr b (pr (yb_types (yb_args G A)) j) ∈ P ↔ pr b (pr S j) ∈ P)" (by congr))
				(c6 #"b = B ∧ yb_args G A = V → (pair b (pair (yb_args G A) (pair M H)) ∈ I ↔ pair B (pair V (pair M H)) ∈ I)" (by congr))
				(k #"Q → pr b W ∈ L ∧ pr b (pr (yb_types (yb_args G A)) j) ∈ P → pair b (pair (yb_args G A) (pair M H)) ∈ I" (by taut o c1 c2 c5 c6 t v h (yz_vals G A V S)))
				(k1 #"Q → ∀ b ∀ j (pr b W ∈ L ∧ pr b (pr (yb_types (yb_args G A)) j) ∈ P → pair b (pair (yb_args G A) (pair M H)) ∈ I)" (!! iald b (!! iald j k)))
				(by taut r s d c1 c2 c3 c4 x t v k1 (yz_code G X S W) (yz_vals G A V S))))

		# --Areas for Linux
		(theorem F yz_not_after ((X Y class)) #"(pNat X ∧ pNat Y) ∧ paLT X Y → ¬ paLT Y X" (proof (by lia :cert ((0 1)))))
		(theorem F yz_area_ends ((M R K class)) #"yi_memory M ∧ ya_area M R K → (¬ paLT word_mod64 (pAdd R K) ∧ ym_mapped M R K) ∧ (pNat R ∧ pNat K)"
			(proof
				(s #"ya_area M R K → (pNat R ∧ pNat K) ∧ paLT (pAdd R K) word_mod64" ya_area_size)
				(m #"yi_memory M → ya_area M R K → ym_mapped M R K" ya_area_mapped)
				(n #"pNat R → pNat K → pNat (pAdd R K)" pAddNat)
				(w #"pNat word_mod64" word_mod64Nat)
				(l #"(pNat (pAdd R K) ∧ pNat word_mod64) ∧ paLT (pAdd R K) word_mod64 → ¬ paLT word_mod64 (pAdd R K)" yz_not_after)
				(by taut s m n w l)))
		(theorem F pub yz_write
			((Q wff) (P L I F X J D A B G M H V R K class) (bound i set) (hx #"is_set X") (hj #"is_set J") (hd #"is_set D") (ha #"is_set A") (hb #"is_set B")
				(d #"Q → yz_is G D u40 V") (a #"Q → yz_is G A u40 R") (b #"Q → yz_is G B u40 K") (m #"Q → yi_memory M") (r #"Q → ya_area M R K")
				(h #"Q ∧ yi_result K i → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J M (pr (linux_amd64_writeEvent V (bytes_slice M R K) i) H)"))
			#"Q → yi_body P L I F G (yb_let X (linux_amd64_write D A B) J) M H"
			(proof
				(w #"(is_set V ∧ is_set R) ∧ is_set K → ((((yb_at G D (yb_bv u40) V ∧ yb_at G A (yb_bv u40) R) ∧ yb_at G B (yb_bv u40) K) ∧ (¬ paLT word_mod64 (pAdd R K) ∧ ym_mapped M R K)) ∧ (pNat R ∧ pNat K) → ∀ i (yi_result K i → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J M (pr (linux_amd64_writeEvent V (bytes_slice M R K) i) H)) → yi_body P L I F G (yb_let X (linux_amd64_write D A B) J) M H)"
					(!! yi_write i hx hj ha hb hd))
				(s1 #"yb_bits u40 V → (is_set u40 ∧ is_set V) ∧ (pNat u40 ∧ pNat V)" yz_sets)
				(s2 #"yb_bits u40 R → (is_set u40 ∧ is_set R) ∧ (pNat u40 ∧ pNat R)" yz_sets)
				(s3 #"yb_bits u40 K → (is_set u40 ∧ is_set K) ∧ (pNat u40 ∧ pNat K)" yz_sets)
				(e #"yi_memory M ∧ ya_area M R K → (¬ paLT word_mod64 (pAdd R K) ∧ ym_mapped M R K) ∧ (pNat R ∧ pNat K)" yz_area_ends)
				(k #"Q → ∀ i (yi_result K i → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J M (pr (linux_amd64_writeEvent V (bytes_slice M R K) i) H))" (!! iald i (exp h)))
				(by taut w s1 s2 s3 e k d a b m r (yz_is G D u40 V) (yz_is G A u40 R) (yz_is G B u40 K))))

		# --A memory that Linux has changed gets a name
		(def F yw_got ((M R K N I E class) (dummy z set)) wff #"∃ z ((bytes_seq z K ∧ yi_got K z I E) ∧ N = seq_write M R z K)")
		(theorem F yw_got_of ((M R K I E class) (n set) (bound z set)) #"(bytes_seq z K ∧ yi_got K z I E) ∧ n = seq_write M R z K → yw_got M R K n I E"
			(proof
				(d0 #"(bytes_seq z K ∧ yi_got K z I E) ∧ n = seq_write M R z K → (bytes_seq z K ∧ yi_got K z I E) ∧ n = seq_write M R z K" Lid)
				(d1 #"(bytes_seq z K ∧ yi_got K z I E) ∧ n = seq_write M R z K → ∃ z ((bytes_seq z K ∧ yi_got K z I E) ∧ n = seq_write M R z K)" (by exi d0 z))
				d1))
		(theorem F yz_written ((M R K class) (n z set)) #"(yi_memory M ∧ pNat R) ∧ (bytes_seq z K ∧ n = seq_write M R z K) → yi_memory n"
			(proof
				(a #"yi_memory M ∧ (seq_of z K seq_octets ∧ pNat R) → yi_memory (seq_write M R z K)" yi_write_memory)
				(b #"bytes_seq z K ↔ seq_of z K seq_octets" seq_bytes)
				(c #"n = seq_write M R z K → (yi_memory n ↔ yi_memory (seq_write M R z K))" (by congr))
				(by taut a b c)))
		(theorem F pub yz_read
			((Q wff) (P L I F X J D A B G M H V R K class) (bound i n e set) (hx #"is_set X") (hj #"is_set J") (hd #"is_set D") (ha #"is_set A") (hb #"is_set B")
				(d #"Q → yz_is G D u40 V") (a #"Q → yz_is G A u40 R") (b #"Q → yz_is G B u40 K") (m #"Q → yi_memory M") (r #"Q → ya_area M R K")
				(h #"Q ∧ (yi_memory n ∧ yw_got M R K n i e) → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J n (pr (linux_amd64_readEvent V K i e) H)"))
			#"Q → yi_body P L I F G (yb_let X (linux_amd64_read D A B) J) M H"
			(proof
				(w #"(is_set V ∧ is_set R) ∧ is_set K → ((((yb_at G D (yb_bv u40) V ∧ yb_at G A (yb_bv u40) R) ∧ yb_at G B (yb_bv u40) K) ∧ (¬ paLT word_mod64 (pAdd R K) ∧ ym_mapped M R K)) ∧ (pNat R ∧ pNat K) → ∀ i ∀ z ∀ e (bytes_seq z K ∧ yi_got K z i e → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J (seq_write M R z K) (pr (linux_amd64_readEvent V K i e) H)) → yi_body P L I F G (yb_let X (linux_amd64_read D A B) J) M H)"
					(!! yi_read i z e hx hj ha hb hd))
				(s1 #"yb_bits u40 V → (is_set u40 ∧ is_set V) ∧ (pNat u40 ∧ pNat V)" yz_sets)
				(s2 #"yb_bits u40 R → (is_set u40 ∧ is_set R) ∧ (pNat u40 ∧ pNat R)" yz_sets)
				(s3 #"yb_bits u40 K → (is_set u40 ∧ is_set K) ∧ (pNat u40 ∧ pNat K)" yz_sets)
				(l #"yi_memory M ∧ ya_area M R K → (¬ paLT word_mod64 (pAdd R K) ∧ ym_mapped M R K) ∧ (pNat R ∧ pNat K)" yz_area_ends)
				(g #"(bytes_seq z K ∧ yi_got K z i e) ∧ n = seq_write M R z K → yw_got M R K n i e" yw_got_of)
				(y #"(yi_memory M ∧ pNat R) ∧ (bytes_seq z K ∧ n = seq_write M R z K) → yi_memory n" yz_written)
				(k1 #"Q ∧ (bytes_seq z K ∧ yi_got K z i e) → n = seq_write M R z K → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J n (pr (linux_amd64_readEvent V K i e) H)" (by taut h g y l m r))
				(k2 #"Q ∧ (bytes_seq z K ∧ yi_got K z i e) → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J (seq_write M R z K) (pr (linux_amd64_readEvent V K i e) H)" (!! yn_memory n k1))
				(k3 #"Q → ∀ i ∀ z ∀ e (bytes_seq z K ∧ yi_got K z i e → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J (seq_write M R z K) (pr (linux_amd64_readEvent V K i e) H))"
					(!! iald i (!! iald z (!! iald e (exp k2)))))
				(by taut w s1 s2 s3 l k3 d a b m r (yz_is G D u40 V) (yz_is G A u40 R) (yz_is G B u40 K))))
		(def F yw_fresh ((M K N I class)) wff
			#"((ym_page I ∧ ¬ paLT u800000000000 (pAdd I K)) ∧ inter_class (ym_domain M) (ym_window I K) = empty_class) ∧ N = seq_write M I (seq_rep mz K) K")
		(theorem F yz_page_size () #"pNat u1000" (bkM-nat 4096))
		(theorem F yz_page_nat ((P class)) #"ym_page P → pNat P"
			(proof
				(d #"ym_page P → ∃ j (finiteNat j ∧ P = pMul u1000 j)" Lid)
				(n #"finiteNat j → pNat j" indNatCv)
				(u #"pNat u1000" yz_page_size)
				(p #"pNat u1000 → pNat j → pNat (pMul u1000 j)" pMulNat)
				(c #"P = pMul u1000 j → (pNat P ↔ pNat (pMul u1000 j))" (by congr))
				(k #"finiteNat j ∧ P = pMul u1000 j → pNat P" (by taut n u p c))
				(e #"(∃ j (finiteNat j ∧ P = pMul u1000 j)) → pNat P" (!! eex j k))
				(by taut d e)))
		(theorem F pub yz_mmap
			((Q wff) (P L I F X J A G M H K class) (bound i n set) (hx #"is_set X") (hj #"is_set J") (ha #"is_set A") (a #"Q → yz_is G A u40 K") (m #"Q → yi_memory M")
				(h #"Q ∧ linux_amd64_error i → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J M H")
				(k #"Q ∧ (yi_memory n ∧ yw_fresh M K n i) → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J n H"))
			#"Q → yi_body P L I F G (yb_let X (linux_amd64_mmap A) J) M H"
			(proof
				(w #"is_set K → (yb_at G A (yb_bv u40) K → ∀ i (linux_amd64_error i → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J M H) → ∀ i ((ym_page i ∧ ¬ paLT u800000000000 (pAdd i K)) ∧ inter_class (ym_domain M) (ym_window i K) = empty_class → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J (seq_write M i (seq_rep mz K) K) H) → yi_body P L I F G (yb_let X (linux_amd64_mmap A) J) M H)"
					(!! yi_mmap i hx hj ha))
				(s #"yb_bits u40 K → (is_set u40 ∧ is_set K) ∧ (pNat u40 ∧ pNat K)" yz_sets)
				(p #"ym_page i → pNat i" yz_page_nat)
				(z1 #"pNat K → bytes_seq (seq_rep mz K) K" yi_zeros)
				(z2 #"bytes_seq (seq_rep mz K) K ↔ seq_of (seq_rep mz K) K seq_octets" seq_bytes)
				(z #"pNat K → seq_of (seq_rep mz K) K seq_octets" (by taut z1 z2))
				(y #"yi_memory M ∧ (seq_of (seq_rep mz K) K seq_octets ∧ pNat i) → yi_memory (seq_write M i (seq_rep mz K) K)" yi_write_memory)
				(c #"n = seq_write M i (seq_rep mz K) K → (yi_memory n ↔ yi_memory (seq_write M i (seq_rep mz K) K))" (by congr))
				(k1 #"Q ∧ ((ym_page i ∧ ¬ paLT u800000000000 (pAdd i K)) ∧ inter_class (ym_domain M) (ym_window i K) = empty_class) → n = seq_write M i (seq_rep mz K) K → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J n H"
					(by taut k s p z y c a m (yz_is G A u40 K) (yw_fresh M K n i)))
				(k2 #"Q ∧ ((ym_page i ∧ ¬ paLT u800000000000 (pAdd i K)) ∧ inter_class (ym_domain M) (ym_window i K) = empty_class) → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J (seq_write M i (seq_rep mz K) K) H" (!! yn_memory n k1))
				(k3 #"Q → ∀ i ((ym_page i ∧ ¬ paLT u800000000000 (pAdd i K)) ∧ inter_class (ym_domain M) (ym_window i K) = empty_class → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J (seq_write M i (seq_rep mz K) K) H)" (!! iald i (exp k2)))
				(k4 #"Q → ∀ i (linux_amd64_error i → yi_body P L I F (yb_set G X (pr (yb_bv u40) i)) J M H)" (!! iald i (exp h)))
				(by taut w s k3 k4 a (yz_is G A u40 K))))

		# --Results
		(theorem F yz_count_bits ((K R class)) #"yb_bits u40 K ∧ linux_amd64_count K R → yb_bits u40 R"
			(proof (b #"(yb_bits u40 K ∧ pNat R) ∧ ¬ paLT K R → yb_bits u40 R" yz_less_bits) (by taut b (linux_amd64_count K R))))
		(theorem F yz_word_end () #"pow2 u40 = word_mod64" (pow2-num 64))
		(theorem F yz_error_e ((R class) (e set)) #"(pNat R ∧ pNat e) ∧ (paLT mz e ∧ pAdd R e = word_mod64) → paLT R word_mod64"
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F yz_error_bits ((R class)) #"linux_amd64_error R → yb_bits u40 R"
			(proof
				(d #"linux_amd64_error R → pNat R ∧ ∃ e ((word_below u1000 e ∧ paLT mz e) ∧ pAdd R e = word_mod64)" Lid)
				(n #"finiteNat e → pNat e" indNatCv)
				(a #"(pNat R ∧ pNat e) ∧ (paLT mz e ∧ pAdd R e = word_mod64) → paLT R word_mod64" yz_error_e)
				(k #"pNat R → (word_below u1000 e ∧ paLT mz e) ∧ pAdd R e = word_mod64 → paLT R word_mod64" (by taut n a (word_below u1000 e)))
				(k2 #"pNat R → (∃ e ((word_below u1000 e ∧ paLT mz e) ∧ pAdd R e = word_mod64)) → paLT R word_mod64" (!! opsElim e k))
				(p #"pow2 u40 = word_mod64" yz_word_end)
				(c #"pow2 u40 = word_mod64 → (paLT R (pow2 u40) ↔ paLT R word_mod64)" (by congr))
				(w #"yb_bits u40 mz" yk_word0)
				(by taut d k2 p c w (yb_bits u40 R) (yb_bits u40 mz))))
		(theorem F yz_result_word ((K R class)) #"yb_bits u40 K ∧ yi_result K R → yb_bits u40 R"
			(proof
				(a #"yb_bits u40 K ∧ linux_amd64_count K R → yb_bits u40 R" yz_count_bits)
				(b #"linux_amd64_error R → yb_bits u40 R" yz_error_bits)
				(by taut a b (yi_result K R))))
		(theorem F yz_errors () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))" (bkM-nat 4095))
		(theorem F yz_errors_end () #"ms (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))) = u1000" (bkM-suc 4095))
		(theorem F yz_sum_below ((I K T class)) #"((pNat I ∧ pNat K) ∧ pNat T) ∧ ¬ paLT T (pAdd I K) → ¬ paLT T I" (proof (by lia :cert ((0 1)))))
		(theorem F yz_error_low ((R C T class) (e set)) #"((pNat R ∧ pNat e) ∧ (pNat C ∧ pNat T)) ∧ ((paLT e (ms T) ∧ pAdd R e = word_mod64) ∧ pAdd C T = word_mod64) → ¬ paLT R C"
			(proof (by lia :cert ((1 1) (0 -1) (2 1)))))
		(theorem F yz_error_word ((R C T class)) #"((pNat C ∧ pNat T) ∧ (ms T = u1000 ∧ pAdd C T = word_mod64)) ∧ linux_amd64_error R → pNat R ∧ (paLT R word_mod64 ∧ ¬ paLT R C)"
			(proof
				(d #"linux_amd64_error R → pNat R ∧ ∃ e ((word_below u1000 e ∧ paLT mz e) ∧ pAdd R e = word_mod64)" Lid)
				(n #"finiteNat e → pNat e" indNatCv)
				(a #"(pNat R ∧ pNat e) ∧ (paLT mz e ∧ pAdd R e = word_mod64) → paLT R word_mod64" yz_error_e)
				(b #"((pNat R ∧ pNat e) ∧ (pNat C ∧ pNat T)) ∧ ((paLT e (ms T) ∧ pAdd R e = word_mod64) ∧ pAdd C T = word_mod64) → ¬ paLT R C" yz_error_low)
				(c #"ms T = u1000 → (paLT e (ms T) ↔ paLT e u1000)" (by congr))
				(k #"((pNat C ∧ pNat T) ∧ (ms T = u1000 ∧ pAdd C T = word_mod64)) ∧ pNat R → (word_below u1000 e ∧ paLT mz e) ∧ pAdd R e = word_mod64 → paLT R word_mod64 ∧ ¬ paLT R C" (by taut n a b c (word_below u1000 e)))
				(k2 #"((pNat C ∧ pNat T) ∧ (ms T = u1000 ∧ pAdd C T = word_mod64)) ∧ pNat R → (∃ e ((word_below u1000 e ∧ paLT mz e) ∧ pAdd R e = word_mod64)) → paLT R word_mod64 ∧ ¬ paLT R C" (!! opsElim e k))
				(by taut d k2)))
		(theorem F pub yz_result_bits ((Q wff) (K R class) (k #"Q → yb_bits u40 K") (h #"Q → yi_result K R")) #"Q → yb_bits u40 R"
			(proof (r #"yb_bits u40 K ∧ yi_result K R → yb_bits u40 R" yz_result_word) (by taut r k h)))
		(theorem F pub yz_got_bits ((Q wff) (M R K N I E class) (k #"Q → yb_bits u40 K") (h #"Q → yw_got M R K N I E")) #"Q → yb_bits u40 I"
			(proof
				(r #"yb_bits u40 K ∧ yi_result K I → yb_bits u40 I" yz_result_word)
				(a #"(bytes_seq z K ∧ yi_got K z I E) ∧ N = seq_write M R z K → yi_result K I" (by taut (yi_got K z I E) (yi_result K I)))
				(b #"(∃ z ((bytes_seq z K ∧ yi_got K z I E) ∧ N = seq_write M R z K)) → yi_result K I" (!! eex z a))
				(c #"yw_got M R K N I E → yi_result K I" b)
				(by taut r c k h)))
		(theorem F pub yz_error_range ((Q wff) (R C D class) (c #"pNat C ∧ pNat D") (e #"pAdd C (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))) = u10000000000000000")
				(d #"ms D = u10000000000000000") (h #"Q → linux_amd64_error R"))
			#"Q → ya_range R C D"
			(proof
				(e1 #"pAdd C (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))) = word_mod64" e)
				(d1 #"ms D = word_mod64" d)
				(n #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))" yz_errors)
				(s #"ms (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))) = u1000" yz_errors_end)
				(o #"((pNat C ∧ pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))) ∧ (ms (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))) = u1000 ∧ pAdd C (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))))))) = word_mod64)) ∧ linux_amd64_error R → pNat R ∧ (paLT R word_mod64 ∧ ¬ paLT R C)"
					yz_error_word)
				(b #"(pNat R ∧ pNat D) ∧ paLT R (ms D) → ¬ paLT D R" ya_below_top)
				(x #"ms D = word_mod64 → (paLT R (ms D) ↔ paLT R word_mod64)" (by congr))
				(by taut n s o b x c e1 d1 h (ya_range R C D))))
		(theorem F yz_fresh_end () #"pNat u800000000000" (bkM-nat (expt 2 47)))
		(theorem F pub yz_fresh_range ((Q wff) (M K N I class) (k #"Q → yb_bits u40 K") (h #"Q → yw_fresh M K N I")) #"Q → ya_range I mz u800000000000"
			(proof
				(n #"pNat u800000000000" yz_fresh_end)
				(z #"pNat mz" pZeroNat)
				(p #"ym_page I → pNat I" yz_page_nat)
				(o #"((pNat I ∧ pNat K) ∧ pNat u800000000000) ∧ ¬ paLT u800000000000 (pAdd I K) → ¬ paLT u800000000000 I" yz_sum_below)
				(l #"pNat I → ¬ paLT I mz" ya_zero_least)
				(by taut n z p o l k h (yb_bits u40 K) (yw_fresh M K N I) (ya_range I mz u800000000000))))))
