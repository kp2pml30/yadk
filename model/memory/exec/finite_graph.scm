(define-library (model memory exec finite_graph)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model memory exec derived) F) model/memory/exec/derived:))
	(export F)
	(begin
		(define F (unit "model/memory/exec/finite_graph"))
		(import-unit F model/memory/exec/derived:F)
		(def F pub put_field ((G N X class)) class #"adjoin_class G (pair N X)")
		(def F pub put_event ((G A T K L O V class)) class
			#"put_field (put_field (put_field (put_field (put_field (put_field (put_field G mz A) (ms mz) (pair A T)) (ms (ms mz)) (pair A K)) (ms (ms (ms mz))) (pair A L)) (ms (ms (ms (ms mz)))) (pair A O)) (ms (ms (ms (ms (ms mz))))) (pair A V)) (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))) (pair A excl_no)")
		(def F pub put_po ((G A B class)) class #"put_field G (ms (ms (ms (ms (ms (ms mz)))))) (pair A B)")
		(def F pub put_rf ((G A B class)) class #"put_field G (ms (ms (ms (ms (ms (ms (ms mz))))))) (pair A B)")
		(def F pub put_mo ((G A B class)) class #"put_field G (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))) (pair A B)")
		(define F (congr-lemmas F '((put_field 3 #false))))
		# A member of a class that is a set, and equal pairs
		(theorem F fg_in_adjoin ((D E Q class) (h #"is_set Q")) #"Q ∈ adjoin_class D E ↔ Q ∈ D ∨ Q = E"
			(proof
				(m #"q ∈ adjoin_class D E ↔ q ∈ D ∨ q = E" in_adjoin)
				(c1 #"q = Q → (q ∈ adjoin_class D E ↔ Q ∈ adjoin_class D E)" (by congr))
				(c2 #"q = Q → (q ∈ D ↔ Q ∈ D)" (by congr))
				(c3 #"q = Q → (q = E ↔ Q = E)" (by congr))
				(k #"q = Q → (Q ∈ adjoin_class D E ↔ Q ∈ D ∨ Q = E)" (by taut m c1 c2 c3))
				(ax_mp h (!! eex q k))))
		(theorem F fg_pair ((A B C D class) (ha #"is_set A") (hb #"is_set B") (hc #"is_set C") (hd #"is_set D"))
			#"pair A B = pair C D ↔ A = C ∧ B = D"
			(proof
				(i #"is_set A → is_set B → is_set C → is_set D → pair A B = pair C D → A = C ∧ B = D" pair_inj)
				(e #"A = C → B = D → pair A B = pair C D" pair_eq)
				(by taut i e ha hb hc hd)))
		(theorem F fg_pair_in ((D A B V W class) (ha #"is_set A") (hb #"is_set B") (hv #"is_set V") (hw #"is_set W"))
			#"pair B W ∈ adjoin_class D (pair A V) ↔ pair B W ∈ D ∨ (B = A ∧ W = V)"
			(proof
				(m #"pair B W ∈ adjoin_class D (pair A V) ↔ pair B W ∈ D ∨ pair B W = pair A V" (fg_in_adjoin (pair_is_set hb hw)))
				(e #"pair B W = pair A V ↔ B = A ∧ W = V" (fg_pair hb hw ha hv))
				(by taut m e)))
		(theorem F pub put_field_is_set ((G N X class) (hn #"is_set N") (hx #"is_set X")) #"is_set G → is_set (put_field G N X)"
			(proof
				(a #"is_set G → is_set (adjoin_class G p)" adjoin_is_set)
				(c #"p = pair N X → (is_set (adjoin_class G p) ↔ is_set (adjoin_class G (pair N X)))" (by congr))
				(k #"p = pair N X → is_set G → is_set (adjoin_class G (pair N X))" (by taut a c))
				(k2 #"is_set G → is_set (adjoin_class G (pair N X))" (ax_mp (pair_is_set hn hx) (!! eex p k)))
				k2))
		(theorem F pub put_field_same ((G N X class) (hn #"is_set N") (hx #"is_set X")) #"field (put_field G N X) N = adjoin_class (field G N) X"
			(proof
				(m #"x ∈ field (put_field G N X) N ↔ pair N x ∈ adjoin_class G (pair N X)" in_field)
				(p #"pair N x ∈ adjoin_class G (pair N X) ↔ pair N x ∈ G ∨ (N = N ∧ x = X)" (fg_pair_in hn hn hx set_is_set))
				(e #"N = N" mEqId)
				(f #"x ∈ field G N ↔ pair N x ∈ G" in_field)
				(a #"x ∈ adjoin_class (field G N) X ↔ x ∈ field G N ∨ x = X" in_adjoin)
				(k #"T. → (x ∈ field (put_field G N X) N ↔ x ∈ adjoin_class (field G N) X)" (by taut m p e f a))
				(ax_mp tru (!! eq_of_mem x k))))
		(theorem F pub put_field_other ((G N M X class) (hn #"is_set N") (hm #"is_set M") (hx #"is_set X") (n #"¬ N = M"))
			#"field (put_field G N X) M = field G M"
			(proof
				(m #"x ∈ field (put_field G N X) M ↔ pair M x ∈ adjoin_class G (pair N X)" in_field)
				(p #"pair M x ∈ adjoin_class G (pair N X) ↔ pair M x ∈ G ∨ (M = N ∧ x = X)" (fg_pair_in hn hm hx set_is_set))
				(e #"M = N → N = M" Teqcom)
				(f #"x ∈ field G M ↔ pair M x ∈ G" in_field)
				(k #"T. → (x ∈ field (put_field G N X) M ↔ x ∈ field G M)" (by taut m p e n f))
				(ax_mp tru (!! eq_of_mem x k))))
		(theorem F pub related_adjoin ((R A B class) (a b set) (ha #"is_set A") (hb #"is_set B"))
			#"related (adjoin_class R (pair A B)) a b ↔ related R a b ∨ (a = A ∧ b = B)"
			(proof
				(p #"pair a b ∈ adjoin_class R (pair A B) ↔ pair a b ∈ R ∨ (a = A ∧ b = B)" (fg_pair_in ha set_is_set hb set_is_set))
				p))
		(theorem F pub relation_on_empty ((C class)) #"relation_on C empty_class"
			(proof
				(n #"¬ p ∈ empty_class" in_empty)
				(k #"p ∈ empty_class → ∃ x ∃ y (p = pair x y ∧ x ∈ C ∧ y ∈ C)" (by taut n))
				(!! ax_gen p k)))
		(theorem F fg_relation_put ((C R class) (a b set)) #"a ∈ C ∧ b ∈ C → relation_on C R → relation_on C (adjoin_class R (pair a b))"
			(proof
				(d0 #"relation_on C R → ∀ p (p ∈ R → ∃ x ∃ y (p = pair x y ∧ x ∈ C ∧ y ∈ C))" Lid)
				(d #"relation_on C R → q ∈ R → ∃ x ∃ y (q = pair x y ∧ x ∈ C ∧ y ∈ C)" (by inst d0 q))
				(n #"q ∈ adjoin_class R (pair a b) ↔ q ∈ R ∨ q = pair a b" in_adjoin)
				(h #"q = pair a b ∧ (a ∈ C ∧ b ∈ C) → q = pair a b ∧ a ∈ C ∧ b ∈ C" (by taut))
				(h2 #"q = pair a b ∧ (a ∈ C ∧ b ∈ C) → ∃ x ∃ y (q = pair x y ∧ x ∈ C ∧ y ∈ C)" (by exi h a b))
				(k #"(a ∈ C ∧ b ∈ C) ∧ relation_on C R → (q ∈ adjoin_class R (pair a b) → ∃ x ∃ y (q = pair x y ∧ x ∈ C ∧ y ∈ C))" (by taut d n h2))
				(exp (!! iald q k))))
		(theorem F pub relation_on_adjoin ((C R A B class) (ha #"is_set A") (hb #"is_set B") (ia #"A ∈ C") (ib #"B ∈ C") (h #"relation_on C R"))
			#"relation_on C (adjoin_class R (pair A B))"
			(proof
				(t #"a ∈ C ∧ b ∈ C → relation_on C R → relation_on C (adjoin_class R (pair a b))" fg_relation_put)
				(c1 #"a = A → (a ∈ C ↔ A ∈ C)" (by congr))
				(c2 #"b = B → (b ∈ C ↔ B ∈ C)" (by congr))
				(c3 #"a = A ∧ b = B → (relation_on C (adjoin_class R (pair a b)) ↔ relation_on C (adjoin_class R (pair A B)))" (by congr))
				(k #"a = A → b = B → relation_on C (adjoin_class R (pair A B))" (by taut t c1 c2 c3 ia ib h))
				(k2 #"b = B → relation_on C (adjoin_class R (pair A B))" (ax_mp ha (!! eex a k)))
				(ax_mp hb (!! eex b k2))))
		(theorem F pub finite_put ((C A class) (ha #"is_set A") (h #"finite C")) #"finite (adjoin_class C A)"
			(proof
				(t #"finite C → finite (adjoin_class C a)" finite_adjoin)
				(c #"a = A → (finite (adjoin_class C a) ↔ finite (adjoin_class C A))" (by congr))
				(k #"a = A → finite (adjoin_class C A)" (by taut t c h))
				(ax_mp ha (!! eex a k))))
		# --Functions
		(theorem F pub label_empty () #"function_on empty_class empty_class ∧ domain_in empty_class empty_class"
			(proof
				(n #"¬ x ∈ empty_class" in_empty)
				(a #"x ∈ empty_class → value_defined empty_class x" (by taut n))
				(b #"x ∈ empty_class → ∃ y ∃ z (x = pair y z ∧ y ∈ empty_class)" (by taut n))
				(a2 #"function_on empty_class empty_class" (!! ax_gen x a))
				(b2 #"domain_in empty_class empty_class" (!! ax_gen x b))
				(by taut a2 b2)))
		(theorem F fg_value ((bound c set) (G wff) (F A class) (w set) (h #"G → (pair A c ∈ F ↔ c = w)")) #"G → value_defined F A ∧ value F A = w"
			(proof
				(e #"c = w ↔ c =s w" mSetEq)
				(k #"G → (pair A c ∈ F ↔ c =s w)" (by taut h e))
				(k2 #"G → ∀ c (pair A c ∈ F ↔ c =s w)" (!! iald c k))
				(v #"∀ c (pair A c ∈ F ↔ c =s w) → value F A = w" (!! value_the c))
				(x #"G → ∃ w1 ∀ c (pair A c ∈ F ↔ c =s w1)" (by exi k2 w))
				(d #"∃ w1 ∀ c (pair A c ∈ F ↔ c =s w1) → value_defined F A" Lid)
				(by taut k2 v x d)))
		(theorem F fg_put_same ((C F class) (a v set))
			#"¬ a ∈ C → domain_in C F → value_defined (adjoin_class F (pair a v)) a ∧ value (adjoin_class F (pair a v)) a = v"
			(proof
				(p #"pair a c ∈ adjoin_class F (pair a v) ↔ pair a c ∈ F ∨ (a = a ∧ c = v)" (fg_pair_in set_is_set set_is_set set_is_set set_is_set))
				(e #"a = a" mEqId)
				(d #"domain_in C F → pair a c ∈ F → a ∈ C" domain_in_at)
				(k #"¬ a ∈ C ∧ domain_in C F → (pair a c ∈ adjoin_class F (pair a v) ↔ c = v)" (by taut p e d))
				(exp (!! fg_value c k))))
		(theorem F fg_put_other ((F W class) (a b v w set))
			#"w = W → ¬ a = b → value_defined F b ∧ value F b = W → value_defined (adjoin_class F (pair a v)) b ∧ value (adjoin_class F (pair a v)) b = W"
			(proof
				(p #"pair b c ∈ adjoin_class F (pair a v) ↔ pair b c ∈ F ∨ (b = a ∧ c = v)" (fg_pair_in set_is_set set_is_set set_is_set set_is_set))
				(e #"b = a → a = b" Teqcom)
				(d #"value_defined F b → (pair b c ∈ F ↔ value F b = c)" value_at)
				(t1 #"value F b = c → value F b = W → c = W" Teqtr3)
				(t2 #"c = W → w = W → c = w" (exp (mEqTrd anl (opsSym anr))))
				(t3 #"value F b = W → w = W → value F b = w" (exp (mEqTrd anl (opsSym anr))))
				(t4 #"value F b = w → c = w → value F b = c" (exp (mEqTrd anl (opsSym anr))))
				(k #"(w = W ∧ ¬ a = b) ∧ (value_defined F b ∧ value F b = W) → (pair b c ∈ adjoin_class F (pair a v) ↔ c = w)" (by taut p e d t1 t2 t3 t4))
				(l #"(w = W ∧ ¬ a = b) ∧ (value_defined F b ∧ value F b = W) → value_defined (adjoin_class F (pair a v)) b ∧ value (adjoin_class F (pair a v)) b = w" (!! fg_value c k))
				(t5 #"value (adjoin_class F (pair a v)) b = w → w = W → value (adjoin_class F (pair a v)) b = W" Teqtr)
				(by taut l t5)))
		(theorem F fg_put_label ((C F class) (a v set))
			#"¬ a ∈ C → function_on C F ∧ domain_in C F → function_on (adjoin_class C a) (adjoin_class F (pair a v)) ∧ domain_in (adjoin_class C a) (adjoin_class F (pair a v))"
			(proof
				(s #"¬ a ∈ C → domain_in C F → value_defined (adjoin_class F (pair a v)) a ∧ value (adjoin_class F (pair a v)) a = v" fg_put_same)
				(o #"w = value F x → ¬ a = x → value_defined F x ∧ value F x = value F x → value_defined (adjoin_class F (pair a v)) x ∧ value (adjoin_class F (pair a v)) x = value F x" fg_put_other)
				(o2 #"is_set (value F x) → ¬ a = x → value_defined F x ∧ value F x = value F x → value_defined (adjoin_class F (pair a v)) x ∧ value (adjoin_class F (pair a v)) x = value F x" (!! eex w o))
				(vs #"value_defined F x → is_set (value F x)" value_is_set)
				(ve #"value F x = value F x" mEqId)
				(m #"x ∈ adjoin_class C a ↔ x ∈ C ∨ x = a" in_adjoin)
				(f #"function_on C F → x ∈ C → value_defined F x" function_on_at)
				(c1 #"a = x → (a ∈ C ↔ x ∈ C)" (by congr))
				(c2 #"x = a → (value_defined (adjoin_class F (pair a v)) x ↔ value_defined (adjoin_class F (pair a v)) a)" (by congr))
				(k1 #"¬ a ∈ C ∧ (function_on C F ∧ domain_in C F) → (x ∈ adjoin_class C a → value_defined (adjoin_class F (pair a v)) x)" (by taut s o2 vs ve m f c1 c2))
				(l1 #"¬ a ∈ C ∧ (function_on C F ∧ domain_in C F) → function_on (adjoin_class C a) (adjoin_class F (pair a v))" (!! iald x k1))
				(d0 #"domain_in C F → ∀ p (p ∈ F → ∃ x ∃ y (p = pair x y ∧ x ∈ C))" Lid)
				(d1 #"domain_in C F → q ∈ F → ∃ x ∃ y (q = pair x y ∧ x ∈ C)" (by inst d0 q))
				(g1 #"q = pair x y ∧ x ∈ C → q = pair x y ∧ x ∈ adjoin_class C a" (by taut m))
				(g2 #"∃ x ∃ y (q = pair x y ∧ x ∈ C) → ∃ x ∃ y (q = pair x y ∧ x ∈ adjoin_class C a)" (!! eximi x (!! eximi y g1)))
				(n #"q ∈ adjoin_class F (pair a v) ↔ q ∈ F ∨ q = pair a v" in_adjoin)
				(ma #"a ∈ adjoin_class C a ↔ a ∈ C ∨ a = a" in_adjoin)
				(ea #"a = a" mEqId)
				(h1 #"q = pair a v → q = pair a v ∧ a ∈ adjoin_class C a" (by taut ma ea))
				(h2 #"q = pair a v → ∃ x ∃ y (q = pair x y ∧ x ∈ adjoin_class C a)" (by exi h1 a v))
				(k2 #"¬ a ∈ C ∧ (function_on C F ∧ domain_in C F) → (q ∈ adjoin_class F (pair a v) → ∃ x ∃ y (q = pair x y ∧ x ∈ adjoin_class C a))" (by taut d1 g2 n h2))
				(l2 #"¬ a ∈ C ∧ (function_on C F ∧ domain_in C F) → domain_in (adjoin_class C a) (adjoin_class F (pair a v))" (!! iald q k2))
				(by taut l1 l2)))
		(theorem F pub label_put ((C F A V class) (ha #"is_set A") (hv #"is_set V") (n #"¬ A ∈ C") (h #"function_on C F ∧ domain_in C F"))
			#"function_on (adjoin_class C A) (adjoin_class F (pair A V)) ∧ domain_in (adjoin_class C A) (adjoin_class F (pair A V))"
			(proof
				(t #"¬ a ∈ C → function_on C F ∧ domain_in C F → function_on (adjoin_class C a) (adjoin_class F (pair a v)) ∧ domain_in (adjoin_class C a) (adjoin_class F (pair a v))" fg_put_label)
				(c1 #"a = A → (a ∈ C ↔ A ∈ C)" (by congr))
				(c2 #"a = A ∧ v = V → (function_on (adjoin_class C a) (adjoin_class F (pair a v)) ↔ function_on (adjoin_class C A) (adjoin_class F (pair A V)))" (by congr))
				(c3 #"a = A ∧ v = V → (domain_in (adjoin_class C a) (adjoin_class F (pair a v)) ↔ domain_in (adjoin_class C A) (adjoin_class F (pair A V)))" (by congr))
				(k #"a = A → v = V → function_on (adjoin_class C A) (adjoin_class F (pair A V)) ∧ domain_in (adjoin_class C A) (adjoin_class F (pair A V))" (by taut t c1 c2 c3 n h))
				(k2 #"v = V → function_on (adjoin_class C A) (adjoin_class F (pair A V)) ∧ domain_in (adjoin_class C A) (adjoin_class F (pair A V))" (ax_mp ha (!! eex a k)))
				(ax_mp hv (!! eex v k2))))
		(theorem F pub label_put_same ((C F A V class) (ha #"is_set A") (hv #"is_set V") (n #"¬ A ∈ C") (h #"function_on C F ∧ domain_in C F"))
			#"value_defined (adjoin_class F (pair A V)) A ∧ value (adjoin_class F (pair A V)) A = V"
			(proof
				(t #"¬ a ∈ C → domain_in C F → value_defined (adjoin_class F (pair a v)) a ∧ value (adjoin_class F (pair a v)) a = v" fg_put_same)
				(c1 #"a = A → (a ∈ C ↔ A ∈ C)" (by congr))
				(c2 #"a = A ∧ v = V → (value_defined (adjoin_class F (pair a v)) a ↔ value_defined (adjoin_class F (pair A V)) A)" (by congr))
				(c3 #"a = A ∧ v = V → (value (adjoin_class F (pair a v)) a = v ↔ value (adjoin_class F (pair A V)) A = V)" (by congr))
				(k #"a = A → v = V → value_defined (adjoin_class F (pair A V)) A ∧ value (adjoin_class F (pair A V)) A = V" (by taut t c1 c2 c3 n h))
				(k2 #"v = V → value_defined (adjoin_class F (pair A V)) A ∧ value (adjoin_class F (pair A V)) A = V" (ax_mp ha (!! eex a k)))
				(ax_mp hv (!! eex v k2))))
		(theorem F pub label_put_other ((F A B V W class) (ha #"is_set A") (hb #"is_set B") (hv #"is_set V") (n #"¬ A = B")
				(h #"value_defined F B ∧ value F B = W"))
			#"value_defined (adjoin_class F (pair A V)) B ∧ value (adjoin_class F (pair A V)) B = W"
			(proof
				(s0 #"value_defined F B → is_set (value F B)" value_is_set)
				(s1 #"value F B = W → (is_set (value F B) ↔ is_set W)" (by congr))
				(hw #"is_set W" (by taut s0 s1 h))
				(t #"w = W → ¬ a = b → value_defined F b ∧ value F b = W → value_defined (adjoin_class F (pair a v)) b ∧ value (adjoin_class F (pair a v)) b = W" fg_put_other)
				(c1 #"a = A ∧ b = B → (a = b ↔ A = B)" (by congr))
				(c2 #"b = B → (value_defined F b ↔ value_defined F B)" (by congr))
				(c3 #"b = B → (value F b = W ↔ value F B = W)" (by congr))
				(c4 #"(a = A ∧ b = B) ∧ v = V → (value_defined (adjoin_class F (pair a v)) b ↔ value_defined (adjoin_class F (pair A V)) B)" (by congr))
				(c5 #"(a = A ∧ b = B) ∧ v = V → (value (adjoin_class F (pair a v)) b = W ↔ value (adjoin_class F (pair A V)) B = W)" (by congr))
				(k #"w = W → a = A → b = B → v = V → value_defined (adjoin_class F (pair A V)) B ∧ value (adjoin_class F (pair A V)) B = W" (by taut t c1 c2 c3 c4 c5 n h))
				(k1 #"a = A → b = B → v = V → value_defined (adjoin_class F (pair A V)) B ∧ value (adjoin_class F (pair A V)) B = W" (ax_mp hw (!! eex w k)))
				(k2 #"b = B → v = V → value_defined (adjoin_class F (pair A V)) B ∧ value (adjoin_class F (pair A V)) B = W" (ax_mp ha (!! eex a k1)))
				(k3 #"v = V → value_defined (adjoin_class F (pair A V)) B ∧ value (adjoin_class F (pair A V)) B = W" (ax_mp hb (!! eex b k2)))
				(ax_mp hv (!! eex v k3))))))
