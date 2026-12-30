(define-library (model concurrent marking)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(core mm1)
		(prefix (only (model memory exec exec) F) model/memory/exec/exec:)
		(prefix (only (logic relation size) F) logic/relation/size:))
	(export F)
	(begin
		(define F (unit "model/concurrent/marking"))
		(import-unit F model/memory/exec/exec:F)
		(import-unit F logic/relation/size:F)
		(def F co_ops ((G class)) class #"field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))))))))))))))")
		(def F co_calls ((G class)) class #"field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))))))))))))))")
		(def F co_rets ((G class)) class #"field G (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))))))))))))))))")
		(def F co_O ((G class) (dummy o e set)) class #"{o | ∃ e (e ∈ ex_E G ∧ related (co_ops G) e o)}")
		(def F co_done ((G O class)) wff #"value_defined (co_rets G) O")
		(def F co_pending ((G T O class) (dummy e set)) wff #"∃ e (e ∈ ex_thread G T ∧ related (co_ops G) e O) ∧ ¬ co_done G O")
		(def F co_wf ((G class) (dummy e a b x y u v set)) wff
			#"(∀ e ∀ a ∀ b (related (co_ops G) e a ∧ related (co_ops G) e b → a = b) ∧ ∀ e ∀ a (related (co_ops G) e a → e ∈ ex_E G ∧ ¬ e ∈ ex_init G) ∧ ∀ x ∀ y ∀ a (related (co_ops G) x a ∧ related (co_ops G) y a → ex_tid G x = ex_tid G y)) ∧ (function_on (co_O G) (co_calls G) ∧ ∀ a (co_done G a → a ∈ co_O G)) ∧ ∀ x ∀ y ∀ a ∀ b ((related (co_ops G) x a ∧ related (co_ops G) y b) ∧ (ex_tid G x = ex_tid G y ∧ ¬ a = b) → (co_done G a ∧ ∀ u ∀ v (related (co_ops G) u a ∧ related (co_ops G) v b → related (ex_po G) u v)) ∨ (co_done G b ∧ ∀ u ∀ v (related (co_ops G) u a ∧ related (co_ops G) v b → related (ex_po G) v u)))")
		(def F co_extends ((G H class) (dummy e o set)) wff
			#"(down_closed (ex_E H) (ex_po H) (ex_E G) ∧ ∀ e (e ∈ ex_E G → ex_tid G e = ex_tid H e ∧ ex_label G e = ex_label H e)) ∧ ((ex_po G = restrict (ex_po H) (ex_E G) ∧ ex_rf G = restrict (ex_rf H) (ex_E G)) ∧ (ex_mo G = restrict (ex_mo H) (ex_E G) ∧ ex_rmw G = restrict (ex_rmw H) (ex_E G))) ∧ (∀ e ∀ o (related (co_ops G) e o ↔ related (co_ops H) e o ∧ e ∈ ex_E G) ∧ ∀ o (o ∈ co_O G → value (co_calls G) o = value (co_calls H) o)) ∧ (∀ o (co_done G o → co_done H o ∧ value (co_rets G) o = value (co_rets H) o) ∧ ∀ e ∀ o (related (co_ops H) e o ∧ co_done G o → e ∈ ex_E G) ∧ ∀ o (co_done H o ∧ ¬ co_done G o → ∃ e (related (co_ops H) e o ∧ ¬ e ∈ ex_E G)))")
		(def F co_new ((G H T class) (dummy e set)) class #"{e | e ∈ ex_thread H T ∧ ¬ e ∈ ex_E G}")
		(def F co_steps ((G H T class) (n set) (dummy d set)) wff #"∃ d (d ⊆ co_new G H T ∧ has_size d n)")
		(def F co_solo ((G H T class) (dummy e set)) wff #"∀ e (e ∈ ex_E H ∧ ¬ e ∈ ex_E G → ex_tid H e = T)")
		(define F
			(congr-lemmas F
				'((co_ops 1 #false) (co_calls 1 #false) (co_rets 1 #false) (co_O 1 #false) (co_done 2 #true) (co_pending 3 #true) (co_wf 1 #true)
					(co_extends 2 #true) (co_new 3 #false) (co_solo 3 #true))))
		(theorem F pub in_co_O ((G class) (a set) (bound e set)) #"a ∈ co_O G ↔ ∃ e (e ∈ ex_E G ∧ related (co_ops G) e a)"
			(proof (c #"o = a → (∃ e (e ∈ ex_E G ∧ related (co_ops G) e o) ↔ ∃ e (e ∈ ex_E G ∧ related (co_ops G) e a))" (by subst)) (!! in_abs o c)))
		(theorem F pub in_co_new ((G H T class) (a set)) #"a ∈ co_new G H T ↔ a ∈ ex_thread H T ∧ ¬ a ∈ ex_E G"
			(proof (c #"e = a → (e ∈ ex_thread H T ∧ ¬ e ∈ ex_E G ↔ a ∈ ex_thread H T ∧ ¬ a ∈ ex_E G)" (by congr)) (!! in_abs e c)))
		(theorem F pub co_pending_at ((G T O class) (bound e set))
			#"co_pending G T O ↔ ∃ e (e ∈ ex_thread G T ∧ related (co_ops G) e O) ∧ ¬ co_done G O" 'Lbiid)
		(theorem F pub co_steps_at ((G H T class) (n set) (bound d set)) #"co_steps G H T n ↔ ∃ d (d ⊆ co_new G H T ∧ has_size d n)" 'Lbiid)
		(theorem F pub co_solo_at ((G H T class) (e set)) #"co_solo G H T → e ∈ ex_E H ∧ ¬ e ∈ ex_E G → ex_tid H e = T"
			(proof (by inst (co_solo G H T) e)))
		# The parts of `co_wf`
		(theorem F co_wf_part_unique ((G class) (bound x y z set)) #"co_wf G → ∀ x ∀ y ∀ z (related (co_ops G) x y ∧ related (co_ops G) x z → y = z)"
			(with-dummies (aux1 aux2 aux3 aux4) '(Lsyl anl (Lsyl anl (Lsyl anl anl)))))
		(theorem F co_wf_part_event ((G class) (bound x y set)) #"co_wf G → ∀ x ∀ y (related (co_ops G) x y → x ∈ ex_E G ∧ ¬ x ∈ ex_init G)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5) '(Lsyl anr (Lsyl anl (Lsyl anl anl)))))
		(theorem F co_wf_part_tid ((G class) (bound u v w set)) #"co_wf G → ∀ u ∀ v ∀ w (related (co_ops G) u w ∧ related (co_ops G) v w → ex_tid G u = ex_tid G v)"
			(with-dummies (aux1 aux2 aux3 aux4) '(Lsyl anr (Lsyl anl anl))))
		(theorem F co_wf_part_done ((G class) (bound x set)) #"co_wf G → ∀ x (co_done G x → x ∈ co_O G)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) '(Lsyl anr (Lsyl anr anl))))
		(theorem F co_wf_part_two ((G class) (bound p q r s u v set))
			#"co_wf G → ∀ p ∀ q ∀ r ∀ s ((related (co_ops G) p r ∧ related (co_ops G) q s) ∧ (ex_tid G p = ex_tid G q ∧ ¬ r = s) → (co_done G r ∧ ∀ u ∀ v (related (co_ops G) u r ∧ related (co_ops G) v s → related (ex_po G) u v)) ∨ (co_done G s ∧ ∀ u ∀ v (related (co_ops G) u r ∧ related (co_ops G) v s → related (ex_po G) v u)))"
			(with-dummies (aux1) 'anr))
		(theorem F pub co_wf_unique ((G class) (e a b set)) #"co_wf G → related (co_ops G) e a ∧ related (co_ops G) e b → a = b"
			(proof
				(h #"co_wf G → ∀ x ∀ y ∀ z (related (co_ops G) x y ∧ related (co_ops G) x z → y = z)" co_wf_part_unique)
				(by inst h e a b)))
		(theorem F pub co_wf_event ((G class) (e a set)) #"co_wf G → related (co_ops G) e a → e ∈ ex_E G ∧ ¬ e ∈ ex_init G"
			(proof
				(h #"co_wf G → ∀ x ∀ y (related (co_ops G) x y → x ∈ ex_E G ∧ ¬ x ∈ ex_init G)" co_wf_part_event)
				(by inst h e a)))
		(theorem F pub co_wf_tid ((G class) (x y a set)) #"co_wf G → related (co_ops G) x a ∧ related (co_ops G) y a → ex_tid G x = ex_tid G y"
			(proof
				(h #"co_wf G → ∀ u ∀ v ∀ w (related (co_ops G) u w ∧ related (co_ops G) v w → ex_tid G u = ex_tid G v)" co_wf_part_tid)
				(by inst h x y a)))
		(theorem F pub co_wf_calls ((G class)) #"co_wf G → function_on (co_O G) (co_calls G)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) '(Lsyl anl (Lsyl anr anl))))
		(theorem F pub co_wf_done ((G class) (a set)) #"co_wf G → co_done G a → a ∈ co_O G"
			(proof
				(h #"co_wf G → ∀ x (co_done G x → x ∈ co_O G)" co_wf_part_done)
				(by inst h a)))
		(theorem F pub co_wf_two ((G class) (x y a b set) (bound u v set))
			#"co_wf G → (related (co_ops G) x a ∧ related (co_ops G) y b) ∧ (ex_tid G x = ex_tid G y ∧ ¬ a = b) → (co_done G a ∧ ∀ u ∀ v (related (co_ops G) u a ∧ related (co_ops G) v b → related (ex_po G) u v)) ∨ (co_done G b ∧ ∀ u ∀ v (related (co_ops G) u a ∧ related (co_ops G) v b → related (ex_po G) v u))"
			(proof
				(h #"co_wf G → ∀ p ∀ q ∀ r ∀ s ((related (co_ops G) p r ∧ related (co_ops G) q s) ∧ (ex_tid G p = ex_tid G q ∧ ¬ r = s) → (co_done G r ∧ ∀ u ∀ v (related (co_ops G) u r ∧ related (co_ops G) v s → related (ex_po G) u v)) ∨ (co_done G s ∧ ∀ u ∀ v (related (co_ops G) u r ∧ related (co_ops G) v s → related (ex_po G) v u)))" co_wf_part_two)
				(by inst h x y a b)))
		# The parts of `co_extends`
		(theorem F co_extends_part_label ((G H class) (bound x set)) #"co_extends G H → ∀ x (x ∈ ex_E G → ex_tid G x = ex_tid H x ∧ ex_label G x = ex_label H x)"
			(with-dummies (aux1) '(Lsyl anr (Lsyl anl (Lsyl anl anl)))))
		(theorem F co_extends_part_calls ((G H class) (bound y set)) #"co_extends G H → ∀ y (y ∈ co_O G → value (co_calls G) y = value (co_calls H) y)"
			(with-dummies (aux1) '(Lsyl anr (Lsyl anr anl))))
		(theorem F co_extends_part_done ((G H class) (bound y set)) #"co_extends G H → ∀ y (co_done G y → co_done H y ∧ value (co_rets G) y = value (co_rets H) y)"
			(with-dummies (aux1) '(Lsyl anl (Lsyl anl anr))))
		(theorem F pub co_extends_closed ((G H class)) #"co_extends G H → down_closed (ex_E H) (ex_po H) (ex_E G)"
			(with-dummies (aux1 aux2) '(Lsyl anl (Lsyl anl (Lsyl anl anl)))))
		(theorem F pub co_extends_sub ((G H class)) #"co_extends G H → ex_E G ⊆ ex_E H"
			(proof
				(c #"co_extends G H → down_closed (ex_E H) (ex_po H) (ex_E G)" co_extends_closed)
				(s #"down_closed (ex_E H) (ex_po H) (ex_E G) → ex_E G ⊆ ex_E H" down_closed_sub)
				(by taut c s)))
		(theorem F pub co_extends_event ((G H class) (e set)) #"co_extends G H → e ∈ ex_E G → e ∈ ex_E H"
			(proof
				(s #"co_extends G H → ex_E G ⊆ ex_E H" co_extends_sub)
				(m #"ex_E G ⊆ ex_E H → e ∈ ex_E G → e ∈ ex_E H" sub_mem)
				(by taut s m)))
		(theorem F pub co_extends_label ((G H class) (e set)) #"co_extends G H → e ∈ ex_E G → ex_tid G e = ex_tid H e ∧ ex_label G e = ex_label H e"
			(proof
				(h #"co_extends G H → ∀ x (x ∈ ex_E G → ex_tid G x = ex_tid H x ∧ ex_label G x = ex_label H x)" co_extends_part_label)
				(by inst h e)))
		(theorem F pub co_extends_relations ((G H class))
			#"co_extends G H → (ex_po G = restrict (ex_po H) (ex_E G) ∧ ex_rf G = restrict (ex_rf H) (ex_E G)) ∧ (ex_mo G = restrict (ex_mo H) (ex_E G) ∧ ex_rmw G = restrict (ex_rmw H) (ex_E G))"
			(with-dummies (aux1 aux2) '(Lsyl anr (Lsyl anl anl))))
		(theorem F pub co_extends_po ((G H class) (a b set)) #"co_extends G H → (related (ex_po G) a b ↔ related (ex_po H) a b ∧ a ∈ ex_E G ∧ b ∈ ex_E G)"
			(proof
				(r #"co_extends G H → (ex_po G = restrict (ex_po H) (ex_E G) ∧ ex_rf G = restrict (ex_rf H) (ex_E G)) ∧ (ex_mo G = restrict (ex_mo H) (ex_E G) ∧ ex_rmw G = restrict (ex_rmw H) (ex_E G))" co_extends_relations)
				(c #"ex_po G = restrict (ex_po H) (ex_E G) → (related (ex_po G) a b ↔ related (restrict (ex_po H) (ex_E G)) a b)" (by congr))
				(rr #"related (restrict (ex_po H) (ex_E G)) a b ↔ related (ex_po H) a b ∧ a ∈ ex_E G ∧ b ∈ ex_E G" related_restrict)
				(by taut r c rr)))
		(theorem F pub co_extends_ops ((G H class) (e o set)) #"co_extends G H → (related (co_ops G) e o ↔ related (co_ops H) e o ∧ e ∈ ex_E G)"
			(proof
				(h #"co_extends G H → ∀ x ∀ y (related (co_ops G) x y ↔ related (co_ops H) x y ∧ x ∈ ex_E G)" (Lsyl anl (Lsyl anr anl)))
				(by inst h e o)))
		(theorem F pub co_extends_calls ((G H class) (o set)) #"co_extends G H → o ∈ co_O G → value (co_calls G) o = value (co_calls H) o"
			(proof
				(h #"co_extends G H → ∀ y (y ∈ co_O G → value (co_calls G) y = value (co_calls H) y)" co_extends_part_calls)
				(by inst h o)))
		(theorem F pub co_extends_done ((G H class) (o set)) #"co_extends G H → co_done G o → co_done H o ∧ value (co_rets G) o = value (co_rets H) o"
			(proof
				(h #"co_extends G H → ∀ y (co_done G y → co_done H y ∧ value (co_rets G) y = value (co_rets H) y)" co_extends_part_done)
				(by inst h o)))
		(theorem F pub co_extends_complete ((G H class) (e o set)) #"co_extends G H → related (co_ops H) e o ∧ co_done G o → e ∈ ex_E G"
			(proof
				(h #"co_extends G H → ∀ x ∀ y (related (co_ops H) x y ∧ co_done G y → x ∈ ex_E G)" (Lsyl anr (Lsyl anl anr)))
				(by inst h e o)))
		(theorem F pub co_extends_new ((G H class) (o set) (bound e set))
			#"co_extends G H → co_done H o ∧ ¬ co_done G o → ∃ e (related (co_ops H) e o ∧ ¬ e ∈ ex_E G)"
			(proof
				(h #"co_extends G H → ∀ y (co_done H y ∧ ¬ co_done G y → ∃ e (related (co_ops H) e y ∧ ¬ e ∈ ex_E G))" (Lsyl anr anr))
				(by inst h o)))
		# The graph with no events has no operations
		(theorem F co_not_in_empty ((A class)) #"¬ A ∈ empty_class"
			(proof
				(ne #"¬ q ∈ empty_class" in_empty)
				(c #"q = A → (q ∈ empty_class ↔ A ∈ empty_class)" (by congr))
				(k #"q = A → ¬ A ∈ empty_class" (by taut ne c))
				(kk #"is_set A → ¬ A ∈ empty_class" (!! eex q k))
				(ms #"A ∈ empty_class → is_set A" mem_is_set)
				(by taut kk ms)))
		(theorem F co_related_none ((N A B class)) #"¬ related (field empty_class N) A B"
			(proof
				(fe #"field empty_class N = empty_class" field_empty)
				(c #"field empty_class N = empty_class → (pair A B ∈ field empty_class N ↔ pair A B ∈ empty_class)" (by congr))
				(r #"related (field empty_class N) A B ↔ pair A B ∈ field empty_class N" Lbiid)
				(n #"¬ pair A B ∈ empty_class" co_not_in_empty)
				(by taut fe c r n)))
		(theorem F co_event_none ((a set)) #"¬ a ∈ ex_E empty_class"
			(proof
				(fe #"ex_E empty_class = empty_class" field_empty)
				(c #"ex_E empty_class = empty_class → (a ∈ ex_E empty_class ↔ a ∈ empty_class)" (by congr))
				(ne #"¬ a ∈ empty_class" in_empty)
				(by taut fe c ne)))
		(theorem F co_O_none ((a set)) #"¬ a ∈ co_O empty_class"
			(proof
				(m #"a ∈ co_O empty_class ↔ ∃ x (x ∈ ex_E empty_class ∧ related (co_ops empty_class) x a)" in_co_O)
				(n #"¬ x ∈ ex_E empty_class" co_event_none)
				(k #"x ∈ ex_E empty_class ∧ related (co_ops empty_class) x a → ¬ a ∈ co_O empty_class" (by taut n))
				(kk #"∃ x (x ∈ ex_E empty_class ∧ related (co_ops empty_class) x a) → ¬ a ∈ co_O empty_class" (!! eex x k))
				(by taut m kk)))
		(theorem F co_done_none ((O class)) #"¬ co_done empty_class O"
			(proof
				(r #"value_defined (co_rets empty_class) O → pair O (value (co_rets empty_class) O) ∈ co_rets empty_class" value_result)
				(n #"¬ related (co_rets empty_class) O (value (co_rets empty_class) O)" co_related_none)
				(by taut (co_done empty_class O) (related (co_rets empty_class) O (value (co_rets empty_class) O)) r n)))
		(theorem F pub co_wf_empty () #"co_wf empty_class"
			(proof
				(n #"¬ related (co_ops empty_class) x a" co_related_none)
				(ne #"¬ related (co_ops empty_class) e a" co_related_none)
				(p1 #"related (co_ops empty_class) e a ∧ related (co_ops empty_class) e b → a = b" (by taut ne))
				(a1 #"∀ e ∀ a ∀ b (related (co_ops empty_class) e a ∧ related (co_ops empty_class) e b → a = b)" (!! ax_gen e (!! ax_gen a (!! ax_gen b p1))))
				(p2 #"related (co_ops empty_class) e a → e ∈ ex_E empty_class ∧ ¬ e ∈ ex_init empty_class" (by taut ne))
				(a2 #"∀ e ∀ a (related (co_ops empty_class) e a → e ∈ ex_E empty_class ∧ ¬ e ∈ ex_init empty_class)" (!! ax_gen e (!! ax_gen a p2)))
				(p3 #"related (co_ops empty_class) x a ∧ related (co_ops empty_class) y a → ex_tid empty_class x = ex_tid empty_class y" (by taut n))
				(a3 #"∀ x ∀ y ∀ a (related (co_ops empty_class) x a ∧ related (co_ops empty_class) y a → ex_tid empty_class x = ex_tid empty_class y)" (!! ax_gen x (!! ax_gen y (!! ax_gen a p3))))
				(no #"¬ a ∈ co_O empty_class" co_O_none)
				(p4 #"a ∈ co_O empty_class → value_defined (co_calls empty_class) a" (by taut no))
				(a4 #"function_on (co_O empty_class) (co_calls empty_class)" (!! ax_gen a p4))
				(nd #"¬ co_done empty_class a" co_done_none)
				(p5 #"co_done empty_class a → a ∈ co_O empty_class" (by taut nd))
				(a5 #"∀ a (co_done empty_class a → a ∈ co_O empty_class)" (!! ax_gen a p5))
				(p6 #"(related (co_ops empty_class) x a ∧ related (co_ops empty_class) y b) ∧ (ex_tid empty_class x = ex_tid empty_class y ∧ ¬ a = b) → (co_done empty_class a ∧ ∀ u ∀ v (related (co_ops empty_class) u a ∧ related (co_ops empty_class) v b → related (ex_po empty_class) u v)) ∨ (co_done empty_class b ∧ ∀ u ∀ v (related (co_ops empty_class) u a ∧ related (co_ops empty_class) v b → related (ex_po empty_class) v u))" (by taut n))
				(a6 #"∀ x ∀ y ∀ a ∀ b ((related (co_ops empty_class) x a ∧ related (co_ops empty_class) y b) ∧ (ex_tid empty_class x = ex_tid empty_class y ∧ ¬ a = b) → (co_done empty_class a ∧ ∀ u ∀ v (related (co_ops empty_class) u a ∧ related (co_ops empty_class) v b → related (ex_po empty_class) u v)) ∨ (co_done empty_class b ∧ ∀ u ∀ v (related (co_ops empty_class) u a ∧ related (co_ops empty_class) v b → related (ex_po empty_class) v u)))" (!! ax_gen x (!! ax_gen y (!! ax_gen a (!! ax_gen b p6)))))
				(iani (iani (iani (iani a1 a2) a3) (iani a4 a5)) a6)))
		(theorem F restrict_self ((C R class)) #"relation_on C R → R = restrict R C"
			(proof
				(a #"relation_on C R → related R x y → x ∈ C ∧ y ∈ C" relation_on_at)
				(rr #"related (restrict R C) x y ↔ related R x y ∧ x ∈ C ∧ y ∈ C" related_restrict)
				(k #"relation_on C R → (related R x y → related (restrict R C) x y)" (by taut a rr))
				(al #"relation_on C R → ∀ x ∀ y (related R x y → related (restrict R C) x y)" (!! iald x (!! iald y k)))
				(s #"relation_on C R → ∀ x ∀ y (related R x y → related (restrict R C) x y) → R ⊆ restrict R C" sub_of_related)
				(rs #"restrict R C ⊆ R" restrict_sub)
				(an #"R ⊆ restrict R C ∧ restrict R C ⊆ R → R = restrict R C" sub_antisym)
				(by taut al s rs an)))
		(theorem F restrict_restrict ((R C D class)) #"D ⊆ C → restrict (restrict R C) D = restrict R D"
			(proof
				(r1 #"related (restrict (restrict R C) D) x y ↔ related (restrict R C) x y ∧ x ∈ D ∧ y ∈ D" related_restrict)
				(r2 #"related (restrict R C) x y ↔ related R x y ∧ x ∈ C ∧ y ∈ C" related_restrict)
				(r3 #"related (restrict R D) x y ↔ related R x y ∧ x ∈ D ∧ y ∈ D" related_restrict)
				(mx #"D ⊆ C → x ∈ D → x ∈ C" sub_mem)
				(my #"D ⊆ C → y ∈ D → y ∈ C" sub_mem)
				(k1 #"D ⊆ C → (related (restrict (restrict R C) D) x y → related (restrict R D) x y)" (by taut r1 r2 r3))
				(k2 #"D ⊆ C → (related (restrict R D) x y → related (restrict (restrict R C) D) x y)" (by taut r1 r2 r3 mx my))
				(a1 #"D ⊆ C → ∀ x ∀ y (related (restrict (restrict R C) D) x y → related (restrict R D) x y)" (!! iald x (!! iald y k1)))
				(a2 #"D ⊆ C → ∀ x ∀ y (related (restrict R D) x y → related (restrict (restrict R C) D) x y)" (!! iald x (!! iald y k2)))
				(o1 #"relation_on D (restrict (restrict R C) D)" relation_on_restrict)
				(o2 #"relation_on D (restrict R D)" relation_on_restrict)
				(s1 #"relation_on D (restrict (restrict R C) D) → ∀ x ∀ y (related (restrict (restrict R C) D) x y → related (restrict R D) x y) → restrict (restrict R C) D ⊆ restrict R D" sub_of_related)
				(s2 #"relation_on D (restrict R D) → ∀ x ∀ y (related (restrict R D) x y → related (restrict (restrict R C) D) x y) → restrict R D ⊆ restrict (restrict R C) D" sub_of_related)
				(an #"restrict (restrict R C) D ⊆ restrict R D ∧ restrict R D ⊆ restrict (restrict R C) D → restrict (restrict R C) D = restrict R D" sub_antisym)
				(by taut a1 a2 o1 o2 s1 s2 an)))
		(theorem F restrict_chain ((R S T C D class)) #"(R = restrict S D ∧ S = restrict T C) ∧ D ⊆ C → R = restrict T D"
			(proof
				(c #"S = restrict T C → restrict S D = restrict (restrict T C) D" (by congr))
				(rr #"D ⊆ C → restrict (restrict T C) D = restrict T D" restrict_restrict)
				(t1 #"R = restrict S D → restrict S D = restrict (restrict T C) D → R = restrict (restrict T C) D" Teqtr)
				(t2 #"R = restrict (restrict T C) D → restrict (restrict T C) D = restrict T D → R = restrict T D" Teqtr)
				(by taut c rr t1 t2)))
		(theorem F co_refl_relations ((G class))
			#"ex_wf G → (ex_po G = restrict (ex_po G) (ex_E G) ∧ ex_rf G = restrict (ex_rf G) (ex_E G)) ∧ (ex_mo G = restrict (ex_mo G) (ex_E G) ∧ ex_rmw G = restrict (ex_rmw G) (ex_E G))"
			(proof
				(o #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(po #"ex_wf G → relation_on (ex_E G) (ex_po G)" (by taut o (strict_order (ex_E G) (ex_po G))))
				(rf #"ex_wf G → relation_on (ex_E G) (ex_rf G)" ex_rf_on)
				(mo #"ex_wf G → relation_on (ex_E G) (ex_mo G)" ex_mo_on)
				(rmw #"ex_wf G → relation_on (ex_E G) (ex_rmw G)" ex_rmw_on)
				(s1 #"relation_on (ex_E G) (ex_po G) → ex_po G = restrict (ex_po G) (ex_E G)" restrict_self)
				(s2 #"relation_on (ex_E G) (ex_rf G) → ex_rf G = restrict (ex_rf G) (ex_E G)" restrict_self)
				(s3 #"relation_on (ex_E G) (ex_mo G) → ex_mo G = restrict (ex_mo G) (ex_E G)" restrict_self)
				(s4 #"relation_on (ex_E G) (ex_rmw G) → ex_rmw G = restrict (ex_rmw G) (ex_E G)" restrict_self)
				(by taut po rf mo rmw s1 s2 s3 s4)))
		# A graph has gone on to itself; `co_wf` is for the events of operations, which `ex_wf` does not put in `ex_E`
		(theorem F pub co_extends_refl ((G class)) #"ex_wf G ∧ co_wf G → co_extends G G"
			(proof
				(so #"ex_wf G → strict_order (ex_E G) (ex_po G)" ex_po_order)
				(dc #"relation_on (ex_E G) (ex_po G) → down_closed (ex_E G) (ex_po G) (ex_E G)" down_closed_all)
				(d #"ex_wf G ∧ co_wf G → down_closed (ex_E G) (ex_po G) (ex_E G)" (by taut so dc (strict_order (ex_E G) (ex_po G))))
				(q1 #"ex_tid G e = ex_tid G e" mEqId)
				(q2 #"ex_label G e = ex_label G e" mEqId)
				(l1 #"ex_wf G ∧ co_wf G → (e ∈ ex_E G → ex_tid G e = ex_tid G e ∧ ex_label G e = ex_label G e)" (by taut q1 q2))
				(l #"ex_wf G ∧ co_wf G → ∀ e (e ∈ ex_E G → ex_tid G e = ex_tid G e ∧ ex_label G e = ex_label G e)" (!! iald e l1))
				(rr #"ex_wf G → (ex_po G = restrict (ex_po G) (ex_E G) ∧ ex_rf G = restrict (ex_rf G) (ex_E G)) ∧ (ex_mo G = restrict (ex_mo G) (ex_E G) ∧ ex_rmw G = restrict (ex_rmw G) (ex_E G))" co_refl_relations)
				(r #"ex_wf G ∧ co_wf G → (ex_po G = restrict (ex_po G) (ex_E G) ∧ ex_rf G = restrict (ex_rf G) (ex_E G)) ∧ (ex_mo G = restrict (ex_mo G) (ex_E G) ∧ ex_rmw G = restrict (ex_rmw G) (ex_E G))" (by taut rr))
				(ev #"co_wf G → related (co_ops G) e o → e ∈ ex_E G ∧ ¬ e ∈ ex_init G" co_wf_event)
				(p1 #"ex_wf G ∧ co_wf G → (related (co_ops G) e o ↔ related (co_ops G) e o ∧ e ∈ ex_E G)" (by taut ev))
				(a1 #"ex_wf G ∧ co_wf G → ∀ e ∀ o (related (co_ops G) e o ↔ related (co_ops G) e o ∧ e ∈ ex_E G)" (!! iald e (!! iald o p1)))
				(q3 #"value (co_calls G) o = value (co_calls G) o" mEqId)
				(p2 #"ex_wf G ∧ co_wf G → (o ∈ co_O G → value (co_calls G) o = value (co_calls G) o)" (by taut q3))
				(a2 #"ex_wf G ∧ co_wf G → ∀ o (o ∈ co_O G → value (co_calls G) o = value (co_calls G) o)" (!! iald o p2))
				(q4 #"value (co_rets G) o = value (co_rets G) o" mEqId)
				(p3 #"ex_wf G ∧ co_wf G → (co_done G o → co_done G o ∧ value (co_rets G) o = value (co_rets G) o)" (by taut q4))
				(a3 #"ex_wf G ∧ co_wf G → ∀ o (co_done G o → co_done G o ∧ value (co_rets G) o = value (co_rets G) o)" (!! iald o p3))
				(p4 #"ex_wf G ∧ co_wf G → (related (co_ops G) e o ∧ co_done G o → e ∈ ex_E G)" (by taut ev))
				(a4 #"ex_wf G ∧ co_wf G → ∀ e ∀ o (related (co_ops G) e o ∧ co_done G o → e ∈ ex_E G)" (!! iald e (!! iald o p4)))
				(p5 #"ex_wf G ∧ co_wf G → (co_done G o ∧ ¬ co_done G o → ∃ e (related (co_ops G) e o ∧ ¬ e ∈ ex_E G))" (by taut))
				(a5 #"ex_wf G ∧ co_wf G → ∀ o (co_done G o ∧ ¬ co_done G o → ∃ e (related (co_ops G) e o ∧ ¬ e ∈ ex_E G))" (!! iald o p5))
				(iand (iand (iand (iand d l) r) (iand a1 a2)) (iand (iand a3 a4) a5))))
		(theorem F pair_proper ((A B class)) #"¬ is_set B → pair A B = pair A A"
			(proof
				(i #"y = B → y = B" Lid)
				(j #"y = B → is_set B" (by exi i y))
				(k #"¬ is_set B → ((y ∈_set s ↔ (y = A ∨ y = B)) ↔ (y ∈_set s ↔ (y = A ∨ y = A)))" (by taut j))
				(q #"¬ is_set B → (∀ y (y ∈_set s ↔ (y = A ∨ y = B)) ↔ ∀ y (y ∈_set s ↔ (y = A ∨ y = A)))" (!! aleqd y k))
				(c1 #"x = s → (∀ y (y ∈_set x ↔ y = A) ∨ ∀ y (y ∈_set x ↔ (y = A ∨ y = B)) ↔ ∀ y (y ∈_set s ↔ y = A) ∨ ∀ y (y ∈_set s ↔ (y = A ∨ y = B)))" (by subst))
				(m1 #"s ∈ pair A B ↔ ∀ y (y ∈_set s ↔ y = A) ∨ ∀ y (y ∈_set s ↔ (y = A ∨ y = B))" (!! in_abs x c1))
				(c2 #"x = s → (∀ y (y ∈_set x ↔ y = A) ∨ ∀ y (y ∈_set x ↔ (y = A ∨ y = A)) ↔ ∀ y (y ∈_set s ↔ y = A) ∨ ∀ y (y ∈_set s ↔ (y = A ∨ y = A)))" (by subst))
				(m2 #"s ∈ pair A A ↔ ∀ y (y ∈_set s ↔ y = A) ∨ ∀ y (y ∈_set s ↔ (y = A ∨ y = A))" (!! in_abs x c2))
				(h #"¬ is_set B → (s ∈ pair A B ↔ s ∈ pair A A)" (by taut q m1 m2))
				(!! eq_of_mem s h)))
		(theorem F co_extends_ops_class ((G H O class) (e set)) #"co_extends G H → (related (co_ops G) e O ↔ related (co_ops H) e O ∧ e ∈ ex_E G)"
			(proof
				(s #"co_extends G H → (related (co_ops G) e o ↔ related (co_ops H) e o ∧ e ∈ ex_E G)" co_extends_ops)
				(c #"o = O → ((related (co_ops G) e o ↔ related (co_ops H) e o ∧ e ∈ ex_E G) ↔ (related (co_ops G) e O ↔ related (co_ops H) e O ∧ e ∈ ex_E G))" (by congr))
				(k #"o = O → (co_extends G H → (related (co_ops G) e O ↔ related (co_ops H) e O ∧ e ∈ ex_E G))" (by taut s c))
				(k1 #"is_set O → (co_extends G H → (related (co_ops G) e O ↔ related (co_ops H) e O ∧ e ∈ ex_E G))" (!! eex o k))
				(t #"co_extends G H → (related (co_ops G) e e ↔ related (co_ops H) e e ∧ e ∈ ex_E G)" co_extends_ops)
				(p #"¬ is_set O → pair e O = pair e e" pair_proper)
				(d1 #"pair e O = pair e e → (pair e O ∈ co_ops G ↔ pair e e ∈ co_ops G)" (by congr))
				(d2 #"pair e O = pair e e → (pair e O ∈ co_ops H ↔ pair e e ∈ co_ops H)" (by congr))
				(by taut k1 t p d1 d2 (related (co_ops G) e O) (related (co_ops H) e O) (related (co_ops G) e e) (related (co_ops H) e e))))
		(theorem F pub co_extends_thread ((G H T O class) (e set))
			#"co_extends G H → e ∈ ex_thread G T ∧ related (co_ops G) e O → e ∈ ex_thread H T ∧ related (co_ops H) e O"
			(proof
				(m1 #"e ∈ ex_thread G T ↔ e ∈ ex_E G ∧ ex_tid G e = T" in_ex_thread)
				(m2 #"e ∈ ex_thread H T ↔ e ∈ ex_E H ∧ ex_tid H e = T" in_ex_thread)
				(v #"co_extends G H → e ∈ ex_E G → e ∈ ex_E H" co_extends_event)
				(l #"co_extends G H → e ∈ ex_E G → ex_tid G e = ex_tid H e ∧ ex_label G e = ex_label H e" co_extends_label)
				(tr #"ex_tid G e = ex_tid H e → ex_tid G e = T → ex_tid H e = T" Teqtr3)
				(o #"co_extends G H → (related (co_ops G) e O ↔ related (co_ops H) e O ∧ e ∈ ex_E G)" co_extends_ops_class)
				(by taut m1 m2 v l tr o)))
		(theorem F pub co_extends_O ((G H class) (a set)) #"co_extends G H → a ∈ co_O G → a ∈ co_O H"
			(proof
				(m1 #"a ∈ co_O G ↔ ∃ x (x ∈ ex_E G ∧ related (co_ops G) x a)" in_co_O)
				(m2 #"a ∈ co_O H ↔ ∃ e (e ∈ ex_E H ∧ related (co_ops H) e a)" in_co_O)
				(o #"co_extends G H → (related (co_ops G) x a ↔ related (co_ops H) x a ∧ x ∈ ex_E G)" co_extends_ops)
				(v #"co_extends G H → x ∈ ex_E G → x ∈ ex_E H" co_extends_event)
				(k1 #"co_extends G H ∧ (x ∈ ex_E G ∧ related (co_ops G) x a) → x ∈ ex_E H ∧ related (co_ops H) x a" (by taut o v))
				(k2 #"co_extends G H ∧ (x ∈ ex_E G ∧ related (co_ops G) x a) → ∃ e (e ∈ ex_E H ∧ related (co_ops H) e a)" (by exi k1 x))
				(k3 #"co_extends G H → (∃ x (x ∈ ex_E G ∧ related (co_ops G) x a) → ∃ e (e ∈ ex_E H ∧ related (co_ops H) e a))" (!! opsElim x (exp k2)))
				(by taut m1 m2 k3)))
		# The parts of `co_extends_trans`
		(theorem F co_trans_closed ((G H K class)) #"co_extends G H ∧ co_extends H K → down_closed (ex_E K) (ex_po K) (ex_E G)"
			(proof
				(s1 #"co_extends G H → ex_E G ⊆ ex_E H" co_extends_sub)
				(s2 #"co_extends H K → ex_E H ⊆ ex_E K" co_extends_sub)
				(st #"ex_E G ⊆ ex_E H ∧ ex_E H ⊆ ex_E K → ex_E G ⊆ ex_E K" sub_trans)
				(s #"co_extends G H ∧ co_extends H K → ex_E G ⊆ ex_E K" (by taut s1 s2 st))
				(c1 #"co_extends G H → down_closed (ex_E H) (ex_po H) (ex_E G)" co_extends_closed)
				(d1 #"down_closed (ex_E H) (ex_po H) (ex_E G) → related (ex_po H) x y ∧ y ∈ ex_E G → x ∈ ex_E G" down_closed_at)
				(c2 #"co_extends H K → down_closed (ex_E K) (ex_po K) (ex_E H)" co_extends_closed)
				(d2 #"down_closed (ex_E K) (ex_po K) (ex_E H) → related (ex_po K) x y ∧ y ∈ ex_E H → x ∈ ex_E H" down_closed_at)
				(p #"co_extends H K → (related (ex_po H) x y ↔ related (ex_po K) x y ∧ x ∈ ex_E H ∧ y ∈ ex_E H)" co_extends_po)
				(v #"co_extends G H → y ∈ ex_E G → y ∈ ex_E H" co_extends_event)
				(h #"(co_extends G H ∧ co_extends H K) ∧ (related (ex_po K) x y ∧ y ∈ ex_E G) → x ∈ ex_E G" (by taut c1 d1 c2 d2 p v))
				(!! down_closed_intro x y s h)))
		(theorem F co_trans_label ((G H K class) (bound e set))
			#"co_extends G H ∧ co_extends H K → ∀ e (e ∈ ex_E G → ex_tid G e = ex_tid K e ∧ ex_label G e = ex_label K e)"
			(proof
				(l1 #"co_extends G H → e ∈ ex_E G → ex_tid G e = ex_tid H e ∧ ex_label G e = ex_label H e" co_extends_label)
				(l2 #"co_extends H K → e ∈ ex_E H → ex_tid H e = ex_tid K e ∧ ex_label H e = ex_label K e" co_extends_label)
				(v #"co_extends G H → e ∈ ex_E G → e ∈ ex_E H" co_extends_event)
				(t1 #"ex_tid G e = ex_tid H e → ex_tid H e = ex_tid K e → ex_tid G e = ex_tid K e" Teqtr)
				(t2 #"ex_label G e = ex_label H e → ex_label H e = ex_label K e → ex_label G e = ex_label K e" Teqtr)
				(k #"co_extends G H ∧ co_extends H K → (e ∈ ex_E G → ex_tid G e = ex_tid K e ∧ ex_label G e = ex_label K e)" (by taut l1 l2 v t1 t2))
				(!! iald e k)))
		(theorem F co_trans_relations ((G H K class))
			#"co_extends G H ∧ co_extends H K → (ex_po G = restrict (ex_po K) (ex_E G) ∧ ex_rf G = restrict (ex_rf K) (ex_E G)) ∧ (ex_mo G = restrict (ex_mo K) (ex_E G) ∧ ex_rmw G = restrict (ex_rmw K) (ex_E G))"
			(proof
				(r1 #"co_extends G H → (ex_po G = restrict (ex_po H) (ex_E G) ∧ ex_rf G = restrict (ex_rf H) (ex_E G)) ∧ (ex_mo G = restrict (ex_mo H) (ex_E G) ∧ ex_rmw G = restrict (ex_rmw H) (ex_E G))" co_extends_relations)
				(r2 #"co_extends H K → (ex_po H = restrict (ex_po K) (ex_E H) ∧ ex_rf H = restrict (ex_rf K) (ex_E H)) ∧ (ex_mo H = restrict (ex_mo K) (ex_E H) ∧ ex_rmw H = restrict (ex_rmw K) (ex_E H))" co_extends_relations)
				(s #"co_extends G H → ex_E G ⊆ ex_E H" co_extends_sub)
				(c1 #"(ex_po G = restrict (ex_po H) (ex_E G) ∧ ex_po H = restrict (ex_po K) (ex_E H)) ∧ ex_E G ⊆ ex_E H → ex_po G = restrict (ex_po K) (ex_E G)" restrict_chain)
				(c2 #"(ex_rf G = restrict (ex_rf H) (ex_E G) ∧ ex_rf H = restrict (ex_rf K) (ex_E H)) ∧ ex_E G ⊆ ex_E H → ex_rf G = restrict (ex_rf K) (ex_E G)" restrict_chain)
				(c3 #"(ex_mo G = restrict (ex_mo H) (ex_E G) ∧ ex_mo H = restrict (ex_mo K) (ex_E H)) ∧ ex_E G ⊆ ex_E H → ex_mo G = restrict (ex_mo K) (ex_E G)" restrict_chain)
				(c4 #"(ex_rmw G = restrict (ex_rmw H) (ex_E G) ∧ ex_rmw H = restrict (ex_rmw K) (ex_E H)) ∧ ex_E G ⊆ ex_E H → ex_rmw G = restrict (ex_rmw K) (ex_E G)" restrict_chain)
				(by taut r1 r2 s c1 c2 c3 c4)))
		(theorem F co_trans_ops ((G H K class) (bound e o set))
			#"co_extends G H ∧ co_extends H K → ∀ e ∀ o (related (co_ops G) e o ↔ related (co_ops K) e o ∧ e ∈ ex_E G)"
			(proof
				(o1 #"co_extends G H → (related (co_ops G) e o ↔ related (co_ops H) e o ∧ e ∈ ex_E G)" co_extends_ops)
				(o2 #"co_extends H K → (related (co_ops H) e o ↔ related (co_ops K) e o ∧ e ∈ ex_E H)" co_extends_ops)
				(v #"co_extends G H → e ∈ ex_E G → e ∈ ex_E H" co_extends_event)
				(k #"co_extends G H ∧ co_extends H K → (related (co_ops G) e o ↔ related (co_ops K) e o ∧ e ∈ ex_E G)" (by taut o1 o2 v))
				(!! iald e (!! iald o k))))
		(theorem F co_trans_calls ((G H K class) (bound o set))
			#"co_extends G H ∧ co_extends H K → ∀ o (o ∈ co_O G → value (co_calls G) o = value (co_calls K) o)"
			(proof
				(c1 #"co_extends G H → o ∈ co_O G → value (co_calls G) o = value (co_calls H) o" co_extends_calls)
				(c2 #"co_extends H K → o ∈ co_O H → value (co_calls H) o = value (co_calls K) o" co_extends_calls)
				(m #"co_extends G H → o ∈ co_O G → o ∈ co_O H" co_extends_O)
				(t #"value (co_calls G) o = value (co_calls H) o → value (co_calls H) o = value (co_calls K) o → value (co_calls G) o = value (co_calls K) o" Teqtr)
				(k #"co_extends G H ∧ co_extends H K → (o ∈ co_O G → value (co_calls G) o = value (co_calls K) o)" (by taut c1 c2 m t))
				(!! iald o k)))
		(theorem F co_trans_done ((G H K class) (bound o set))
			#"co_extends G H ∧ co_extends H K → ∀ o (co_done G o → co_done K o ∧ value (co_rets G) o = value (co_rets K) o)"
			(proof
				(c1 #"co_extends G H → co_done G o → co_done H o ∧ value (co_rets G) o = value (co_rets H) o" co_extends_done)
				(c2 #"co_extends H K → co_done H o → co_done K o ∧ value (co_rets H) o = value (co_rets K) o" co_extends_done)
				(t #"value (co_rets G) o = value (co_rets H) o → value (co_rets H) o = value (co_rets K) o → value (co_rets G) o = value (co_rets K) o" Teqtr)
				(k #"co_extends G H ∧ co_extends H K → (co_done G o → co_done K o ∧ value (co_rets G) o = value (co_rets K) o)" (by taut c1 c2 t))
				(!! iald o k)))
		(theorem F co_trans_complete ((G H K class) (bound e o set))
			#"co_extends G H ∧ co_extends H K → ∀ e ∀ o (related (co_ops K) e o ∧ co_done G o → e ∈ ex_E G)"
			(proof
				(d #"co_extends G H → co_done G o → co_done H o ∧ value (co_rets G) o = value (co_rets H) o" co_extends_done)
				(c1 #"co_extends G H → related (co_ops H) e o ∧ co_done G o → e ∈ ex_E G" co_extends_complete)
				(c2 #"co_extends H K → related (co_ops K) e o ∧ co_done H o → e ∈ ex_E H" co_extends_complete)
				(o2 #"co_extends H K → (related (co_ops H) e o ↔ related (co_ops K) e o ∧ e ∈ ex_E H)" co_extends_ops)
				(k #"co_extends G H ∧ co_extends H K → (related (co_ops K) e o ∧ co_done G o → e ∈ ex_E G)" (by taut d c1 c2 o2))
				(!! iald e (!! iald o k))))
		(theorem F co_trans_new ((G H K class) (bound e o set))
			#"co_extends G H ∧ co_extends H K → ∀ o (co_done K o ∧ ¬ co_done G o → ∃ e (related (co_ops K) e o ∧ ¬ e ∈ ex_E G))"
			(proof
				(n1 #"co_extends G H → co_done H o ∧ ¬ co_done G o → ∃ x (related (co_ops H) x o ∧ ¬ x ∈ ex_E G)" co_extends_new)
				(n2 #"co_extends H K → co_done K o ∧ ¬ co_done H o → ∃ x (related (co_ops K) x o ∧ ¬ x ∈ ex_E H)" co_extends_new)
				(o2 #"co_extends H K → (related (co_ops H) x o ↔ related (co_ops K) x o ∧ x ∈ ex_E H)" co_extends_ops)
				(v #"co_extends G H → x ∈ ex_E G → x ∈ ex_E H" co_extends_event)
				(a1 #"(co_extends G H ∧ co_extends H K) ∧ (related (co_ops H) x o ∧ ¬ x ∈ ex_E G) → related (co_ops K) x o ∧ ¬ x ∈ ex_E G" (by taut o2))
				(a2 #"(co_extends G H ∧ co_extends H K) ∧ (related (co_ops H) x o ∧ ¬ x ∈ ex_E G) → ∃ e (related (co_ops K) e o ∧ ¬ e ∈ ex_E G)" (by exi a1 x))
				(a3 #"co_extends G H ∧ co_extends H K → (∃ x (related (co_ops H) x o ∧ ¬ x ∈ ex_E G) → ∃ e (related (co_ops K) e o ∧ ¬ e ∈ ex_E G))" (!! opsElim x (exp a2)))
				(b1 #"(co_extends G H ∧ co_extends H K) ∧ (related (co_ops K) x o ∧ ¬ x ∈ ex_E H) → related (co_ops K) x o ∧ ¬ x ∈ ex_E G" (by taut v))
				(b2 #"(co_extends G H ∧ co_extends H K) ∧ (related (co_ops K) x o ∧ ¬ x ∈ ex_E H) → ∃ e (related (co_ops K) e o ∧ ¬ e ∈ ex_E G)" (by exi b1 x))
				(b3 #"co_extends G H ∧ co_extends H K → (∃ x (related (co_ops K) x o ∧ ¬ x ∈ ex_E H) → ∃ e (related (co_ops K) e o ∧ ¬ e ∈ ex_E G))" (!! opsElim x (exp b2)))
				(k #"co_extends G H ∧ co_extends H K → (co_done K o ∧ ¬ co_done G o → ∃ e (related (co_ops K) e o ∧ ¬ e ∈ ex_E G))" (by taut n1 n2 a3 b3))
				(!! iald o k)))
		(theorem F pub co_extends_trans ((G H K class)) #"co_extends G H ∧ co_extends H K → co_extends G K"
			(proof
				(d #"co_extends G H ∧ co_extends H K → down_closed (ex_E K) (ex_po K) (ex_E G)" co_trans_closed)
				(l #"co_extends G H ∧ co_extends H K → ∀ e (e ∈ ex_E G → ex_tid G e = ex_tid K e ∧ ex_label G e = ex_label K e)" co_trans_label)
				(r #"co_extends G H ∧ co_extends H K → (ex_po G = restrict (ex_po K) (ex_E G) ∧ ex_rf G = restrict (ex_rf K) (ex_E G)) ∧ (ex_mo G = restrict (ex_mo K) (ex_E G) ∧ ex_rmw G = restrict (ex_rmw K) (ex_E G))" co_trans_relations)
				(a1 #"co_extends G H ∧ co_extends H K → ∀ e ∀ o (related (co_ops G) e o ↔ related (co_ops K) e o ∧ e ∈ ex_E G)" co_trans_ops)
				(a2 #"co_extends G H ∧ co_extends H K → ∀ o (o ∈ co_O G → value (co_calls G) o = value (co_calls K) o)" co_trans_calls)
				(a3 #"co_extends G H ∧ co_extends H K → ∀ o (co_done G o → co_done K o ∧ value (co_rets G) o = value (co_rets K) o)" co_trans_done)
				(a4 #"co_extends G H ∧ co_extends H K → ∀ e ∀ o (related (co_ops K) e o ∧ co_done G o → e ∈ ex_E G)" co_trans_complete)
				(a5 #"co_extends G H ∧ co_extends H K → ∀ o (co_done K o ∧ ¬ co_done G o → ∃ e (related (co_ops K) e o ∧ ¬ e ∈ ex_E G))" co_trans_new)
				(iand (iand (iand (iand d l) r) (iand a1 a2)) (iand (iand a3 a4) a5))))
		(theorem F pub co_solo_trans ((G H K T class)) #"co_extends G H ∧ co_extends H K → co_solo G H T ∧ co_solo H K T → co_solo G K T"
			(proof
				(e #"co_solo G H T → x ∈ ex_E H ∧ ¬ x ∈ ex_E G → ex_tid H x = T" co_solo_at)
				(f #"co_solo H K T → x ∈ ex_E K ∧ ¬ x ∈ ex_E H → ex_tid K x = T" co_solo_at)
				(l #"co_extends H K → x ∈ ex_E H → ex_tid H x = ex_tid K x ∧ ex_label H x = ex_label K x" co_extends_label)
				(tr #"ex_tid H x = ex_tid K x → ex_tid H x = T → ex_tid K x = T" Teqtr3)
				(k #"(co_extends G H ∧ co_extends H K) ∧ (co_solo G H T ∧ co_solo H K T) → (x ∈ ex_E K ∧ ¬ x ∈ ex_E G → ex_tid K x = T)" (by taut e f l tr))
				(al #"(co_extends G H ∧ co_extends H K) ∧ (co_solo G H T ∧ co_solo H K T) → co_solo G K T" (!! iald x k))
				(exp al)))
		(theorem F pub co_solo_refl ((G T class)) #"co_solo G G T"
			(proof
				(k #"x ∈ ex_E G ∧ ¬ x ∈ ex_E G → ex_tid G x = T" (by taut))
				(!! ax_gen x k)))
		(theorem F pub co_pending_extends ((G H T O class)) #"co_extends G H → co_pending G T O ∧ ¬ co_done H O → co_pending H T O"
			(proof
				(p1 #"co_pending G T O ↔ ∃ x (x ∈ ex_thread G T ∧ related (co_ops G) x O) ∧ ¬ co_done G O" co_pending_at)
				(p2 #"co_pending H T O ↔ ∃ e (e ∈ ex_thread H T ∧ related (co_ops H) e O) ∧ ¬ co_done H O" co_pending_at)
				(th #"co_extends G H → x ∈ ex_thread G T ∧ related (co_ops G) x O → x ∈ ex_thread H T ∧ related (co_ops H) x O" co_extends_thread)
				(k1 #"co_extends G H ∧ (x ∈ ex_thread G T ∧ related (co_ops G) x O) → x ∈ ex_thread H T ∧ related (co_ops H) x O" (by taut th))
				(k2 #"co_extends G H ∧ (x ∈ ex_thread G T ∧ related (co_ops G) x O) → ∃ e (e ∈ ex_thread H T ∧ related (co_ops H) e O)" (by exi k1 x))
				(k3 #"co_extends G H → (∃ x (x ∈ ex_thread G T ∧ related (co_ops G) x O) → ∃ e (e ∈ ex_thread H T ∧ related (co_ops H) e O))" (!! opsElim x (exp k2)))
				(by taut p1 p2 k3)))
		# The steps of a thread: what was new stays new, and a step after `H` is none of them
		(theorem F pub co_new_mono ((G H K T class) (x set)) #"co_extends H K → x ∈ co_new G H T → x ∈ co_new G K T"
			(proof
				(n1 #"x ∈ co_new G H T ↔ x ∈ ex_thread H T ∧ ¬ x ∈ ex_E G" in_co_new)
				(n2 #"x ∈ co_new G K T ↔ x ∈ ex_thread K T ∧ ¬ x ∈ ex_E G" in_co_new)
				(m1 #"x ∈ ex_thread H T ↔ x ∈ ex_E H ∧ ex_tid H x = T" in_ex_thread)
				(m2 #"x ∈ ex_thread K T ↔ x ∈ ex_E K ∧ ex_tid K x = T" in_ex_thread)
				(v #"co_extends H K → x ∈ ex_E H → x ∈ ex_E K" co_extends_event)
				(l #"co_extends H K → x ∈ ex_E H → ex_tid H x = ex_tid K x ∧ ex_label H x = ex_label K x" co_extends_label)
				(tr #"ex_tid H x = ex_tid K x → ex_tid H x = T → ex_tid K x = T" Teqtr3)
				(by taut n1 n2 m1 m2 v l tr)))
		(theorem F pub co_new_fresh ((G H K T class) (e set)) #"co_extends G H → e ∈ co_new H K T → e ∈ co_new G K T ∧ ¬ e ∈ co_new G H T"
			(proof
				(n1 #"e ∈ co_new H K T ↔ e ∈ ex_thread K T ∧ ¬ e ∈ ex_E H" in_co_new)
				(n2 #"e ∈ co_new G K T ↔ e ∈ ex_thread K T ∧ ¬ e ∈ ex_E G" in_co_new)
				(n3 #"e ∈ co_new G H T ↔ e ∈ ex_thread H T ∧ ¬ e ∈ ex_E G" in_co_new)
				(m #"e ∈ ex_thread H T ↔ e ∈ ex_E H ∧ ex_tid H e = T" in_ex_thread)
				(v #"co_extends G H → e ∈ ex_E G → e ∈ ex_E H" co_extends_event)
				(by taut n1 n2 n3 m v)))
		(theorem F pub co_steps_zero ((G H T class) (bound z set)) #"zEmpty z → co_steps G H T z"
			(proof
				(hs #"zEmpty z → has_size empty_class z" has_size_empty)
				(es #"empty_class ⊆ co_new G H T" empty_sub)
				(c #"d = empty_class → (d ⊆ co_new G H T ∧ has_size d z ↔ empty_class ⊆ co_new G H T ∧ has_size empty_class z)" (by congr))
				(k #"d = empty_class ∧ zEmpty z → d ⊆ co_new G H T ∧ has_size d z" (by taut hs es c))
				(k2 #"d = empty_class ∧ zEmpty z → ∃ d (d ⊆ co_new G H T ∧ has_size d z)" (Lsyl (!! iex d) k))
				(su #"co_steps G H T z ↔ ∃ d (d ⊆ co_new G H T ∧ has_size d z)" co_steps_at)
				(k3 #"d = empty_class ∧ zEmpty z → co_steps G H T z" (by taut k2 su))
				(ax_mp empty_is_set (!! eex d (exp k3)))))
		(theorem F pub co_steps_more ((G H K T class) (e set) (bound a b set))
			#"(co_extends G H ∧ co_extends H K) ∧ (e ∈ co_new H K T ∧ (co_steps G H T a ∧ zSucc a b)) → co_steps G K T b"
			(proof
				(fr #"co_extends G H → e ∈ co_new H K T → e ∈ co_new G K T ∧ ¬ e ∈ co_new G H T" co_new_fresh)
				(mo #"co_extends H K → x ∈ co_new G H T → x ∈ co_new G K T" co_new_mono)
				(sd #"d ⊆ co_new G H T → x ∈ d → x ∈ co_new G H T" sub_mem)
				(sde #"d ⊆ co_new G H T → e ∈ d → e ∈ co_new G H T" sub_mem)
				(ia #"x ∈ adjoin_class d e ↔ x ∈ d ∨ x = e" in_adjoin)
				(ce #"x = e → (x ∈ co_new G K T ↔ e ∈ co_new G K T)" (by congr))
				(k1 #"((co_extends G H ∧ co_extends H K) ∧ (e ∈ co_new H K T ∧ zSucc a b)) ∧ (d ⊆ co_new G H T ∧ has_size d a) → (x ∈ adjoin_class d e → x ∈ co_new G K T)" (by taut fr mo sd ia ce))
				(k2 #"((co_extends G H ∧ co_extends H K) ∧ (e ∈ co_new H K T ∧ zSucc a b)) ∧ (d ⊆ co_new G H T ∧ has_size d a) → adjoin_class d e ⊆ co_new G K T" (!! iald x k1))
				(ha #"(has_size d a ∧ zSucc a b) ∧ ¬ e ∈ d → has_size (adjoin_class d e) b" has_size_adjoin)
				(k3 #"((co_extends G H ∧ co_extends H K) ∧ (e ∈ co_new H K T ∧ zSucc a b)) ∧ (d ⊆ co_new G H T ∧ has_size d a) → adjoin_class d e ⊆ co_new G K T ∧ has_size (adjoin_class d e) b" (by taut k2 ha fr sde))
				(cq #"c = adjoin_class d e → (c ⊆ co_new G K T ∧ has_size c b ↔ adjoin_class d e ⊆ co_new G K T ∧ has_size (adjoin_class d e) b)" (by congr))
				(k4 #"(((co_extends G H ∧ co_extends H K) ∧ (e ∈ co_new H K T ∧ zSucc a b)) ∧ (d ⊆ co_new G H T ∧ has_size d a)) ∧ c = adjoin_class d e → c ⊆ co_new G K T ∧ has_size c b" (by taut k3 cq))
				(k5 #"(((co_extends G H ∧ co_extends H K) ∧ (e ∈ co_new H K T ∧ zSucc a b)) ∧ (d ⊆ co_new G H T ∧ has_size d a)) ∧ c = adjoin_class d e → ∃ c (c ⊆ co_new G K T ∧ has_size c b)" (Lsyl (!! iex c) k4))
				(su #"co_steps G K T b ↔ ∃ c (c ⊆ co_new G K T ∧ has_size c b)" co_steps_at)
				(k6 #"(((co_extends G H ∧ co_extends H K) ∧ (e ∈ co_new H K T ∧ zSucc a b)) ∧ (d ⊆ co_new G H T ∧ has_size d a)) ∧ c = adjoin_class d e → co_steps G K T b" (by taut k5 su))
				(ss #"is_set (adjoin_class d e)" (ax_mp set_is_set adjoin_is_set))
				(k7 #"((co_extends G H ∧ co_extends H K) ∧ (e ∈ co_new H K T ∧ zSucc a b)) ∧ (d ⊆ co_new G H T ∧ has_size d a) → co_steps G K T b" (!! opsUse c (La1i ss) k6))
				(k8 #"(co_extends G H ∧ co_extends H K) ∧ (e ∈ co_new H K T ∧ zSucc a b) → (∃ d (d ⊆ co_new G H T ∧ has_size d a) → co_steps G K T b)" (!! opsElim d (exp k7)))
				(sa #"co_steps G H T a ↔ ∃ d (d ⊆ co_new G H T ∧ has_size d a)" co_steps_at)
				(by taut k8 sa)))))
