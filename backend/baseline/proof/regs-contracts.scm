# The contracts of `assign`, `evict`, `take` and `given` with the state of the registers
(define-library (backend baseline proof regs-contracts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend baseline proof regs-calls) field-at place-at outs field-area)
		(only (backend baseline proof regs) ring-frame)
		(only (backend baseline proof regs-steps) assign-writes)
		(prefix (only (backend baseline proof regs-spill) F) backend/baseline/proof/regs-spill:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/regs-contracts"))
		(import-unit F backend/baseline/proof/regs-spill:F)

		# --`assign`
		(def F rl_place_word ((M A T class)) class #"yw_add u40 T (yw_shl u40 u10 (yp_field M A blf_gen))")
		(theorem F rl_regs_put_at ((Q wff) (M N A R X P T V K class) (bound y i j s x1 x2 set) (mm #"Q → yi_memory M") (c #"Q → rl_can M A K (Tb0 (Tb0 (Tb0 (Tb1 u1))))") (r #"Q → rl_regs M A R")
				(x #"Q → sx_isNat X ∧ paLT (natv X) u1000") (p #"Q → sx_isPlace P") (t #"Q → (pNat T ∧ paLT T u10000) ∧ rl_place T V P")
				(e #"Q → yp_assigned M N A (yp_place_of A (natv X)) (rl_place_word M A T) V"))
			#"Q → rl_regs N A (bl_set R X P)"
			`(:steps
				(a #"Q → ya_area M A blc_size_arena" (by taut c (rl_can M A K (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))
				(o #"Q → yp_open M A → ya_apart (yp_field M A blf_change) (Tb0 (Tb0 (Tb0 (Tb1 u1)))) A blc_size_arena" (by taut c (rl_can M A K (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))
				(b #"Q → pNat A" (Lsyl yp_base a))
				(q #"Q → (rl_places M A (sx_arg1 R) ∧ rl_ring M A (sx_arg2 R)) ∧ (sx_isList sxt_Slot (sx_arg2 R) ∧ natv (list_len (sx_arg2 R)) = Tb0 (Tb0 (Tb1 u1)))" (Lsyl rl_regs_parts r))
				(px #"Q → yp_place A (yp_place_of A (natv X))" (Lsyl rl_at_place (iand b x)))
				(w #"Q → yp_assigned M N A (yp_place_of A (natv X)) (yw_add u40 T (yw_shl u40 u10 (yp_field M A blf_gen))) V" e)
				(n #"Q → yi_memory N ∧ ya_same_but M N (rl_assign_writes A (yp_place_of A (natv X)))" (!! rl_assigned_in x1 x2 w o))
				(pl #"Q → rl_places N A (bl_put (sx_arg1 R) X P)" (!! rl_places_put y x1 x2 (iand mm a) (yz_left (yz_left q)) o x p t w))
				(ri #"Q → rl_ring N A (sx_arg2 R)" ,(ring-frame '(iand mm (yz_left n)) 'a '(yz_right (yz_left q)) '(yz_right n) assign-writes 'outer))
				(Lsyl rl_regs_of (iand (yz_left (yz_right q)) (iand pl ri)))))
		(theorem F pub rl_regs_put ((Q wff) (M N A R X P T V K class) (mm #"Q → yi_memory M") (c #"Q → rl_can M A K (Tb0 (Tb0 (Tb0 (Tb1 u1))))") (r #"Q → rl_regs M A R")
				(x #"Q → sx_isNat X ∧ paLT (natv X) u1000") (p #"Q → sx_isPlace P") (t #"Q → (pNat T ∧ paLT T u10000) ∧ rl_place T V P")
				(s #"Q → yp_assigned M N A (yp_place_of A (natv X)) (rl_place_word M A T) V"))
			#"Q → rl_regs N A (bl_set R X P)" (with-dummies (y i j e x1 x2) '(rl_regs_put_at mm c r x p t s)))
		(theorem F pub rl_does_assign ((D wff) (P L E J M H A R X Y T V K B class) (bound n set) (has #"blb_has P") (l #"D → yw_links P L") (hm #"D → is_set M ∧ is_set H") (mm #"D → yi_memory M")
				(c #"D → rl_can M A K (Tb0 (Tb0 (Tb0 (Tb1 u1))))") (r #"D → rl_regs M A R") (x #"D → sx_isNat X ∧ paLT (natv X) u1000")
				(p #"D → sx_isPlace Y") (t #"D → (pNat T ∧ paLT T u10000) ∧ rl_place T V Y") (w #"D → yb_bits u40 (rl_place_word M A T) ∧ yb_bits u40 V") (b #"D → yp_returns P L M A blf_assign_frame B")
				(h #"D ∧ (yp_assigned M n A (yp_place_of A (natv X)) (rl_place_word M A T) V ∧ rl_regs n A (bl_set R X Y)) → yp_at B (yp_1 A) n H ∈ J"))
			#"D → yp_at bln_assign (yp_4 A (yp_place_of A (natv X)) (rl_place_word M A T) V) M H ∈ yk_until P L yp_assign_in E J"
			(proof
				(a #"D → ya_area M A blc_size_arena" (by taut c (rl_can M A K (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))
				(na #"D → pNat A" (Lsyl yp_base a))
				(px #"D → yp_place A (yp_place_of A (natv X))" (Lsyl rl_at_place (iand na x)))
				(can #"D → yp_assign_can M A (yp_place_of A (natv X)) (rl_place_word M A T) V" (by taut a px w c (rl_can M A K (Tb0 (Tb0 (Tb0 (Tb1 u1))))) (yp_assign_can M A (yp_place_of A (natv X)) (rl_place_word M A T) V)))
				(k #"D ∧ yp_assigned M n A (yp_place_of A (natv X)) (rl_place_word M A T) V → rl_regs n A (bl_set R X Y)"
					(rl_regs_put (yz_lift mm) (yz_lift c) (yz_lift r) (yz_lift x) (yz_lift p) (yz_lift t) anr))
				(h2 #"D ∧ yp_assigned M n A (yp_place_of A (natv X)) (rl_place_word M A T) V → yp_at B (yp_1 A) n H ∈ J" (by taut h k))
				(!! yp_assign n has l hm can b h2)))

		# --`evict`
		(theorem F pub rl_does_evict ((D wff) (P L E J M H A R S W T B class) (bound m n set) (has #"blb_has P") (l #"D → yw_links P L ∧ yw_alone L") (hm #"D → is_set M ∧ is_set H") (mm #"D → yi_memory M")
				(c #"D → rl_can M A u8 (Tb0 (Tb0 (Tb0 (Tb1 u1))))") (r #"D → rl_regs M A R") (s #"D → S ∈ sxt_Slot ∧ rl_slot W S") (u #"D → ws_isSet T") (t #"D → yp_returns P L M A blf_evict_frame B")
				(h #"D ∧ ((rl_evicted M n A W ∧ rl_wrote M n A (bl_spill (sx_arg1 R) (sx_arg1 S) (sx_arg2 S) sx_Nil) T) ∧ rl_regs n A (sx_regs (bl_evict (sx_arg1 R) (sx_arg1 S) (sx_arg2 S)) (sx_arg2 R))) → yp_at B (yp_1 A) n H ∈ J"))
			#"D → yp_at bln_evict (rl_2 A W) M H ∈ yk_until P L rl_evict_in E J"
			(proof
				(b #"D → yb_bits u40 W" (Lsyl rl_slot_word s))
				(k #"D ∧ rl_evicted M n A W → rl_regs n A (sx_regs (bl_evict (sx_arg1 R) (sx_arg1 S) (sx_arg2 S)) (sx_arg2 R))" (rl_regs_evict (yz_lift mm) (yz_lift c) (yz_lift r) (yz_lift s) anr))
				(o #"D ∧ rl_evicted M n A W → rl_wrote M n A (bl_spill (sx_arg1 R) (sx_arg1 S) (sx_arg2 S) sx_Nil) T" (rl_spill_wrote (yz_lift mm) (yz_lift c) (yz_lift r) (yz_lift s) (yz_lift u) anr))
				(h2 #"D ∧ rl_evicted M n A W → yp_at B (yp_1 A) n H ∈ J" (by taut h k o))
				(!! rl_evict m n has l hm c b t h2)))

		# --`take` and `given`
		(theorem F rl_head_low ((M A R class)) #"rl_regs M A R → paLT (yp_field M A blf_head) (Tb0 (Tb0 (Tb1 u1)))"
			(proof (yz_left (Lsyl rl_ring_ends (yz_right (yz_left rl_regs_parts))))))
		(theorem F pub rl_does_take ((D wff) (P L E J M H A R T B class) (bound m n u x1 x2 w set) (has #"blb_has P") (l #"D → yw_links P L ∧ yw_alone L") (hm #"D → is_set M ∧ is_set H") (mm #"D → yi_memory M")
				(c #"D → rl_can M A u8 (Tb0 (Tb0 (Tb0 (Tb1 u1))))") (r #"D → rl_regs M A R") (g #"D → ws_isSet T") (t #"D → rl_returns_2 P L M A blf_take_frame B")
				(h #"D ∧ ((rl_taken M n A ∧ rl_wrote M n A (rl_take_spill R) T) ∧ rl_regs n A (rl_freed R)) → yp_at B (rl_2 A (natv (sx_arg1 (rl_head_of R)))) n H ∈ J"))
			#"D → yp_at bln_take (yp_1 A) M H ∈ yk_until P L rl_take_in E J"
			(proof
				(a #"D → ya_area M A blc_size_arena" (by taut c (rl_can M A u8 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))
				(hl #"D → paLT (yp_field M A blf_head) (Tb0 (Tb0 (Tb1 u1)))" (Lsyl rl_head_low r))
				(d #"D → rl_reg (rl_first M A) = natv (sx_arg1 (rl_head_of R))" (yz_left (Lsyl rl_first_parts (rl_first_is (iand mm a) r))))
				(e #"rl_reg (rl_first M A) = natv (sx_arg1 (rl_head_of R)) → (yp_at B (rl_2 A (rl_reg (rl_first M A))) n H ∈ J ↔ yp_at B (rl_2 A (natv (sx_arg1 (rl_head_of R)))) n H ∈ J)" (by congr))
				(k #"D ∧ rl_taken M n A → rl_regs n A (rl_freed R)" (rl_regs_take (yz_lift mm) (yz_lift c) (yz_lift r) anr))
				(o #"D ∧ rl_taken M n A → rl_wrote M n A (rl_take_spill R) T" (rl_take_wrote (yz_lift mm) (yz_lift c) (yz_lift r) (yz_lift g) anr))
				(h2 #"D ∧ rl_taken M n A → yp_at B (rl_2 A (rl_reg (rl_first M A))) n H ∈ J" (by taut h k o d e))
				(!! rl_take m n u x1 x2 w has l hm c hl t h2)))
		(theorem F rl_width_bits ((B class)) #"pNat B ∧ paLT B u100 → yb_bits u40 B"
			(proof
				(a #"pNat B → paLT B u100 → paLT B u10000000000000000" (by lia :cert ((0 1))))
				(b #"pNat B ∧ paLT B u10000000000000000 → yb_bits u40 B" rl_word)
				(by taut a b)))
		(theorem F pub rl_does_given ((D wff) (P L E J M H A R X W K B class) (bound m n u w x1 x2 set) (has #"blb_has P") (l #"D → yw_links P L ∧ yw_alone L") (hm #"D → is_set M ∧ is_set H") (mm #"D → yi_memory M")
				(c #"D → rl_can M A K (Tb0 (Tb0 (Tb0 (Tb1 u1))))") (r #"D → rl_regs M A (rl_freed R)")
				(x #"D → sx_isNat X ∧ paLT (natv X) u1000") (b #"D → pNat W ∧ paLT W u100") (t #"D → yp_returns P L M A blf_given_frame B")
				(h #"D ∧ (rl_given_to M n A (natv X) W ∧ rl_regs n A (bl_take R X)) → yp_at B (yp_1 A) n H ∈ J"))
			#"D → yp_at bln_given (rl_3 A (natv X) W) M H ∈ yk_until P L rl_given_in E J"
			(proof
				(hl #"D → paLT (yp_field M A blf_head) (Tb0 (Tb0 (Tb1 u1)))" (Lsyl rl_head_low r))
				(xb #"D → yb_bits u40 (natv X) ∧ paLT (natv X) u1000" (yz_right (Lsyl rl_name_nat x)))
				(wb #"D → yb_bits u40 W" (Lsyl rl_width_bits b))
				(k #"D ∧ rl_given_to M n A (natv X) W → rl_regs n A (rl_used (rl_freed R) X)" (rl_regs_given (yz_lift mm) (yz_lift c) (yz_lift r) (yz_lift x) (yz_lift b) anr))
				(e #"D → bl_take R X = rl_used (rl_freed R) X" (Lsyl rl_take_is r))
				(f #"bl_take R X = rl_used (rl_freed R) X → (rl_regs n A (bl_take R X) ↔ rl_regs n A (rl_used (rl_freed R) X))" (by congr))
				(h2 #"D ∧ rl_given_to M n A (natv X) W → yp_at B (yp_1 A) n H ∈ J" (by taut h k e f))
				(!! rl_given m n u w x1 x2 has l hm c hl xb wb t h2)))
))
