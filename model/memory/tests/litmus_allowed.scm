(define-library (model memory tests litmus_allowed)
	(import (owl toplevel)
		(core file)
		(prefix (only (model memory litmus lb) F) model/memory/litmus/lb:)
		(prefix (only (model memory litmus sb) F) model/memory/litmus/sb:)
		(prefix (only (model memory litmus mp) F) model/memory/litmus/mp:)
		(prefix (only (model memory litmus w22) F) model/memory/litmus/w22:)
		(prefix (only (model memory litmus iriw) F) model/memory/litmus/iriw:)
		(prefix (only (model memory litmus mp_sync) F) model/memory/litmus/mp_sync:)
		(prefix (only (model memory litmus race) F) model/memory/litmus/race:)
		(prefix (only (model memory litmus cas_ok) F) model/memory/litmus/cas_ok:)
		(prefix (only (model memory litmus cas_fail) F) model/memory/litmus/cas_fail:)
		(prefix (only (model memory litmus sb_fence_one) F) model/memory/litmus/sb_fence_one:)
		(prefix (only (model memory litmus lb_dep_one) F) model/memory/litmus/lb_dep_one:)
		(prefix (only (model memory litmus update_ok) F) model/memory/litmus/update_ok:)
		(prefix (only (model memory litmus update_fail) F) model/memory/litmus/update_fail:)
		(prefix (only (model memory litmus sb_fences) F) model/memory/litmus/sb_fences:)
		(prefix (only (model memory litmus lb_addr_one) F) model/memory/litmus/lb_addr_one:)
		(prefix (only (model memory litmus lb_ctrl_one) F) model/memory/litmus/lb_ctrl_one:)
		(prefix (only (model memory litmus mp_fence) F) model/memory/litmus/mp_fence:)
		(prefix (only (model memory litmus mp_update) F) model/memory/litmus/mp_update:)
		(prefix (only (model memory litmus mp_chain) F) model/memory/litmus/mp_chain:)
		(prefix (only (model memory litmus wrc) F) model/memory/litmus/wrc:)
		(prefix (only (model memory litmus publish_ok) F) model/memory/litmus/publish_ok:)
		(prefix (only (model memory litmus acqrel_fence) F) model/memory/litmus/acqrel_fence:)
		(prefix (only (model memory litmus acq_then_rel) F) model/memory/litmus/acq_then_rel:)
		(prefix (only (model memory litmus mp_fence_acqrel) F) model/memory/litmus/mp_fence_acqrel:)
		(prefix (only (model memory litmus fresh) F) model/memory/litmus/fresh:))
	(export F)
	(begin
		(define F (unit "model/memory/tests/litmus_allowed"))
		(import-unit F model/memory/litmus/lb:F)
		(import-unit F model/memory/litmus/sb:F)
		(import-unit F model/memory/litmus/mp:F)
		(import-unit F model/memory/litmus/w22:F)
		(import-unit F model/memory/litmus/iriw:F)
		(import-unit F model/memory/litmus/mp_sync:F)
		(import-unit F model/memory/litmus/race:F)
		(import-unit F model/memory/litmus/cas_ok:F)
		(import-unit F model/memory/litmus/cas_fail:F)
		(import-unit F model/memory/litmus/sb_fence_one:F)
		(import-unit F model/memory/litmus/lb_dep_one:F)
		(import-unit F model/memory/litmus/update_ok:F)
		(import-unit F model/memory/litmus/update_fail:F)
		(import-unit F model/memory/litmus/sb_fences:F)
		(import-unit F model/memory/litmus/lb_addr_one:F)
		(import-unit F model/memory/litmus/lb_ctrl_one:F)
		(import-unit F model/memory/litmus/mp_fence:F)
		(import-unit F model/memory/litmus/mp_update:F)
		(import-unit F model/memory/litmus/mp_chain:F)
		(import-unit F model/memory/litmus/wrc:F)
		(import-unit F model/memory/litmus/publish_ok:F)
		(import-unit F model/memory/litmus/acqrel_fence:F)
		(import-unit F model/memory/litmus/acq_then_rel:F)
		(import-unit F model/memory/litmus/mp_fence_acqrel:F)
		(import-unit F model/memory/litmus/fresh:F)
		(theorem F pub lb_exists ((bound g set))
			#"∃ g ((raw_consistent g ∧ ¬ raw_ub g) ∧ ((related (ex_po g) u2 u4 ∧ related (ex_rf g) u10 u2) ∧ (related (ex_po g) u8 u10 ∧ related (ex_rf g) u4 u8)))"
			(proof
				(a #"raw_consistent lb_graph ∧ ¬ raw_ub lb_graph" lb_allowed)
				(s #"(related (ex_po lb_graph) u2 u4 ∧ related (ex_rf lb_graph) u10 u2) ∧ (related (ex_po lb_graph) u8 u10 ∧ related (ex_rf lb_graph) u4 u8)" lb_shape)
				(c #"v = lb_graph → ((raw_consistent v ∧ ¬ raw_ub v) ∧ ((related (ex_po v) u2 u4 ∧ related (ex_rf v) u10 u2) ∧ (related (ex_po v) u8 u10 ∧ related (ex_rf v) u4 u8)) ↔ (raw_consistent lb_graph ∧ ¬ raw_ub lb_graph) ∧ ((related (ex_po lb_graph) u2 u4 ∧ related (ex_rf lb_graph) u10 u2) ∧ (related (ex_po lb_graph) u8 u10 ∧ related (ex_rf lb_graph) u4 u8)))" (by congr))
				(k #"v = lb_graph → (raw_consistent v ∧ ¬ raw_ub v) ∧ ((related (ex_po v) u2 u4 ∧ related (ex_rf v) u10 u2) ∧ (related (ex_po v) u8 u10 ∧ related (ex_rf v) u4 u8))" (by taut a s c))
				(e #"v = lb_graph → ∃ g ((raw_consistent g ∧ ¬ raw_ub g) ∧ ((related (ex_po g) u2 u4 ∧ related (ex_rf g) u10 u2) ∧ (related (ex_po g) u8 u10 ∧ related (ex_rf g) u4 u8)))" (by exi k v))
				(ax_mp lb_graph_is_set (!! eex v e))))
		(theorem F pub sb_exists ((bound g set))
			#"∃ g ((raw_consistent g ∧ ¬ raw_ub g) ∧ ((related (ex_po g) u2 u4 ∧ related (ex_rf g) u1 u4) ∧ (related (ex_po g) u8 u10 ∧ related (ex_rf g) mz u10)))"
			(proof
				(a #"raw_consistent sb_graph ∧ ¬ raw_ub sb_graph" sb_allowed)
				(s #"(related (ex_po sb_graph) u2 u4 ∧ related (ex_rf sb_graph) u1 u4) ∧ (related (ex_po sb_graph) u8 u10 ∧ related (ex_rf sb_graph) mz u10)" sb_shape)
				(c #"v = sb_graph → ((raw_consistent v ∧ ¬ raw_ub v) ∧ ((related (ex_po v) u2 u4 ∧ related (ex_rf v) u1 u4) ∧ (related (ex_po v) u8 u10 ∧ related (ex_rf v) mz u10)) ↔ (raw_consistent sb_graph ∧ ¬ raw_ub sb_graph) ∧ ((related (ex_po sb_graph) u2 u4 ∧ related (ex_rf sb_graph) u1 u4) ∧ (related (ex_po sb_graph) u8 u10 ∧ related (ex_rf sb_graph) mz u10)))" (by congr))
				(k #"v = sb_graph → (raw_consistent v ∧ ¬ raw_ub v) ∧ ((related (ex_po v) u2 u4 ∧ related (ex_rf v) u1 u4) ∧ (related (ex_po v) u8 u10 ∧ related (ex_rf v) mz u10))" (by taut a s c))
				(e #"v = sb_graph → ∃ g ((raw_consistent g ∧ ¬ raw_ub g) ∧ ((related (ex_po g) u2 u4 ∧ related (ex_rf g) u1 u4) ∧ (related (ex_po g) u8 u10 ∧ related (ex_rf g) mz u10)))" (by exi k v))
				(ax_mp sb_graph_is_set (!! eex v e))))
		(theorem F pub mp_exists ((bound g set))
			#"∃ g ((raw_consistent g ∧ ¬ raw_ub g) ∧ ((related (ex_po g) u2 u4 ∧ related (ex_po g) u8 u10) ∧ (related (ex_rf g) u4 u8 ∧ related (ex_rf g) mz u10)))"
			(proof
				(a #"raw_consistent mp_graph ∧ ¬ raw_ub mp_graph" mp_allowed)
				(s #"(related (ex_po mp_graph) u2 u4 ∧ related (ex_po mp_graph) u8 u10) ∧ (related (ex_rf mp_graph) u4 u8 ∧ related (ex_rf mp_graph) mz u10)" mp_shape)
				(c #"v = mp_graph → ((raw_consistent v ∧ ¬ raw_ub v) ∧ ((related (ex_po v) u2 u4 ∧ related (ex_po v) u8 u10) ∧ (related (ex_rf v) u4 u8 ∧ related (ex_rf v) mz u10)) ↔ (raw_consistent mp_graph ∧ ¬ raw_ub mp_graph) ∧ ((related (ex_po mp_graph) u2 u4 ∧ related (ex_po mp_graph) u8 u10) ∧ (related (ex_rf mp_graph) u4 u8 ∧ related (ex_rf mp_graph) mz u10)))" (by congr))
				(k #"v = mp_graph → (raw_consistent v ∧ ¬ raw_ub v) ∧ ((related (ex_po v) u2 u4 ∧ related (ex_po v) u8 u10) ∧ (related (ex_rf v) u4 u8 ∧ related (ex_rf v) mz u10))" (by taut a s c))
				(e #"v = mp_graph → ∃ g ((raw_consistent g ∧ ¬ raw_ub g) ∧ ((related (ex_po g) u2 u4 ∧ related (ex_po g) u8 u10) ∧ (related (ex_rf g) u4 u8 ∧ related (ex_rf g) mz u10)))" (by exi k v))
				(ax_mp mp_graph_is_set (!! eex v e))))
		(theorem F pub w22_exists ((bound g set))
			#"∃ g ((raw_consistent g ∧ ¬ raw_ub g) ∧ ((related (ex_po g) u2 u4 ∧ related (ex_mo g) u4 u8) ∧ (related (ex_po g) u8 u10 ∧ related (ex_mo g) u10 u2)))"
			(proof
				(a #"raw_consistent w22_graph ∧ ¬ raw_ub w22_graph" w22_allowed)
				(s #"(related (ex_po w22_graph) u2 u4 ∧ related (ex_mo w22_graph) u4 u8) ∧ (related (ex_po w22_graph) u8 u10 ∧ related (ex_mo w22_graph) u10 u2)" w22_shape)
				(c #"v = w22_graph → ((raw_consistent v ∧ ¬ raw_ub v) ∧ ((related (ex_po v) u2 u4 ∧ related (ex_mo v) u4 u8) ∧ (related (ex_po v) u8 u10 ∧ related (ex_mo v) u10 u2)) ↔ (raw_consistent w22_graph ∧ ¬ raw_ub w22_graph) ∧ ((related (ex_po w22_graph) u2 u4 ∧ related (ex_mo w22_graph) u4 u8) ∧ (related (ex_po w22_graph) u8 u10 ∧ related (ex_mo w22_graph) u10 u2)))" (by congr))
				(k #"v = w22_graph → (raw_consistent v ∧ ¬ raw_ub v) ∧ ((related (ex_po v) u2 u4 ∧ related (ex_mo v) u4 u8) ∧ (related (ex_po v) u8 u10 ∧ related (ex_mo v) u10 u2))" (by taut a s c))
				(e #"v = w22_graph → ∃ g ((raw_consistent g ∧ ¬ raw_ub g) ∧ ((related (ex_po g) u2 u4 ∧ related (ex_mo g) u4 u8) ∧ (related (ex_po g) u8 u10 ∧ related (ex_mo g) u10 u2)))" (by exi k v))
				(ax_mp w22_graph_is_set (!! eex v e))))
		(theorem F pub iriw_exists ((bound g set))
			#"∃ g ((raw_consistent g ∧ ¬ raw_ub g) ∧ (((related (ex_po g) u8 u10 ∧ related (ex_rf g) u2 u8) ∧ related (ex_rf g) u1 u10) ∧ ((related (ex_po g) u20 u40 ∧ related (ex_rf g) u4 u20) ∧ related (ex_rf g) mz u40)))"
			(proof
				(a #"raw_consistent iriw_graph ∧ ¬ raw_ub iriw_graph" iriw_allowed)
				(s #"((related (ex_po iriw_graph) u8 u10 ∧ related (ex_rf iriw_graph) u2 u8) ∧ related (ex_rf iriw_graph) u1 u10) ∧ ((related (ex_po iriw_graph) u20 u40 ∧ related (ex_rf iriw_graph) u4 u20) ∧ related (ex_rf iriw_graph) mz u40)" iriw_shape)
				(c #"v = iriw_graph → ((raw_consistent v ∧ ¬ raw_ub v) ∧ (((related (ex_po v) u8 u10 ∧ related (ex_rf v) u2 u8) ∧ related (ex_rf v) u1 u10) ∧ ((related (ex_po v) u20 u40 ∧ related (ex_rf v) u4 u20) ∧ related (ex_rf v) mz u40)) ↔ (raw_consistent iriw_graph ∧ ¬ raw_ub iriw_graph) ∧ (((related (ex_po iriw_graph) u8 u10 ∧ related (ex_rf iriw_graph) u2 u8) ∧ related (ex_rf iriw_graph) u1 u10) ∧ ((related (ex_po iriw_graph) u20 u40 ∧ related (ex_rf iriw_graph) u4 u20) ∧ related (ex_rf iriw_graph) mz u40)))" (by congr))
				(k #"v = iriw_graph → (raw_consistent v ∧ ¬ raw_ub v) ∧ (((related (ex_po v) u8 u10 ∧ related (ex_rf v) u2 u8) ∧ related (ex_rf v) u1 u10) ∧ ((related (ex_po v) u20 u40 ∧ related (ex_rf v) u4 u20) ∧ related (ex_rf v) mz u40))" (by taut a s c))
				(e #"v = iriw_graph → ∃ g ((raw_consistent g ∧ ¬ raw_ub g) ∧ (((related (ex_po g) u8 u10 ∧ related (ex_rf g) u2 u8) ∧ related (ex_rf g) u1 u10) ∧ ((related (ex_po g) u20 u40 ∧ related (ex_rf g) u4 u20) ∧ related (ex_rf g) mz u40)))" (by exi k v))
				(ax_mp iriw_graph_is_set (!! eex v e))))
		# The tests of `litmus-graph`. (what g) is what is said of the graph g; `whole` proves it of `graph`, a set by `set`
		(define (exists-proof graph set what whole)
			`(:steps
				(pp ,(what graph) ,whole)
				(cc ,(string-append "v = " graph " → (" (what "v") " ↔ " (what graph) ")") (by congr))
				(kk ,(string-append "v = " graph " → " (what "v")) (by taut pp cc))
				(ee ,(string-append "v = " graph " → ∃ g (" (what "g") ")") (by exi kk v))
				(ax_mp ,set (!! eex v ee))))
		(define (allowed g) (string-append "(raw_consistent " g " ∧ ¬ raw_ub " g ")"))
		(define (mp-sync-shape g)
			(string-append "((related (ex_po " g ") u2 u4 ∧ related (ex_rf " g ") u4 u8) ∧ (related (ex_po " g ") u8 u10 ∧ related (ex_rf " g ") u2 u10))"))
		(define (threads g) (string-append "(ex_tid " g " u2 = u1 ∧ ex_tid " g " u10 = u2)"))
		(define (mp-sync g)
			(string-append (allowed g) " ∧ ((" (mp-sync-shape g) " ∧ ((ex_ord " g " u2 = ord_na ∧ ex_ord " g " u4 = ord_rel) ∧ (ex_ord " g
				" u8 = ord_acq ∧ ex_ord " g " u10 = ord_na))) ∧ " (threads g) ")"))
		(theorem F pub mp_sync_exists ((bound g set)) (string-append "∃ g (" (mp-sync "g") ")")
			(exists-proof "mp_sync_graph" 'mp_sync_graph_is_set mp-sync
				'(iani mp_sync_allowed (iani (iani mp_sync_shape mp_sync_orders) mp_sync_threads))))
		(define (race g)
			(string-append "raw_ub " g " ∧ ((" (mp-sync-shape g) " ∧ ((ex_ord " g " u2 = ord_na ∧ ex_ord " g " u4 = ord_rlx) ∧ (ex_ord " g
				" u8 = ord_rlx ∧ ex_ord " g " u10 = ord_na))) ∧ (" (threads g) " ∧ (¬ related (imm_hb " g ") u2 u10 ∧ ¬ related (imm_hb " g
				") u10 u2)))"))
		(theorem F pub race_exists ((bound g set)) (string-append "∃ g (" (race "g") ")")
			(exists-proof "race_graph" 'race_graph_is_set race
				'(iani race_ub (iani (iani race_shape race_orders) (iani race_threads race_unordered)))))
		(define (cas-ok g)
			(string-append (allowed g) " ∧ ((related (ex_rmw " g ") u2 u4 ∧ related (ex_rf " g ") mz u2) ∧ (related (ex_po " g ") u4 u8 ∧ related (ex_rf "
				g ") u4 u8))"))
		(theorem F pub cas_ok_exists ((bound g set)) (string-append "∃ g (" (cas-ok "g") ")")
			(exists-proof "cas_ok_graph" 'cas_ok_graph_is_set cas-ok '(iani cas_ok_allowed cas_ok_shape)))
		(define (cas-fail g)
			(string-append (allowed g) " ∧ ((related (ex_rf " g ") u2 u4 ∧ ex_rmw " g " = empty_class) ∧ ex_excl " g " u4 = excl_yes)"))
		(theorem F pub cas_fail_exists ((bound g set)) (string-append "∃ g (" (cas-fail "g") ")")
			(exists-proof "cas_fail_graph" 'cas_fail_graph_is_set cas-fail '(iani cas_fail_allowed (iani cas_fail_shape cas_fail_exclusive))))
		(define (sb-fence-one g)
			(string-append (allowed g) " ∧ ((((related (ex_po " g ") u2 u4 ∧ related (ex_po " g ") u4 u8) ∧ related (ex_po " g ") u10 u20) ∧ ((related (ex_rf "
				g ") u1 u8 ∧ related (ex_mo " g ") u1 u10) ∧ (related (ex_rf " g ") mz u20 ∧ related (ex_mo " g ") mz u2))) ∧ (ex_kind " g
				" u4 = kind_fence ∧ ex_ord " g " u4 = ord_sc))"))
		(theorem F pub sb_fence_one_exists ((bound g set)) (string-append "∃ g (" (sb-fence-one "g") ")")
			(exists-proof "sb_fence_one_graph" 'sb_fence_one_graph_is_set sb-fence-one
				'(iani sb_fence_one_allowed (iani sb_fence_one_shape sb_fence_one_fence))))
		(define (lb-dep-one g)
			(string-append (allowed g) " ∧ (((related (imm_data " g ") u2 u4 ∧ related (ex_rf " g ") u10 u2) ∧ (related (ex_po " g ") u8 u10 ∧ related (ex_rf "
				g ") u4 u8)) ∧ (imm_data " g " = adjoin_class empty_class (pair u2 u4) ∧ ((imm_addr " g " = empty_class ∧ imm_ctrl " g " = empty_class) ∧ imm_casdep " g " = empty_class)))"))
		(theorem F pub lb_dep_one_exists ((bound g set)) (string-append "∃ g (" (lb-dep-one "g") ")")
			(exists-proof "lb_dep_one_graph" 'lb_dep_one_graph_is_set lb-dep-one '(iani lb_dep_one_allowed (iani lb_dep_one_shape lb_dep_one_deps))))
		(define (update-ok g)
			(string-append (allowed g) " ∧ (related (ex_rmw " g ") u2 u4 ∧ (related (ex_rf " g ") mz u2 ∧ related (ex_mo " g ") mz u4))"))
		(theorem F pub update_ok_exists ((bound g set)) (string-append "∃ g (" (update-ok "g") ")")
			(exists-proof "update_ok_graph" 'update_ok_graph_is_set update-ok '(iani update_ok_allowed update_ok_shape)))
		(define (update-fail g)
			(string-append (allowed g) " ∧ ((related (ex_rf " g ") mz u2 ∧ ex_rmw " g " = empty_class) ∧ ex_excl " g " u2 = excl_yes)"))
		(theorem F pub update_fail_exists ((bound g set)) (string-append "∃ g (" (update-fail "g") ")")
			(exists-proof "update_fail_graph" 'update_fail_graph_is_set update-fail
				'(iani update_fail_allowed (iani update_fail_shape update_fail_exclusive))))
		# the parts of what is said of a graph g: a pair of the relation `r`, the label `f` of an event, and 2 parts together
		(define (related r g a b) (string-append "related (" r " " g ") " a " " b))
		(define (label f g a v) (string-append f " " g " " a " = " v))
		(define (both a b) (string-append "(" a " ∧ " b ")"))
		(define (fence g a o) (both (label "ex_kind" g a "kind_fence") (label "ex_ord" g a o)))
		(define (two-threads g a b) (both (label "ex_tid" g a "u1") (label "ex_tid" g b "u2")))
		(define (one-dependency g of others)
			(both (string-append of " " g " = adjoin_class empty_class (pair u2 u4)")
				(both (both (string-append (car others) " " g " = empty_class") (string-append (cadr others) " " g " = empty_class"))
					(string-append "imm_casdep " g " = empty_class"))))
		(define (sb-fences g)
			(string-append (allowed g) " ∧ "
				(both
					(both
						(both (both (related "ex_po" g "u2" "u4") (related "ex_po" g "u4" "u8"))
							(both (related "ex_po" g "u10" "u20") (related "ex_po" g "u20" "u40")))
						(both (both (related "ex_rf" g "u1" "u8") (related "ex_mo" g "u1" "u10")) (related "ex_rf" g "u2" "u40")))
					(both (fence g "u4" "ord_sc") (fence g "u20" "ord_sc")))))
		(theorem F pub sb_fences_exists ((bound g set)) (string-append "∃ g (" (sb-fences "g") ")")
			(exists-proof "sb_fences_graph" 'sb_fences_graph_is_set sb-fences '(iani sb_fences_allowed (iani sb_fences_shape sb_fences_fences))))
		# load buffering where the write 4 depends on the read 2 by `of`, and by neither of `others`
		(define (lb-one of others)
			(λ (g)
				(string-append (allowed g) " ∧ "
					(both
						(both (both (related of g "u2" "u4") (related "ex_rf" g "u10" "u2")) (both (related "ex_po" g "u8" "u10") (related "ex_rf" g "u4" "u8")))
						(one-dependency g of others)))))
		(theorem F pub lb_addr_one_exists ((bound g set)) (string-append "∃ g (" ((lb-one "imm_addr" '("imm_data" "imm_ctrl")) "g") ")")
			(exists-proof "lb_addr_one_graph" 'lb_addr_one_graph_is_set (lb-one "imm_addr" '("imm_data" "imm_ctrl"))
				'(iani lb_addr_one_allowed (iani lb_addr_one_shape lb_addr_one_deps))))
		(theorem F pub lb_ctrl_one_exists ((bound g set)) (string-append "∃ g (" ((lb-one "imm_ctrl" '("imm_data" "imm_addr")) "g") ")")
			(exists-proof "lb_ctrl_one_graph" 'lb_ctrl_one_graph_is_set (lb-one "imm_ctrl" '("imm_data" "imm_addr"))
				'(iani lb_ctrl_one_allowed (iani lb_ctrl_one_shape lb_ctrl_one_deps))))
		# the orders of 4 events, 2 and 2
		(define (orders g a b c d)
			(both (both (label "ex_ord" g (car a) (cadr a)) (label "ex_ord" g (car b) (cadr b)))
				(both (label "ex_ord" g (car c) (cadr c)) (label "ex_ord" g (car d) (cadr d)))))
		(define (mp-fence g)
			(string-append (allowed g) " ∧ "
				(both
					(both
						(both (both (both (related "ex_po" g "u2" "u4") (related "ex_po" g "u4" "u8")) (related "ex_rf" g "u8" "u10"))
							(both (both (related "ex_po" g "u10" "u20") (related "ex_po" g "u20" "u40")) (related "ex_rf" g "u2" "u40")))
						(both (orders g '("u2" "ord_na") '("u8" "ord_rlx") '("u10" "ord_rlx") '("u40" "ord_na"))
							(both (fence g "u4" "ord_rel") (fence g "u20" "ord_acq"))))
					(two-threads g "u2" "u40"))))
		(theorem F pub mp_fence_exists ((bound g set)) (string-append "∃ g (" (mp-fence "g") ")")
			(exists-proof "mp_fence_graph" 'mp_fence_graph_is_set mp-fence
				'(iani mp_fence_allowed (iani (iani mp_fence_shape (iani mp_fence_orders mp_fence_fences)) mp_fence_threads))))
		(define (mp-update g)
			(string-append (allowed g) " ∧ "
				(both
					(both
						(both
							(both (both (related "ex_po" g "u2" "u4") (related "ex_rmw" g "u4" "u8"))
								(both (related "ex_rf" g "u1" "u4") (related "ex_rf" g "u8" "u10")))
							(both (related "ex_po" g "u10" "u20") (related "ex_rf" g "u2" "u20")))
						(orders g '("u2" "ord_na") '("u8" "ord_rel") '("u10" "ord_acq") '("u20" "ord_na")))
					(two-threads g "u2" "u20"))))
		(theorem F pub mp_update_exists ((bound g set)) (string-append "∃ g (" (mp-update "g") ")")
			(exists-proof "mp_update_graph" 'mp_update_graph_is_set mp-update
				'(iani mp_update_allowed (iani (iani mp_update_shape mp_update_orders) mp_update_threads))))
		(define (mp-chain g)
			(string-append (allowed g) " ∧ "
				(both
					(both
						(both
							(both (both (related "ex_po" g "u2" "u4") (related "ex_rf" g "u4" "u8"))
								(both (related "ex_rmw" g "u8" "u10") (related "ex_rf" g "u10" "u20")))
							(both (related "ex_po" g "u20" "u40") (related "ex_rf" g "u2" "u40")))
						(both (both (label "ex_ord" g "u2" "ord_na") (label "ex_ord" g "u4" "ord_rel"))
							(orders g '("u8" "ord_rlx") '("u10" "ord_rlx") '("u20" "ord_acq") '("u40" "ord_na"))))
					(both (two-threads g "u2" "u8") (label "ex_tid" g "u40" "u4")))))
		(theorem F pub mp_chain_exists ((bound g set)) (string-append "∃ g (" (mp-chain "g") ")")
			(exists-proof "mp_chain_graph" 'mp_chain_graph_is_set mp-chain
				'(iani mp_chain_allowed (iani (iani mp_chain_shape mp_chain_orders) mp_chain_threads))))
		(define (wrc g)
			(string-append (allowed g) " ∧ "
				(both
					(both
						(both (both (related "ex_rf" g "u2" "u4") (both (related "imm_data" g "u4" "u8") (related "ex_rf" g "u8" "u10")))
							(both (related "ex_po" g "u10" "u20") (both (related "ex_rf" g "mz" "u20") (related "ex_mo" g "mz" "u2"))))
						(both (string-append "imm_data " g " = adjoin_class empty_class (pair u4 u8)")
							(both (both (string-append "imm_addr " g " = empty_class") (string-append "imm_ctrl " g " = empty_class"))
								(string-append "imm_casdep " g " = empty_class"))))
					(both (two-threads g "u2" "u4") (label "ex_tid" g "u10" "u4")))))
		(theorem F pub wrc_exists ((bound g set)) (string-append "∃ g (" (wrc "g") ")")
			(exists-proof "wrc_graph" 'wrc_graph_is_set wrc '(iani wrc_allowed (iani (iani wrc_shape wrc_deps) wrc_threads))))
		(define (publish-ok g)
			(string-append (allowed g) " ∧ "
				(both
					(both (both (related "ex_po" g "u2" "u4") (related "ex_rf" g "u4" "u8"))
						(both (related "imm_addr" g "u8" "u10") (related "ex_rf" g "u2" "u10")))
					(orders g '("u2" "ord_rlx") '("u4" "ord_rel") '("u8" "ord_rlx") '("u10" "ord_rlx")))))
		(theorem F pub publish_ok_exists ((bound g set)) (string-append "∃ g (" (publish-ok "g") ")")
			(exists-proof "publish_ok_graph" 'publish_ok_graph_is_set publish-ok '(iani publish_ok_allowed (iani publish_ok_shape publish_ok_orders))))
		(define (acqrel-fence g)
			(string-append (allowed g) " ∧ "
				(both
					(both
						(both (both (both (related "ex_po" g "u2" "u4") (related "ex_po" g "u4" "u8")) (related "ex_rf" g "u8" "u10"))
							(both (related "ex_po" g "u10" "u20") (related "ex_rf" g "u2" "u20")))
						(both (fence g "u4" "ord_acqrel") (orders g '("u2" "ord_na") '("u8" "ord_rlx") '("u10" "ord_acq") '("u20" "ord_na"))))
					(two-threads g "u2" "u20"))))
		(theorem F pub acqrel_fence_exists ((bound g set)) (string-append "∃ g (" (acqrel-fence "g") ")")
			(exists-proof "acqrel_fence_graph" 'acqrel_fence_graph_is_set acqrel-fence
				'(iani acqrel_fence_allowed (iani (iani acqrel_fence_shape (iani acqrel_fence_fence acqrel_fence_orders)) acqrel_fence_threads))))
		(define (acq-then-rel g)
			(string-append (allowed g) " ∧ "
				(both
					(both
						(both (both (related "ex_rf" g "u8" "u2") (related "ex_po" g "u2" "u4")) (both (related "ex_rf" g "u4" "u10") (related "ex_po" g "u8" "u10")))
						(orders g '("u2" "ord_acq") '("u4" "ord_rel") '("u8" "ord_rel") '("u10" "ord_acq")))
					(two-threads g "u2" "u8"))))
		(theorem F pub acq_then_rel_exists ((bound g set)) (string-append "∃ g (" (acq-then-rel "g") ")")
			(exists-proof "acq_then_rel_graph" 'acq_then_rel_graph_is_set acq-then-rel
				'(iani acq_then_rel_allowed (iani (iani acq_then_rel_shape acq_then_rel_orders) acq_then_rel_threads))))
		(define (mp-fence-acqrel g)
			(string-append (allowed g) " ∧ "
				(both
					(both
						(both (both (both (related "ex_po" g "u2" "u4") (related "ex_po" g "u4" "u8")) (related "ex_rf" g "u8" "u10"))
							(both (both (related "ex_po" g "u10" "u20") (related "ex_po" g "u20" "u40")) (related "ex_rf" g "u2" "u40")))
						(both (orders g '("u2" "ord_na") '("u8" "ord_rlx") '("u10" "ord_rlx") '("u40" "ord_na"))
							(both (fence g "u4" "ord_rel") (fence g "u20" "ord_acqrel"))))
					(two-threads g "u2" "u40"))))
		(theorem F pub mp_fence_acqrel_exists ((bound g set)) (string-append "∃ g (" (mp-fence-acqrel "g") ")")
			(exists-proof "mp_fence_acqrel_graph" 'mp_fence_acqrel_graph_is_set mp-fence-acqrel
				'(iani mp_fence_acqrel_allowed (iani (iani mp_fence_acqrel_shape (iani mp_fence_acqrel_orders mp_fence_acqrel_fences)) mp_fence_acqrel_threads))))
		(define (fresh g)
			(string-append (allowed g) " ∧ "
				(both
					(both (string-append "¬ raw_reuse " g " fresh_overlap") (string-append "raw_overlap fresh_overlap (ex_loc " g " u4) (ex_loc " g " u40)"))
					(both
						(both (both (related "ex_po" g "u4" "u8") (related "ex_po" g "u8" "u10"))
							(both (related "ex_rf" g "u10" "u20") (both (related "imm_addr" g "u20" "u40") (related "ex_rf" g "u8" "u40"))))
						(both
							(both (both (both (label "ex_ord" g "u4" "ord_rlx") (label "ex_ord" g "u8" "ord_rlx")) (label "ex_ord" g "u10" "ord_rel"))
								(both (label "ex_ord" g "u20" "ord_rlx") (label "ex_ord" g "u40" "ord_rlx")))
							(both (both (label "ex_tid" g "u4" "u1") (label "ex_tid" g "u40" "u2"))
								(both (string-append "¬ " (related "imm_hb" g "u4" "u40")) (string-append "¬ " (related "imm_hb" g "u40" "u4")))))))))
		(theorem F pub fresh_exists ((bound g set)) (string-append "∃ g (" (fresh "g") ")")
			(exists-proof "fresh_graph" 'fresh_graph_is_set fresh
				'(iani fresh_allowed (iani (iani fresh_no_reuse fresh_overlaps) (iani fresh_shape (iani fresh_orders (iani fresh_threads fresh_unordered)))))))))
