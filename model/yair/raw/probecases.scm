(define-library (model yair raw probecases)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw probelet) F) model/yair/raw/probelet:)
		(prefix (only (model yair raw probeupdate) F) model/yair/raw/probeupdate:)
		(prefix (only (model yair raw probewrite) F) model/yair/raw/probewrite:)
		(prefix (only (model yair raw probedos) F) model/yair/raw/probedos:)
		(prefix (only (model yair raw probemap) F) model/yair/raw/probemap:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probecases"))
		(import-unit F model/yair/raw/probelet:F)
		(import-unit F model/yair/raw/probeupdate:F)
		(import-unit F model/yair/raw/probewrite:F)
		(import-unit F model/yair/raw/probedos:F)
		(import-unit F model/yair/raw/probemap:F)
		# Both steps use R for the mapping guards, not the initial memory M
		(theorem F yc_probe_lets ((P T L M R class) (g d c e t i x f l u s j set) (bound r set))
			#"yc_probe P T M t i u s j → ym_lets P L R g d c e t i x f l u → ∃ r (ym_lets P L R g d c e t i x f l r ∧ yc_alternate M t i s j r)"
			'(!! yc_probe_or r
				(!! yc_probe_or r
					(!! yc_probe_or r (!! yc_probe_let_step r) (!! yc_probe_update_step r))
					(!! yc_probe_or r (!! yc_probe_mmap_step r) (!! yc_probe_munmap_step r)))
				(!! yc_probe_or r (!! yc_probe_read_step r) (!! yc_probe_write_step r))))
		(theorem F yc_probe_dos ((P T M R class) (g d c e t i f l u s j set) (bound r set))
			#"yc_probe P T M t i u s j → ym_dos R g d c e t i f l u → ∃ r (ym_dos R g d c e t i f l r ∧ yc_alternate M t i s j r)"
			'(!! yc_probe_or r (!! yc_probe_or r (!! yc_probe_do_step r) (!! yc_probe_fence_step r)) (!! yc_probe_forget_step r)))
		(theorem F yc_probe_cases ((P T L M R class) (g d c e t i k u s j set) (bound r set))
			#"yc_probe P T M t i u s j → q_cases P L R g d c e t i k u → ∃ r (q_cases P L R g d c e t i k r ∧ yc_alternate M t i s j r)"
			(proof
				(lets #"yc_probe P T M t i u s j → ∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L R g d c e t i x f l u) → ∃ r ((∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L R g d c e t i x f l r)) ∧ yc_alternate M t i s j r)"
					(!! yc_probe_ex x r (!! yc_probe_ex f r (!! yc_probe_ex l r (!! yc_probe_and r (!! yc_probe_lets r))))))
				(dos #"yc_probe P T M t i u s j → ∃ f ∃ l (k = yb_do f l ∧ ym_dos R g d c e t i f l u) → ∃ r ((∃ f ∃ l (k = yb_do f l ∧ ym_dos R g d c e t i f l r)) ∧ yc_alternate M t i s j r)"
					(!! yc_probe_ex f r (!! yc_probe_ex l r (!! yc_probe_and r (!! yc_probe_dos r)))))
				(all #"yc_probe P T M t i u s j → ∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L R g d c e t i x f l u) ∨ ym_exit_step g d c e t i k u ∨ ∃ f ∃ l (k = yb_do f l ∧ ym_dos R g d c e t i f l u) ∨ yq_branch g d c e t i k u ∨ yq_jump P L g d c e t i k u → ∃ r ((∃ x ∃ f ∃ l (k = yb_let x f l ∧ ym_lets P L R g d c e t i x f l r) ∨ ym_exit_step g d c e t i k r ∨ ∃ f ∃ l (k = yb_do f l ∧ ym_dos R g d c e t i f l r) ∨ yq_branch g d c e t i k r ∨ yq_jump P L g d c e t i k r) ∧ yc_alternate M t i s j r)"
					(!! yc_probe_or r (!! yc_probe_or r (!! yc_probe_or r (!! yc_probe_or r lets (!! yc_probe_exit_step r)) dos) (!! yc_probe_branch r)) (!! yc_probe_jump r)))
				all))
	))
