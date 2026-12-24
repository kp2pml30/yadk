(define-library (model yair link ends)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair link link) F) model/yair/link/link:))
	(export F)
	(begin
		(define F (unit "model/yair/link/ends"))
		(import-unit F model/yair/link/link:F)
		(def F yl_endless ((R class) (x set) (dummy z y w set)) wff
			#"E. z (x es. z /\ A. y (y es. z -> E. w (w es. z /\ iterEdge y w R)))")
		(def F yl_held ((S H class) (dummy x y t l set)) class
			#"relationClass x y (iterEdge x y (run_step S) /\ E. t E. l (y = pr t l /\ l ec. H))")
		(def F yl_halts ((I S H class) (dummy a x y s l set)) wff
			#"A. a A. x (a ec. I /\ x = pr a mz -> ~ yl_endless (yl_held S H) x /\ A. y A. s A. l (io_chain x (yl_held S H) y /\ y = pr s l -> ~ run_ub S s))")
		(def F yl_upto ((h set) (dummy l set)) class
			#"{l | io_chain l io_adds h}")
		(def F yl_returns ((P T P2 N Q R K H class) (dummy b c h m g j e u l s x set)) wff
			#"A. b A. c A. h A. m A. g A. j A. e A. u A. l A. s A. x ( (((pr b (pr (yb_types g) c) e. N /\ (yl_fun g /\ yo_enters P2 b g j)) /\ (pr c (pr (yl_at h m g) e) e. Q /\ yl_ready P R c (pr h m) g)) /\ pr u l e. K) /\ (s = yo_state h m g j /\ x = pr s l) -> ~ yl_endless (yl_off (yl_held T H) (yl_answers P R K c h m g (pr e u))) x)")))
