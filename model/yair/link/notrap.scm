(define-library (model yair link notrap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair link link) F) model/yair/link/link:))
	(export F)
	(begin
		(define F (unit "model/yair/link/notrap"))
		(import-unit F model/yair/link/link:F)
		(def F yl_quiet ((T Z F Y class) (dummy x y s l e r set)) wff
			#"A. x A. y A. s A. l A. e A. r ( ((x = Y /\ io_chain x (yl_off (run_step T) Z) y) /\ (y = pr s l /\ ~ y ec. Z)) /\ pr s (pr e r) e. T -> ~ e ec. F)")
		(def F yl_noTrap ((P T P2 N Q R K W F class) (dummy b c h m g j e u l s set)) wff
			#"A. b A. c A. h A. m A. g A. j A. e A. u A. l A. s ( (((pr b (pr (yb_types g) c) e. N /\ (yl_fun g /\ yo_enters P2 b g j)) /\ (pr c (pr (yl_at h m g) e) e. Q /\ yl_ready P R c (pr h m) g)) /\ pr u l e. K) /\ (s = yo_state h m g j /\ e ec. W) -> yl_quiet T (yl_answers P R K c h m g (pr e u)) F (pr s l))")
		(def F yl_clean ((T F class) (dummy h e set)) wff
			#"A. h A. e (h ec. T /\ io_has h e -> ~ e ec. F)")
		(def F yl_harmless ((C F class) (dummy f e set)) wff
			#"A. f A. e (pr f e e. C -> ~ e ec. F)")))
