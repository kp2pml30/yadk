(define-library (model concurrent tests concurrent)
	(import (owl toplevel)
		(core file)
		(prefix (only (model concurrent graph) F) model/concurrent/graph:)
		(prefix (only (model concurrent progress) F) model/concurrent/progress:)
		(prefix (only (model concurrent queue) F) model/concurrent/queue:))
	(export F)
	(begin
		(define F (unit "model/concurrent/tests/concurrent"))
		(import-unit F model/concurrent/graph:F)
		(import-unit F model/concurrent/progress:F)
		(import-unit F model/concurrent/queue:F)
		(theorem F pub first_deq_is_empty ((X R class)) #"is_set X ∧ is_set R → pair bytes_empty (pair (pair q_deq X) R) ∈ queue_spec → X = q_empty"
			(proof
				(d #"is_set X ∧ is_set R → (pair bytes_empty (pair (pair q_deq X) R) ∈ queue_spec ↔ X = q_empty ∧ R = bytes_empty)" queue_deq_empty)
				(by taut d)))
		(theorem F pub bounded_obstruction_free ((X class)) #"wait_free_bounded X → obstruction_free X"
			(proof
				(b #"wait_free_bounded X → wait_free X" wait_free_bounded_wait_free)
				(w #"wait_free X → obstruction_free X" wait_free_obstruction_free)
				(by taut b w)))
		(theorem F pub bounded_lock_free ((X class)) #"wait_free_bounded X → lock_free X"
			(proof
				(b #"wait_free_bounded X → wait_free X" wait_free_bounded_wait_free)
				(w #"wait_free X → lock_free X" wait_free_lock_free)
				(by taut b w)))
		(theorem F pub lock_free_finishes ((X class) (g t o set) (bound h set))
			#"co_runs X → lock_free X → g ∈ X ∧ co_pending g t o → ∃ h (((h ∈ X ∧ co_extends g h) ∧ co_solo g h t) ∧ co_done h o)"
			(proof
				(l #"co_runs X → lock_free X → obstruction_free X" lock_free_obstruction_free)
				(f #"co_runs X → obstruction_free X → g ∈ X ∧ co_pending g t o → ∃ h (((h ∈ X ∧ co_extends g h) ∧ co_solo g h t) ∧ co_done h o)"
					obstruction_free_finishes)
				(by taut l f)))
		(theorem F pub no_runs_lock_free () #"lock_free empty_class"
			(proof
				(e #"wait_free_bounded empty_class" wait_free_bounded_empty)
				(b #"wait_free_bounded empty_class → wait_free empty_class" wait_free_bounded_wait_free)
				(w #"wait_free empty_class → lock_free empty_class" wait_free_lock_free)
				(by taut e b w)))
		(theorem F pub no_events_linearizable ((H D I class)) #"co_linearizable empty_class H D I" 'co_linearizable_empty)))
