(define-library (frontend lisp source wasip1)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source linux) F) frontend/lisp/source/linux:)
		(prefix (only (model wasm wasm32 file) F) model/wasm/wasm32/file:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/wasip1"))
		(import-unit F frontend/lisp/source/linux:F)
		(import-unit F model/wasm/wasm32/file:F)
		(def F lw_fails ((F S T G H class) (dummy b n r e set)) wff
			(flat #"E. b E. n (lk_next S T b n /\ (H = pr (linux_amd64_writeEvent F b mz) G \/ E. e (wp1_errno e /\ (H = pr (w32_refusedEvent u1 F e) G \/
				E. r (linux_amd64_count n r /\ H = pr (w32_failedEvent (linux_amd64_writeEvent F b r) e) G)))))"))
		(def F lw_tells ((S G H class) (dummy t g set)) wff
			#"E. t E. g (lk_writes u2 S t G g /\ (t = S /\ H = g \/ lw_fails u2 S t g H))")
		(def F lw_readFails((F G H class) (dummy n r d e set)) wff
			(flat #"E. e (wp1_errno e /\ (H = pr (w32_refusedEvent mz F e) G \/ E. n E. r E. d (
				(paLT mz n /\ (linux_amd64_count n r /\ bytes_seq d r)) /\ H = pr (w32_failedEvent (linux_amd64_readEvent F n r d) e) G)))"))
		(def F lw_moves ((F S T N G H class) (dummy b m set)) wff
			#"E. b E. m ((lk_next S T b m /\ io_moved m N) /\ H = pr (linux_amd64_writeEvent F b N) G)")
		(def F lw_asked ((N X V G H class) (dummy f g p s n m r set)) wff
			(flat #"E. f E. g (lk_fd g f /\ (
				E. p E. s ((N = ln_put /\ X = lp_part g p s) /\ (
					E. n (V = lp_ok (lp_nat n) /\ lw_moves f s (seq_take s p) n G H) \/ lp_failed V /\ lw_fails f s (seq_take s p) G H)) \/
				E. m ((N = ln_get /\ X = lp_two g (lp_nat m)) /\ (lp_failed V /\ lw_readFails f G H \/
					E. s E. n E. r (((paLT mz n /\ ~ paLT m n) /\ (linux_amd64_count n r /\ bytes_seq s r)) /\
						(V = lp_ok (lp_bytes s) /\ H = pr (linux_amd64_readEvent f n r s) G))))))"))
		(def F lw_event ((E G H class) (dummy n m s t g r x v set)) wff
			(flat #"E = lm_ok /\ H = pr (linux_amd64_exitEvent mz) G \/
				E. m E. g ((E = lm_err m /\ lw_tells (lk_said m) G g) /\ H = pr (linux_amd64_exitEvent u1) g) \/
				E. n E. m E. g ((E = lm_gaveUp /\ (bytes_seq m n /\ lw_tells m G g)) /\ H = pr (linux_amd64_exitEvent u2) g) \/
				E. s E. t E. g ((E = lm_out s t /\ lk_writes u1 s t G g) /\ (t = s /\ H = g \/ ~ t = s /\ lw_fails u1 s t g H)) \/
				E. s E. n E. r ((E = lm_in s /\ H = pr (linux_amd64_readEvent mz n r s) G) /\
					(io_moved n r /\ bytes_seq s r \/ paLT mz n /\ (r = mz /\ s = mz))) \/
				E = lm_inFailed /\ lw_readFails mz G H \/
				E. n E. x E. v (E = lm_asked n x v /\ (lw_asked n x v G H \/ (lk_silent n x /\ lp_failed v) /\ H = G)) \/
				E. n (E = lm_exit n /\ H = pr (linux_amd64_exitEvent n) G)"))
		(def F lw_step ((dummy x y h g e k set)) class
			#"relationClass x y (E. h E. g E. e E. k ((x = pr h g /\ y = pr (pr e h) k) /\ lw_event e g k))")
		(def F lm_wasip1 ((H class) (dummy x y h g k set)) class
			#"{g | E. x E. y E. h E. k (((x = pr mz mz /\ y = pr h k) /\ (h ec. H /\ io_chain x lw_step y)) /\ io_chain g io_adds k)}")
		(def F lm_wasmCorrect ((K class) (dummy i o p set)) wff
			#"A. i A. o (pr i o e. K -> E. p (lm_text i p /\ refines (wasm_traces o) (lm_wasip1 (lm_limited lp_table lp_operations p))))")))
