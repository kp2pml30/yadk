(define-library (frontend lisp source linux)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source primitives) flat)
		(prefix (only (frontend lisp source text) F)frontend/lisp/source/text:)
		(prefix (only (model linux io-history) F) model/linux/io-history:)
		(prefix (only (model linux elf) F) model/linux/elf:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/linux"))
		(import-unit F frontend/lisp/source/text:F)
		(import-unit F model/linux/io-history:F)
		(import-unit F model/linux/elf:F)
		(def F lk_next ((S T B N class)) wff #"paLT mz N /\ (bytes_seq B N /\ io_starts S (io_cat T B))")
		(def F lk_write ((F S class) (dummy x y t b n r g set)) class
			#"relationClass x y (E. t E. b E. n E. r E. g ((lk_next S t b n /\ io_moved n r) /\ (x = pr t g /\ y = pr (io_cat t (seq_take b r)) (pr (linux_amd64_writeEvent F b r) g))))")
		(def F lk_writes ((F S T G H class) (dummy x y set)) wff #"E. x E. y ((x = pr mz G /\ y = pr T H) /\ io_chain x (lk_write F S) y)")
		(def F lk_fails ((F S T G H class) (dummy b n r set)) wff
			#"E. b E. n E. r ((lk_next S T b n /\ (r = mz \/ linux_amd64_error r)) /\ H = pr (linux_amd64_writeEvent F b r) G)")
		(def F lk_tells ((S G H class) (dummy t g set)) wff
			#"E. t E. g (lk_writes u2 S t G g /\ (t = S /\ H = g \/ lk_fails u2 S t g H))")
		(def F lk_said ((M class)) class
			#"io_cat (io_cat (seq_cons sxt_e (seq_cons lt_r (seq_cons lt_r (seq_cons sxt_o (seq_cons lt_r (seq_cons lr_colon (bytes_one sxt_space))))))) M) (bytes_one sxt_lf)")
		(def F lk_event ((E G H class) (dummy n m s t g r set)) wff
			(flat #"E = lm_ok /\ H = pr (linux_amd64_exitEvent mz) G \/
				E. m E. g ((E = lm_err m /\ lk_tells (lk_said m) G g) /\ H = pr (linux_amd64_exitEvent u1) g) \/
				E. n E. m E. g ((E = lm_gaveUp /\ (bytes_seq m n /\ lk_tells m G g)) /\ H = pr (linux_amd64_exitEvent u2) g) \/
				E. s E. t E. g ((E = lm_out s t /\ lk_writes u1 s t G g) /\ (t = s /\ H = g \/ ~ t = s /\ lk_fails u1 s t g H)) \/
				E. s E. n E. r ((E = lm_in s /\ H = pr (linux_amd64_readEvent mz n r s) G) /\
					(io_moved n r /\ bytes_seq s r \/ paLT mz n /\ (r = mz /\ s = mz))) \/
				E. n E. r ((E = lm_inFailed /\ H = pr (linux_amd64_readEvent mz n r mz) G) /\ (paLT mz n /\ linux_amd64_error r))"))
		(def F lk_step ((dummy x y h g e k set)) class
			#"relationClass x y (E. h E. g E. e E. k ((x = pr h g /\ y = pr (pr e h) k) /\ lk_event e g k))")
		(def F lm_linux ((H class) (dummy x y h g k set)) class
			#"{g | E. x E. y E. h E. k (((x = pr mz mz /\ y = pr h k) /\ (h ec. H /\ io_chain x lk_step y)) /\ io_chain g io_adds k)}")
		(def F lm_world ((dummy a set)) class #"{a | a = lp_sys}")
		(def F lm_correct ((K class) (dummy i o p q set)) wff
			#"A. i A. o (pr i o e. K -> E. p ((lm_text i p /\ A. q (lm_text i q -> q = p)) /\ refines (elf_traces o) (lm_linux (lm_limited lp_table lm_world p))))")
		(def F lm_total ((K F class) (dummy i o p set)) wff #"A. i (i ec. F /\ E. p lm_text i p -> E. o pr i o e. K)")
		(def F lk_refused ((N S T class) (dummy p r k q j l set)) wff
			(flat #"E. p E. r E. k E. q E. j E. l ((S = elf_state p r k /\ T = elf_state q j l) /\
				((x_trap (elf_image k N) p q /\ x_reg r x_rax = Tb1 u4) /\ linux_amd64_error (x_reg j x_rax)))"))
		(def F lk_granted ((N class) (dummy s y e t set)) class
			(flat #"relationClass s y (E. e E. t (pr s (pr e t) e. elf_step N /\
				(~ lk_refused N s t /\ y = pr e t \/ lk_refused N s t /\ y = pr mz mz)))"))
		(def F lm_frugal ((K class) (dummy i o p set)) wff
			(flat #"A. i A. o (pr i o e. K -> E. p (lm_text i p /\
				refines (traces (elf_start o) (lk_granted (x_len o))) (lm_linux (lm_traces lp_table lm_world p))))"))))
