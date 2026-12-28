(define-library (frontend lisp source linux)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source text) F) frontend/lisp/source/text:)
		(prefix (only (model linux io-history) F) model/linux/io-history:)
		(prefix (only (model linux regs) F) model/linux/regs:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/linux"))
		(import-unit F frontend/lisp/source/text:F)
		(import-unit F model/linux/io-history:F)
		(import-unit F model/linux/regs:F)
		(def F lk_next ((S T B N class)) wff #"paLT mz N /\ (bytes_seq B N /\ io_starts S (io_cat T B))")
		(def F lk_write ((F S class) (dummy x y t b n r g set)) class
			#"relationClass x y (E. t E. b E. n E. r E. g ((lk_next S t b n /\ io_moved n r) /\ (x = pr t g /\ y = pr (io_cat t (seq_take b r)) (pr (linux_amd64_writeEvent F b r) g))))")
		(def F lk_writes ((F S T G H class) (dummy x y set)) wff #"E. x E. y ((x = pr mz G /\ y = pr T H) /\ io_chain x (lk_write F S) y)")
		(def F lk_fails ((F S T G H class) (dummy b n r set)) wff
			#"E. b E. n E. r ((lk_next S T b n /\ (r = mz \/ linux_amd64_error r)) /\ H = pr (linux_amd64_writeEvent F b r) G)")
		(def F lk_tells ((S G H class) (dummy t g set)) wff
			#"E. t E. g (lk_writes u2 S t G g /\ (t = S /\ H = g \/ lk_fails u2 S t g H))")
		(def F lk_fd ((V F class)) wff #"V = lp_nat F /\ paLT F (Tb1 u1) \/ V = lp_file F")
		(def F lk_flags ((M F class) (dummy k set)) wff
			(flat #"E. k (F = pAdd (pAdd u80000 u100) k /\ (((M = mz /\ k = mz \/ M = u1 /\ k = pAdd u200 (pAdd u40 u1)) \/
				(M = u2 /\ k = pAdd u400 (pAdd u40 u1) \/ M = Tb1 u1 /\ k = pAdd u80 (pAdd u40 u1))) \/ (M = u4 /\ k = u10000 \/ M = Tb1 u2 /\ k = u2)))"))
		(def F lk_dir ((D F class)) wff #"(D = lp_nat mz /\ pNat F) /\ pAdd F (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1)))))) = word_mod64 \/ D = lp_file F")
		(def F lk_word ((Z W class) (dummy n set)) wff
			#"E. n (word_below u8000000000000000 n /\ (Z = lp_nat n /\ W = n \/ Z = lp_neg n /\ (pNat W /\ pAdd W (ms n) = word_mod64)))")
		(def F lk_asks ((N X C A R V class) (dummy f g m s t z set)) wff
			(flat #"E. m E. f E. g E. s E. t (((N = ln_open /\ X = lp_opens m g s) /\ (C = linux_amd64_openNr /\ (lk_dir g f /\ lk_flags m t))) /\
					(A = pr f (pr s (pr t (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))))))) /\ V = lp_file R)) \/
				E. m E. f E. g E. z E. t (((N = ln_seek /\ X = lp_place g m z) /\ (C = linux_amd64_seekNr /\ (lk_fd g f /\ lk_word z t))) /\
					(A = pr f (pr t m) /\ V = lp_nat R)) \/
				((N = ln_close /\ X = lm_one (lp_file A)) /\ (C = linux_amd64_closeNr /\ V = lm_nil))"))
		(def F lk_asked ((N X V B class) (dummy f g p s n m r c a v set)) wff
			(flat #"E. c E. a E. r E. v ((lk_asks N X c a r v /\ B = linux_amd64_askEvent c a r) /\
					(linux_amd64_error r /\ lp_failed V \/ ~ linux_amd64_error r /\ V = lp_ok v)) \/
				E. f E. g E. n E. r (lk_fd g f /\ (
					E. p E. s E. m (((N = ln_put /\ X = lp_part g p s) /\ ((paLT mz n /\ (bytes_seq s m /\ ~ paLT m (pAdd p n))) /\ B = linux_amd64_writeEvent f (bytes_slice s p n) r)) /\
						(io_moved n r /\ V = lp_ok (lp_nat r) \/ (r = mz \/ linux_amd64_error r) /\ lp_failed V)) \/
					E. s E. m (((N = ln_get /\ X = lp_two g (lp_nat m)) /\ ((paLT mz n /\ ~ paLT m n) /\ B = linux_amd64_readEvent f n r s)) /\
						((linux_amd64_count n r /\ bytes_seq s r) /\ V = lp_ok (lp_bytes s) \/ (linux_amd64_error r /\ s = mz) /\ lp_failed V))))"))
		(def F lk_silent ((N X class) (dummy f p s set)) wff #"~ (N = ln_put /\ E. f E. p E. s X = lp_part (lp_nat f) p s)")
		(def F lk_said ((M class)) class
			#"io_cat (io_cat (seq_cons sxt_e (seq_cons lt_r (seq_cons lt_r (seq_cons sxt_o (seq_cons lt_r (seq_cons lr_colon (bytes_one sxt_space))))))) M) (bytes_one sxt_lf)")
		(def F lk_event ((E G H class) (dummy n m s t g r x v c set)) wff
			(flat #"E = lm_ok /\ H = pr (linux_amd64_exitEvent mz) G \/
				E. m E. g ((E = lm_err m /\ lk_tells (lk_said m) G g) /\ H = pr (linux_amd64_exitEvent u1) g) \/
				E. n E. m E. g ((E = lm_gaveUp /\ (bytes_seq m n /\ lk_tells m G g)) /\ H = pr (linux_amd64_exitEvent u2) g) \/
				E. s E. t E. g ((E = lm_out s t /\ lk_writes u1 s t G g) /\ (t = s /\ H = g \/ ~ t = s /\ lk_fails u1 s t g H)) \/
				E. s E. n E. r ((E = lm_in s /\ H = pr (linux_amd64_readEvent mz n r s) G) /\
					(io_moved n r /\ bytes_seq s r \/ paLT mz n /\ (r = mz /\ s = mz))) \/
				E. n E. r ((E = lm_inFailed /\ H = pr (linux_amd64_readEvent mz n r mz) G) /\ (paLT mz n /\ linux_amd64_error r)) \/
				E. n E. x E. v (E = lm_asked n x v /\ (E. c (lk_asked n x v c /\ H = pr c G) \/ (lk_silent n x /\ lp_failed v) /\ H = G)) \/
				E. n (E = lm_exit n /\ H = pr (linux_amd64_exitEvent n) G)"))
		(def F lk_step ((dummy x y h g e k set)) class
			#"relationClass x y (E. h E. g E. e E. k ((x = pr h g /\ y = pr (pr e h) k) /\ lk_event e g k))")
		(def F lm_linux ((H class) (dummy x y h g k set)) class
			#"{g | E. x E. y E. h E. k (((x = pr mz mz /\ y = pr h k) /\ (h ec. H /\ io_chain x lk_step y)) /\ io_chain g io_adds k)}")
		(def F lm_correct ((K class) (dummy i o p set)) wff
			#"A. i A. o (pr i o e. K -> E. p (lm_text i p /\ refines (elf_regTraces o) (lm_linux (lm_limited lp_table lp_operations p))))")
		(def F lm_total ((K F class) (dummy i o p set)) wff #"A. i (i ec. F /\ E. p lm_text i p -> E. o pr i o e. K)")))
