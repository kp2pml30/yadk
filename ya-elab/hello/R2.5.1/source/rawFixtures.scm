# Transpiled from R2.5.1/source/rawFixtures.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 source rawFixtures)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 source fixtures) F) R2.5.1/source/fixtures:))
	(export F)
	(begin
		(define F (unit "R2.5.1/source/rawFixtures.mm1"))
		(import-unit F R2.5.1/source/fixtures:F)
		(theorem F raw_atCong ((B class) (i b c set)) #"b =s c -> (bytes_at B i b <-> bytes_at B i c)"
			(fresh '(!! exeqd p @ aneq1d opCongB)))
		(theorem F raw_cell
			((bound i b set) (G (wff i b)) (s h m a q c set) (E class) (n set)
				(r #"G -> sys_request s h a n E") (at #"G -> bytes_at E i b") (mem #"G -> sys_mem s h m")
				(addr #"G -> pAdd a i = q") (other #"G -> sys_at m q c"))
			#"G -> c =s b"
			(fresh
				'(!! opsUse k (sylc (!! sys_requestAt i b k) r at) @ sylc sys_atValue
					(Lmpd (anwl addr) (sylc sys_memSameByte anr (anwl mem))) (Lsyl anl (anwl other)))))
		(theorem F raw_transfer
			((bound i b set) (G (wff i b)) (s h a n c m set) (B C class) (r #"G -> sys_request s h a n B")
				(at #"G -> bytes_at B i b") (w #"G -> bytes_at C i c") (mem #"G -> sys_mem s h m")
				(rd #"G -> sys_read m a i c"))
			#"G -> bytes_at C i b"
			(fresh
				'(!! opsUse q rd @ mpbid
					(Lsyl raw_atCong @ raw_cell (anwl r) (anwl at) (anwl mem) (Lsyl anll anr) anrr) (anwl w))))
		(theorem F raw_incl
			((bound i b set) (G (wff i b)) (s h a n set) (B C class) (r #"G -> sys_request s h a n B")
				(s2 #"G -> sys_request s h a n C") (at #"G -> bytes_at B i b"))
			#"G -> bytes_at C i b"
			(fresh
				'(!! opsUse c
					(sylc (!! bytes_total i c) (Lsyl sys_requestSeq s2)
						(Lsyl anl (sylc (!! bytes_bound i b) (Lsyl sys_requestSeq r) at))) @ !! opsUse m
					(sylc (!! sys_requestAt i c m) (anwl s2) anr) @ !! raw_transfer i b (anwl (anwl r))
					(anwl (anwl at)) anlr anrl anrr)))
		(theorem F pub raw_requestUnique ((s h a n set) (B C class))
			#"sys_request s h a n B -> sys_request s h a n C -> B = C"
			(fresh
				'(exp @ Lmpd
					(!! iald i @ !! iald b @ ibid (exp @ !! raw_incl i b anll anlr anr)
						(exp @ !! raw_incl i b anlr anll anr)) @ sylc (!! bytes_ext i b)
					(Lsyl sys_requestSeq anl) (Lsyl sys_requestSeq anr))))
		(def F raw_hello ((s h z n o tr set) (B R D class) (dummy t x set)) wff
			#"src_write s h z n tr B R D x t (src_exit o z t)")
		(def F raw_two ((s h z f u o tr set) (B R D C S F class) (dummy q t x y set)) wff
			#"src_write s h f f tr B R D x t (src_write s h z f t C S F y q (src_exit o u q))")
		(theorem F raw_eventCong ((A B R D class) (e set))
			#"A = B -> (sys_writeEvent c1 A R D e <-> sys_writeEvent c1 B R D e)"
			(fresh
				'(!! exeqd f @ !! exeqd b @ !! exeqd r @ !! exeqd d @ aneq1d @ aneq1d @ aneq1d @ aneq2d bEq2)))
		(theorem F raw_oneCong ((A B R D class) (tr set))
			#"A = B -> (fix_oneTrace tr A R D <-> fix_oneTrace tr B R D)"
			(fresh '(!! exeqd e @ !! exeqd t @ aneq1d @ aneq1d raw_eventCong)))
		(theorem F raw_twoCong ((A B R D C J S F class) (tr set))
			#"A = B -> C = J -> (fix_twoTrace tr A R D C S F <-> fix_twoTrace tr B R D J S F)"
			(fresh
				'(exp @ !! exeqd e @ !! exeqd t @ aneqd (aneq1d (Lsyl raw_eventCong anl))
					(Lsyl raw_oneCong anr))))
		(theorem F raw_req ((bound x t set) (s h a n tr set) (B R D class) (K (wff x t)))
			#"src_write s h a n tr B R D x t K -> sys_request s h a n B"
			(fresh '(!! src_writeElim e x t @ Lsyl an3l an3l)))
		(theorem F raw_helloResult
			((G wff) (s h z n o tr set) (B R D class) (bit #"G -> z = mz")
				(req #"G -> sys_request s h z n img_hello") (run #"G -> raw_hello s h z n o tr B R D"))
			#"G -> (B = img_hello /\ yX o z /\ fix_oneTrace tr img_hello R D)"
			(fresh
				(let* ((eq '(sylc raw_requestUnique (Lsyl (!! raw_req x t) run) req)))
					`(iand
						(iand ,eq
							(sylc fix_goodExit (Lsyl orr (Lsyl (fix_bit word_tag0Nat word_bound0w1) bit))
								(Lsyl (!! fix_cont x t anr) run)))
						(mpbid (Lsyl raw_oneCong ,eq) (Lsyl (!! fix_cons e x t anl) run))))))
		(theorem F pub raw_helloInv ((s h z n o tr set) (B R D class))
			#"z = mz -> sys_request s h z n img_hello -> raw_hello s h z n o tr B R D -> (B = img_hello /\ yX o z /\ fix_oneTrace tr img_hello R D)"
			'(exp @ exp @ raw_helloResult anll anlr anr))
		(theorem F raw_twoResult
			((G wff) (s h z f u o tr set) (B R D C S F class) (bit #"G -> u = c1")
				(r #"G -> sys_request s h f f img_head") (q #"G -> sys_request s h z f img_tail")
				(run #"G -> raw_two s h z f u o tr B R D C S F"))
			#"G -> (B = img_head /\ C = img_tail /\ yX o u /\ fix_twoTrace tr img_head R D img_tail S F)"
			(fresh
				(let*
					((first '(sylc raw_requestUnique (Lsyl (!! raw_req x t) run) r))
						(last '(sylc raw_requestUnique (Lsyl (!! fix_cont x t (!! raw_req y v)) run) q)))
					`(iand
						(iand (iand ,first ,last)
							(sylc fix_goodExit (Lsyl orl (Lsyl (fix_bit word_tag1Nat word_bound1w1) bit))
								(Lsyl (!! fix_cont x t (!! fix_cont y v anr)) run)))
						(mpbid (sylc raw_twoCong ,first ,last)
							(Lsyl (!! fix_cons e x t (!! fix_cons j y v anl)) run))))))
		(theorem F pub raw_twoInv ((s h z f u o tr set) (B R D C S F class))
			#"u = c1 -> (sys_request s h f f img_head /\ sys_request s h z f img_tail) -> raw_two s h z f u o tr B R D C S F -> (B = img_head /\ C = img_tail /\ yX o u /\ fix_twoTrace tr img_head R D img_tail S F)"
			'(exp @ exp @ raw_twoResult anll (Lsyl anl anlr) (Lsyl anr anlr) anr))))
