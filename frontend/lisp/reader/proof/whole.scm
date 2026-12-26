# The whole text: the list that is left at its end is the datum that `push/read` gives for the same octets
(define-library (frontend lisp reader proof whole)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp source one-datum) F) frontend/lisp/source/one-datum:)
		(prefix (only (frontend lisp reader proof ledger) F) frontend/lisp/reader/proof/ledger:)
		(prefix (only (frontend lisp reader proof octets) F) frontend/lisp/reader/proof/octets:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/whole"))
		(import-unit F frontend/lisp/reader/proof/octets:F)
		(import-unit F frontend/lisp/reader/proof/ledger:F)
		(import-unit F frontend/lisp/source/one-datum:F)
		(theorem F pub lrn_comesReady ((T P M B Y G J S W class) (o x e set))
			#"(lrn_comes T P M B (lrn_leafs Y T) o x e /\ ~ lrn_slot M B o mz u8) /\ lrn_owns Y -> lrn_ready T P M B Y mz G J S W o (lrn_at B x) e"
			'(Lsyl lrn_waitsReady (iand (Lsyl lrn_comesWaits anl) anr)))
		(theorem F lrnTextC ((I D E class)) #"D = E -> (lr_reads I D <-> lr_reads I E)" (proof (by congr)))
		(theorem F lrnDatumIs ((I D class) (d set))
			#"(sx_isList abs_byte I /\ lps_read I = sx_Some D) /\ lr_reads (sxd_bytes I) d -> d = lpd_datum D"
			`(!! opsUse e1 (La1i sxd_trSet) ,(tr
				`(Lsyl loReadsOnce (iand ,(down 'anr) (mpbird (Lsyl lrnTextC anr) ,(downs 2 (snd '(sylc lph_read anl anr)))))) 'anr)))
		(theorem F pub lrn_whole ((I D P M B Q class) (o l e set) (bound v c set))
			(flat #"((lrn_waits (io_cat (sxd_bytes I) (bytes_one sxt_lf)) P M B Q o l e /\ ((pNat B /\ ~ B = mz) /\ (lrn_slot M B o mz (Tb0 (Tb1 u1)) /\ lrn_slot M B o u2 mz))) /\
				(pNat P /\ ~ E. c pr P c e. io_cat (sxd_bytes I) (bytes_one sxt_lf))) /\ (sx_isList abs_byte I /\ lps_read I = sx_Some D) ->
				E. v lrn_reads (sxd_bytes I) M B Q o e v (lpd_datum D)")
			(let ((seq `(Lsyl (Lsyl anl loReadsAt) ,(snd `(sylc lph_read ,(fst 'anr) ,(snd 'anr))))))
				(open `(Lsyl (!! lrn_waitsEnd x1 y1 c) (iand ,(fst 'anl) (iand ,seq ,(snd 'anl)))) (list '(x1 y1)
					`(!! xPut v xSetS (mpbird (Lsyl lrnReadsC (iand anr ,(sym `(Lsyl lrnDatumIs (iand ,(snd (up 2)) ,(down (snd 'anr))))))) anlr))))))
))
