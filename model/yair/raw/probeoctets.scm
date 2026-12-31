(define-library (model yair raw probeoctets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model yair raw syncpairsys) F) model/yair/raw/syncpairsys:)
		(prefix (only (model yair raw lastbytes) F) model/yair/raw/lastbytes:)
		(prefix (only (model yair raw shapeacts) F) model/yair/raw/shapeacts:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/probeoctets"))
		(import-unit F model/yair/raw/syncpairsys:F)
		(import-unit F model/yair/raw/lastbytes:F)
		(import-unit F model/yair/raw/shapeacts:F)
		(theorem F yc_sync_plain ((M W N L X D A C class) (o z set) (hl #"is_set L"))
			#"yc_last M W N L z → yc_sync M W N (ym_action (ym_label kind_read L o X) D A C) (ym_action (ym_label kind_read L o z) D A C)"
			(proof
				(h #"yc_last M W N L z → yc_sync M W N (ym_action (pair kind_read (pair L (pair o (pair X excl_no)))) D A C) (ym_action (pair kind_read (pair L (pair o (pair z excl_no)))) D A C)" (yc_sync_read hl set_is_set set_is_set ym_no_set))
				h))
		(theorem F yc_plain_not_read ((L O X D A C class)) #"¬ yc_kind (ym_action (ym_label kind_write L O X) D A C) = kind_read"
			(proof
				(h #"¬ yc_kind (ym_action (pair kind_write (pair L (pair O (pair X excl_no)))) D A C) = kind_read" yc_write_not_read)
				h))
		(theorem F yc_octets_value ((T P K O D A C class) (y i set) (bound b set))
			#"seq_of (ym_octets T P K O y D A C) K seq_univ → word_below K i → ∃ b (word_octet y i b ∧ value (ym_octets T P K O y D A C) i = ym_action (ym_label T (ym_octet (pAdd P i)) O b) D A C)"
			(proof
				(t #"seq_of (ym_octets T P K O y D A C) K seq_univ → word_below K i → ∃ v bytes_at (ym_octets T P K O y D A C) i v" (!! seq_total v))
				(val #"seq_of (ym_octets T P K O y D A C) K seq_univ → bytes_at (ym_octets T P K O y D A C) i v → value (ym_octets T P K O y D A C) i = v" yc_value_at)
				(a #"bytes_at (ym_octets T P K O y D A C) i v ↔ word_below K i ∧ ∃ b (word_octet y i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O b) D A C)" (!! ym_octets_at b))
				(f #"value (ym_octets T P K O y D A C) i = v → ∃ b (word_octet y i b ∧ v = ym_action (ym_label T (ym_octet (pAdd P i)) O b) D A C) → ∃ b (word_octet y i b ∧ value (ym_octets T P K O y D A C) i = ym_action (ym_label T (ym_octet (pAdd P i)) O b) D A C)" (!! eximd b (anim2d Teqtr)))
				(h #"seq_of (ym_octets T P K O y D A C) K seq_univ → bytes_at (ym_octets T P K O y D A C) i v → ∃ b (word_octet y i b ∧ value (ym_octets T P K O y D A C) i = ym_action (ym_label T (ym_octet (pAdd P i)) O b) D A C)" (by taut val a f))
				(syld t (!! opsElim v h))))
		# The new octet supplies the last value at the common address
		(theorem F yc_probe_octet ((M W N P K D A C U V class) (o y z i set) (bound b c set))
			#"mem_raw_le K z = yc_lastbytes M W N P K ∧ word_below K i → ∃ b (word_octet y i b ∧ U = ym_action (ym_label kind_read (ym_octet (pAdd P i)) o b) D A C) → ∃ c (word_octet z i c ∧ V = ym_action (ym_label kind_read (ym_octet (pAdd P i)) o c) D A C) → yc_sync M W N U V"
			(proof
				(l #"mem_raw_le K z = yc_lastbytes M W N P K → word_below K i → word_octet z i c → yc_last M W N (ym_octet (pAdd P i)) c" yc_lastbytes_lookup)
				(r #"yc_last M W N (ym_octet (pAdd P i)) c → yc_sync M W N (ym_action (ym_label kind_read (ym_octet (pAdd P i)) o b) D A C) (ym_action (ym_label kind_read (ym_octet (pAdd P i)) o c) D A C)" (yc_sync_plain ym_octet_set))
				(e #"U = ym_action (ym_label kind_read (ym_octet (pAdd P i)) o b) D A C ∧ V = ym_action (ym_label kind_read (ym_octet (pAdd P i)) o c) D A C → (yc_sync M W N U V ↔ yc_sync M W N (ym_action (ym_label kind_read (ym_octet (pAdd P i)) o b) D A C) (ym_action (ym_label kind_read (ym_octet (pAdd P i)) o c) D A C))" (by congr))
				(h #"mem_raw_le K z = yc_lastbytes M W N P K ∧ word_below K i ∧ (word_octet y i b ∧ U = ym_action (ym_label kind_read (ym_octet (pAdd P i)) o b) D A C) → word_octet z i c ∧ V = ym_action (ym_label kind_read (ym_octet (pAdd P i)) o c) D A C → yc_sync M W N U V" (by taut l r e))
				(!! opsElim b (exp (!! opsElim c h)))))
		(theorem F yc_probe_octets ((M W N P K D A C class) (o y z set))
			#"pNat K ∧ pNat y ∧ pNat z → mem_raw_le K z = yc_lastbytes M W N P K → yc_block M W N (ym_octets kind_read P K o y D A C) K (ym_octets kind_read P K o z D A C) K K"
			(proof
				(a #"pNat K ∧ pNat y → seq_of (ym_octets kind_read P K o y D A C) K seq_univ" ym_octets_seq)
				(new #"pNat K ∧ pNat z → seq_of (ym_octets kind_read P K o z D A C) K seq_univ" ym_octets_seq)
				(s #"pNat K ∧ pNat y → word_below K i → ∃ b (word_octet y i b ∧ value (ym_octets kind_read P K o y D A C) i = ym_action (ym_label kind_read (ym_octet (pAdd P i)) o b) D A C)" (Lsyl (!! yc_octets_value b) a))
				(t #"pNat K ∧ pNat z → word_below K i → ∃ c (word_octet z i c ∧ value (ym_octets kind_read P K o z D A C) i = ym_action (ym_label kind_read (ym_octet (pAdd P i)) o c) D A C)" (Lsyl (!! yc_octets_value c) new))
				(r #"mem_raw_le K z = yc_lastbytes M W N P K ∧ word_below K i → ∃ b (word_octet y i b ∧ value (ym_octets kind_read P K o y D A C) i = ym_action (ym_label kind_read (ym_octet (pAdd P i)) o b) D A C) → ∃ c (word_octet z i c ∧ value (ym_octets kind_read P K o z D A C) i = ym_action (ym_label kind_read (ym_octet (pAdd P i)) o c) D A C) → yc_sync M W N (value (ym_octets kind_read P K o y D A C) i) (value (ym_octets kind_read P K o z D A C) i)" (!! yc_probe_octet b c))
				(h #"pNat K ∧ pNat y ∧ pNat z ∧ mem_raw_le K z = yc_lastbytes M W N P K → word_below K i → yc_sync M W N (value (ym_octets kind_read P K o y D A C) i) (value (ym_octets kind_read P K o z D A C) i)" (by taut s t r))
				(exp (Lmpd (!! yc_all_sync_of i h) (sylc yc_block_reads (anwl (anwl a)) (anwl (Lsyl new (iand anll anr))))))))
		(theorem F yc_tail_octets ((P K O D A C class) (y set))
			#"seq_of (ym_octets kind_write P K O y D A C) K seq_univ → yc_tail (ym_octets kind_write P K O y D A C) K mz"
			(proof
				(v #"seq_of (ym_octets kind_write P K O y D A C) K seq_univ → word_below K i → ∃ b (word_octet y i b ∧ value (ym_octets kind_write P K O y D A C) i = ym_action (ym_label kind_write (ym_octet (pAdd P i)) O b) D A C)" (!! yc_octets_value b))
				(n #"¬ yc_kind (ym_action (ym_label kind_write (ym_octet (pAdd P i)) O b) D A C) = kind_read" yc_plain_not_read)
				(c #"value (ym_octets kind_write P K O y D A C) i = ym_action (ym_label kind_write (ym_octet (pAdd P i)) O b) D A C → (yc_kind (value (ym_octets kind_write P K O y D A C) i) = kind_read ↔ yc_kind (ym_action (ym_label kind_write (ym_octet (pAdd P i)) O b) D A C) = kind_read)" (by congr))
				(h #"word_octet y i b ∧ value (ym_octets kind_write P K O y D A C) i = ym_action (ym_label kind_write (ym_octet (pAdd P i)) O b) D A C → ¬ yc_kind (value (ym_octets kind_write P K O y D A C) i) = kind_read" (by taut n c))
				(!! yc_tail_intro i (syl5 anl (syl6 (!! eex b h) v)))))
	))
