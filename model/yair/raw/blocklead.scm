(define-library (model yair raw blocklead)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(prefix (only (model yair raw blockshift) F) model/yair/raw/blockshift:)
		(prefix (only (model yair raw leadpath) F) model/yair/raw/leadpath:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/blocklead"))
		(import-unit F model/yair/raw/blockshift:F)
		(import-unit F model/yair/raw/leadpath:F)
		(theorem F yc_lead_gap ((V N I L class)) #"yc_lead V N I → yc_gap V N I L"
			(proof
				(r #"yc_lead V N I → word_below I j ∧ ¬ paLT j N → yc_kind (value V j) = kind_read" yc_lead_at)
				(a #"yc_kind (value V j) = kind_read → yc_read V j (yc_loc (value V j))" (sylc yc_read_of Lid (La1i mEqId)))
				(s #"yc_kind (value V j) = kind_read → ¬ yc_write V j L" (Lsyl yc_read_skip a))
				(!! yc_gap_of j (syl6 s r))))
		(theorem F yc_lead_last ((M W V N I L X class))
			#"yc_history W V N → pNat N → ¬ paLT I N → pNat I → yc_lead V N I → (yc_last M W N L X ↔ yc_last M V I L X)"
			(proof
				(h #"yc_history W V N → (yc_last M W N L X ↔ yc_last M V N L X)" yc_history_last)
				(g #"yc_lead V N I → yc_gap V N I L" yc_lead_gap)
				(l #"pNat N ∧ pNat I ∧ ¬ paLT I N → yc_gap V N I L → (yc_last M V N L X ↔ yc_last M V I L X)" yc_gap_last)
				(by taut h g l)))
		# All the actions between the cut and a paired read are reads too
		(theorem F yc_band_lead ((M W N V Z T I class))
			#"yc_band M W N V Z T → paLT I T → yc_lead V N I ∧ yc_lead Z N I"
			(proof
				(n #"word_below I j → pNat j" (word_belowNat Lid))
				(t #"pNat j → paLT j I → paLT I T → paLT j T" ordTrans)
				(s #"yc_band M W N V Z T → word_below T j ∧ ¬ paLT j N → yc_sync M W N (value V j) (value Z j)" yc_band_at)
				(r #"yc_sync M W N (value V j) (value Z j) → yc_kind (value V j) = kind_read ∧ yc_kind (value Z j) = kind_read" (anld yc_sync_reads))
				(h #"yc_band M W N V Z T ∧ paLT I T → word_below I j ∧ ¬ paLT j N → yc_kind (value V j) = kind_read ∧ yc_kind (value Z j) = kind_read" (by taut n t s r (word_below I j) (word_below T j)))
				(exp (iand (!! yc_lead_of j (syl6 anl h)) (!! yc_lead_of j (syl6 anr h))))))
		# A new read of either list identifies both reads and their prefixes
		(def F local yc_shift ((M W N V H Z P class) (dummy i set)) wff
			#"yc_history W V N ∧ yc_history W Z N ∧ ∀ i ((word_below H i ∧ ¬ paLT i N ∧ yc_kind (value V i) = kind_read) ∨ (word_below P i ∧ ¬ paLT i N ∧ yc_kind (value Z i) = kind_read) → word_below H i ∧ word_below P i ∧ yc_lead V N i ∧ yc_lead Z N i ∧ yc_sync M W N (value V i) (value Z i))")
		(define F (congr-lemmas F '((yc_shift 7 #true))))
		(theorem F yc_shift_history_l ((M W N V H Z P class)) #"yc_shift M W N V H Z P → yc_history W V N" (with-dummies (i) 'anll))
		(theorem F yc_shift_history_r ((M W N V H Z P class)) #"yc_shift M W N V H Z P → yc_history W Z N" (with-dummies (i) 'anlr))
		(theorem F yc_shift_read ((M W N V H Z P class) (i set))
			#"yc_shift M W N V H Z P → (word_below H i ∧ ¬ paLT i N ∧ yc_kind (value V i) = kind_read) ∨ (word_below P i ∧ ¬ paLT i N ∧ yc_kind (value Z i) = kind_read) → word_below H i ∧ word_below P i ∧ yc_lead V N i ∧ yc_lead Z N i ∧ yc_sync M W N (value V i) (value Z i)"
			(proof
				(h #"yc_shift M W N V H Z P → ∀ j ((word_below H j ∧ ¬ paLT j N ∧ yc_kind (value V j) = kind_read) ∨ (word_below P j ∧ ¬ paLT j N ∧ yc_kind (value Z j) = kind_read) → word_below H j ∧ word_below P j ∧ yc_lead V N j ∧ yc_lead Z N j ∧ yc_sync M W N (value V j) (value Z j))" anr)
				(by inst h i)))
		(theorem F yc_shift_read_l ((M W N V H Z P class) (i set))
			#"yc_shift M W N V H Z P → word_below H i ∧ ¬ paLT i N ∧ yc_kind (value V i) = kind_read → word_below H i ∧ word_below P i ∧ yc_lead V N i ∧ yc_lead Z N i ∧ yc_sync M W N (value V i) (value Z i)"
			'(syl5 orl yc_shift_read))
		(theorem F yc_shift_read_r ((M W N V H Z P class) (i set))
			#"yc_shift M W N V H Z P → word_below P i ∧ ¬ paLT i N ∧ yc_kind (value Z i) = kind_read → word_below H i ∧ word_below P i ∧ yc_lead V N i ∧ yc_lead Z N i ∧ yc_sync M W N (value V i) (value Z i)"
			'(syl5 orr yc_shift_read))
		(theorem F yc_tail_below ((V H T class) (i set))
			#"yc_tail V H T → word_below H i ∧ yc_kind (value V i) = kind_read → word_below T i"
			(proof
				(a #"yc_tail V H T → word_below H i ∧ ¬ paLT i T → ¬ yc_kind (value V i) = kind_read" yc_tail_at)
				(by taut a (word_below H i) (word_below T i))))
		(theorem F yc_shift_of ((G wff) (M W N V H Z P T class)
				(v #"G → yc_history W V N") (z #"G → yc_history W Z N")
				(a #"G → pNat H ∧ pNat T ∧ ¬ paLT H T") (b #"G → pNat P ∧ pNat T ∧ ¬ paLT P T")
				(x #"G → yc_tail V H T") (y #"G → yc_tail Z P T") (s #"G → yc_band M W N V Z T"))
			#"G → yc_shift M W N V H Z P"
			(proof
				(c #"yc_tail V H T → word_below H i ∧ yc_kind (value V i) = kind_read → word_below T i" yc_tail_below)
				(d #"yc_tail Z P T → word_below P i ∧ yc_kind (value Z i) = kind_read → word_below T i" yc_tail_below)
				(e #"pNat H → pNat T ∧ ¬ paLT H T → word_below T i → word_below H i" yc_cat_below)
				(f #"pNat P → pNat T ∧ ¬ paLT P T → word_below T i → word_below P i" yc_cat_below)
				(l #"yc_band M W N V Z T → paLT i T → yc_lead V N i ∧ yc_lead Z N i" yc_band_lead)
				(r #"yc_band M W N V Z T → word_below T i ∧ ¬ paLT i N → yc_sync M W N (value V i) (value Z i)" yc_band_at)
				(h #"G → (word_below H i ∧ ¬ paLT i N ∧ yc_kind (value V i) = kind_read) ∨ (word_below P i ∧ ¬ paLT i N ∧ yc_kind (value Z i) = kind_read) → word_below H i ∧ word_below P i ∧ yc_lead V N i ∧ yc_lead Z N i ∧ yc_sync M W N (value V i) (value Z i)" (by taut a b x y s c d e f l r (word_below T i)))
				(iand (iand v z) (!! iald i h))))
		(theorem F yc_block_shift ((M W N A K B J R class))
			#"seq_of W N seq_univ → yc_block M W N A K B J R → yc_shift M W N (bytes_cat W N A) (pAdd N K) (bytes_cat W N B) (pAdd N J)"
			(proof
				(a #"seq_of W N seq_univ ∧ yc_block M W N A K B J R → seq_of W N seq_univ ∧ seq_of A K seq_univ" (iand anl (anwr yc_block_seq_l)))
				(b #"seq_of W N seq_univ ∧ yc_block M W N A K B J R → seq_of W N seq_univ ∧ seq_of B J seq_univ" (iand anl (anwr yc_block_seq_r)))
				(r #"seq_of W N seq_univ ∧ yc_block M W N A K B J R → pNat R ∧ ¬ paLT K R ∧ ¬ paLT J R" (anwr yc_block_bounds))
				(t #"seq_of W N seq_univ ∧ yc_block M W N A K B J R → pNat R" (anld (anld r)))
				(x #"seq_of W N seq_univ ∧ yc_block M W N A K B J R → yc_tail (bytes_cat W N A) (pAdd N K) (pAdd N R)" (Lmpd (anwr yc_block_tail_l) (sylc yc_cat_tail_r a t)))
				(y #"seq_of W N seq_univ ∧ yc_block M W N A K B J R → yc_tail (bytes_cat W N B) (pAdd N J) (pAdd N R)" (Lmpd (anwr yc_block_tail_r) (sylc yc_cat_tail_r b t)))
				(exp (yc_shift_of (Lsyl yc_cat_history a) (Lsyl yc_cat_history b)
					(sylc yc_shift_bound a (anld r)) (sylc yc_shift_bound b (iand t (anrd r))) x y yc_block_band))))
	))
