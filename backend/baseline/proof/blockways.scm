# The ways of `row-block`: its start, a turn of its loop over the words of the item, with `known!` for a word that is `any-type` and without, and the end of the loop
(define-library (backend baseline proof blockways)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem le bits-of)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof ways) way way-steps needs below-word sum-text)
		(only (backend baseline proof objects) current at-work field-hyp item-text set-binders current-name)
		(only (backend baseline proof follows) front-text)
		(prefix (only (backend baseline proof words) F) backend/baseline/proof/words:)
		(prefix (only (backend baseline proof follows) F) backend/baseline/proof/follows:))
	(export F block-head first-steps ask-steps other-steps back-steps end-steps loop-args turn-items turn-needs stays nat-of front some-turn)
	(begin
		(define F (unit "backend/baseline/proof/blockways"))
		(import-unit F backend/baseline/proof/words:F)
		(import-unit F backend/baseline/proof/follows:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define names (offset "blc_names"))
		(define any-type (offset "blc_any-type"))
		(define any (number-text any-type))
		(define small (number-text (- (expt 2 40) 1)))

		# --The ways
		(define run '("A"))
		(define (block-name b) (str "bln_" (mm0-name b)))
		(define next-args '("(pAdd u1 Iv)" "A"))
		(define turn-items
			(list at-work (list 'below 'Iv names) (list 'below 'Nn names) (list 'load 'A (current "e") 'Nn) (list 'load 'A (current "front") 0) (list 'load 'A (current "list") 'Lk)
				(list 'load 'A (current "shift") 'Wk) '(base Qv 8) '(load Qv 0 Vw)
				'(fact (ltu Iv Nn) yes "paLT Iv Nn") (list 'fact (list 'ltu '(lin 1 (1 Iv)) names) 'yes (str "paLT (pAdd u1 Iv) " (number-text names))) '(fact (ltu Iv 0) no "~ paLT Iv mz")
				'(fact (sub Iv 0) Iv "(pAdd Iv mz = Iv /\\ (yb_bits u40 Iv /\\ yb_bits u40 Iv))") '(fact (add Lk (lin 0 (8 Iv))) (at Qv 0) "cgr_sum Lk (pAdd mz (pMul u8 Iv)) Qv")))
		(define turn-params '(Iv (at A 0)))
		(define other-way
			(list "blr_block_other" "objects"
				(append turn-items (list '(word Zx) '(fact (add Vw Wk) Zx "cgr_sum Vw Wk Zx") (list 'fact (list 'eq 'Zx any-type) 'no (str "~ Zx = " any))))
				turn-params '("row-block+108" "row-block+88") '(still) '() (ok-goal "objects" next-args)))
		(define stash (+ (field "assign-frame") 8))
		(define place-key (list 'fact (list 'add (list 'at 'A (field "known")) '(lin 16 (16 Iv)))))
		(define ask-way
			(list "blr_block_ask" "objects"
				(append turn-items (list (list 'fact '(add Vw Wk) any-type (str "cgr_sum Vw Wk " any)) (list 'below 'Sk (expt 2 40)) '(load A "scope" Sk) '(base Qc 16)
					(append place-key '((at Qc 0) "cgr_sum (pAdd A blf_known) (pAdd u10 (pMul u10 Iv)) Qc"))))
				turn-params '("row-block+108") '(span A "assign-frame" "args") (list '(load A "assign-frame" (word "row-block+99")) (list 'load 'A stash 'Iv))
				(ok-goal "assign" (list "A" "Qc" (sum-text 1 '(65536 Sk)) "mz"))))
		(define back-way (list "blr_block_back" "row-block+99" (list (list 'below 'Iv names) (list 'load 'A stash 'Iv)) '((at A 0)) '("row-block+88") '(still) '() (ok-goal "objects" next-args)))
		(define end-way
			(list "blr_block_end" "objects" (list at-work (list 'below 'Iv names) (list 'load 'A (current "e") 'Iv) '(fact (ltu Iv Iv) no "~ paLT Iv Iv"))
				turn-params '() '(still) '() (ok-goal "row-block+74" run)))
		(define (first-way name items)
			(list name "row-block" (append (list at-work (list 'below 'Lb (- (expt 2 40) 1)) '(load A "last-block" Lb)) items) '((at A 0)) '("row-block+135")
				'(spans (A "last-block" "gen") (A "scope" "wide")) '((load A "last-block" (lin 1 (1 Lb))) (load A "scope" (lin 1 (1 Lb)))) (ok-goal "objects" '("mz" "A"))))
		(define later-way (first-way "blr_block_later" (list (list 'load 'A (current "b") 'Bx) '(fact (eq Bx 0) no "~ Bx = mz"))))
		(define entry-way (first-way "blr_block_entry" (list (list 'load 'A (current "b") 0) (list 'load 'A (current "e") 0))))
		(define all-ways (list other-way ask-way back-way end-way later-way entry-way))
		(define F (fold (λ (F w) (apply way (cons F w))) F all-ways))
		(define (steps-of w) (apply way-steps w))
		(define other-steps (steps-of other-way))
		(define ask-steps (steps-of ask-way))
		(define back-steps (steps-of back-way))
		(define end-steps (steps-of end-way))
		(define first-steps (max (steps-of later-way) (steps-of entry-way)))

		# --Small facts
		(define F (add-theorem F 'blr_current_front '((A class)) (str "pNat A -> pAdd (pAdd A " (number-text (field "current")) ") " (number-text (offset "blf_work_front")) " = pAdd A " (number-text (current "front")))
			'(:steps (by lia))))
		(theorem F blr_headCount ((M T Q F E class)) "blt_head M T Q F E -> mem_raw_loadRel M (pAdd Q blf_work_e) u8 E" (named (pth 'anl 'anl)))
		(theorem F blr_turnLess ((I E class)) (str #"((pNat I /\ pNat E) /\ paLT I E) /\ paLT E " (number-text names) " -> paLT I " (number-text names) #" /\ paLT (pAdd u1 I) " (number-text names))
			(proof (by lia :cert (((0 1) (1 1)) ((0 1) (1 1))))))
		(theorem F blr_eightTimes ((I class)) "pNat I -> pNat (pMul u8 I)" (proof (by lia)))
		(theorem F blr_listWordUnder ((Q class)) #"pNat Q /\ ~ paLT u800000000000 (pAdd Q u8) -> pNat Q /\ paLT Q u1000000000000" (proof (by lia :cert (#false ((0 1))))))
		(theorem F blr_wordThere ((M Q X class)) #"(pNat Q /\ ~ paLT u800000000000 (pAdd Q u8)) /\ mem_raw_loadRel M Q u8 X -> blm_area M Q u8" `(iand (iand (iand anll ,(n 8)) anlr) ,(on 'anr 'anl 'anr)))
		(theorem F blr_placeSame ((I class)) "pNat I -> pAdd mz (pMul u10 (pAdd u1 I)) = pAdd u10 (pMul u10 I)" (proof (by lia)))
		(theorem F blr_sumC ((K X Y Q class)) "X = Y -> (cgr_sum K X Q <-> cgr_sum K Y Q)" (proof (by congr)))
		(theorem F blr_lastLess ((L class)) (str #"pNat L /\ paLT (pAdd u1 L) u10000000000 -> paLT L " small) (proof (by lia :cert ((0 1)))))

		# --The word I of the item: where it lies, and what the shift makes of it
		(define at-i "(pAdd Lk (pMul u8 i))")
		(define (read v) (str "((mem_raw_loadRel M " at-i #" u8 w /\ (pNat " at-i #" /\ ~ paLT u800000000000 (pAdd " at-i " u8))) /\\ " v " = pAdd w Sh)"))
		(define (reads v) (str "(blt_words M T Qc mz Lk Sh E X /\\ pr i " v " e. X -> E. w " (read v) ")"))
		(theorem F blr_wordRead ((M T Qc Lk Sh E X class) (bound i v h z w set)) (reads "v")
			(let* ((of (λ steps (apply on (cons 'anr steps)))) (at (of 'anr 'anl)) (place `(Lsyl Taddeq2 (Lsyl Tmuleq2 (Lsyl blr_zeroIs ,(of 'anl))))))
				`(Lmpd (Lmpd anr (Lsyl (!! blr_wordOf i v) anl)) (exp (Lmpd (Lsyl (!! blr_wordOut h z) anrr) (eord
					(exp (sylc absurd (Lsyl blr_notBelow ,(on 'anl 'anr 'anl 'anl)) anrl))
					(!! opsElim h (!! opsElim z (exp ,(put-names '() '((w xSetS)) (λ (lf eq)
						(lf (list 'and '(and (mem_raw_loadRel M (pAdd Lk (pMul (u8) i)) (u8) w) (and (pNat (pAdd Lk (pMul (u8) i))) (not (paLT (u800000000000) (pAdd (pAdd Lk (pMul (u8) i)) (u8)))))) '(= v (pAdd w Sh)))
							`(iand
								(iand (mpbid ,(congr 'congr_mem_raw_loadRel same place same same) ,(pth at 'anl 'anl))
									(iand (mpbid (Lsyl bNatCong ,place) ,(pth at 'anl 'anr 'anl 'anl)) (mpbid (noteqd ,(congr 'congr_paLT same `(Lsyl Taddeq1 ,place))) ,(snd at))))
								,(of 'anr 'anr))))))))))))))
		(theorem F blr_wordReadC ((M T Qc Lk Sh E X V class) (i v set) (bound w set)) (str "v = V -> (" (reads "v") " <-> " (reads "V") ")") (proof (by congr)))
		(theorem F blr_wordReadOf ((M T Qc Lk Sh E X V class) (bound i v h z w set) (hV "xSet V")) (reads "V")
			`(ax_mp tru ,(wits '((v hV)) `(mpbid (Lsyl (!! blr_wordReadC w) ,(at 1 1)) (La1i (!! blr_wordRead i v h z w))))))

		# --Each word is one of the machine, also with the shift
		(def F blr_areWords ((X class) (dummy j w set)) wff #"A. j A. w (pr j w e. X -> pNat j /\ yb_bits u40 w)")
		(theorem F blr_areWordsAll ((X class) (bound j w set)) #"blr_areWords X -> A. j A. w (pr j w e. X -> pNat j /\ yb_bits u40 w)" 'Lid)

		# --The ways, from what the row knows of the item at work
		(define loop-args (λ (i) (str "(cgr_w " i " (cgr_w A mz))")))
		(define (ok block args steps) (str "blp_ok P L R " (block-name block) " M (sxd_from1 " args ") b " steps))
		(define (steps k) (str "(pAdd " (number-text k) " N)"))
		(define front (front-text "N"))
		(define way-classes '(M A B C O S Fi E X P L R N))
		(define some-turn (str #"(blt_lists Fi /\ paLT E " (number-text names) #") /\ (pNat i /\ paLT i E)"))
		(define (nat-of p) (fst (snd `(Lsyl blm_loadBits ,p))))
		# READY and HIGH are the paths to those, NAT-I, LESS and BELOW to `i`, WORDS and READ to what is known of the words
		(define (turn-needs ready high nat-i less below words read more)
			(let* ((nat-a (pth ready 'anr 'anl 'anl 'anl)) (head `(Lsyl blr_highHead ,high)) (loads (fst words)) (work (λ (f lemma p) (cons (list 'load 'A (current f)) `(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl ,lemma ,nat-a) same same) ,p))))
					(count `(Lsyl blr_headCount ,head)) (nat-e (nat-of count)) (under `(Lsyl blr_turnLess (iand (iand (iand ,nat-i ,nat-e) ,less) ,below)))
					(below-i `(iand ,nat-i ,(fst under))) (bits-i (below-word names below-i)) (q-low (pth read 'anl 'anr)) (at-q (pth read 'anl 'anl)))
				(append more
					(list (cons at-work `(Lsyl blr_highLoad ,high)) (cons '(below Iv) below-i) (cons '(below Nn) `(iand ,nat-e ,below)) (work "e" 'blr_current_e count) (work "front" 'blr_current_front (fst loads))
						(work "list" 'blr_current_list (pth loads 'anr 'anl)) (work "shift" 'blr_current_shift (pth loads 'anr 'anr))
						(cons '(base Qv) `(Lsyl blr_wordThere (iand ,q-low ,at-q))) (cons '(load Qv) at-q)
						(cons '(fact (ltu Iv Nn)) less) (cons (list 'fact (list 'ltu '(lin 1 (1 Iv)) names)) (snd under)) (cons '(fact (ltu Iv 0)) `(Lsyl blr_notBelow ,nat-i))
						(cons '(fact (sub Iv 0)) `(iand (opsSym (Lsyl blm_zero ,nat-i)) (iand ,bits-i ,bits-i)))
						(cons '(fact (add Lk (lin 0 (8 Iv)))) `(iand (Lsyl Taddeq2 (Lsyl blr_zeroPlus (Lsyl blr_eightTimes ,nat-i))) (Lsyl obl_bits48 (Lsyl blr_listWordUnder ,q-low))))))))
		(define (stays p) `(!! iald m (exp (mpbid ,(congr 'congr_blp_ok same same same same 'anr same same same) (Lsyl ,p anl)))))
		(theorem F blr_highLoad ((M A S Fi E X class)) "blr_high M A S Fi E X -> mem_raw_loadRel M (pAdd A blf_item) u8 (pAdd A blf_current)" (named 'anl))
		(theorem F blr_highHead ((M A S Fi E X class))
			"blr_high M A S Fi E X -> blt_head M (blm_span (pAdd A blf_current) (pAdd A blf_records)) (pAdd A blf_current) Fi E" (named '(Lsyl anl anr)))
		(theorem F blr_objectsOther ((M A B C O S Fi E X P L R N class) (b set) (bound i v l s w h z m j set) (hM "xSet M"))
			(str "(" front #" /\ (" some-turn #")) /\ (blr_areWords X /\ (pr i v e. X /\ ~ v = " any ")) -> " (ok "objects" (loop-args "(pAdd u1 i)") "N") " -> " (ok "objects" (loop-args "i") (steps other-steps)))
			# behind the state: what is next, the words and the one of the turn
			(let* ((given (λ steps (apply pth (cons (up 3) (cons 'anl steps))))) (more (λ steps (apply pth (cons (up 3) (cons 'anr steps)))))
					(high (given 'anl 'anl 'anr)) (has (more 'anr 'anl)) (words (on 'anl 'anr)) (is (on 'anr 'anr)) (nat-i (given 'anr 'anr 'anl))
					(bits (snd `(Lmpd ,has (Lsyl (!! eal v) (Lsyl (!! eal i) (Lsyl (!! blr_areWordsAll i v) ,(more 'anl))))))))
				`(exp (Lmpd (Lsyl (!! blr_highWords l s) (iand ,(on 'anl 'anl 'anr 'anl 'anl) ,(on 'anl 'anl 'anl 'anl 'anr))) (!! opsElim l (!! opsElim s (exp
					(Lmpd (Lsyl (!! blr_wordRead i v h z w) (iand ,(on 'anr 'anr 'anl) ,(on 'anl 'anl 'anr 'anr 'anl))) (!! opsElim w (exp
						(Lsyl (!! blr_block_other_in m hM) (iand ,(given 'anl 'anl 'anl) (iand ,(stays (on 'anl 'anl 'anr))
							,(needs (list-ref other-way 2) (turn-needs (given 'anl 'anl 'anl) high nat-i (given 'anr 'anr 'anr) (given 'anr 'anl 'anr) words 'anr
								(list (cons '(word Zx) bits) (cons '(fact (add Vw Wk)) `(iand (opsSym ,is) ,bits)) (cons (list 'fact (list 'eq 'Zx any-type)) (more 'anr 'anr))))))))))))))))))
		(theorem F blr_asksAtOf ((M A Xn Kd Vx Sv Bn Bl Ar Ka P L R N class) (b set) (bound s m set))
			(str #"A. s ((mem_raw_loadRel M (pAdd A blf_scope) u8 s /\ (pNat s /\ paLT s u10000000000)) -> (A. m ((blm_same (blm_span (pAdd A blf_assign_frame) (pAdd A blf_args)) M m /\ "
				#"(mem_raw_loadRel m (pAdd A blf_assign_frame) u8 (blm_word L Bn) /\ mem_raw_loadRel m (pAdd A " (number-text stash) ") u8 Sv)) -> "
				"blp_ok P L R bln_assign m (sxd_from1 (cgr_w A (cgr_w (blk_name A (pAdd blc_names Xn)) (cgr_w (pAdd Kd (pMul u10000 s)) (cgr_w Vx mz))))) b N) -> "
				"blp_ok P L R Bl M (sxd_from1 Ar) b (pAdd Ka N))) -> blr_asksAt M A Xn Kd Vx Sv Bn Bl Ar Ka P L R N b") 'Lid)
		(theorem F blr_objectsAsk ((M A B C O S Fi E X P L R N class) (b set) (bound i l t w h z m s v set) (hM "xSet M"))
			(str "(" front #" /\ (" some-turn #")) /\ pr i " any " e. X -> blr_asksAt M A (pAdd u1 i) u1 mz i bln_row_block_99 bln_objects " (loop-args "i") " " (number-text ask-steps) " P L R N b")
			# behind the state: `scope`, what is next, the words and the one of the turn
			(let* ((given (λ steps (apply pth (cons (up 4) (cons 'anl steps))))) (scope (on 'anl 'anl 'anl 'anr)) (ready (given 'anl 'anl 'anl)) (nat-i (given 'anr 'anr 'anl)) (is (on 'anr 'anr)) (less (given 'anr 'anr 'anr)) (below (given 'anr 'anl 'anr))
					(nat-e (nat-of `(Lsyl blr_headCount (Lsyl blr_highHead ,(given 'anl 'anl 'anr)))))
					(known `(iand (sylc pAddNat ,(n 1) ,nat-i) ,(snd `(Lsyl blr_turnLess (iand (iand (iand ,nat-i ,nat-e) ,less) ,below)))))
					(place `(Lsyl blr_knownPlace (iand ,(snd ready) ,known))))
				`(Lsyl (!! blr_asksAtOf s m) (!! iald s (exp (exp
					(Lmpd (Lsyl (!! blr_highWords l t) (iand ,(on 'anl 'anl 'anl 'anr 'anl 'anl) ,(on 'anl 'anl 'anl 'anl 'anl 'anr))) (!! opsElim l (!! opsElim t (exp
						(Lmpd (Lsyl (!! blr_wordReadOf i v h z w ,(num any-type)) (iand ,(on 'anr 'anr 'anl) ,(on 'anl 'anl 'anl 'anr))) (!! opsElim w (exp
							(Lsyl (!! blr_block_ask_in m hM) (iand ,ready (iand ,(on 'anl 'anl 'anr)
								,(needs (list-ref ask-way 2) (turn-needs ready (given 'anl 'anl 'anr) nat-i less below (on 'anl 'anr) 'anr
									(list (cons '(fact (add Vw Wk)) `(iand (opsSym ,is) (La1i ,(bits-of 64 any-type)))) (cons '(below Sk) (snd scope)) (cons '(load A "scope") (fst scope))
										(cons '(base Qc) (fst place)) (cons place-key `(mpbid (Lsyl blr_sumC (Lsyl blr_placeSame ,nat-i)) ,(snd place))))))))))))))))))))))
		(define (stash-load i) (str "mem_raw_loadRel M (pAdd A " (number-text stash) ") u8 " i))
		(theorem F blr_objectsBack ((M A B C O S Fi E X P L R N class) (b set) (i set) (bound m set) (hM "xSet M"))
			(str front #" /\ ((pNat i /\ paLT i " (number-text names) #") /\ " (stash-load "i") ") -> " (ok "objects" (loop-args "(pAdd u1 i)") "N") " -> " (ok "row-block+99" "(cgr_w A mz)" (steps back-steps)))
			`(exp (Lsyl (!! blr_block_back_in m hM) (iand ,(on 'anl 'anl 'anl 'anl) (iand ,(stays 'anr)
				,(needs (list-ref back-way 2) (list (cons '(below Iv) (on 'anl 'anr 'anl)) (cons (list 'load 'A stash) (on 'anl 'anr 'anr)))))))))
		(theorem F blr_objectsEnd ((M A B C O S Fi E X P L R N class) (b set) (bound m set) (hM "xSet M"))
			(str front #" /\ paLT E " (number-text names) " -> " (ok "row-block+74" "(cgr_w A mz)" "N") " -> " (ok "objects" (loop-args "E") (steps end-steps)))
			(let* ((ready (on 'anl 'anl 'anl 'anl)) (high (on 'anl 'anl 'anl 'anr)) (count `(Lsyl blr_headCount (Lsyl blr_highHead ,high))) (nat-e (nat-of count)))
				`(exp (Lsyl (!! blr_block_end_in m hM) (iand ,ready (iand ,(stays 'anr)
					,(needs (list-ref end-way 2) (list (cons at-work `(Lsyl blr_highLoad ,high)) (cons '(below Iv) `(iand ,nat-e ,(on 'anl 'anr)))
						(cons (list 'load 'A (current "e")) `(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl blr_current_e ,(pth ready 'anr 'anl 'anl 'anl)) same same) ,count))
						(cons '(fact (ltu Iv Iv)) `(Lsyl ordIrrefl ,nat-e))))))))))

		# --The start: the new block gets the next number, and is the one at work
		(define block-head (list (cons "blc_any_block" (num (offset "blc_any-block"))) 'Fn 'Fa 'Bx 'Fc 'Fd 'Fv))
		(define head-vars '(Fn Fa Bx Fc Fd Fv))
		(define was #"(mem_raw_loadRel M (pAdd A blf_last_block) u8 Lb /\ (pNat Lb /\ paLT (pAdd u1 Lb) u10000000000))")
		(define behind (str #"A. m ((blm_same (blr_counts A) M m /\ (mem_raw_loadRel m (pAdd A blf_last_block) u8 (pAdd u1 Lb) /\ mem_raw_loadRel m (pAdd A blf_scope) u8 (pAdd u1 Lb))) -> "
			"blp_ok P L R bln_objects m (sxd_from1 " (loop-args "mz") ") b N)"))
		(define given-start (str "((blm_ready P L M A N /\\ blr_high M A S " (item-text block-head) #" E X) /\ ((~ Bx = mz \/ E = mz) /\ " was "))"))
		(define F (add-theorem F 'blr_blockFirst `((M A S E X P L R N Lb ,@head-vars class) (b set) (bound m g j set) (hM "xSet M") ,@(set-binders head-vars))
			(str given-start " -> " behind " -> " (ok "row-block" "(cgr_w A mz)" (steps first-steps)))
			(let* ((in (λ steps (apply on (cons 'anl (cons 'anl steps))))) (ready (in 'anl 'anl)) (high (in 'anl 'anr)) (last (in 'anr 'anr)) (nat-a (pth ready 'anr 'anl 'anl 'anl))
					(cur `(Lsyl blr_fieldNat (iand ,nat-a ,(n (field "current")))))
					(b-load `(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl ,(current-name "b") ,nat-a) same same) ,(pth `(Lsyl (blr_headAt ,(num (offset "blc_any-block")) ,@(map field-hyp head-vars)) (iand ,cur (Lsyl blr_highHead ,high))) 'anr 'anr 'anr 'anr 'anl)))
					(e-load `(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl blr_current_e ,nat-a) same same) (Lsyl blr_headCount (Lsyl blr_highHead ,high))))
					(to-zero (λ (p is) `(mpbid ,(congr 'congr_mem_raw_loadRel same same same is) ,p)))
					(use (λ (w facts)
						`(Lmpd (Lsyl (!! ,(string->symbol (str (car w) "_in")) m hM) (iand ,ready (iand anlr
								,(needs (list-ref w 2) (append facts (list (cons at-work `(Lsyl blr_highLoad ,high)) (cons '(below Lb) `(iand ,(pth last 'anr 'anl) (Lsyl blr_lastLess ,(snd last)))) (cons '(load A "last-block") (fst last))))))))
							(Lsyl (!! blr_more g j hM ,(bkM-nat first-steps) ,(bkM-nat (steps-of w)) ,(le (steps-of w) first-steps)) (iand (Lsyl blr_args1 ,nat-a) ,(pth ready 'anl 'anr)))))))
				`(exp (Lmpd (La1i em) (eord
					(exp ,(use entry-way (list (cons (list 'load 'A (current "b")) (to-zero b-load 'anr))
						(cons (list 'load 'A (current "e")) (to-zero e-load `(Lmpd ,(in 'anr 'anl) (eord (exp (sylc absurd anr anlr)) (exp anr))))))))
					(exp ,(use later-way (list (cons (list 'load 'A (current "b")) b-load) (cons '(fact (eq Bx 0)) 'anr))))))))))
	))
