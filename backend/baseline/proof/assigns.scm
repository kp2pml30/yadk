# The contract of `assign` within a row: the place of the name T gets the words X and Y, and the log, if a branch is open, the 2 of before
(define-library (backend baseline proof assigns)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-mul)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field offset)
		(backend baseline proof regions)
		(only (backend baseline proof relate) marks)
		(only (backend baseline proof logs) logged)
		(only (backend baseline proof assign) put-steps quiet-steps logs-steps)
		(prefix (only (backend baseline proof calls) F) backend/baseline/proof/calls:)
		(prefix (only (backend baseline proof logs) F) backend/baseline/proof/logs:))
	(export F assign-steps)
	(begin
		(define F (unit "backend/baseline/proof/assigns"))
		(import-unit F backend/baseline/proof/calls:F)
		(import-unit F backend/baseline/proof/logs:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define arena (offset "blc_size_arena"))
		(define change (offset "blc_size_change"))
		(define args (field "args"))
		(define (up1 p) `(Lsyl ,p anl))

		# --1 change more in the log
		(define added
			(str #"((bls_order A B C O S /\ bll_fits C O F K (ms Rg)) /\ (blk_isName T /\ (blk_log M A F K /\ bll_since W M A C F K))) /\ "
				#"((blm_same (bla_log A (blu_at F K)) M Vm /\ bla_change Vm (blu_at F K) (blk_name A T) Xo Yo) /\ (blm_same (bla_place (blk_name A T)) Vm N /\ bla_words M (blk_name A T) Xo Yo))"))
		(theorem F bll_changeOne ((N A F K T Xo Yo class) (hT "xSet T") (hX "xSet Xo") (hY "xSet Yo")) #"blk_isName T /\ blu_entry N F K (blk_name A T) Xo Yo -> blk_change N A F K"
			(named (put-names '() '((n hT) (x hX) (y hY)) (λ (lf eq) (lf '(and (blk_isName n) (blu_entry N F K (blk_name A n) x y)) 'Lid)))))
		(theorem F bll_added ((A B C O S W M Vm N F K Rg T Xo Yo class) (hT "xSet T") (hX "xSet Xo") (hY "xSet Yo")) (str added " -> blk_log N A F (ms K) /\\ bll_since W N A C F (ms K)")
			(let* ((k (on 'anl 'anl 'anr 'anl 'anr 'anl)) (name (on 'anl 'anr 'anl)) (logged (on 'anr 'anl))
					(given `(iand (iand (iand (iand (Lsyl bll_behind ,(on 'anl 'anl)) ,k) ,name) ,logged) ,(on 'anr 'anr)))
					(j (on 'anr 'anl 'anl)) (jk `(sylc pAddNat ,j ,(up1 k))) (since `(Lmpd anr (Lsyl (!! eal j) (Lsyl (!! eal c) ,(up1 (on 'anl 'anr 'anr 'anr))))))
					(eq `(opsSym (mEqTrd (Lsyl Taddeq1 ,(on 'anr 'anl 'anr)) (Lsyl blk_atMore (iand (iand ,(on 'anr 'anr 'anl 'anl 'anr) ,j) ,(up1 k))))))
					(at-mark `(iand (iand (iand (iand ,(on 'anr 'anr 'anl) ,jk) ,(up1 name)) (iand
							(mpbird ,(congr 'congr_blm_same (congr 'congr_bla_log same eq) same same) ,(up1 (fst logged)))
							(mpbird ,(congr 'congr_bla_change same eq same same same) ,(up1 (snd logged))))) ,(up1 (on 'anr 'anr)))))
				(named `(iand
					(Lsyl blk_logMore (iand (iand ,k (Lsyl blk_logSame (iand (Lsyl blh_kept ,given) ,(on 'anl 'anr 'anr 'anl))))
						(Lsyl (bll_changeOne hT hX hY) (iand ,name (Lsyl (blh_entry hX hY) ,given)))))
					(!! iald c (!! iald j (exp (iand
						(Lsyl blu_keptThen (iand ,(fst since) (Lsyl blu_keptLess (iand (iand ,j ,(up1 k)) (Lsyl blh_kept ,at-mark)))))
						(!! iald n (!! iald x (!! iald y (exp (syld
							(syld (Lmpd anr (Lsyl (!! eal y) (Lsyl (!! eal x) (Lsyl (!! eal n) ,(up1 (snd since))))))
								(Lsyl (blh_logged blm_addSet hX hY xSetS xSetS) (iand ,(up1 at-mark) anr)))
							(Lsyl bi2 ,(congr 'congr_blu_had same same `(Lsyl blk_addNext ,(up1 `(iand ,j ,(up1 k)))) same same same)))))))))))))))
		# the words of all other names stay
		(def F bll_others ((M N A T class) (dummy n x y set)) wff
			#"A. n A. x A. y ((blk_isName n /\ ~ blk_name A T = blk_name A n) -> bla_words M (blk_name A n) x y -> bla_words N (blk_name A n) x y)")
		(define (others p) (named `(!! iald n (!! iald x (!! iald y (exp ,p))))))
		(theorem F bll_addedOthers ((A B C O S W M Vm N F K Rg T Xo Yo class)) (str added " -> bll_others M N A T")
			(others `(Lmpd (Lsyl anr anr) (Lsyl (blh_other xSetS xSetS) (iand (Lsyl (iand (iand (iand (iand (Lsyl bll_behind ,(on 'anl 'anl)) ,(on 'anl 'anl 'anr 'anl 'anr 'anl)) ,(on 'anl 'anr 'anl)) ,(on 'anr 'anl)) ,(on 'anr 'anr)) anl) (Lsyl anl anr))))))
		(theorem F bll_quietOthers ((A B C O S M Vm N T class))
			(str #"(bls_order A B C O S /\ blk_isName T) /\ (blm_same (blm_span (pAdd A blf_head_frame) (pAdd A blf_assign_frame)) M Vm /\ blm_same (bla_place (blk_name A T)) Vm N) -> bll_others M N A T")
			(let ((order (on 'anl 'anl 'anl)) (name '(Lsyl anl anr)))
				(others `(syld
					(Lsyl (bll_wordsStay xSetS xSetS) (iand (iand ,order (iand ,(region-far order '(("head-frame" "assign-frame")) logged) ,(on 'anl 'anr 'anl))) ,name))
					(Lsyl (blk_else xSetS xSetS) (iand (iand ,(on 'anl 'anr 'anr) (iand (Lsyl bls_natA ,order) (iand (Lsyl anl ,(on 'anl 'anl 'anr)) (Lsyl anl ,name)))) (Lsyl anr anr)))))))
		(define F (congr-lemmas F '((bll_fits 5 #t) (bll_since 6 #t))))
		(define (open-text k)
			(str "(mem_raw_loadRel M (pAdd A blf_change) u8 (blu_at F " k #") /\ bll_fits C O F " k #" Rg) /\ ((Z = B /\ " k #" = mz) \/ (~ Z = B /\ (blk_log M A F " k #" /\ bll_since W M A C F " k ")))"))
		(theorem F bll_openC ((M A C O F Rg W Z B K I class)) (str "K = I -> (" (open-text "K") " <-> " (open-text "I") ")") (proof (by congr)))
		(theorem F bll_openAt ((W M A B C O Z F Rg K class) (bound k set))
			(str #"mem_raw_loadRel M (pAdd A blf_open) u8 Z /\ (" (open-text "K") ") -> bll_open W M A B C O Z F Rg")
			`(iand anl (!! opsUseNat k ,(on 'anr 'anl 'anr 'anl 'anr 'anl) (Lsyl (!! iex k) (mpbird (Lsyl bll_openC anrr) anlr)))))
		(theorem F bll_fitsLess ((C O F K Rg class)) #"(bll_fits C O F K (ms Rg) /\ pNat Rg) /\ pNat O -> bll_fits C O F K Rg"
			`(iand (iand ,(on 'anl 'anl 'anl 'anl) (iand ,(on 'anl 'anl 'anl 'anr 'anl) ,(on 'anl 'anr))) (iand ,(on 'anl 'anl 'anr 'anl)
				(Lsyl bll_lessTo (iand (iand (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anl 'anl 'anl 'anr 'anl)) (iand ,(on 'anl 'anr) anr)) ,(on 'anl 'anl 'anr 'anr))))))
		(theorem F bll_fitsNext ((C O F K Rg class)) #"bll_fits C O F K (ms Rg) /\ pNat Rg -> bll_fits C O F (ms K) Rg"
			(let ((k (on 'anl 'anl 'anr 'anl)))
				`(iand (iand ,(on 'anl 'anl 'anl) (iand (Lsyl pSuccNat ,k) anr)) (iand ,(on 'anl 'anr 'anl)
					(mpbid (noteqd ,(congr 'congr_paLT same (congr 'congr_blu_at same `(Lsyl bll_moveOne (iand ,k anr))))) ,(on 'anl 'anr 'anr))))))

		# --Where the change and the place are
		(define F (congr-lemmas F '((bls_order 5 #t))))
		(define newest "(pAdd F (pMul blc_size_change K))")
		(theorem F bll_newFrom ((F K A Z class)) (str #"((pNat F /\ pNat K) /\ (pNat A /\ pNat Z)) /\ ~ paLT F (pAdd A Z) -> ~ paLT " newest " A") (proof (by lia :cert ((0 1)))))
		(define fits #"bls_order A B C O S /\ bll_fits C O F K (ms Rg)")
		(define fk `(iand ,(on 'anr 'anl 'anl) ,(on 'anr 'anl 'anr 'anl)))
		(define at-new `(Lsyl anl (Lsyl blk_logNat ,fk)))
		(define new-0 `(sylc pAddNat ,at-new ,(n 0)))
		(define new-24 `(sylc pAddNat ,at-new ,(n change)))
		(define arena-end `(Lsyl blr_fieldNat (iand (Lsyl bls_natA anl) ,(n arena))))
		(theorem F bll_newIn ((A B C O S F K Rg class)) (str "(" fits #") /\ pNat Rg -> ~ paLT (pAdd (blu_at F K) mz) C /\ ~ paLT O (pAdd (blu_at F K) blc_size_change)")
			(let ((fk (up1 fk)))
				`(iand (Lsyl bll_nextFrom (iand (iand ,fk (Lsyl bls_natC anll)) ,(on 'anl 'anr 'anr 'anl)))
					(Lsyl bll_nextTo (iand (iand ,fk (iand anr (Lsyl bls_natO anll))) ,(on 'anl 'anr 'anr 'anr))))))
		# what `assign` writes for the name T, within the struct and for each name of the sink
		(def F bll_marks ((A C O T class)) class
			"blm_and (blm_span (pAdd A blf_head_frame) (pAdd A blf_assign_frame)) (blm_and (blm_span (pAdd A blf_change) (pAdd A blf_changes_end)) (blm_and (bla_place (blk_name A T)) (blm_span C O)))")
		(define F (congr-lemmas F '((bll_marks 4 #f))))
		(define frame '("head-frame" "assign-frame"))
		(define log-part '("change" "changes-end"))
		(define wide (list frame log-part '("places" "arena") '(C O)))
		(def F local bll_wide ((A C O class)) class (region-text wide))
		(theorem F bll_logMarks ((A B C O S F K Rg T class)) (str "(" fits #") /\ pNat Rg -> blm_less (bla_log A (blu_at F K)) (bll_marks A C O T)")
			`(Lsyl blm_lessAnd (iand (Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underLeft ,(region-under 'anll log-part (list log-part)))))
				(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underEnds (iand (iand (iand ,(up1 new-0) ,(up1 new-24)) (iand (Lsyl bls_natC anll) (Lsyl bls_natO anll)))
					bll_newIn)))))))))
		(theorem F bll_logMarksOf ((A B C O S F K Rg T class)) (str "((" fits #") /\ pNat Rg) /\ blk_isName T -> blm_less (bla_log A (blu_at F K)) (bll_marks A C O T)") '(Lsyl bll_logMarks anl))
		(define q-nat '(Lsyl blk_nameNat (iand (Lsyl bls_natA anl) anrl)))
		(theorem F bll_placeFrom ((Q K class)) #"pNat Q /\ ~ paLT Q K -> ~ paLT (pAdd Q mz) K" `(mpbid (noteqd ,(congr 'congr_paLT '(Lsyl blm_zero anl) same)) anr))
		(theorem F bll_placeMarks ((A B C O S T class)) #"bls_order A B C O S /\ blk_isName T -> blm_less (bla_place (blk_name A T)) (bll_marks A C O T)"
			(let* ((from `(sylc pAddNat ,q-nat ,(n 0))) (to `(sylc pAddNat ,q-nat ,(n 16))) (both `(iand ,from ,to)))
				`(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underLeft (Lsyl blm_underEnds (iand (iand ,both ,both) (iand (Lsyl ordIrrefl ,from) (Lsyl ordIrrefl ,to))))))))))
		(theorem F bll_framesMarks ((A B C O S T class)) #"bls_order A B C O S /\ blk_isName T -> blm_less (blm_span (pAdd A blf_head_frame) (pAdd A blf_assign_frame)) (bll_marks A C O T)"
			`(Lsyl blm_lessSpan (Lsyl blm_underLeft ,(region-under 'anl frame (list frame)))))
		(define sink-names (offset "blc_names"))
		(theorem F bll_inNames ((A N class)) #"pNat A /\ bls_isName N -> ~ paLT (blk_name A N) (pAdd A blf_places) /\ ~ paLT (pAdd A blf_known) (pAdd (blk_name A N) blc_size_place)"
			`(Lsyl blk_nameIn1 (iand (iand (iand anl anrl) anrr) (La1i (iani (iani (iani ,(bkM-nat (field "places")) ,(bkM-nat (field "known")))
				(Teqtr (Taddeq2 ,(bkM-mul 16 sink-names)) ,(bkM-add (field "places") (* 16 sink-names)))) ,(bkM-nat sink-names))))))
		# the 4 spans are within the spans T, whose 3rd one goes from the places to END, where IN has the place
		(define (marks-less t end in)
			(define (span s) `(Lsyl blm_lessSpan ,(region-under 'anl s t)))
			`(Lsyl blm_lessAnd (iand ,(span frame) (Lsyl blm_lessAnd (iand ,(span log-part) (Lsyl blm_lessAnd (iand
				(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underLeft (Lsyl blm_underEnds (iand
					(iand (iand (sylc pAddNat ,q-nat ,(n 0)) (sylc pAddNat ,q-nat ,(n 16))) (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA anl) ,(n (field "places")))) (Lsyl blr_fieldNat (iand (Lsyl bls_natA anl) ,(n end)))))
					(iand (Lsyl bll_placeFrom (iand ,q-nat ,(fst in))) ,(snd in))))))))
				,(span '(C O)))))))))
		(theorem F bll_marksWide ((A B C O S T class)) #"bls_order A B C O S /\ blk_isName T -> blm_less (bll_marks A C O T) (bll_wide A C O)"
			(marks-less wide arena '(Lsyl blk_inTable (iand (Lsyl bls_natA anl) anr))))
		(theorem F pub bll_marksNames ((A B C O S T class)) #"bls_order A B C O S /\ bls_isName T -> blm_less (bll_marks A C O T) (bls_marks A C O blf_assign_frame)"
			(marks-less (cons frame marks) (field "known") '(Lsyl bll_inNames (iand (Lsyl bls_natA anl) anr))))
		(theorem F bll_marksUpTo ((A B C O S T class)) #"bls_order A B C O S /\ (pNat T /\ (~ paLT T C /\ ~ paLT O T)) -> blm_less (bls_marks A C T blf_assign_frame) (bls_marks A C O blf_assign_frame)"
			(let* ((t (cons frame marks)) (span (λ (s) `(Lsyl blm_lessSpan ,(region-under 'anl s t)))) (from '(Lsyl bls_natC anl)))
				`(Lsyl blm_lessAnd (iand ,(span frame) (Lsyl blm_lessAnd (iand ,(span log-part) (Lsyl blm_lessAnd (iand ,(span '("places" "known"))
					(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underEnds
						(iand (iand (iand ,from anrl) (iand ,from (Lsyl bls_natO anl))) (iand (Lsyl ordIrrefl ,from) (Lsyl anr anrr))))))))))))))))
		# the 3 areas that `assign` needs
		(theorem F bll_nameArea ((M A N class)) #"blm_area M A blc_size_arena /\ blk_isName N -> blm_area M (blk_name A N) u10"
			(let* ((a (on 'anl 'anl 'anl 'anl)) (q `(Lsyl blk_nameNat (iand ,a (Lsyl anl anr)))) (in `(Lsyl blk_inTable (iand ,a anr))))
				`(Lsyl blk_part (iand anl (iand (iand ,q ,(n 16)) (iand (Lsyl bll_aboveA (iand (iand (iand ,a ,q) ,(n (field "places"))) ,(fst in))) ,(snd in)))))))
		(theorem F bll_newArea ((M A B C O S F K Rg class)) (str "((" fits #") /\ pNat Rg) /\ blm_area M A S -> blm_area M (blu_at F K) blc_size_change")
			`(Lsyl blk_part (iand anr (iand (iand ,(up1 (up1 at-new)) ,(n change)) (iand
				(Lsyl bll_newFrom (iand (iand ,(up1 (up1 fk)) (iand (Lsyl bls_natA (Lsyl anl anll)) ,(n arena))) (Lsyl anr (Lsyl bll_behind anll))))
				(Lsyl bll_over (iand (iand (iand ,(up1 (up1 new-24)) (Lsyl bls_natO (Lsyl anl anll))) (Lsyl bls_natEnd (Lsyl anl anll))) (iand (Lsyl anr (Lsyl bll_newIn anl)) (Lsyl bls_upOut (Lsyl anl anll))))))))))
		(theorem F bll_newApart ((A B C O S F K Rg T class))
			(str "(" fits #") /\ blk_isName T -> blm_apart (pAdd A mz) (pAdd A blc_size_arena) (pAdd (blu_at F K) mz) (pAdd (blu_at F K) blc_size_change) /\ "
				"blm_apart (pAdd (blk_name A T) mz) (pAdd (blk_name A T) blc_size_place) (pAdd (blu_at F K) mz) (pAdd (blu_at F K) blc_size_change)")
			(let* ((up `(Lsyl bll_nextFrom (iand (iand ,(up1 fk) ,(up1 arena-end)) (Lsyl anr (Lsyl bll_behind anl))))) (in '(iand (Lsyl bls_natA anll) anr)))
				`(iand (orrd ,up) (orrd (Lsyl bll_over (iand (iand (iand (sylc pAddNat (Lsyl blk_nameNat (iand (Lsyl bls_natA anll) anrl)) ,(n 16)) ,(up1 arena-end)) ,(up1 new-0)) (iand (Lsyl anr (Lsyl blk_inTable ,in)) ,up)))))))

		# --What stays
		# `blm_far` of `bll_wide` and T, from a proof P of the order
		(define (wide-far p t) (region-far p wide t))
		# the word NAME in what differs from M by STEP, `blm_same S`, FAR of S and the spans T
		(define (stays order name set step far t p)
			`(Lmpd ,p (Lsyl (blm_sameLoad blm_addSet ,set) (iand ,step (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,order) ,(n (field name)))) ,(region-far-word order name far t))))))

		# --The contract
		(define assign-steps (+ (max quiet-steps logs-steps) put-steps))
		(define (sum-steps k) (str "(pAdd " (number-text k) " (pAdd " (number-text put-steps) " N))"))
		(theorem F bll_stepsQuiet ((N class)) (str "pNat N -> ~ paLT (pAdd " (number-text assign-steps) " N) " (sum-steps quiet-steps)) (proof (by lia)))
		(theorem F bll_stepsLogs ((N class)) (str "pNat N -> ~ paLT (pAdd " (number-text assign-steps) " N) " (sum-steps logs-steps)) (proof (by lia)))
		(define call-args "(sxd_from1 (cgr_w A (cgr_w (blk_name A T) (cgr_w X (cgr_w Y mz)))))")
		(theorem F bll_argsSet ((A T X Y class)) (str #"(pNat A /\ blk_isName T) /\ (yb_bits u40 X /\ yb_bits u40 Y) -> xSet " call-args)
			`(Lsyl blr_args4 (iand ,(on 'anl 'anl) (iand (Lsyl blk_nameNat (iand ,(on 'anl 'anl) ,(on 'anl 'anr 'anl))) (iand (Lsyl anl (Lsyl anr ,(on 'anr 'anl))) (Lsyl anl (Lsyl anr ,(on 'anr 'anr))))))))
		(def F bll_back ((P L R W M A B C O S T X Y Z F Rg Wd N class) (b set) (dummy m set)) wff
			(str #"A. m (((blm_same (bll_marks A C O T) M m /\ (bla_words m (blk_name A T) X Y /\ bll_others M m A T)) /\ bll_open W m A B C O Z F Rg) -> "
				"blp_leads P L R Wd m (sxd_from1 (cgr_w A mz)) b N)"))
		(theorem F pub bll_assign ((P L R W M A B C O S T X Y Xo Yo Z F Rg Wd N class) (b set) (bound m m2 k i g j set)
				(hM "xSet M") (hA "xSet A") (hB "xSet B") (hT "xSet T") (hX "xSet X") (hY "xSet Y") (hU "xSet Xo") (hV "xSet Yo") (hZ "xSet Z") (hW "xSet Wd"))
			(str #"(blm_ready P L M A N /\ bll_back P L R W M A B C O S T X Y Z F Rg Wd N b) /\ "
				#"(((bls_order A B C O S /\ (blm_area M A S /\ mem_raw_loadRel M (pAdd A blf_opens) u8 B)) /\ (blk_isName T /\ (yb_bits u40 X /\ yb_bits u40 Y))) /\ "
				#"((bll_open W M A B C O Z F (ms Rg) /\ (bla_words M (blk_name A T) Xo Yo /\ pNat Rg)) /\ mem_raw_loadRel M (pAdd A blf_assign_frame) u8 Wd)) -> "
				"blp_ok P L R bln_assign M " call-args " b (pAdd " (number-text assign-steps) " N)")
			(let* ((ready (on 'anl 'anl)) (next (on 'anl 'anr)) (layout (pth ready 'anl 'anl)) (nat-n (pth ready 'anl 'anr)) (area (snd ready))
					(state (on 'anr 'anl)) (order (pth state 'anl 'anl)) (area-s (pth state 'anl 'anr 'anl)) (opens (pth state 'anl 'anr 'anr)) (name (pth state 'anr 'anl)) (bits (pth state 'anr 'anr))
					(open (on 'anr 'anr 'anl 'anl)) (words (on 'anr 'anr 'anl 'anr 'anl)) (nat-r (on 'anr 'anr 'anl 'anr 'anr)) (frame (on 'anr 'anr 'anr))
					(q-area `(Lsyl bll_nameArea (iand ,area ,name))) (frame-f (field "assign-frame"))
					# in the context with k, that with the case, and those with m2 and m
					(change-p (on 'anr 'anl 'anl)) (fits-p (on 'anr 'anl 'anr)) (up2 (λ (p) (up1 (up1 p)))) (up3 (λ (p) (up1 (up1 (up1 p))))) (up4 (λ (p) (up1 (up3 p))))
					(ready-with (λ (up area) `(iand (iand ,(up layout) (sylc pAddNat ,(n put-steps) ,(up nat-n))) ,area)))
					(from-m `(Lsyl blm_sameLess (iand (Lsyl bll_placeMarks (iand ,(up4 order) ,(up4 name))) ,(on 'anr 'anl))))
					(widen (λ (up same) `(Lsyl blm_sameLess (iand (Lsyl bll_marksWide (iand ,(up order) ,(up name))) ,same))))
					(table (list '("places" "arena"))) (rest-t (list (list "stop" "places")))
					# behind the step to m2, SAME1 of it; at the end of the case OTHERS stay, and END gives the log
					(put-from (λ (same1 others end)
						(define area2 `(Lsyl (blm_sameArea hA (xSetN ,(bkM-nat arena))) (iand ,same1 ,(up3 area))))
						(define far (wide-far (up3 order) (list (list "assign-frame" "args"))))
						`(Lsyl (!! bla_put m xSetS hA blm_addSet hX hY hW)
							(iand (iand (iand ,(up3 layout) ,(up3 nat-n)) ,area2) (iand
								(!! iald m (exp (Lmpd (iand (iand (Lsyl blm_sameThen (iand ,(up1 same1) ,from-m)) (iand ,(on 'anr 'anr) ,others))
									,(end `(Lsyl blm_sameThen (iand ,(up1 same1) ,from-m)) (mps 'blk_sameTable `(iand (Lsyl bls_natA ,(up4 order)) ,(up4 name)) (on 'anr 'anl)))) (Lsyl (!! eal m) ,(up4 next)))))
								(iand (iand (Lsyl bll_nameArea (iand ,area2 ,(up3 name))) ,(up3 bits))
									(iand ,(stays (up3 order) "assign-frame" 'hW (widen up3 same1) far (list (list "assign-frame" "args")) (up3 frame))
										(orrd (Lsyl bll_placeFrom (iand (Lsyl blk_nameNat (iand (Lsyl bls_natA ,(up3 order)) (Lsyl anl ,(up3 name)))) (Lsyl anl (Lsyl blk_inTable (iand (Lsyl bls_natA ,(up3 order)) ,(up3 name))))))))))))))
					# the word `open` at the end
					(open-stays (λ (all) (stays (up4 order) "open" 'hZ (widen up4 all) (wide-far (up4 order) (list (list "stop" "change"))) (list (list "stop" "change")) (up4 (fst open)))))
					(less (λ (lemma p) `(Lmpd ,p (Lsyl (!! blr_upto g j hM) (iand (Lsyl bll_argsSet (iand (iand (Lsyl bls_natA ,(up2 order)) ,(up2 name)) ,(up2 bits))) (iand (sylc pAddNat ,(n assign-steps) ,(up2 nat-n)) (Lsyl ,lemma ,(up2 nat-n))))))))
					(table-far (λ (order) (region-far order table rest-t))))
				`(Lmpd ,(snd open) (!! opsElim k (exp (Lmpd ,(on 'anr 'anr) (eord
					(exp ,(less 'bll_stepsQuiet `(Lsyl (!! bla_quiet m2 hM hA blm_addSet hX hY hZ) (iand ,(ready-with up2 (up2 area)) (iand
						(!! iald m2 (exp ,(put-from `(Lsyl blm_sameLess (iand (Lsyl bll_framesMarks (iand ,(up3 order) ,(up3 name))) anr))
							`(Lsyl bll_quietOthers (iand (iand ,(up4 order) ,(up4 name)) (iand anlr ,(on 'anr 'anl))))
							(λ (all place) `(Lsyl (!! bll_openAt i) (iand ,(open-stays all) (iand
								(iand ,(stays (up4 order) "change" 'blm_addSet place (table-far (up4 order)) rest-t
										(stays (up4 order) "change" 'blm_addSet 'anlr (region-far (up4 order) '(("head-frame" "assign-frame")) (list (list "stop" "pos"))) (list (list "stop" "pos")) (up3 change-p)))
									(Lsyl bll_fitsLess (iand (iand ,(up3 fits-p) ,(up4 nat-r)) (Lsyl bls_natO ,(up4 order)))))
								(orld ,(up2 'anr)))))))))
						(iand (iand (Lsyl blm_baseBits ,(up2 q-area)) ,(up2 bits)) (iand ,(up2 (fst open)) (mpbird ,(congr 'congr_mem_raw_loadRel same same same '(Lsyl anl anr)) ,(up2 opens)))))))))
					(exp ,(let* ((fits-o `(iand ,(up1 order) ,fits-p))
							(logged `(iand (iand ,(up3 fits-o) (iand ,(up4 name) ,(up2 '(Lsyl anr anr)))) (iand (iand (Lsyl anl anlr) (Lsyl anl (Lsyl anr anlr))) (iand ,(on 'anr 'anl) ,(up4 words))))))
						(less 'bll_stepsLogs `(Lsyl (!! bla_logs m2 hM hA blm_addSet blm_addSet hX hY hZ hB hU hV) (iand ,(ready-with up2 (up2 area)) (iand
							(!! iald m2 (exp ,(put-from `(Lsyl blm_sameLess (iand (Lsyl bll_logMarksOf (iand (iand ,(up2 fits-o) ,(up3 nat-r)) ,(up3 name))) (Lsyl anl anr)))
								`(Lsyl bll_addedOthers ,logged)
								(λ (all place) `(Lsyl (!! bll_openAt i) (iand ,(open-stays all) (iand
									(iand (mpbird ,(congr 'congr_mem_raw_loadRel same same same `(Lsyl blk_atNext (iand (Lsyl anl (Lsyl anl ,(up3 fits-p))) (Lsyl anl (Lsyl anr (Lsyl anl ,(up3 fits-p)))))))
											,(stays (up4 order) "change" 'blm_addSet place (table-far (up4 order)) rest-t '(Lsyl anr (Lsyl anr anlr))))
										(Lsyl bll_fitsNext (iand ,(up3 fits-p) ,(up4 nat-r))))
									(orrd (iand ,(up2 '(Lsyl anl anr)) (Lsyl (bll_added hT hU hV) ,logged))))))))))
							(iand (iand (iand ,(up2 q-area) (Lsyl bll_newArea (iand (iand ,(up1 fits-o) ,(up2 nat-r)) ,(up2 area-s)))) ,(up2 bits))
								(iand (iand (iand ,(up2 (fst open)) ,(up2 opens)) (iand (Lsyl anl anr) ,(up1 change-p)))
									(iand ,(up2 words) (Lsyl bll_newApart (iand ,(up1 fits-o) ,(up2 name)))))))))))))))))))
))
