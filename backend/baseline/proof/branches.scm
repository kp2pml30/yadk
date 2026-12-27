# A branch as a whole: its start, the 1st arm, the blocks at its end, the start of the 2nd arm, that undoes the changes, and the 2nd arm
(define-library (backend baseline proof branches)
	(import (owl toplevel)
		(core file)
		(only (core mm1) with-dummies)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof relate) core-of writes)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof pushes) F) backend/baseline/proof/pushes:))
	(export F at-terms)
	(begin
		(define F (unit "backend/baseline/proof/branches"))
		(import-unit F backend/baseline/proof/pushes:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define same '(La1i mEqId))
		# words with blanks between them
		(define (sp . xs) (foldr (λ (x r) (if r (str x " " r) x)) #false xs))

		# --The shapes
		(define (goal block m steps) (sp "blp_ok P L R" block m "(sxd_from1 (cgr_w A mz)) b" steps))
		(define (all v m g i q h s d w z f r hw k) (sp "blr_all J" v "Vf" m "A B C O S" g i q h s d w z f r hw "Ls Ad Nb" k))
		(define (from m g i h s d w z f r bw is js y un) (sp "blr_from J Vf" m "A B C O S" g i h s d w z f r "Ls Ad Nb Zs Dp Ev Lo Co Cc Cb" bw is js y un))
		(define (till m g i h w z f bl bw y js un rr nc steps)
			(sp "blr_till J Vf" m "A B C O S" g i h w z f "Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb" bl bw y js un rr nc "P L R" steps "b"))
		(define (kept z y m n) (sp "blr_kept A B S" z "Eh" y m n))
		(define (ready m steps) (sp "blm_ready P L" m "A" steps))
		(define (tied m w f e) (str "pr " m " (pr " w " (pr " f " " e ")) e. Br"))
		(define first-item "(pr (blt_with Fi E X) Is)")
		(define (bodied m z bw is js y un q g) (sp "blr_body" m "A C S" z "Zs Dp Ev Lo Co Cc Cb" bw is js y un q g))
		(define at-item (λ (m) (str "(blr_work " m #" A S Fi E X /\ blr_allowed " m " A S Dp Fi E X)")))
		(define outer "J Vf M A B C O S G I H Sr D W Z F Rg Ls Ad Nb Zs Dp Ev Lo Co Cc Cb Bw Is Js Y Un")
		(define (from-parts v k q) (str (all v "M" "G" "I" q "H" "Sr" "D" "W" "Z" "F" "Rg" "mz" k) #" /\ " (bodied "M" "Z" "Bw" "Is" "Js" "Y" "Un" q "Rg")))
		(def F blr_from ((J Vf M A B C O S G I H Sr D W Z F Rg Ls Ad Nb Zs Dp Ev Lo Co Cc Cb Bw Is Js Y Un class) (dummy v k q set)) wff
			(str "E. v E. k E. q (" (from-parts "v" "k" "q") ")"))
		(define (till-text m s d g e y)
			(str "(" (from m "G" "Ij" "H" s d "W" "Z" "F" g "Bw" "Js" "Js" y "Un") #" /\ (" (kept "Z" "Y" "M" m) #" /\ (pNat " e #" /\ pAdd " g " " e " = Rr))) -> "
				(goal "Bl" m (str "(pAdd (pAdd Nc (pMul Ku " e ")) N)"))))
		(def F blr_till ((J Vf M A B C O S G Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Bl Bw Y Js Un Rr Nc P L R N class) (b set) (dummy m s d g e y set)) wff
			(str "A. m A. s A. d A. g A. e A. y (" (till-text "m" "s" "d" "g" "e" "y") ")"))
		(define (works-text m g)
			(str "((" (ready m "N") #" /\ " (at-item m) #") /\ (" (from m "G" "I" "H" "Sr" "D" "W" "Z" "F" g "u1" "Is" first-item "Y" "Un") #" /\ "
				(till m "G" "Ij" "H" "W" "Z" "F" "bln_ended" "u1" "Y" "Js" "(blm_and Un Xb)" g "Nc" "N") ")) -> " (goal "bln_go" m "(pAdd Na N)")))
		(def F blr_works ((J Vf A B C O S G I Ij H Sr D W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Un Fi E X Is Js Xb Na Nc P L R N class) (b set) (dummy m g set)) wff
			(str "A. m A. g (" (works-text "m" "g") ")"))
		(define (nexts-text m g)
			(str "(" (ready m "N") #" /\ (" (from m "G" "I" "H" "Sr" "D" "W" "Z" "F" g "u1" "Is" "Is" "Y" "Un") #" /\ "
				(till m "G" "Ij" "H" "W" "Z" "F" "bln_ended" "u1" "Y" "Js" "(blm_and Un Xb)" g "Nc" "N") ")) -> " (goal "bln_next" m "(pAdd Na N)")))
		(def F blr_nexts ((J Vf A B C O S G I Ij H Sr D W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Un Is Js Xb Na Nc P L R N class) (b set) (dummy m g set)) wff
			(str "A. m A. g (" (nexts-text "m" "g") ")"))
		(define (gaps-text m g a s d y z)
			(str "(" (ready m z) #" /\ (" (from m a "I" "H" s d "W" "Z" "F" g "mz" "Is" "Is" y "Un") #" /\ A. c "
				(till m "c" "Ij" "H" "W" "Z" "F" "bln_next" "mz" y "Js" "(blm_and Un Xb)" g "Nc" z) ")) -> " (goal "bln_next" m (str "(pAdd Na " z ")"))))
		(def F blr_gaps ((J Vf A B C O S I Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Un Is Js Xb Na Nc P L R class) (b set) (dummy m g a s d y c z set)) wff
			(str "A. m A. g A. a A. s A. d A. y A. z (" (gaps-text "m" "g" "a" "s" "d" "y" "z") ")"))
		(define (closes-text m u g a s d y r z)
			(let ((at (λ (m bw) (from m a "I" "H" s d "W" "Z" "F" g bw r r y u))))
				(str "(" (ready m z) #" /\ (" (at m "u1") #" /\ A. n ((" (at "n" "mz") #" /\ " (kept "Z" y m "n") ") -> " (goal "bln_next" "n" z) "))) -> " (goal "bln_ended" m (str "(pAdd Ke " z ")")))))
		(def F blr_closes ((J Vf A B C O S I H W Z F Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Ke P L R class) (b set) (dummy m n u g a s d y r z set)) wff
			(str "A. m A. u A. g A. a A. s A. d A. y A. r A. z (" (closes-text "m" "u" "g" "a" "s" "d" "y" "r" "z") ")"))
		(define (meets-text m u g a s d y z)
			(let ((at (λ (m is) (from m a "I" "H" s d "W" "Z" "F" g "mz" is first-item y u))))
				(str "(" (ready m z) #" /\ (" (at m first-item) #" /\ A. n ((" (at "n" "Is") #" /\ (" (at-item "n") #" /\ " (kept "Z" y m "n") ")) -> "
					(goal "bln_second_arm" "n" z) "))) -> " (goal "bln_next" m (str "(pAdd Km " z ")")))))
		(def F blr_meets ((J Vf A B C O S I H W Z F Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Fi E X Is Km P L R class) (b set) (dummy m n u g a s d y z set)) wff
			(str "A. m A. u A. g A. a A. s A. d A. y A. z (" (meets-text "m" "u" "g" "a" "s" "d" "y" "z") ")"))

		# --The starts of the arms
		(define opened '(("open" "opens-end")))
		(define armed '(("body" "last-block") ("gen" "opens") ("open" "opens-end") ("places" "arena")))
		(define next-end "(pAdd Z blc_size_branch)")
		(def F blr_opening ((A B C S Z class)) class (str "blm_and (blt_writes A B C S) (blm_and " (region-text opened) " (blm_span Z C))"))
		(def F blr_arming ((A B C S class)) class (str "blm_and (blt_writes A B C S) " (region-text armed)))
		(define (again-word name) (str "(mem_raw_loadRel M (pAdd A blf_" name ") u8 u -> mem_raw_loadRel N (pAdd A blf_" name ") u8 u)"))
		(def F blr_again ((M N A class) (dummy n x y u set)) wff
			(str #"A. n A. x A. y ((blk_isName n /\ ~ bls_isName n) -> bla_words M (blk_name A n) x y -> bla_words N (blk_name A n) x y) /\ "
				"A. u (" (again-word "scope") #" /\ " (again-word "wide") ")"))
		(define opens-given
			(str #"((blm_ready P L M A N /\ blr_item M A S Fi E X) /\ (blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K /\ blt_fork Vf Ls Xc Jc I In Im)) /\ "
				#"((blr_between B C Z /\ blr_between B C " next-end #") /\ ((pAdd I Q = pAdd In Qn /\ (pNat Qn /\ ~ paLT Qn blc_most_octets)) /\ (Rg = ms Rn /\ pNat Rn)))"))
		(define opens-then
			(str "A. m A. v A. k A. w A. f A. e ((" (all "v" "m" "G" "In" "Qn" "(blo_and H e)" "Sa" "Da" "w" next-end "f" "Rn" "mz" "k") #" /\ "
				#"((blm_same (blr_opening A B C S Z) M m /\ blr_blocks M m A Nb) /\ " (tied "m" "w" "f" "e") ")) -> " (goal "bln_next" "m" "N") ")"))
		(define opens-args "(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Fi E X Xc Jc Sa Da In Im Qn Rn Br Ko Bl P L R N class)")
		(def F blr_opens ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Fi E X Xc Jc Sa Da In Im Qn Rn Br Ko Bl P L R N class) (b set) (dummy m v k w f e set)) wff
			(str "(" opens-given #") /\ " opens-then " -> " (goal "Bl" "M" "(pAdd Ko N)")))
		(define (arms-post m n v k q)
			(str (all v n "G" "Im" q "H" "Sb" "Db" "W" "Z" "F" "Rn" "mz" k) #" /\ ((blm_same (blr_arming A B C S) " m " " n #" /\ blr_blocks " m " " n #" A Nb) /\ "
				"(blr_again M " n #" A /\ mem_raw_loadRel " n " (pAdd A blf_body) u8 u1))"))
		(define (arms-text m v k q w f e a s d g x)
			(str "((" (ready m "N") #" /\ (pNat " x #" /\ pAdd " g " " x #" = Rn)) /\ ((" (all v m a "Im" q (str "(blo_and H " e ")") s d w next-end f g "mz" k) #" /\ " (tied m w f e) #") /\ "
				"A. n A. o A. r ((" (arms-post m "n" "o" "r" q)") -> " (goal "bln_go" "n" "N") "))) -> " (goal "bln_second_arm" m (str "(pAdd (pAdd Ka (pMul Ku " x ")) N)"))))
		(def F blr_arms ((J Vf M A B C O S G Im H Sb Db W Z F Ls Ad Nb Rn Br Ka Ku P L R N class) (b set) (dummy m n v k q w f e a s d g x o r set)) wff
			(str "A. m A. v A. k A. q A. w A. f A. e A. a A. s A. d A. g A. x (" (arms-text "m" "v" "k" "q" "w" "f" "e" "a" "s" "d" "g" "x") ")"))
		(define (stays-text m n x) (str "blm_same (blr_inner A B S Z) " m " " n " -> pr " m " " x " e. Br -> pr " n " " x " e. Br"))
		(def F blr_stays ((A B S Z Br class) (dummy m n x set)) wff (str "A. m A. n A. x (" (stays-text "m" "n" "x") ")"))
		(define (gens-text g) (str "mem_raw_loadRel M (pAdd A blf_gen) u8 " g #" /\ mem_raw_loadRel N (pAdd A blf_gen) u8 " g))
		(def F blr_sameGen ((M N A class) (dummy g set)) wff (str "E. g (" (gens-text "g") ")"))
		(define (undoes-text m n o x y)
			(str "(blm_same (blr_arming A B C S) " n " " o #" /\ blr_blocks " n " " o " A Nb) -> (((pr " m " " y #" e. Ev /\ pr " y " (pr " m " " n #") e. Eh) /\ (blr_again " m " " o #" A /\ blr_sameGen " m " " o " A)) -> "
				"(pr " o " " y #" e. Ev /\ pr " y " (pr " m " " o #") e. Eh)) /\ ((blr_again " m " " o #" A /\ (pr " m " " x #" e. Lo /\ pr " x " " y " e. Cr)) -> (pr " n " " y " e. Lo -> pr " o " " y " e. Lo))"))
		(def F blr_undoes ((A B C S Nb Ev Eh Lo Cr class) (dummy m n o x y set)) wff (str "A. m A. n A. o A. x A. y (" (undoes-text "m" "n" "o" "x" "y") ")"))
		(define (links-text m n o y z) (str "(pr " y " (pr " m " " n #") e. Eh /\ pr " z " (pr " n " " o ") e. Eh) -> pr " y " (pr " m " " o ") e. Eh"))
		(def F blr_links ((Eh class) (dummy m n o y z set)) wff (str "A. m A. n A. o A. y A. z (" (links-text "m" "n" "o" "y" "z") ")"))
		(define (finer-text m n y) (str "pr " y " (pr " m " " n ") e. Eg -> pr " y " (pr " m " " n ") e. Eh"))
		(def F blr_finer ((Eg Eh class) (dummy m n y set)) wff (str "A. m A. n A. y (" (finer-text "m" "n" "y") ")"))

		# --What stays from the end of the 1st arm to the 2nd one: all that is behind the stack may change
		(define (at-field order name) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA ,order) ,(n (if (number? name) name (field name))))))
		(define behind '(("blocks" "args") ("places" End)))
		(define keeps #"(bls_order A B C O S /\ blm_same (blr_behind A S) M N)")
		# from a proof P of the word at NAME in M, that in N, where ORDER and SAME are proved and WORDS has it
		(define (word-stays order kept words) (λ (name p) `(Lmpd ,p (Lsyl (!! blt_loadStays x blm_addSet) (iand ,kept (iand ,(at-field order name) ,(region-far-word order name (region-far order behind words) words)))))))
		(define item-words '(("stop" "current")))
		(define work-words '(("current" "records")))
		(theorem F blr_itemKeep ((M N A B C O S Fi E X class) (bound p t x set)) (str keeps " -> blr_item M A S Fi E X -> blr_item N A S Fi E X")
			(let ((stays (word-stays (on 'anl 'anl) (on 'anl 'anr) item-words)))
				(named `(!! eximd p (!! eximd t (exp (iand (iand ,(stays "item" (on 'anr 'anl 'anl)) ,(on 'anr 'anl 'anr))
					(Lmpd ,(on 'anr 'anr) (Lsyl blt_work_keep (iand ,(on 'anl 'anr) ,(on 'anr 'anl 'anr)))))))))))
		(define (current f) (+ (field "current") (offset (str "blf_work_" f))))
		(define (current-text f) (str "pNat A -> pAdd (pAdd A blf_current) blf_work_" f " = pAdd A " (number-text (current f))))
		(theorem F blr_currentFront ((A class)) (current-text "front") (proof (by lia)))
		(theorem F blr_currentList ((A class)) (current-text "list") (proof (by lia)))
		(theorem F blr_currentShift ((A class)) (current-text "shift") (proof (by lia)))
		(theorem F blr_armHighKeep ((M N A B C O S Fi E X class) (bound l s x set)) (str keeps " -> blr_high M A S Fi E X -> blr_high N A S Fi E X")
			(let* ((o (on 'anl 'anl)) (k (on 'anl 'anr)) (oo (on 'anl 'anl 'anl)) (kk (on 'anl 'anl 'anr)) (a `(Lsyl bls_natA ,oo))
					(eq (λ (lemma) (congr 'congr_mem_raw_loadRel same `(Lsyl ,lemma ,a) same same)))
					(stays (word-stays oo kk work-words)) (moved (λ (f lemma p) `(mpbird ,(eq lemma) ,(stays (current f) `(mpbid ,(eq lemma) ,p)))))
					(free `(Lsyl blr_behindFree (iand ,oo (iand ,(at-field oo "stack") (Lsyl blm_addLe (iand (iand (iand ,a ,(n (field "stack"))) ,(n (field "blocks"))) (La1i ,(le (field "stack") (field "blocks"))))))))))
				(named `(exp (iand ,((word-stays o k item-words) "item" (on 'anr 'anl))
					(iand (Lmpd ,(on 'anr 'anr 'anl) (Lsyl blt_head_keep (iand ,k ,(region-far o behind work-words))))
						(Lmpd ,(on 'anr 'anr 'anr) (orimd (La1i Lid) (!! eximd l (!! eximd s (exp (iand
							(iand ,(moved "front" 'blr_currentFront (on 'anr 'anl 'anl))
								(iand ,(moved "list" 'blr_currentList (on 'anr 'anl 'anr 'anl)) ,(moved "shift" 'blr_currentShift (on 'anr 'anl 'anr 'anr))))
							(iand (Lmpd ,(on 'anr 'anr 'anl) (Lsyl blt_words_keep (iand ,kk (Lsyl blm_farLeft (iand (La1i (ax_mp tru blr_farApart)) ,free))))) ,(on 'anr 'anr 'anr))))))))))))))
		(theorem F blr_workKeep ((M N A B C O S Fi E X class)) (str keeps " -> blr_work M A S Fi E X -> blr_work N A S Fi E X")
			(named '(orimd (anim2d (!! blr_itemKeep p t x)) (anim2d (!! blr_armHighKeep l s x)))))
		(define placed #"mem_raw_loadRel M (pAdd A blf_top) u8 p -> blr_mayBe M A S Dp Fi E X p")
		(theorem F blr_armAllowedAll ((M A S Dp Fi E X class) (bound p set)) (str "blr_allowed M A S Dp Fi E X -> A. p (" placed ")") (named 'Lid))
		(theorem F blr_armAllowedC ((M A S Dp Fi E X class) (p r set)) "p = r -> (blr_mayBe M A S Dp Fi E X p <-> blr_mayBe M A S Dp Fi E X r)" (proof (by congr)))
		(theorem F blr_topHas ((M A S Zs Dp Is class) (bound p q set)) "blr_coming M A S Zs Dp Is -> E. p mem_raw_loadRel M (pAdd A blf_top) u8 p"
			(named '(!! eximi p (!! eex q (Lsyl anl (Lsyl anl anl))))))
		(theorem F blr_allowedAt ((M N A B C O S Dp Fi E X class) (p set) (bound r x set))
			(str "((" keeps #" /\ blr_allowed M A S Dp Fi E X) /\ mem_raw_loadRel N (pAdd A blf_top) u8 p) /\ mem_raw_loadRel M (pAdd A blf_top) u8 r -> blr_mayBe N A S Dp Fi E X p")
			`(mpbird (Lsyl blr_armAllowedC (sylc abp_loadUniq ,(on 'anl 'anr) ,((word-stays (on 'anl 'anl 'anl 'anl) (on 'anl 'anl 'anl 'anr) '(("top" "stack"))) "top" 'anr)))
				(Lmpd (Lmpd anr (Lsyl (!! eal r) (Lsyl (!! blr_armAllowedAll r) ,(on 'anl 'anl 'anr)))) (Lsyl blr_mayKeep ,(on 'anl 'anl 'anl)))))
		(theorem F blr_armAllowedKeep ((M N A B C O S Zs Dp Is Fi E X class) (bound p r q x set)) (str keeps #" /\ (blr_coming M A S Zs Dp Is /\ blr_allowed M A S Dp Fi E X) -> blr_allowed N A S Dp Fi E X")
			(named `(!! iald p (exp (!! opsUse r (Lsyl (!! blr_topHas r q) ,(on 'anl 'anr 'anl))
				(Lsyl (!! blr_allowedAt r x) (iand (iand (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anl 'anr 'anr)) ,(on 'anl 'anr)) anr)))))))

		# --The rooms: all changes are free again, and so is the branch
		(theorem F blr_moreRoom ((I K Q X R class)) #"((pNat I /\ pNat K) /\ (pNat Q /\ pNat X)) /\ (pAdd Q X = R /\ ~ paLT Q (pAdd I K)) -> ~ paLT R (pAdd I K)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blr_paysMore ((C K Is Q X R class) (bound i set)) #"(pNat K /\ (pNat Q /\ pNat X)) /\ pAdd Q X = R -> blr_pays C K Is Q -> blr_pays C K Is R"
			(named `(!! eximd i (exp (iand anrl (Lsyl blr_moreRoom (iand (iand (iand ,(on 'anr 'anl 'anl) ,(on 'anl 'anl 'anl)) ,(on 'anl 'anl 'anr)) (iand ,(on 'anl 'anr) anrr))))))))
		(define rooms-half #"(blr_pays Co blc_most_octets Js Q /\ blr_pays Cc blc_most_changes Js Rg)")
		(define (rooms-of r) (str rooms-half #" /\ ((pNat " r #" /\ pAdd Z " r #" = C) /\ blr_pays Cb blc_branch_slack Js " r ")"))
		(theorem F blr_roomsSet ((C Z Co Cc Cb Js Q Rg class) (bound r set)) (str (rooms-of "r") " -> blr_rooms C Z Co Cc Cb Js Q Rg") (named '(iand anl (Lsyl (!! iex r) anr))))
		(theorem F blr_roomsC ((C Z Co Cc Cb Js Q Rg U class) (r set)) (str "r = U -> ((" (rooms-of "r") ") <-> (" (rooms-of "U") "))") (proof (by congr)))
		(theorem F blr_roomsOf ((C Z Co Cc Cb Js Q Rg U class) (bound r set) (hU "xSet U")) (str (rooms-of "U") " -> blr_rooms C Z Co Cc Cb Js Q Rg")
			`(ax_mp tru ,(wits '((r hU)) `(mpbid (imeqd (Lsyl blr_roomsC ,(at 1 1)) (La1i Lbiid)) (La1i (!! blr_roomsSet r))))))
		(theorem F blr_roomsPlace ((Z X K C class)) #"(pNat Z /\ (pNat X /\ pNat K)) /\ pAdd (pAdd Z K) X = C -> pAdd Z (pAdd X K) = C" (proof (by lia :cert ((0 1)))))
		(theorem F blr_roomsBack ((C Z Co Cc Cb Js Q Rg X Rn class) (bound r i t set))
			(str #"(pNat Z /\ ((pNat Rg /\ pNat X) /\ pAdd Rg X = Rn)) /\ blr_rooms C " next-end #" Co Cc Cb Js Q Rg -> blr_rooms C Z Co Cc Cb Js Q Rn")
			(let ((r (on 'anr 'anl 'anl)) (size (n (offset "blc_size_branch"))))
				(named `(Lmpd ,(on 'anr 'anr) (!! opsElim r (exp (Lsyl (!! blr_roomsOf t blm_addSet) (iand
					(iand ,(on 'anl 'anr 'anl 'anl) (Lmpd ,(on 'anl 'anr 'anl 'anr) (Lsyl (!! blr_paysMore i) (iand (iand ,(n (offset "blc_most-changes")) ,(on 'anl 'anl 'anr 'anl)) ,(on 'anl 'anl 'anr 'anr)))))
					(iand (iand (sylc pAddNat ,r ,size) (Lsyl blr_roomsPlace (iand (iand ,(on 'anl 'anl 'anl) (iand ,r ,size)) ,(on 'anr 'anl 'anr))))
						(Lmpd anrr (Lsyl (!! blr_paysMore i) (iand (iand ,(n (offset "blc_branch-slack")) (iand ,r ,size)) (La1i mEqId)))))))))))))

		# --The spans of the 2 starts among the others
		(define (less-all ps) (foldr (λ (p r) (if r `(Lsyl blm_lessAnd (iand ,p ,r)) p)) #false ps))
		(define blocks '("arena" B))
		(define walked '(("item" "rank") ("top" "blocks") ("body" "last-block") ("open" "opens-end") (B C)))
		(define struct '(("stop" "arena")))
		# all that a row of rank 0 may write, as WRAP puts the spans of `blt_writes` in what is wanted
		(define (writes-less p wrap)
			`(Lsyl blm_lessAnd (iand ,(less-all (map (λ (s) `(Lsyl blm_lessSpan ,(wrap `(Lsyl blm_underLeft ,(region-under p s writes))))) writes))
				(Lsyl blm_lessSpan ,(wrap `(Lsyl blm_underRight ,(region-under p blocks (list blocks))))))))
		(define between-z #"(bls_order A B C O S /\ blr_between B C Z)")
		(define z-nat (on 'anr 'anl))
		(theorem F blr_openedLess ((A B C O S Z class)) (str between-z " -> blm_less (blm_span Z C) (blm_span B C)")
			(let ((b '(Lsyl bls_natB anl)) (c '(Lsyl bls_natC anl)))
				`(Lsyl blm_lessSpan (Lsyl blm_underEnds (iand (iand (iand ,z-nat ,c) (iand ,b ,c)) (iand ,(on 'anr 'anr 'anl) (Lsyl ordIrrefl ,c)))))))
		(theorem F blm_lessThen ((S T R class) (bound x y set)) #"blm_less S T /\ blm_less T R -> blm_less S R"
			(named `(!! iald x (!! iald y (exp (Lsyl blm_underLess (iand (Lsyl (!! blm_lessAt1 x y) (iand anll anr)) anlr)))))))
		(theorem F blr_openingWalks ((A B C O S Z class)) (str between-z " -> blm_less (blr_opening A B C S Z) (blr_walks A B C S)")
			(named (less-all (list (writes-less 'anl (λ (p) `(Lsyl blm_underLeft ,p)))
				`(Lsyl blm_lessSpan (Lsyl blm_underRight ,(region-under 'anl (car opened) walked)))
				`(Lsyl (!! blm_lessThen x y) (iand (Lsyl blr_openedLess Lid) (Lsyl blm_lessRight ,(region-less 'anl '((B C)) walked))))))))
		(theorem F blr_openingBehind ((A B C O S Z class)) (str between-z " -> blm_less (blr_opening A B C S Z) (blr_behind A S)")
			(named (less-all (list '(Lsyl blr_writesBehind anl) (region-less 'anl opened behind)
				`(Lsyl (!! blm_lessThen x y) (iand (Lsyl blr_openedLess Lid) ,(region-less 'anl '((B C)) behind)))))))
		(theorem F blr_structInner ((A B C O S Z class)) (str "bls_order A B C O S -> blm_less " (region-text struct) " (blr_inner A B S Z)")
			(let ((start (at-field 'Lid "stop")) (b '(Lsyl bls_natB Lid)))
				(named `(Lsyl blm_lessSpan (Lsyl blm_underLeft (Lsyl blm_underEnds (iand (iand (iand ,start ,(at-field 'Lid (offset "blc_size_arena"))) (iand ,start ,b))
					(iand (Lsyl ordIrrefl ,start) ,(on 'anr 'anl 'anl)))))))))
		(define (in-struct p spans) `(Lsyl (!! blm_lessThen x y) (iand ,(region-less p spans struct) (Lsyl blr_structInner ,p))))
		(theorem F blr_openingInner ((A B C O S Z class)) (str between-z " -> blm_less (blr_opening A B C S Z) (blr_inner A B S Z)")
			(let ((end '(Lsyl bls_natEnd anl)))
				(named (less-all (list '(Lsyl blr_innerWrites Lid) (in-struct 'anl opened)
					`(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underEnds (iand (iand (iand ,z-nat (Lsyl bls_natC anl)) (iand ,z-nat ,end)) (iand (Lsyl ordIrrefl ,z-nat) (Lsyl bls_upAll anl)))))))))))
		(theorem F blr_armingInner ((A B C O S Z class)) (str between-z " -> blm_less (blr_arming A B C S) (blr_inner A B S Z)")
			(named (less-all (cons '(Lsyl blr_innerWrites Lid) (map (λ (s) (in-struct 'anl (list s))) armed)))))
		(theorem F blr_armingBehind ((A B C O S class)) "bls_order A B C O S -> blm_less (blr_arming A B C S) (blr_behind A S)"
			(named (less-all (cons 'blr_writesBehind (map (λ (s) (region-less 'Lid (list s) behind)) armed)))))
		(define body-words '(("body" "last-block")))
		(theorem F blr_openingBody ((M N A B C O S Z X class) (bound x y set))
			(str "(" between-z #" /\ blm_same (blr_opening A B C S Z) M N) /\ mem_raw_loadRel M (pAdd A blf_body) u8 X -> mem_raw_loadRel N (pAdd A blf_body) u8 X")
			(let* ((order (on 'anl 'anl 'anl)) (far (λ (s) (region-far order s body-words))) (both (λ (p q) `(Lsyl blm_farAnd (iand ,p ,q)))))
				(named `(Lmpd anr (Lsyl (!! blt_loadStays x blm_addSet) (iand ,(on 'anl 'anr) (iand ,(at-field order "body") ,(region-far-word order "body"
					(both (both (far writes) (far (list blocks))) (both (far opened) `(Lsyl blm_farLeft (iand ,(far '((B C))) (Lsyl blr_openedLess ,(on 'anl 'anl)))))) body-words))))))))

		# --From a shape for all its variables to that for terms: NAME_all, NAME_c and NAME_in are the steps to NAME. INNER are those that TEXT binds itself
		(define (big v) (str "W" (symbol->string v)))
		(define (ands ps) (foldr (λ (p r) (if r `(iand ,p ,r) p)) #false ps))
		(define (sym . xs) (string->symbol (apply str xs)))
		(define (at-terms F name params sets head vars inner text)
			(let* ((d (length vars)) (within (if (null? inner) '() `((bound ,@inner set)))) (smalls (map symbol->string vars)) (bigs (map big vars)) (big-names (map string->symbol bigs)) (hs (map (λ (v) (sym "h" (symbol->string v))) vars))
					(all (sym name "_all")) (c (sym name "_c")) (in (sym name "_in")) (binders `((,@params ,@big-names class) ,@sets))
					(given (zip (λ (h b) (list h (str "xSet " b))) hs bigs))
					(F (add-theorem F all `((,@params class) ,@sets (bound ,@vars set) ,@within)
						(str head " -> " (foldr (λ (v r) (str "A. " v " " r)) (str "(" (apply text smalls) ")") smalls)) (named 'Lid)))
					(F (add-theorem F c `(,(car binders) ,@sets (,@vars set) ,@within)
						(str (foldr (λ (e r) (if r (str e #" /\ (" r ")") e)) #false (zip (λ (v b) (str v " = " b)) smalls bigs)) " -> ((" (apply text smalls) ") <-> (" (apply text bigs) "))")
						'(:steps (by congr))))
					(F (add-theorem F in `(,(car binders) ,@sets (bound ,@vars set) ,@within ,@given) (str head " -> (" (apply text bigs) ")")
						(wits (zip (λ (v h) (list v h)) vars hs) `(mpbid (Lsyl ,c ,(ands (map (λ (i) (at d i)) (iota 1 1 (+ d 1)))))
							,(fold (λ (p v) `(Lsyl (!! eal ,v) ,p)) `(Lsyl (!! ,all ,@vars ,@inner) ,(up d)) vars))))))
				(add-theorem F (sym name) `(,@binders ,@within ,@given) (str head " -> (" (apply text bigs) ")") (with-dummies ,(names-of d) `(,in ,@hs)))))
		(define b-set '((b set)))
		(define F (at-terms F "blr_worksAt" '(J Vf A B C O S G I Ij H Sr D W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Un Fi E X Is Js Xb Na Nc P L R N) b-set
			"blr_works J Vf A B C O S G I Ij H Sr D W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Un Fi E X Is Js Xb Na Nc P L R N b" '(m g) '() works-text))
		(define F (at-terms F "blr_nextsAt" '(J Vf A B C O S G I Ij H Sr D W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Un Is Js Xb Na Nc P L R N) b-set
			"blr_nexts J Vf A B C O S G I Ij H Sr D W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Un Is Js Xb Na Nc P L R N b" '(m g) '() nexts-text))
		(define F (at-terms F "blr_gapsAt" '(J Vf A B C O S I Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Un Is Js Xb Na Nc P L R) b-set
			"blr_gaps J Vf A B C O S I Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Un Is Js Xb Na Nc P L R b" '(m g a s d y z) '(c) gaps-text))
		(define F (at-terms F "blr_closesAt" '(J Vf A B C O S I H W Z F Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Ke P L R) b-set
			"blr_closes J Vf A B C O S I H W Z F Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Ke P L R b" '(m u g a s d y r z) '(n) closes-text))
		(define F (at-terms F "blr_meetsAt" '(J Vf A B C O S I H W Z F Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Fi E X Is Km P L R) b-set
			"blr_meets J Vf A B C O S I H W Z F Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Fi E X Is Km P L R b" '(m u g a s d y z) '(n) meets-text))
		(define F (at-terms F "blr_armsAt" '(J Vf M A B C O S G Im H Sb Db W Z F Ls Ad Nb Rn Br Ka Ku P L R N) b-set
			"blr_arms J Vf M A B C O S G Im H Sb Db W Z F Ls Ad Nb Rn Br Ka Ku P L R N b" '(m v k q w f e a s d g x) '(n o r) arms-text))
		(define F (at-terms F "blr_armStaysAt" '(A B S Z Br) '() "blr_stays A B S Z Br" '(m n x) '() stays-text))
		(define F (at-terms F "blr_undoesAt" '(A B C S Nb Ev Eh Lo Cr) '() "blr_undoes A B C S Nb Ev Eh Lo Cr" '(m n o x y) '() undoes-text))
		(define F (at-terms F "blr_linksAt" '(Eh) '() "blr_links Eh" '(m n o y z) '() links-text))
		(define F (at-terms F "blr_finerAt" '(Eg Eh) '() "blr_finer Eg Eh" '(m n y) '() finer-text))
		(define (ends-text m v k s d q g e y)
			(str "((" (all v m "G" "Ij" q "H" s d "W" "Z" "F" g "mz" k) #" /\ " (kept "Z" "Y" "M" m) #") /\ ((pNat " e #" /\ pAdd " g " " e #" = Rr) /\ " (bodied m "Z" "u1" "Js" "Js" y "Un" q g) ")) -> "
				(goal "bln_ended" m (str "(pAdd (pAdd Nc (pMul Ku " e ")) N)"))))
		(define F (at-terms F "blr_endsAt" '(J Vf M A B C O S G Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Js Un Rr Nc P L R N) b-set
			"blr_ends J Vf M A B C O S G Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Js Un Rr Nc P L R N b" '(m v k s d q g e y) '() ends-text))
		(define opens-head "blr_opens J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Fi E X Xc Jc Sa Da In Im Qn Rn Br Ko Bl P L R N b")
		(define F (add-theorem F 'blr_opensOut `((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Fi E X Xc Jc Sa Da In Im Qn Rn Br Ko Bl P L R N class) (b set) (bound m v k w f e set))
			(str opens-head " -> (" opens-given #") /\ " opens-then " -> " (goal "Bl" "M" "(pAdd Ko N)")) (named 'Lid)))

		# --What `blr_from` holds
		(define from-args '(J Vf M A B C O S G I H Sr D W Z F Rg Ls Ad Nb Zs Dp Ev Lo Co Cc Cb Bw Is Js Y Un))
		(define F (add-theorem F 'blr_fromOut `((,@from-args class) (bound v k q set)) (str "blr_from " outer " -> E. v E. k E. q (" (from-parts "v" "k" "q") ")") (named 'Lid)))
		(define F (add-theorem F 'blr_fromSet `((,@from-args class) (bound v k q set)) (str (from-parts "v" "k" "q") " -> blr_from " outer) (named (ex '(v k q) 'Lid))))
		(define F (add-theorem F 'blr_fromC `((,@from-args T class) (v k q set)) (str "q = T -> ((" (from-parts "v" "k" "q") ") <-> (" (from-parts "v" "k" "T") "))") '(:steps (by congr))))
		(define F (add-theorem F 'blr_fromAt `((,@from-args T class) (bound v k q set) (hT "xSet T")) (str (from-parts "v" "k" "T") " -> blr_from " outer)
			`(ax_mp tru ,(wits '((q hT)) `(mpbid (imeqd (Lsyl blr_fromC ,(at 1 1)) (La1i Lbiid)) (La1i (!! blr_fromSet v k q)))))))
		(theorem F bll_knownNat ((W M A B C O Z F R class) (bound k set)) "bll_known W M A B C O Z F R -> pNat R" (named `(!! eex k ,(on 'anl 'anr 'anl 'anr 'anr))))
		(theorem F bll_withinNat ((W M A B C O Z F R class) (bound f t set)) "bll_within W M A B C O Z F R -> pNat R" (named `(!! eex f (!! eex t (Lsyl bll_knownNat ,(on 'anr 'anr))))))
		(define all-is (all "V" "M" "G" "I" "Q" "H" "Sr" "D" "W" "Z" "F" "Rg" "Hw" "K"))
		(define all-args '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K))
		(define F (add-theorem F 'blr_allNat `((,@all-args class)) (str all-is " -> pNat Rg") (named `(Lsyl bll_withinNat ,(on 'anl 'anl 'anr 'anr)))))
		(define F (add-theorem F 'blr_allOrder `((,@all-args class)) (str all-is " -> bls_order A B C O S") (named (core-of (on 'anl 'anl 'anl) 'order))))
		(define F (add-theorem F 'blr_allGen `((,@all-args class)) (str all-is " -> mem_raw_loadRel M (pAdd A blf_gen) u8 G") (named (core-of (on 'anl 'anl 'anl) 'gen))))
		(theorem F blr_sameGenSet ((M N A class) (bound g set)) (str "(" (gens-text "g") ") -> blr_sameGen M N A") (named (ex '(g) 'Lid)))
		(theorem F blr_sameGenC ((M N A T class) (g set)) (str "g = T -> ((" (gens-text "g") ") <-> (" (gens-text "T") "))") (proof (by congr)))
		(theorem F blr_sameGenAt ((M N A T class) (bound g set) (hT "xSet T")) (str "(" (gens-text "T") ") -> blr_sameGen M N A")
			`(ax_mp tru ,(wits '((g hT)) `(mpbid (imeqd (Lsyl blr_sameGenC ,(at 1 1)) (La1i Lbiid)) (La1i (!! blr_sameGenSet g))))))
		(define F (add-theorem F 'blr_allReady`((,@all-args U P L N T class)) (str #"(blm_ready P L U A N /\ pNat T) /\ " all-is " -> blm_ready P L M A T")
			(let* ((order '(Lsyl blr_allOrder anr)) (a `(Lsyl bls_natA ,order)) (size (offset "blc_size_arena")))
				(named `(iand (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anl 'anr)) (Lsyl blk_part (iand ,(core-of (on 'anr 'anl 'anl 'anl) 'area)
					(iand (iand ,a ,(n size)) (iand (Lsyl ordIrrefl ,a) (Lsyl bls_upEnd (iand ,order (La1i (iani ,(bkM-nat size) ,(le size size))))))))))))))
))
