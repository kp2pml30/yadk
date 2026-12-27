# A branch in front of what the induction has of its 2 arms and of the blocks between them
(define-library (backend baseline proof forkgoes)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof branches) at-terms)
		(except (backend baseline proof bodyruns) F)
		(only (backend baseline proof lowruns) S g from run-set)
		(except (backend baseline proof forkrows) F)
		(prefix (only (backend baseline proof forkrows) F) backend/baseline/proof/forkrows:)
		(prefix (only (backend baseline proof goesruns) F) backend/baseline/proof/goesruns:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/forkgoes"))
		(import-unit F backend/baseline/proof/goesruns:F)
		(import-unit F backend/baseline/proof/forkrows:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (cut p body) `(Lmpd ,p (exp ,body)))

		# --The words of the statements
		(define gaps-args '(J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Ra I X Js Ij))
		(define (gaps-with eh) (λ (z ra i x js ij) (sp "bli_gaps J Vf A B C O S" z "Ls Ad Nb Ku Zs Dp Ev" eh "Lo Co Cc Cb Ct Cw P L R" ra i x js ij "b")))
		(define gaps-of (gaps-with "Eh"))
		(define gaps-in (gaps-with "Eg"))
		(define (gaps-text h w f u a c)
			(str #"(((blr_rowed J A L /\ blr_says A Nb Lo) /\ blr_between B C Z) /\ (paLT Ij blc_most /\ (" (sp "blt_costs Ct Cw" u "Ra" a) #" /\ " (sp "blt_costs Ct Cw (blm_and" u "X) Js" c) "))) -> "
				(sp "blr_gaps J Vf A B C O S I Ij" h w "Z" f "Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb" u "Ra Js X" a c "P L R b")))
		(define gap-vars '(h w f u a c))
		(define gaps-first #"(((pNat I /\ pNat Ij) /\ ~ paLT Ij I) /\ bli_sums Ct Cw Ra Js)")
		(def F bli_gaps ((J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Ra I X Js Ij class) (b set) (dummy h w f u a c set)) wff (str gaps-first #" /\ " (forall gap-vars gaps-text)))
		(define F (add-theorem F 'bli_gapsFirst `((,@gaps-args class) (b set) (bound ,@gap-vars set)) (str (gaps-of "Z" "Ra" "I" "X" "Js" "Ij") " -> " gaps-first) (named 'anl)))
		(def F local bli_anygaps ((J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Ra I X Js Ij class) (b set) (dummy h w f u a c set)) wff (forall gap-vars gaps-text))
		(define anygaps "bli_anygaps J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Ra I X Js Ij b")
		(define F (add-theorem F 'bli_gapsRest `((,@gaps-args class) (b set) (bound ,@gap-vars set)) (str (gaps-of "Z" "Ra" "I" "X" "Js" "Ij") " -> " (forall gap-vars gaps-text)) (named 'anr)))
		(define F (add-theorem F 'bli_gapsAny `((,@gaps-args class) (b set)) (str (gaps-of "Z" "Ra" "I" "X" "Js" "Ij") " -> " anygaps) (named 'bli_gapsRest)))
		(define F (at-terms F "bli_gapsAt" gaps-args b-set anygaps gap-vars '() gaps-text))

		# --A set with 1 more member is one
		(theorem F bli_oneAt ((E class) (h set) (bound x set)) "h ec. {x | x = E} <-> h = E" (named '(!! mBeta x (Lsyl Teqeq1 (bi2i mSetEq)))))
		(theorem F bli_oneSet ((e set) (bound u x s t set)) "xSet {x | x = e}"
			(named '(ax_mp (!! pairExists u) (!! eex u (Lsyl (!! bsSep s t) (!! iald t (exp (mpbird (Lsyl (!! eal t) anl) (orld (Lsyl (bi1i mSetEq) (Lsyl (bi1i bli_oneAt) anr)))))))))))
		(theorem F bli_holesSet ((h e set) (bound p x set)) "xSet (blo_and h e)"
			(named '(ax_mp (blm_andSet xSetS bli_oneSet) (bi1i (ax_mp (bi2i (!! df_cleq p) (ax_gen (bitr4 (bitr blm_andIs (oreq2i bli_oneAt)) blo_andAt))) bli_setC)))))
		(theorem F bli_holesC ((H E class) (h e set)) #"h = H /\ e = E -> (xSet (blo_and h e) <-> xSet (blo_and H E))" (proof (by congr)))
		(theorem F bli_holesOf ((H class) (e set) (bound h p x set) (hH "xSet H")) "xSet (blo_and H e)"
			`(ax_mp tru (!! opsUse h (La1i hH) (mpbid (Lsyl bli_holesC (iand anr ,same)) (La1i (!! bli_holesSet p x))))))
		(theorem F bli_holesIs ((H class) (e set) (hH "xSet H")) "xSet (blo_and H e)" (named '(bli_holesOf hH)))

		# --The room where the branch is open
		(define rooms (λ (z rs q r) (sp "blr_rooms C" z "Co Cc Cb" rs q r)))
		(theorem F bli_placeOpen ((Z K X T C class)) #"((pNat Z /\ pNat K) /\ pNat X) /\ (pAdd Z T = C /\ pAdd K X = T) -> pAdd (pAdd Z K) X = C" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bli_placeOver ((B Z K class)) #"((pNat B /\ pNat Z) /\ pNat K) /\ ~ paLT Z B -> ~ paLT (pAdd Z K) B" (proof (by lia :cert ((0 1)))))
		(theorem F bli_placeUnder ((Z K X C class)) #"(((pNat Z /\ pNat K) /\ pNat X) /\ pNat C) /\ pAdd (pAdd Z K) X = C -> ~ paLT C (pAdd Z K)" (proof (by lia :cert ((0 1)))))
		(theorem F bli_roomsFirst ((C Z Co Cc Cb R Q Rg class)) (str (rooms "Z" "R" "Q" "Rg") #" -> blr_pays Co blc_most_octets R Q /\ blr_pays Cc blc_most_changes R Rg") (named 'anl))
		(theorem F bli_roomsLast ((C Z Co Cc Cb R Q Rg class) (bound t set)) (str (rooms "Z" "R" "Q" "Rg") #" -> E. t ((pNat t /\ pAdd Z t = C) /\ blr_pays Cb blc_branch_slack R t)") (named 'anr))
		(define slack `(La1i ,(bkM-nat (offset "blc_branch-slack"))))
		(define size `(La1i ,(bkM-nat (offset "blc_size_branch"))))
		(define F (add-theorem F 'bli_roomsOpen '((C B Z Co Cc Cb F R Q Rg J H class) (bound q r t x n v w z i j s set) (hF "xSet F") (hR "xSet R"))
			(str "((" (rooms "Z" "(pr F R)" "Q" "Rg") #" /\ (pNat Q /\ pNat Rg)) /\ ((pNat J /\ bli_most Co F J) /\ (pNat H /\ bli_most Cc F H))) /\ (((pNat B /\ pNat C) /\ blr_between B C Z) /\ bli_most Cb F blc_size_branch) -> "
				#"E. q E. r (((pNat q /\ pAdd J q = Q) /\ (pNat r /\ pAdd H r = Rg)) /\ (" (rooms (past "Z") "R" "q" "r") #" /\ blr_between B C " (past "Z") "))")
			(let* ((nat-z (g 3 (on 'anr 'anl 'anr 'anl))) (nats `(iand (iand ,nat-z ,size) ,(from 3 3 'anl 'anl)))
					(place `(Lsyl bli_placeOpen (iand ,nats (iand ,(from 3 2 'anl 'anr) ,(from 3 3 'anl 'anr))))))
				`(Lmpd (Lsyl (!! bli_roomsOff q r hF hR) anl) (!! eximd q (!! eximd r (exp
					(Lmpd ,(g 1 `(Lsyl (!! bli_roomsLast t) ,(on 'anl 'anl 'anl))) (!! opsElim t (exp
						(Lmpd (Lsyl (!! bli_paysOff x n v w z i j hF hR) (iand (iand ,(on 'anr 'anr) (iand ,slack ,(on 'anr 'anl 'anl))) (iand ,size ,(g 2 (on 'anr 'anr))))) (!! opsElim x (exp
							(iand ,(from 3 1 'anl) (iand
								(Lsyl (!! blr_roomsOf s xSetS) (iand (Lsyl bli_roomsFirst ,(from 3 1 'anr)) (iand (iand ,(from 3 3 'anl 'anl) ,place) ,(from 3 3 'anr))))
								(iand (sylc pAddNat ,nat-z ,size) (iand
									(Lsyl bli_placeOver (iand (iand (iand ,(g 3 (on 'anr 'anl 'anl 'anl)) ,nat-z) ,size) ,(g 3 (on 'anr 'anl 'anr 'anr 'anl))))
									(Lsyl bli_placeUnder (iand (iand ,nats ,(g 3 (on 'anr 'anl 'anl 'anr))) ,place)))))))))))))))))))

		# where Sv octets are kept aside, which the branch takes besides its own J
		(theorem F bli_sparedSum ((J S N O Q R class)) #"((pNat J /\ pNat S) /\ pNat N) /\ (O = pAdd J S /\ (pAdd S R = Q /\ pAdd J N = R)) -> pAdd O N = Q" (proof (by lia :cert ((0 1) (1 1) (2 1)))))
		(define F (add-theorem F 'bli_sparedOpen '((C B Z Co Cc Cb F R Sv Q Rg J H class) (bound q r t x n v w z i j s o7 l7 set) (hF "xSet F") (hR "xSet R"))
			(str #"((bli_spared C Z Co Cc Cb (pr F R) Sv Q Rg /\ (pNat Q /\ pNat Rg)) /\ (bli_takes Co F Sv J /\ (pNat H /\ bli_most Cc F H))) /\ (((pNat B /\ pNat C) /\ blr_between B C Z) /\ bli_most Cb F blc_size_branch) -> "
				#"E. q E. r (((pNat q /\ pAdd J q = Q) /\ (pNat r /\ pAdd H r = Rg)) /\ (" (rooms (past "Z") "R" "q" "r") #" /\ blr_between B C " (past "Z") "))")
			`(Lmpd (Lsyl (!! bli_sparedOut o7) ,(on 'anl 'anl 'anl)) (!! opsElim o7 (exp (Lmpd (Lsyl (!! bli_takesOut l7) ,(g 1 (on 'anl 'anr 'anl))) (!! opsElim l7 (exp
				(Lmpd (Lsyl (!! bli_roomsOpen q r t x n v w z i j s hF hR) (iand (iand (iand ,(from 2 1 'anr) (iand ,(from 2 1 'anl 'anl 'anr) ,(g 2 (on 'anl 'anl 'anr 'anr))))
						(iand ,(from 2 2 'anl) ,(g 2 (on 'anl 'anr 'anr)))) ,(g 2 'anr)))
					(!! eximd q (!! eximd r (exp (iand (iand (iand ,(from 3 3 'anl 'anl 'anl)
							(Lsyl bli_sparedSum (iand (iand (iand ,(from 3 2 'anl 'anl) ,(from 3 1 'anl 'anl 'anl)) ,(from 3 3 'anl 'anl 'anl)) (iand ,(from 3 2 'anr) (iand ,(from 3 1 'anl 'anr) ,(from 3 3 'anl 'anl 'anr))))))
						,(from 3 3 'anl 'anr)) ,(from 3 3 'anr))))))))))))))
		# such room is room for the items by itself, and all of it when nothing is kept aside
		(theorem F bli_moreRoom ((S O N K Q class)) #"((pNat S /\ pNat O) /\ (pNat N /\ pNat K)) /\ (pAdd S O = Q /\ ~ paLT O (pAdd N K)) -> ~ paLT Q (pAdd N K)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bli_paysMore ((C K F S O Q class) (bound n set)) #"(blr_pays C K F O /\ pNat K) /\ ((pNat S /\ pNat O) /\ pAdd S O = Q) -> blr_pays C K F Q"
			(named `(Lmpd ,(on 'anl 'anl) (!! eximd n (exp (iand ,(on 'anr 'anl) (Lsyl bli_moreRoom
				(iand (iand ,(on 'anl 'anr 'anl) (iand ,(on 'anr 'anl 'anl) ,(on 'anl 'anl 'anr))) (iand ,(on 'anl 'anr 'anr) ,(on 'anr 'anr))))))))))
		(theorem F bli_sparedRooms ((C Z Co Cc Cb R Sv Q Rg class) (bound n o set)) (str "bli_spared C Z Co Cc Cb R Sv Q Rg -> " (rooms "Z" "R" "Q" "Rg"))
			(named `(Lmpd (Lsyl (!! bli_sparedOut o) Lid) (!! opsElim o (exp
				(iand (iand (Lsyl (!! bli_paysMore n) (iand (iand ,(on 'anr 'anr 'anl 'anl) (La1i ,(bkM-nat (offset "blc_most-octets")))) ,(on 'anr 'anl))) ,(on 'anr 'anr 'anl 'anr)) ,(on 'anr 'anr 'anr)))))))
		(theorem F bli_spareC ((C Z Co Cc Cb R Sv Q Rg O class) (o set)) (str #"o = O -> ((((pNat Sv /\ pNat o) /\ pAdd Sv o = Q) /\ " (rooms "Z" "R" "o" "Rg") #") <-> (((pNat Sv /\ pNat O) /\ pAdd Sv O = Q) /\ " (rooms "Z" "R" "O" "Rg") "))")
			(proof (by congr)))
		(theorem F bli_sparedPut ((C Z Co Cc Cb R Sv Q Rg O class) (bound o set) (hO "xSet O")) (str #"((pNat Sv /\ pNat O) /\ pAdd Sv O = Q) /\ " (rooms "Z" "R" "O" "Rg") " -> bli_spared C Z Co Cc Cb R Sv Q Rg")
			(named `(Lsyl (!! bli_sparedIn o) (Lmpd (La1i hO) (!! eximd o (exp (mpbird (Lsyl bli_spareC anr) anl)))))))
		(theorem F bli_noneMore ((Q class)) "pNat Q -> pAdd mz Q = Q" (proof (by lia :cert ())))
		(theorem F bli_sparedNone ((C Z Co Cc Cb R Q Rg class) (bound o set) (hQ "xSet Q")) (str "pNat Q /\\ " (rooms "Z" "R" "Q" "Rg") " -> bli_spared C Z Co Cc Cb R mz Q Rg")
			(named `(Lsyl (!! bli_sparedPut o hQ) (iand (iand (iand (La1i ,(bkM-nat 0)) anl) (Lsyl bli_noneMore anl)) anr))))

		# --Numbers
		(theorem F bli_oneMore ((R G class)) #"pNat R /\ pAdd u1 R = G -> ms R = G" (proof (by lia :cert ((0 1)))))
		(theorem F bli_forkFit ((P K Ke Ka Ku W N A M class))
			#"(((pNat P /\ (pNat Ke /\ (pNat Ka /\ pNat Ku))) /\ (pNat W /\ (pNat N /\ pNat A))) /\ (pNat M /\ pNat K)) /\ (pAdd M K = pAdd A W /\ ~ paLT A (pAdd P (pAdd K (pAdd Ke (pAdd Ka Ku))))) -> ~ paLT (pAdd M N) (pAdd P (pAdd W (pAdd Ke (pAdd Ka (pAdd Ku N)))))"
			(proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F bli_placeAbove ((B Z class)) #"(pNat B /\ pNat Z) /\ ~ paLT Z B -> paLT B (pAdd Z blc_size_branch)" (proof (by lia :cert ((0 1)))))
		(define F (add-closed F 'bli_sumsOwed '((Ct Cw Kp Kq R Fi E X Is U V N class) (bound m set) (dummies t v w j set) (sF "xSet Fi") (sE "xSet E") (sX "xSet X") (sIs "xSet Is") (sU "xSet U") (sV "xSet V") (sN "xSet N"))
			#"(blt_paysEnter Ct Kp Kq /\ bli_sums Ct Cw R (pr (blt_with Fi E X) Is)) /\ blt_costs Ct Cw U R N -> E. m (blt_dues Ct Cw Kp Kq V Fi E X Is m /\ pNat (blt_entering Kp Kq Fi E))"
			`(Lmpd (Lmpd anr (Lsyl (!! bli_sumsAt t sU sV sN) ,(on 'anl 'anr))) (!! opsElim t (exp
				(Lmpd (Lsyl (!! bli_owedSome m v w j sF sE sX sIs) (iand ,(on 'anl 'anl 'anl) anr)) (!! eximd m (exp ,(on 'anr 'anl)))))))))
		(theorem F bli_endsC ((J Vf M A B C O S G Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Js Un Rr Rn Nc P L R N class) (b set))
			(let ((ends (λ (r) (sp "blr_ends J Vf M A B C O S G Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Js Un" r "Nc P L R N b")))) (str "Rr = Rn -> (" (ends "Rr") " <-> " (ends "Rn") ")")) (proof (by congr)))

		# --The branch
		(define later "(pr (blt_with Fc Ec Wc) Rd)")
		# `Eg` is what is kept within the 1st arm, `Eh` in the body of the branch
		(define (goes z eh s d ra i x js ij) (sp "Gi -> bli_goes J Vf A B C O S" z "Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev" eh "Lo Co Cc Cb Ct Cw P L R" s d "Y" ra i x js ij "b"))
		(define go-sets '(M V K A G H W Z F Y U Ua Ub Uc Fi E X Sa Da Sb Db In Ib Im Ra Rb Fc Ec Wc Rd Js T1 T2 Na Nc N))
		(define go-args '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Ka Ku Kp Kq Ke Zs Dp Ev Eg Eh Lo Cr Co Cc Cb Ct Cw Y U Ua Ub Uc Fi E X Cx Xc Jc Sa Da Sb Db In Ib Im Ij Fu Sv Ra Rb Fc Ec Wc Rd Js T1 T2 Kw Na Nc P L R N))
		(define go-hyps
			`((hKs #"Gi -> pNat Ke /\ (pNat Ka /\ pNat Ku)") (hKp #"Gi -> blt_paysEnter Ct Kp Kq /\ pNat Kw") (hF "Gi -> blt_branch Fi Cx") (hLater "Gi -> ~ blt_opens (blt_with Fc Ec Wc)")
				(hFork "Gi -> blt_fork Vf Ls Xc Jc I In Im") (hLink "Gi -> blr_links Eh") (hLinkIn "Gi -> blr_links Eg") (hFiner "Gi -> blr_finer Eg Eh")
				(hQuiet "Gi -> blr_quiet A B C S Nb Ev Eg Lo") (hLows "Gi -> blr_lowsGo Lo") (hUn "Gi -> blr_undoes A B C S Nb Ev Eg Lo Cr")
				(hCr ,(str "Gi -> pr (pr U Ra) (pr (blm_and (blm_and U Ua) Ub) " later ") e. Cr"))
				(hT "Gi -> bli_turns J Vf A B C O S Ls Ad Nb Kw Kp Kq Zs Dp Ev Eh Lo Co Cc Cb P L R b") (hTIn "Gi -> bli_turns J Vf A B C O S Ls Ad Nb Kw Kp Kq Zs Dp Ev Eg Lo Co Cc Cb P L R b")
				(hClose "Gi -> bli_closes J Vf A B C O S Ls Ad Nb Zs Dp Ev Eg Lo Co Cc Cb Ke P L R b") (hMeet "Gi -> bli_meets J Vf A B C O S Ls Ad Nb Zs Dp Ev Eg Lo Co Cc Cb Kp Kq P L R b")
				(hRow ,(str "Gi -> A. a (pr " item " a e. Ct -> " (branches-of "(pAdd (blt_entering Kp Kq Fi E) (pAdd Ke (pAdd Ka Ku)))" "a") ")"))
				(hOne ,(goes (past "Z") "Eg" "Sa" "Da" "Ra" "In" "(pr T1 Ua)" "Rb" "Ib")) (hGap ,(str "Gi -> " (gaps-in (past "Z") "Rb" "Ib" "Ub" later "Im"))) (hTwo ,(goes "Z" "Eh" "Sb" "Db" later "Im" "(pr T2 Uc)" "Js" "Ij"))
				(hReady "Gi -> blm_ready P L M A N") (hRowed #"Gi -> blr_rowed J A L /\ blr_says A Nb Lo") (hWork "Gi -> blr_work M A S Fi E X") (hBz "Gi -> blr_between B C Z") (hMost "Gi -> paLT Ij blc_most")
				(hSum ,(str #"Gi -> blt_dues Ct Cw Kp Kq U Fi E X Ra Na /\ blt_costs Ct Cw (blm_and U (blm_and Ua (blm_and Ub Uc))) Js Nc")) (hAll ,(str "Gi -> " (all-of "V" "M" "G" "H" "W" "Z" "F" "Hw" "K" "Sr" "D" "I" "Q" "Rg")))
				(hBody ,(str "Gi -> " (body-of "M" "Z" "Ra" (str "(pr " item " Ra)") "Y" "U" "Q" "Rg")))
				(hEnd "Gi -> blr_ends J Vf M A B C O S G Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Js (blm_and U (blm_and Ua (blm_and Ub Uc))) Rg Nc P L R N b")
				(hSpare ,(str "Gi -> bli_spared C Z Co Cc Cb (pr " item " Ra) Sv Q Rg"))))
		# what is known where the ledger is taken apart: `Oc` octets, `Pc` steps, `Qn` and `Rn` left, and `Wa`, `Wb`, `Wd` steps for the items from the arms and the blocks on
		(define opened #"((pNat Oc /\ pAdd I Oc = In) /\ pNat Qn)")
		(define all-now (all-of "V" "M" "G" "H" "W" "Z" "F" "Hw" "K" "Sr" "D" "I" "(pAdd Oc Qn)" "(ms Rn)"))
		(define known-now #"(blr_coming M A S Zs Dp Ra /\ (mem_raw_loadRel M (pAdd A blf_body) u8 u1 /\ (pr M Y e. Ev /\ pr M (pr U (pr (blt_with Fi E X) Ra)) e. Lo)))")
		(define rooms-now (rooms (past "Z") "Ra" "Qn" "Rn"))
		(define sums-now (str #"(blt_costs Ct Cw U Ra Wa /\ blt_costs Ct Cw (blm_and U Ua) Rb Wb) /\ (blt_dues Ct Cw Kp Kq (blm_and (blm_and U Ua) Ub) Fc Ec Wc Rd Wd /\ blt_costs Ct Cw (blm_and U (blm_and Ua (blm_and Ub Uc))) Js Nc)"))
		(define mid-steps "(pAdd Pc (pAdd Wa (pAdd Ke (pAdd Ka (pAdd Ku N)))))")
		(define mid-args (append (filter (λ (x) (not (memq x '(Q Rg Na Sv)))) go-args) '(Oc Pc Qn Rn Wa Wb Wd)))
		(define mid-sets (append (filter (λ (x) (not (eq? x 'Na))) go-sets) '(Qn Rn Wa Wb Wd)))
		(define mid-hyps
			(append (filter (λ (h) (not (memq (car h) '(hRow hSum hAll hBody hEnd hSpare)))) go-hyps)
				`((hBn ,(str "Gi -> blr_between B C " (past "Z"))) (hOct ,(str "Gi -> " opened)) (hNatRn "Gi -> pNat Rn") (hNatW "Gi -> pNat Wa") (hNatE "Gi -> pNat (blt_entering Kp Kq Fc Ec)") (hSums ,(str "Gi -> " sums-now)) (hAll ,(str "Gi -> " all-now)) (hKnown ,(str "Gi -> " known-now))
					(hRooms ,(str "Gi -> " rooms-now)) (hRow ,(str "Gi -> " (opens-is "Oc" "Pc") #" /\ " arms-is))
					(hEnd "Gi -> blr_ends J Vf M A B C O S G Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Js (blm_and U (blm_and Ua (blm_and Ub Uc))) (ms Rn) Nc P L R N b"))))
		(define (sets-of names) (map (λ (v) (list (string->symbol (str "s" (symbol->string v))) (str "xSet " (symbol->string v)))) names))
		(define end 0)
		(define (k . way) (apply pth (cons (g end 'hKs) way)))
		(define ke (k 'anl))
		(define ka (k 'anr 'anl))
		(define ku (k 'anr 'anr))
		(define nat-n (pth (g end 'hReady) 'anl 'anr))
		(define one-read '(blm_andSet sU sUa))
		(define all-read `(blm_andSet ,one-read sUb))
		(define one-sums `(Lsyl (!! bli_goesFirst k3 e3 x3 l3) hOne))
		(define two-first `(Lsyl (!! bli_goesFirst k3 e3 x3 l3) ,(g end 'hTwo)))
		(define gap-first (λ (d) `(Lsyl (!! bli_gapsFirst h6 w6 f6 u6 a6 c6) ,(g d 'hGap))))
		(define most `(La1i ,(bkM-nat (offset "blc_most"))))
		(define im-most `(Lsyl bli_mostLess (iand (iand ,(pth two-first 'anl 'anl 'anr 'anl) ,most) (iand ,(pth two-first 'anl 'anl 'anr 'anr) ,(g end 'hMost)))))
		(define ib-most `(Lsyl bli_mostLess (iand (iand ,(pth (gap-first end) 'anl 'anl) ,most) (iand ,(pth (gap-first end) 'anl 'anr) ,im-most))))
		(define later-set '(xSetP (xSetP sFc (xSetP sEc sWc)) sRd))
		(define item-set '(xSetP sFi (xSetP sE sX)))
		(define log-set '(bli_holesIs sH))
		(define rowed (g end 'hRowed))
		(define (arms steps) `(Lmpd (iand (iand hAll (iand hBz hBn)) hNatRn) (Lsyl (bli_armsAt sM sV sK sG sH sW sZ sF blm_addSet sRn ,steps) ,(snd 'hRow))))
		(theorem F bli_forkNone ((F X class) (bound l set)) "blt_branch F X -> ~ E. l blt_starts F l" '(Lsyl (!! bli_noStarts l) (!! iald l (bli_forkIn xSetS))))
		(define not-start `(Lsyl (!! bli_forkNone l6) ,(g end 'hF)))
		(define mid-names '(w f e k3 e3 x3 l3 h6 w6 f6 u6 a6 c6 l6 x8))
		(define F (add-theorem F 'bli_forkMid
			`((Gi wff) (,@mid-args class) (b set) (bound ,@mid-names set) ,@(sets-of mid-sets) ,@mid-hyps)
			(str "Gi -> " (goal-at "bln_go" "M" mid-steps))
			`(!! blr_branched w f e sM sY sG sU sUa sUb sQn sRn sRa sRb ,later-set
				,nat-n ,ku hNatW (Lsyl bli_costsNat ,(pth 'hSums 'anl 'anr)) ,(pth 'hSums 'anr 'anl 'anl) (Lsyl bli_costsNat ,(pth 'hSums 'anr 'anr))
				,ka hNatE ,ke hNatRn ,same hReady (Lsyl blr_allOrder hAll) hBz hBn
				(iand (iand (Lsyl bli_lowItem (iand hWork (Lsyl bli_forkLow hF))) (iand hAll hFork))
					(iand (Lsyl bli_octetsFit (iand (iand (iand (Lsyl bli_allNatI hAll) ,(pth 'hOct 'anl 'anl)) ,(snd 'hOct)) ,(pth 'hOct 'anl 'anr))) ,(snd 'hOct)))
				(iand ,(fst 'hKnown) ,(pth 'hKnown 'anr 'anl)) ,(pth 'hKnown 'anr 'anr 'anl)
				(Lmpd (iand ,(pth 'hKnown 'anr 'anr 'anr) (iand (Lsyl bli_forkLow hF) ,not-start)) (Lsyl (blr_lowsGoAt sM sU sFi sE sX sRa) hLows))
				hCr hRooms ,(fst (arms 'sRn)) hLink hLinkIn hFiner hUn hQuiet
				(Lsyl (bli_opensAt sM sV sK sG sH sW sZ sF sQn sRn blm_addSet) ,(fst 'hRow))
				(bli_nextsOf sG ,log-set ,S blm_addSet ,S sSa sDa sY sU sIn sT1 sUa sWa sWb blm_addSet hTIn hLinkIn hOne hRowed hBn ,ib-most
					,(fst 'hSums) hKp hNatW)
				(Lmpd (iand ,(fst rowed) hBn) (Lsyl (bli_closesAt sIb ,log-set ,S blm_addSet ,S) hClose))
				(Lmpd (iand (iand hRowed hBn) (iand ,im-most (iand ,(pth 'hSums 'anl 'anr) ,(pth 'hSums 'anr 'anl 'anr)))) (Lsyl (bli_gapsAt ,log-set ,S ,S ,one-read sWb blm_addSet) (Lsyl bli_gapsAny hGap)))
				(Lmpd (iand (iand (iand ,(fst rowed) hBn) (iand (Lsyl bli_placeAbove (iand (iand (Lsyl bls_natB (Lsyl blr_allOrder hAll)) ,(fst 'hBz)) ,(pth 'hBz 'anr 'anl))) ,im-most)) hLater) (Lsyl (bli_meetsAt sIm ,log-set ,S blm_addSet ,S sFc sEc sWc sRd) hMeet))
				,(snd (arms 'blm_addSet))
				(bli_worksOf sG sH sW sZ sF sSb sDb ,all-read sIm sT2 sUc sWd sNc blm_addSet sFc sEc sWc sRd hTwo hRowed hBz hMost
					(iand ,(pth 'hSums 'anr 'anl) (mpbid (Lsyl bli_costsReadC (opsSym (La1i (Teqtr (!! blm_andAssoc x8) (!! blm_andAssoc x8))))) ,(pth 'hSums 'anr 'anr))))
				hEnd)))
		(define (out h) (g 6 h))
		(define F (add-closed F 'bli_forkGo
			`((Gi wff) (,@go-args class) (b set) (bound a set)
				(dummies ,@mid-names w1 t2 t3 o1 p1 q1 r1 t7 x7 n7 v7 w7 z7 i7 j7 s7 o7 l7 j8 set)
				,@(sets-of go-sets) ,@go-hyps)
			(str "Gi -> " (goal-at "bln_go" "M" "(pAdd Na N)"))
			`(Lmpd (Lsyl (!! bli_costsOff a w1 ,item-set sRa) ,(pth 'hSum 'anl 'anr)) ,(elim '(a w1) `(exp
				(Lmpd (Lmpd ,(on 'anr 'anl 'anl 'anl) (Lsyl (!! bli_sumsAt t2 sU ,one-read xSetS) (Lsyl ,(pth one-sums 'anl 'anr) anl))) ,(elim '(t2) `(exp
					(Lmpd (Lsyl (!! bli_sumsOwed t3 sFc sEc sWc sRd ,one-read ,all-read xSetS) (iand (iand ,(fst (g 2 'hKp)) ,(pth (gap-first 2) 'anr)) anr)) ,(elim '(t3) `(exp
						(Lmpd (Lsyl (!! bli_branchesOut o1 p1) (Lmpd ,(from 3 1 'anl 'anl 'anr) (Lsyl (!! eal a) ,(g 3 'hRow)))) ,(elim '(o1 p1) `(exp
							(Lmpd (Lsyl (!! bli_sparedOpen q1 r1 t7 x7 n7 v7 w7 z7 i7 j7 s7 o7 l7 ,item-set sRa) (iand
									(iand (iand ,(g 4 'hSpare) (iand (Lsyl bli_allRoom ,(g 4 'hAll)) (Lsyl blr_allNat ,(g 4 'hAll))))
										(iand ,(from 4 4 'anl 'anl 'anr) (iand (La1i ,(bkM-nat 1)) ,(from 4 4 'anl 'anr 'anl 'anl))))
									(iand (iand (iand (Lsyl bls_natB (Lsyl blr_allOrder ,(g 4 'hAll))) (Lsyl bls_natC (Lsyl blr_allOrder ,(g 4 'hAll)))) ,(g 4 'hBz)) ,(from 4 4 'anl 'anr 'anl 'anr))))
								,(elim '(q1 r1) `(exp ,(cut
									`(mpbird (Lsyl bli_allC (iand (iand (iand ,same ,same) (iand ,same ,(on 'anr 'anl 'anl 'anr))) (iand (Lsyl bli_oneMore ,(on 'anr 'anl 'anr)) ,same))) ,(g 5 'hAll))
									`(Lmpd
										(!! bli_forkMid ,@mid-names ,@(map car (sets-of (filter (λ (x) (not (eq? x 'Na))) go-sets))) ,S ,S ,S ,S ,S
											,@(map (λ (h) (out (car h))) (filter (λ (h) (not (memq (car h) '(hRow hSum hAll hBody hEnd hSpare)))) go-hyps))
											,(from 6 5 'anr 'anr) (iand ,(from 6 4 'anl 'anl 'anl) ,(from 6 5 'anl 'anl 'anl)) ,(from 6 5 'anl 'anr 'anl) ,(from 6 1 'anl 'anr 'anr) ,(from 6 3 'anr)
											(iand (iand ,(from 6 1 'anl 'anl 'anl) ,(from 6 2)) (iand ,(from 6 3 'anl),(snd (out 'hSum)))) anr ,(fst (out 'hBody)) ,(from 6 5 'anr 'anl)
											(Lmpd ,(fst (out 'hRowed)) ,(from 6 4 'anr)) (mpbid (Lsyl bli_endsC (opsSym (Lsyl bli_oneMore ,(from 6 5 'anl 'anr)))) ,(out 'hEnd)))
										(Lsyl (!! blp_lessOk j8 sM ,run-set) (iand (sylc pAddNat ,(pth (out 'hSum) 'anl 'anl) ,(pth (out 'hReady) 'anl 'anr))
											(Lsyl bli_forkFit (iand (iand (iand (iand ,(from 6 4 'anl 'anr 'anr 'anl) ,(out 'hKs)) (iand ,(from 6 1 'anl 'anr 'anr) (iand ,(pth (out 'hReady) 'anl 'anr) ,(from 6 1 'anl 'anr 'anl))))
													(iand ,(pth (out 'hSum) 'anl 'anl) ,(fst `(Lmpd ,(from 6 1 'anl 'anl 'anr) (Lsyl (blt_paysEnterAt sFi sE sX ,S) ,(fst (out 'hKp)))))))
												(iand ,(from 6 1 'anr) ,(from 6 4 'anl 'anr 'anr 'anr)))))))))))))))))))))))))
))
