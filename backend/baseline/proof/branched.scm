# A whole branch, from its row to `ended`: each station is proved from the next one, the last first
(define-library (backend baseline proof branched)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof items) wits)
		(prefix (only (backend baseline proof branches) F) backend/baseline/proof/branches:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/branched"))
		(import-unit F backend/baseline/proof/branches:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (sp . xs) (foldr (λ (x r) (if r (str x " " r) x)) #false xs))

		# --The union of 2 sets is a set
		(theorem F blm_inSome ((x a q set) (bound z set)) #"(x es. a /\ a es. q) -> E. z (x es. z /\ z es. q)" '(!! put z (exp (iand (sylc memberFrom anl anrl) (sylc memberFlip anl anrr)))))
		(theorem F blm_inUnion ((x a q U set) (bound y z set)) #"A. y (E. z (y es. z /\ z es. q) -> y es. U) -> (x es. a /\ a es. q) -> x es. U"
			`(!! get y (exp (exp (sylc memberFlip (Lsyl eqcom anll) (Lmpd (Lsyl (!! blm_inSome z) (iand (sylc memberFlip anll anrl) anrr)) anlr))))))
		(theorem F blm_andIs ((S T class) (p set)) #"p ec. blm_and S T <-> (p ec. S \/ p ec. T)" (named '(!! mBeta x (oreqd xClel xClel))))
		(theorem F blm_andSets ((a b set)) "xSet (blm_and a b)"
			(let* ((up `(Lsyl (!! blm_inUnion y z) ,(on 'anl 'anl 'anr))) (side (λ (lemma) `(exp (Lmpd (iand (Lsyl (bi1i mMember) anr) (Lsyl ,lemma ,(on 'anl 'anl 'anl 'anr))) ,up)))))
				(named `(ax_mp tru (!! opsUse q (La1i (!! pairExists q)) (!! opsUse U (La1i (!! ax_un U y z)) (Lsyl (!! bsSep s x) (!! iald x (exp
					(Lmpd (Lsyl (bi1i blm_andIs) anr) (eord ,(side 'upLeft) ,(side 'upRight))))))))))))
		(theorem F blm_andSetC ((a b set) (S T class)) #"(a = S /\ b = T) -> (xSet (blm_and a b) <-> xSet (blm_and S T))" (proof (by congr)))
		(theorem F pub blm_andSet ((S T class) (hS "xSet S") (hT "xSet T")) "xSet (blm_and S T)"
			`(ax_mp tru ,(wits '((a hS) (b hT)) `(mpbid (Lsyl blm_andSetC (iand ,(at 2 1) ,(at 2 2))) (La1i blm_andSets)))))
		(theorem F blm_andAssoc ((S T R class) (bound x set)) "blm_and (blm_and S T) R = blm_and S (blm_and T R)"
			'(bi2i (!! df_cleq x) (ax_gen (bitr blm_andIs (bitr4 (bitr (oreq1i blm_andIs) orass) (bitr blm_andIs (oreq2i blm_andIs)))))))

		# --The words of the statements
		(define next-end "(pAdd Z blc_size_branch)")
		(define later "(pr (blt_with Fc Ec Wc) Rd)")
		(define u1s "(blm_and U Ua)")
		(define u2s (str "(blm_and " u1s " Ub)"))
		(define u3s (str "(blm_and " u2s " Uc)"))
		(define n-end "(pAdd Ku N)")
		(define n-go (str "(pAdd Tc " n-end ")"))
		(define (n-arm x) (str "(pAdd (pAdd Ka (pMul Ku " x ")) " n-go ")"))
		(define n-meet (str "(pAdd Km (pAdd Ka " n-end "))"))
		(define (n-gap x) (str "(pAdd (pMul Ku " x ") " n-meet ")"))
		(define n-one (str "(pAdd Ke " n-meet ")"))
		(define n-all (str "(pAdd Ta " n-one ")"))
		(define (goal block m steps) (sp "blp_ok P L R" block m "(sxd_from1 (cgr_w A mz)) b" steps))
		(define (from hw z f m g i s d r bw is js y un) (sp "blr_from J Vf" m "A B C O S" g i hw s d (if (equal? hw "H") "W" "w") z f r "Ls Ad Nb Zs Dp Ev Lo Co Cc Cb" bw is js y un))
		(define (inner . xs) (apply from (cons "(blo_and H e)" (cons next-end (cons "f" xs)))))
		(define (outer . xs) (apply from (cons "H" (cons "Z" (cons "F" xs)))))
		(define (kept z y m n) (sp "blr_kept A B S" z "Eh" y m n))
		# and within the arm
		(define (kept-in z y m n) (sp "blr_kept A B S" z "Eg" y m n))
		(define (inv m) (str "(" (kept-in "Z" "Y" "M" m)#" /\ pr " m " (pr w (pr f e)) e. Br)"))
		(define (gone x g r) (str "(pNat " x #" /\ pAdd " g " " x " = " r ")"))
		(define (at-item m) (str "(blr_work " m #" A S Fc Ec Wc /\ blr_allowed " m " A S Dp Fc Ec Wc)"))
		(define log-in "(blo_and H e)")
		(define ends "Zs Dp Ev Eh Lo Co Cc Cb")
		(define ends-in "Zs Dp Ev Eg Lo Co Cc Cb")

		# --What is known of the whole: a hypothesis is named by its letter
		(define known
			(list (list 'hN "Gi -> pNat N") (list 'hKu "Gi -> pNat Ku") (list 'hTb "Gi -> pNat Tb") (list 'hTc "Gi -> pNat Tc") (list 'hTe "Gi -> pNat Te")
				(list 'hTa "Gi -> pNat Ta") (list 'hKa "Gi -> pNat Ka") (list 'hKm "Gi -> pNat Km") (list 'hKe "Gi -> pNat Ke") (list 'hNr "Gi -> pNat Rn") (list 'hRg "Gi -> Rg = ms Rn")
				(list 'hReady "Gi -> blm_ready P L M A N") (list 'hOrder "Gi -> bls_order A B C O S") (list 'hBz "Gi -> blr_between B C Z") (list 'hBn (str "Gi -> blr_between B C " next-end))
				(list 'hStay (str "Gi -> blr_stays A B S " next-end " Br")) (list 'hLink "Gi -> blr_links Eh") (list 'hLinkIn "Gi -> blr_links Eg") (list 'hFiner "Gi -> blr_finer Eg Eh")
				(list 'hUn "Gi -> blr_undoes A B C S Nb Ev Eg Lo Cr") (list 'hEv "Gi -> pr M Y e. Ev")
				(list 'hCr (str "Gi -> pr (pr U Ra) (pr " u2s " " later ") e. Cr"))
				(list 'hQuiet "Gi -> blr_quiet A B C S Nb Ev Eg Lo")
				(list 'hEnd (sp "Gi -> blr_ends J Vf M A B C O S G Ij H W Z F Ls Ad Nb Ku" ends "Y Re (blm_and U (blm_and Ua (blm_and Ub Uc))) Rg Te P L R N b"))
				(list 'hTwo (sp "Gi -> blr_works J Vf A B C O S G Im Ij H Sb Db W Z F Ls Ad Nb Ku" ends "Y" u2s "Fc Ec Wc Rd Re Uc Tc Te P L R" n-end "b"))
				(list 'hArm (sp "Gi -> blr_arms J Vf M A B C O S G Im H Sb Db W Z F Ls Ad Nb Rn Br Ka Ku P L R" n-go "b"))
				(list 'hMeet (sp "Gi -> blr_meets J Vf A B C O S Im" log-in "w" next-end "f Ls Ad Nb" ends-in "Fc Ec Wc Rd Km P L R b"))
				(list 'hGap (sp "Gi -> blr_gaps J Vf A B C O S Ib Im" log-in "w" next-end "f Ls Ad Nb Ku" ends-in u1s "Rb" later "Ub Tb Tc P L R b"))
				(list 'hClose (sp "Gi -> blr_closes J Vf A B C O S Ib" log-in "w" next-end "f Ls Ad Nb" ends-in "Ke P L R b"))
				(list 'hOne (sp "Gi -> blr_nexts J Vf A B C O S G In Ib" log-in "Sa Da w" next-end "f Ls Ad Nb Ku" ends-in "Y U Ra Rb Ua Ta Tb P L R" n-one "b"))
				(list 'hOpen (sp "Gi -> blr_opens J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Fi E X Xc Jc Sa Da In Im Qn Rn Br Ko Bl P L R" n-all "b"))
				(list 'hStart (str "Gi -> ((blr_item M A S Fi E X /\\ (blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K /\\ blt_fork Vf Ls Xc Jc I In Im)) /\\ (pAdd I Q = pAdd In Qn /\\ pNat Qn))"))
				(list 'hCome #"Gi -> (blr_coming M A S Zs Dp Ra /\ mem_raw_loadRel M (pAdd A blf_body) u8 u1)") (list 'hLo "Gi -> pr M (pr U Ra) e. Lo")
				(list 'hRooms (sp "Gi -> blr_rooms C" next-end "Co Cc Cb Ra Qn Rn"))
				(list 'sM "xSet M") (list 'sY "xSet Y") (list 'sG "xSet G") (list 'sU "xSet U") (list 'sUa "xSet Ua") (list 'sUb "xSet Ub") (list 'sRn "xSet Rn") (list 'sX "xSet Ax") (list 'sV "xSet Av") (list 'sQn "xSet Qn")
				(list 'sRa "xSet Ra") (list 'sRb "xSet Rb") (list 'sRc (str "xSet " later))))
		(define class-names '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eg Eh Lo Cr Co Cc Cb Y U Ua Ub Uc Fi E X Xc Jc Sa Da Sb Db In Ib Im Ij Qn Rn Ra Rb Fc Ec Wc Rd Re Br
			Ta Tb Tc Te Ko Ka Ke Km Ku Bl P L R N Ax Av))
		# the words of a text
		(define blanks (string->list " ()"))
		(define (words text)
			(let loop ((cs (string->list text)) (word '()) (all '()))
				(let ((done (if (null? word) all (cons (list->string (reverse word)) all))))
					(if (null? cs) done
						(if (memv (car cs) blanks) (loop (cdr cs) '() done) (loop (cdr cs) (cons (car cs) word) all))))))
		(define (hyps names) (map (λ (h) (assq h known)) names))
		# a theorem with the hypotheses NAMES of `known`, about those classes and sets that are in its texts
		(define (station F name names sets text proof . bounds)
			(let* ((given (hyps names)) (all (words (fold (λ (r h) (str r " " (cadr h))) text given))) (used (λ (v) (member (symbol->string v) all))))
				(add-theorem F name `((Gi wff) (,@(filter used class-names) class) (,@(filter used (append '(b) sets '(w f e))) set) ,@(if (null? bounds) '() `((bound ,@bounds set))) ,@given) text proof)))
		(define (gi h) `(Lsyl ,h anl))
		(define branch-nat `(La1i ,(bkM-nat (offset "blc_size_branch"))))

		# --Numbers
		(theorem F blr_plusLe ((Z K class)) #"pNat Z /\ pNat K -> ~ paLT (pAdd Z K) Z" (proof (by lia)))
		(theorem F blr_stepsEnd ((T X Y K N class)) #"((pNat T /\ pNat X) /\ (pNat K /\ pNat N)) /\ Y = pAdd X (pMul K u1) -> pMul K u1 = K -> pAdd (pAdd T Y) N = pAdd (pAdd T X) (pAdd K N)" (proof (by lia :cert ((0 1)))))
		(theorem F blr_changesEnd ((G X N T class)) #"((pNat G /\ pNat X) /\ pAdd G X = N) /\ T = ms N -> pAdd G (pAdd X u1) = T" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F blr_changesMore ((G X Y N T class)) #"((pNat G /\ pNat X) /\ pNat Y) /\ (pAdd G Y = N /\ pAdd N X = T) -> pAdd G (pAdd X Y) = T" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blr_stepsMeet ((M K X Y Z T N class)) #"(((pNat M /\ pNat K) /\ (pNat X /\ pNat Y)) /\ (pNat T /\ pNat N)) /\ Z = pAdd X Y -> pAdd M (pAdd (pAdd K Z) (pAdd T N)) = pAdd (pAdd T Y) (pAdd X (pAdd M (pAdd K N)))" (proof (by lia :cert ((0 1)))))
		(theorem F blr_stepsClose ((T X K N class)) #"(pNat T /\ pNat X) /\ (pNat K /\ pNat N) -> pAdd K (pAdd T (pAdd X N)) = pAdd (pAdd T X) (pAdd K N)" (proof (by lia)))
		(theorem F blr_timesOne ((K class)) "pNat K -> pMul K u1 = K" (proof (by lia)))
		(theorem F blr_payLess ((N K Q class)) #"((pNat Q /\ pNat K) /\ pNat N) /\ ~ paLT Q (pAdd N K) -> ~ paLT Q K" (proof (by lia :cert ((0 1)))))
		(theorem F blr_payRoom ((C Z Co Cc Cb Js Q Rg class) (bound n set)) #"pNat Q /\ blr_rooms C Z Co Cc Cb Js Q Rg -> ~ paLT Q blc_most_octets"
			(named `(Lmpd ,(on 'anr 'anl 'anl) (!! opsElim n (exp (Lsyl blr_payLess (iand (iand (iand ,(on 'anl 'anl) (La1i ,(bkM-nat (offset "blc_most-octets")))) ,(on 'anr 'anl 'anl)) ,(on 'anr 'anr))))))))
		(define (nats . ps) (foldr (λ (p r) (if r `(sylc pAddNat ,p ,r) p)) #false ps))
		# as many steps: from P for the steps of the left side of EQ
		(define (steps eq p) `(mpbid ,(congr 'congr_blp_ok same same same same same same same eq) ,p))

		# --Parts of the shapes
		(define till-args '(J Vf M A B C O S G Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Bl Bw Y Js Un Rr Nc P L R N))
		(define F (add-theorem F 'blr_tillSet `((,@till-args class) (b set) (bound n s d g x y set))
			(str "A. n A. s A. d A. g A. x A. y ((" (sp "blr_from J Vf n A B C O S G Ij H s d W Z F g Ls Ad Nb Zs Dp Ev Lo Co Cc Cb Bw Js Js y Un") #" /\ (" (kept "Z" "Y" "M" "n") #" /\ "
				(gone "x" "g" "Rr") ")) -> " (goal "Bl" "n" "(pAdd (pAdd Nc (pMul Ku x)) N)") ") -> blr_till J Vf M A B C O S G Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Bl Bw Y Js Un Rr Nc P L R N b") (named 'Lid)))
		(define (till-by p) `(Lsyl (!! blr_tillSet n1 s1 d1 g1 x1 y1) (!! iald n1 (!! iald s1 (!! iald d1 (!! iald g1 (!! iald x1 (!! iald y1 (exp ,p)))))))))
		(define from-args '(J Vf M A B C O S G I H Sr D W Z F Rg Ls Ad Nb Zs Dp Ev Lo Co Cc Cb Bw Is Js Y Un))
		(define F (add-theorem F 'blr_fromReady `((,@from-args U P L N T class) (bound v k q set))
			(str #"(blm_ready P L U A N /\ pNat T) /\ " (sp "blr_from J Vf M A B C O S G I H Sr D W Z F Rg Ls Ad Nb Zs Dp Ev Lo Co Cc Cb Bw Is Js Y Un") " -> blm_ready P L M A T")
			'(Lmpd (Lsyl (!! blr_fromOut v k q) anr) (!! opsElim v (!! opsElim k (!! opsElim q (exp (Lsyl blr_allReady (iand anll (Lsyl anl anr))))))))))
		(define F (add-theorem F 'blr_fromNat `((,@from-args class) (bound v k q set))
			(str (sp "blr_from J Vf M A B C O S G I H Sr D W Z F Rg Ls Ad Nb Zs Dp Ev Lo Co Cc Cb Bw Is Js Y Un") " -> pNat Rg")
			'(Lmpd (Lsyl (!! blr_fromOut v k q) Lid) (!! opsElim v (!! opsElim k (!! opsElim q (exp (Lsyl blr_allNat (Lsyl anl anr)))))))))
		(define (open-from p body) `(Lmpd (Lsyl (!! blr_fromOut v k q) ,p) (!! opsElim v (!! opsElim k (!! opsElim q (exp ,body))))))
		(theorem F blr_bodyC ((M A C S Z Zs Dp Ev Lo Co Cc Cb Bw Is Js Y U T Q Rg class))
			"U = T -> (blr_body M A C S Z Zs Dp Ev Lo Co Cc Cb Bw Is Js Y U Q Rg <-> blr_body M A C S Z Zs Dp Ev Lo Co Cc Cb Bw Is Js Y T Q Rg)" (proof (by congr)))
		# what is kept from the start of the branch on, with what a further step has kept
		(define chain-hyps '(hOrder hBz hBn hStay hLinkIn sM sY))
		(define F (station F 'blr_chained (append chain-hyps '(sV)) '(m n)
			(str #"Gi /\ (" (inv "m") #" /\ " (kept-in next-end "Av" "m" "n") ") -> " (inv "n"))
			(let ((kept0 (on 'anr 'anl 'anl)) (step (on 'anr 'anr)))
				(named `(iand
					(iand (Lsyl blm_sameThen (iand ,(fst kept0) (Lsyl blm_sameLess (iand
							(Lsyl blr_innerMore (iand (iand ,(gi 'hOrder) (iand ,(gi 'hBz) ,(gi 'hBn))) (Lsyl blr_plusLe (iand (Lsyl anl ,(gi 'hBz)) ,branch-nat)))) ,(fst step)))))
						(Lmpd (iand ,(snd kept0) ,(snd step)) (Lsyl (blr_linksAt sM xSetS xSetS sY sV) ,(gi 'hLinkIn))))
					(Lmpd ,(on 'anr 'anl 'anr) (Lmpd ,(fst step) (Lsyl (blr_armStaysAt xSetS xSetS (xSetP xSetS (xSetP xSetS xSetS))) ,(gi 'hStay)))))))))
		# at a new memory, from the proofs that hold before and after a step that began with the names of the set V
		(define (chained v gi old step) `(Lsyl (blr_chained ,@chain-hyps ,v) (iand ,gi (iand ,old ,step))))

		# --The stations, from the last one
		(define end-hyps '(hN hKu hTe hRg hLink hEnd sM sY))
		(define F (station F 'blr_atEnd end-hyps '(m n s d g x y)
			(str #"Gi /\ (" (kept "Z" "Y" "M" "m") #" /\ (" (outer "n" "G" "Ij" "s" "d" "g" "u1" "Re" "Re" "y" u3s) #" /\ (" (kept "Z" "Y" "m" "n") #" /\ " (gone "x" "g" "Rn") "))) -> "
				(goal "bln_ended" "n" (str "(pAdd (pAdd Te (pMul Ku x)) " n-end ")")))
			(let* ((c 'anl) (g (λ (h) `(Lsyl ,h ,(on 'anl 'anl)))) (old (on 'anl 'anr 'anl)) (new (on 'anl 'anr 'anr 'anr 'anl)) (x (on 'anl 'anr 'anr 'anr 'anr)))
				(named (open-from (on 'anr 'anr 'anl)
					(steps `(sylc blr_stepsEnd (iand (iand (iand ,(g 'hTe) (sylc pMulNat ,(g 'hKu) ,(fst x))) (iand ,(g 'hKu) ,(g 'hN))) (Dmuladd ,(g 'hKu) ,(fst x) (La1i ,(bkM-nat 1)))) (Lsyl blr_timesOne ,(g 'hKu)))
						`(Lmpd (iand
								(iand ,(on 'anr 'anl) (iand (Lsyl blm_sameThen (iand ,(fst old) ,(fst new))) (Lmpd (iand ,(snd old) ,(snd new)) (Lsyl (blr_linksAt sM xSetS xSetS sY sY) ,(g 'hLink)))))
								(iand (iand (sylc pAddNat ,(fst x) (La1i ,(bkM-nat 1))) (Lsyl blr_changesEnd (iand (iand (iand (Lsyl blr_allNat ,(on 'anr 'anl)) ,(fst x)) ,(snd x)) ,(g 'hRg))))
									(mpbid (Lsyl blr_bodyC (La1i (Teqtr (!! blm_andAssoc x1) (!! blm_andAssoc x1)))) ,(on 'anr 'anr))))
							(Lsyl (blr_endsAt xSetS xSetS xSetS xSetS xSetS xSetS xSetS blm_addSet xSetS) ,(g 'hEnd)))))))))

		(define go-hyps (append end-hyps '(hTwo sU sUa sUb sRn)))
		(define set-1 '(blm_andSet sU sUa))
		(define set-2 `(blm_andSet ,set-1 sUb))
		(define F (station F 'blr_atGo go-hyps '(m)
			(str #"Gi /\ ((blm_ready P L m A " n-end #" /\ " (at-item "m") #") /\ (" (kept "Z" "Y" "M" "m") #" /\ " (outer "m" "G" "Im" "Sb" "Db" "Rn" "u1" "Rd" later "Y" u2s) ")) -> " (goal "bln_go" "m" n-go))
			`(Lmpd (iand (iand ,(on 'anr 'anl 'anl) ,(on 'anr 'anl 'anr)) (iand ,(on 'anr 'anr 'anr)
					,(till-by `(Lsyl (blr_atEnd ,@end-hyps) (iand ,(on 'anl 'anl) (iand ,(on 'anl 'anr 'anr 'anl) anr))))))
				(Lsyl (blr_worksAt xSetS sRn) ,(gi 'hTwo)))))

		# M is ready for as many steps as the proof NAT is about, from what is known between 2 items there
		(define (ready-by gi nat from) `(Lsyl (!! blr_fromReady v2 k2 q2) (iand (iand (Lsyl hReady ,gi) ,nat) ,from)))
		(define (lifted gi) (λ (h) `(Lsyl ,h ,gi)))
		(define (nat-end g) (nats (g 'hKu) (g 'hN)))
		(define (nat-go g) (nats (g 'hTc) (nat-end g)))
		(define (nat-meet g) (nats (g 'hKm) (nats (g 'hKa) (nat-end g))))
		(define (times g x) `(sylc pMulNat ,(g 'hKu) ,x))
		(define arm-hyps (append go-hyps '(hOrder hBz hArm hFiner hUn hEv hLo hCr hReady hTc sX sRa sRc hStart sG)))
		(define F (station F 'blr_atArm arm-hyps '(m a s d y g)
			(str #"Gi /\ ((" (inv "m") #" /\ " (inner "m" "a" "Im" "s" "d" "g" "mz" "Rd" later "y" u2s) #") /\ (" (at-item "m") #" /\ " (gone "Ax" "g" "Rn") ")) -> "
				(goal "bln_second_arm" "m" (n-arm "Ax")))
			(let* ((before (λ steps (apply on (cons 'anl steps)))) (deep (λ steps (apply on (append '(anl anl) steps)))) (g (lifted (deep 'anl))) (h (lifted (before 'anl)))
					(all1 (before 'anr 'anl)) (body1 (before 'anr 'anr)) (known1 (fst body1)) (kept0 (deep 'anr 'anl 'anl 'anl)) (item (deep 'anr 'anr 'anl)) (gone1 (deep 'anr 'anr 'anr))
					(all0 (on 'anr 'anl)) (same-arm (on 'anr 'anr 'anl 'anl)) (blocks (on 'anr 'anr 'anl 'anr)) (again (on 'anr 'anr 'anr 'anl)) (open (on 'anr 'anr 'anr 'anr))
					(order (g 'hOrder)) (keeps `(iand ,order (Lsyl blm_sameLess (iand (Lsyl blr_armingBehind ,order) ,same-arm))))
					(undo (λ (from set) `(Lmpd (iand ,same-arm ,blocks) (Lsyl (blr_undoesAt sM xSetS xSetS ,from ,set) ,(g 'hUn)))))
					(names `(Lmpd (iand (iand ,(g 'hEv) ,(snd kept0)) (iand ,again (Lsyl (!! blr_sameGenAt p2 sG) (iand (Lsyl blr_allGen ,(pth (g 'hStart) 'anl 'anr 'anl)) (Lsyl blr_allGen ,all0))))) ,(fst (undo 'sY 'sY)))) (reads `(Lmpd (iand ,again (iand ,(g 'hLo) ,(g 'hCr))) ,(snd (undo '(xSetP sU sRa) `(xSetP ,set-2 sRc))))))
				(named (open-from (on 'anr 'anl 'anr)
					`(Lmpd (iand (iand ,(ready-by (before 'anl) (nat-go h) (before 'anr 'anl 'anr)) ,(before 'anr 'anr 'anr))
							(iand (iand ,(on 'anr 'anl) ,(before 'anr 'anl 'anl 'anr)) (!! iald n (!! iald o (!! iald r (exp
								(Lsyl (blr_atGo ,@go-hyps) (iand ,(deep 'anl) (iand
									(iand (Lsyl blr_allReady (iand (iand ,(g 'hReady) ,(nat-end g)) ,all0))
										(iand (Lmpd ,(fst item) (Lsyl blr_workKeep ,keeps)) (Lsyl (!! blr_armAllowedKeep p2 r2 q2 x2) (iand ,keeps (iand ,(fst known1) ,(snd item))))))
									(iand (iand (Lsyl blm_sameThen (iand ,(fst kept0) (Lsyl blm_sameLess (iand (Lsyl blr_armingInner (iand ,order ,(g 'hBz))) ,same-arm)))) (Lmpd ,(snd names) (Lsyl (blr_finerAt sM xSetS sY) ,(g 'hFiner))))
										(Lsyl (!! blr_fromSet o r q) (iand ,all0 (iand
											(iand (Lmpd ,(fst known1) (Lsyl blr_comingKeep ,keeps))
												(iand ,open (iand ,(fst names) (Lmpd ,(snd (snd (snd known1))) ,reads))))
											(Lsyl (!! blr_roomsBack r2 i2 t2) (iand (iand (Lsyl anl ,(g 'hBz)) (iand (iand (Lsyl blr_allNat ,all1) ,(fst gone1)) ,(snd gone1))) ,(snd body1))))))))))))))))
						(Lsyl (blr_armsAt xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS xSetS sX) ,(h 'hArm))))))))

		(define meet-hyps (append arm-hyps '(hBn hStay hLinkIn hMeet hKa hKm)))
		(define F (station F 'blr_atMeet meet-hyps '(m a s d y g)
			(str #"Gi /\ (" (inv "m") #" /\ (" (inner "m" "a" "Im" "s" "d" "g" "mz" later later "y" u2s) #" /\ " (gone "Ax" "g" "Rn") ")) -> " (goal "bln_next" "m" (str "(pAdd Km " (n-arm "Ax") ")")))
			(let ((g (lifted 'anl)) (from (on 'anr 'anr 'anl)))
				`(Lmpd (iand ,(ready-by 'anl (nats (nats (g 'hKa) (times g (on 'anr 'anr 'anr 'anl))) (nat-go g)) from) (iand ,from (!! iald n (exp
						(Lsyl (blr_atArm ,@arm-hyps) (iand ,(on 'anl 'anl) (iand
							(iand ,(chained 'xSetS (on 'anl 'anl) (on 'anl 'anr 'anl) (on 'anr 'anr 'anr)) ,(on 'anr 'anl))
							(iand ,(on 'anr 'anr 'anl) ,(on 'anl 'anr 'anr 'anr)))))))))
					(Lsyl (blr_meetsAt xSetS ,set-2 xSetS xSetS xSetS xSetS xSetS blm_addSet) ,(g 'hMeet))))))

		(define gap-hyps (append (filter (λ (h) (not (eq? h 'sX))) meet-hyps) '(hGap hTb)))
		(define F (station F 'blr_gapTill gap-hyps '(m y g x c)
			(str #"Gi /\ (" (inv "m") #" /\ " (gone "x" "g" "Rn") ") -> "
				(sp "blr_till J Vf m A B C O S c Im" log-in "w" next-end "f Ls Ad Nb Ku" ends-in "bln_next mz y" later u2s "g Tc P L R" (n-gap "x") "b"))
			(let* ((h (lifted (on 'anl 'anl))) (old (on 'anl 'anr 'anr)) (new (on 'anr 'anr 'anr)) (x (fst old)) (x1 (fst new)))
				(till-by (steps `(Lsyl blr_stepsMeet (iand (iand (iand (iand ,(h 'hKm) ,(h 'hKa)) (iand ,(times h x) ,(times h x1))) (iand ,(h 'hTc) ,(nat-end h))) (Dmuladd ,(h 'hKu) ,x ,x1)))
					`(Lsyl (blr_atMeet ,@(map (λ (h) (if (eq? h 'sX) 'blm_addSet h)) meet-hyps)) (iand ,(on 'anl 'anl) (iand
						,(chained 'xSetS (on 'anl 'anl) (on 'anl 'anr 'anl) (on 'anr 'anr 'anl))
						(iand ,(on 'anr 'anl) (iand (sylc pAddNat ,x ,x1)
							(Lsyl blr_changesMore (iand (iand (iand (Lsyl (!! blr_fromNat v2 k2 q2) ,(on 'anr 'anl)) ,x) ,x1) (iand ,(snd new) ,(snd old))))))))))))))
		(define F (station F 'blr_atGap gap-hyps '(m s d y g x)
			(str #"Gi /\ (" (inv "m") #" /\ (" (inner "m" "G" "Ib" "s" "d" "g" "mz" "Rb" "Rb" "y" u1s) #" /\ " (gone "x" "g" "Rn") ")) -> " (goal "bln_next" "m" (str "(pAdd Tb " (n-gap "x") ")")))
			(let ((g (lifted 'anl)) (from (on 'anr 'anr 'anl)) (gone1 (on 'anr 'anr 'anr)))
				`(Lmpd (iand ,(ready-by 'anl (nats (times g (fst gone1)) (nat-meet g)) from) (iand ,from
						(!! iald c (Lsyl (blr_gapTill ,@gap-hyps) (iand anl (iand ,(on 'anr 'anl) ,gone1))))))
					(Lsyl (blr_gapsAt xSetS xSetS sG xSetS xSetS xSetS blm_addSet) ,(g 'hGap))))))

		(define close-hyps (append gap-hyps '(hClose hKe sRb)))
		(define F (station F 'blr_atClose close-hyps '(m s d y g x)
			(str #"Gi /\ (" (inv "m") #" /\ (" (inner "m" "G" "Ib" "s" "d" "g" "u1" "Rb" "Rb" "y" u1s) #" /\ " (gone "x" "g" "Rn") ")) -> "
				(goal "bln_ended" "m" (str "(pAdd (pAdd Tb (pMul Ku x)) " n-one ")")))
			(let* ((g (lifted 'anl)) (from (on 'anr 'anr 'anl)) (x (times g (on 'anr 'anr 'anr 'anl))))
				(steps `(Lsyl blr_stepsClose (iand (iand ,(g 'hTb) ,x) (iand ,(g 'hKe) ,(nat-meet g))))
					`(Lmpd (iand ,(ready-by 'anl (nats (g 'hTb) (nats x (nat-meet g))) from) (iand ,from (!! iald n (exp
							(Lsyl (blr_atGap ,@gap-hyps) (iand ,(on 'anl 'anl) (iand ,(chained 'xSetS (on 'anl 'anl) (on 'anl 'anr 'anl) (on 'anr 'anr)) (iand ,(on 'anr 'anl) ,(on 'anl 'anr 'anr 'anr)))))))))
						(Lsyl (blr_closesAt xSetS ,set-1 xSetS sG xSetS xSetS xSetS sRb blm_addSet) ,(g 'hClose)))))))

		(define one-hyps (append close-hyps '(hOne)))
		(define F (station F 'blr_atOne one-hyps '(m)
			(str #"Gi /\ (" (inv "m") #" /\ " (inner "m" "G" "In" "Sa" "Da" "Rn" "u1" "Ra" "Ra" "Y" "U") ") -> " (goal "bln_next" "m" n-all))
			(let ((g (lifted 'anl)))
				`(Lmpd (iand ,(ready-by 'anl (nats (g 'hKe) (nat-meet g)) (on 'anr 'anr)) (iand ,(on 'anr 'anr) ,(till-by
						`(Lsyl (blr_atClose ,@close-hyps) (iand ,(on 'anl 'anl) (iand ,(chained 'sY (on 'anl 'anl) (on 'anl 'anr 'anl) (on 'anr 'anr 'anl)) (iand ,(on 'anr 'anl) ,(on 'anr 'anr 'anr))))))))
					(Lsyl (blr_nextsAt xSetS sRn) ,(g 'hOne))))))

		# --The start, and the branch as a whole
		(define start-hyps (append one-hyps '(hQuiet hCome hRooms sQn)))
		(define F (station F 'blr_atStart start-hyps '(m)
			(str "Gi /\\ (" (sp "blr_all J v Vf m A B C O S G In Qn" log-in "Sa Da w" next-end "f Rn mz Ls Ad Nb k") #" /\ ((blm_same (blr_opening A B C S Z) M m /\ blr_blocks M m A Nb) /\ pr m (pr w (pr f e)) e. Br)) -> "
				(goal "bln_next" "m" n-all))
			(let* ((g (lifted 'anl)) (same-open (on 'anr 'anr 'anl 'anl)) (order (g 'hOrder)) (between `(iand ,order ,(g 'hBz))) (moved (λ (lemma) `(Lsyl blm_sameLess (iand (Lsyl ,lemma ,between) ,same-open))))
					(quiet (λ (set) `(Lmpd (iand ,(moved 'blr_openingWalks) ,(on 'anr 'anr 'anl 'anr)) (Lsyl (!! blr_quietAt m1 n1 y1 sM xSetS ,set) ,(g 'hQuiet)))))
					(names `(Lmpd ,(g 'hEv) ,(fst (quiet 'sY)))))
				(named `(Lsyl (blr_atOne ,@one-hyps) (iand anl (iand
					(iand (iand ,(moved 'blr_openingInner) ,(snd names)) ,(on 'anr 'anr 'anr))
					(Lsyl (!! blr_fromAt v k qa sQn) (iand ,(on 'anr 'anl) (iand
						(iand (Lmpd ,(fst (g 'hCome)) (Lsyl blr_comingKeep (iand ,order ,(moved 'blr_openingBehind))))
							(iand (Lsyl blr_openingBody (iand (iand ,between ,same-open) ,(snd (g 'hCome)))) (iand ,(fst names) (Lmpd ,(g 'hLo) ,(snd (quiet '(xSetP sU sRa)))))))
						,(g 'hRooms))))))))) 'v 'k))
		(theorem F pub blr_branched ((Gi wff)
				(J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eg Eh Lo Cr Co Cc Cb Y U Ua Ub Uc Fi E X Xc Jc Sa Da Sb Db In Ib Im Ij Qn Rn Ra Rb Fc Ec Wc Rd Re Br
					Ta Tb Tc Te Ko Ka Ke Km Ku Bl P L R N class) (b set) (bound w f e set)
				(sM "xSet M") (sY "xSet Y") (sG "xSet G") (sU "xSet U") (sUa "xSet Ua") (sUb "xSet Ub") (sQn "xSet Qn") (sRn "xSet Rn") (sRa "xSet Ra") (sRb "xSet Rb")
				(sRc "xSet (pr (blt_with Fc Ec Wc) Rd)")
				(hN "Gi -> pNat N") (hKu "Gi -> pNat Ku") (hTa "Gi -> pNat Ta") (hTb "Gi -> pNat Tb") (hTc "Gi -> pNat Tc") (hTe "Gi -> pNat Te")
				(hKa "Gi -> pNat Ka") (hKm "Gi -> pNat Km") (hKe "Gi -> pNat Ke") (hNr "Gi -> pNat Rn") (hRg "Gi -> Rg = ms Rn")
				(hReady "Gi -> blm_ready P L M A N") (hOrder "Gi -> bls_order A B C O S") (hBz "Gi -> blr_between B C Z") (hBn "Gi -> blr_between B C (pAdd Z blc_size_branch)")
				(hStart #"Gi -> ((blr_item M A S Fi E X /\ (blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K /\ blt_fork Vf Ls Xc Jc I In Im)) /\ (pAdd I Q = pAdd In Qn /\ pNat Qn))")
				(hCome #"Gi -> (blr_coming M A S Zs Dp Ra /\ mem_raw_loadRel M (pAdd A blf_body) u8 u1)") (hEv "Gi -> pr M Y e. Ev") (hLo "Gi -> pr M (pr U Ra) e. Lo")
				(hCr "Gi -> pr (pr U Ra) (pr (blm_and (blm_and U Ua) Ub) (pr (blt_with Fc Ec Wc) Rd)) e. Cr")
				(hRooms "Gi -> blr_rooms C (pAdd Z blc_size_branch) Co Cc Cb Ra Qn Rn")
				(hStay "Gi -> blr_stays A B S (pAdd Z blc_size_branch) Br") (hLink "Gi -> blr_links Eh") (hLinkIn "Gi -> blr_links Eg") (hFiner "Gi -> blr_finer Eg Eh") (hUn "Gi -> blr_undoes A B C S Nb Ev Eg Lo Cr") (hQuiet "Gi -> blr_quiet A B C S Nb Ev Eg Lo")
				(hOpen "Gi -> blr_opens J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Fi E X Xc Jc Sa Da In Im Qn Rn Br Ko Bl P L R (pAdd Ta (pAdd Ke (pAdd Km (pAdd Ka (pAdd Ku N))))) b")
				(hOne "Gi -> blr_nexts J Vf A B C O S G In Ib (blo_and H e) Sa Da w (pAdd Z blc_size_branch) f Ls Ad Nb Ku Zs Dp Ev Eg Lo Co Cc Cb Y U Ra Rb Ua Ta Tb P L R (pAdd Ke (pAdd Km (pAdd Ka (pAdd Ku N)))) b")
				(hClose "Gi -> blr_closes J Vf A B C O S Ib (blo_and H e) w (pAdd Z blc_size_branch) f Ls Ad Nb Zs Dp Ev Eg Lo Co Cc Cb Ke P L R b")
				(hGap "Gi -> blr_gaps J Vf A B C O S Ib Im (blo_and H e) w (pAdd Z blc_size_branch) f Ls Ad Nb Ku Zs Dp Ev Eg Lo Co Cc Cb (blm_and U Ua) Rb (pr (blt_with Fc Ec Wc) Rd) Ub Tb Tc P L R b")
				(hMeet "Gi -> blr_meets J Vf A B C O S Im (blo_and H e) w (pAdd Z blc_size_branch) f Ls Ad Nb Zs Dp Ev Eg Lo Co Cc Cb Fc Ec Wc Rd Km P L R b")
				(hArm "Gi -> blr_arms J Vf M A B C O S G Im H Sb Db W Z F Ls Ad Nb Rn Br Ka Ku P L R (pAdd Tc (pAdd Ku N)) b")
				(hTwo "Gi -> blr_works J Vf A B C O S G Im Ij H Sb Db W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y (blm_and (blm_and U Ua) Ub) Fc Ec Wc Rd Re Uc Tc Te P L R (pAdd Ku N) b")
				(hEnd "Gi -> blr_ends J Vf M A B C O S G Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Re (blm_and U (blm_and Ua (blm_and Ub Uc))) Rg Te P L R N b"))
			"Gi -> blp_ok P L R Bl M (sxd_from1 (cgr_w A mz)) b (pAdd Ko (pAdd Ta (pAdd Ke (pAdd Km (pAdd Ka (pAdd Ku N))))))"
			(let* ((start (λ steps (apply pth (cons 'hStart steps)))) (room (start 'anr 'anr)))
				`(Lmpd (iand
						(iand (iand (iand (Lsyl blr_allReady (iand (iand hReady ,(nats 'hTa (nats 'hKe (nats 'hKm (nats 'hKa (nats 'hKu 'hN)))))) ,(start 'anl 'anr 'anl))) ,(start 'anl 'anl)) ,(start 'anl 'anr))
							(iand (iand hBz hBn) (iand (iand ,(start 'anr 'anl) (iand ,room (Lsyl (!! blr_payRoom v) (iand ,room hRooms))))
							(iand hRg hNr))))
						(!! iald m (!! iald v (!! iald k (!! iald w (!! iald f (!! iald e (exp (!! blr_atStart v k ,@start-hyps)))))))))
					(Lsyl (!! blr_opensOut m v k w f e) hOpen))))
	))
