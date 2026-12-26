# The row of a branch that fuses no comparison, up to its 1st arm: `blr_opens` for a condition with any place, also a label
(define-library (backend baseline proof plainrow)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) field offset arena-size)
		(only (backend baseline proof ways) way-steps)
		(only (backend baseline proof relate) core-of)
		(only (backend baseline proof links) args-text add-linked name-at pool passing ready)
		(only (backend baseline proof chains) via-way returned has)
		(only (backend baseline proof anychains) via-any settled)
		(only (backend baseline proof labelled) fetch-any)
		(only (backend baseline proof rowchains) item-at item-proofs)
		(only (backend baseline proof branchways) branch-plain branch-test)
		(only (backend baseline proof branchtest) test-steps)
		(only (backend baseline proof firstarm) first-steps)
		(prefix (only (backend baseline proof compares) F) backend/baseline/proof/compares:)
		(prefix (only (backend baseline proof rowchains) F) backend/baseline/proof/rowchains:)
		(prefix (only (backend baseline proof branchfacts) F) backend/baseline/proof/branchfacts:))
	(export F plain-steps row-classes set-hyps left-text right-text forked-text later-text row-start row-room add-row-run add-opens)
	(begin
		(define F (unit "backend/baseline/proof/plainrow"))
		(import-unit F backend/baseline/proof/compares:F)
		(import-unit F backend/baseline/proof/rowchains:F)
		(import-unit F backend/baseline/proof/branchfacts:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define next-end "(pAdd Z blc_size_branch)")
		(define near (str "paLT Im " (number-text (expt 2 32))))

		# --What is given, with the item opened, which is at Pi, for the comparison HW that waits, the test, the jump, and the state SA and DA of the 1st arm
		(define words
			(let ((w (λ (f v) (str "blt_at M Ti Pi blf_work_" f " " v))))
				(str "((" (w "op" "blc_op_branch") #" /\ " (w "n" "Ni") #") /\ (" (w "a" "Ai") #" /\ " (w "b" "(natv Cx)") #")) /\ ((" (w "c" "Ci") #" /\ " (w "d" "Di") #") /\ " (w "v" "Vi") ")")))
		(define spots (str #"(blr_between B C Z /\ blr_between B C " next-end ")"))
		(define sums #"(pAdd I Q = pAdd In Qn /\ (pNat Qn /\ ~ paLT Qn blc_most_octets))")
		(define (all-text rg hw) (str "blr_all J V Vf M A B C O S G I Q H Sr D W Z F " rg " " hw " Ls Ad Nb K"))
		(define (forked-text jump fu) (str "(blr_forked J Vf M A B C O S G H Sr D W Z F Rn Ls Ad Nb " jump " In Im " fu ")"))
		(define (later-text sa da br) (str "blr_afterOpen J Vf M A B C O S G In Qn H " sa " " da " Z Rn Ls Ad Nb " br " P L R N b"))
		(define (left-text hw)
			(str #"((blm_ready P L M A N /\ " (all-text "(ms Rn)" hw) #") /\ (((mem_raw_loadRel M (pAdd A blf_item) u8 Pi /\ blm_far (blr_behind A S) Ti) /\ (" words #")) /\ blt_isName Cx))"))
		(define (right-text test jump later)
			(str #"((((blt_text Vf Ls " test #" I Mi /\ blt_text Vf Ls (blt_jcc " jump #" U) Mi In) /\ (sx_isNat U /\ pAdd In (natv U) = Im)) /\ " near #") /\ (("
				spots #" /\ pNat Rn) /\ (" sums #" /\ " later ")))"))

		# --The state at the start: LEFT is the path to the text of `left-text`, and what is given ends with that of `right-text`. The text has ROOM octets at most, as LEMMA
		# proves, and (LOAD TEXT) proves it as the 1st procedure wants it
		(define proof-keys '(core nat-q nat-n same nat-0 ahead area layout has more pre rest labels past nat-start old more-0 regs name named num item was fork sixth rooms spots later))
		(define (row-start left room lemma load)
			(let* ((l (λ path (apply on (append left path)))) (ready-0 (l 'anl 'anl)) (all-0 (l 'anl 'anr)) (fork (on 'anr 'anl)) (sums (on 'anr 'anr 'anr 'anl))
					(old (pth all-0 'anl 'anl 'anl)) (rest (pth all-0 'anr)) (nat-0 (core-of old 'nat-i)) (name (l 'anr 'anr)) (regs (pth all-0 'anl 'anr))
					(two `(Lsyl blr_forkTwo (iand (iand ,(fst fork) ,(pth (core-of old 'to) 'anr 'anl 'anr)) ,(snd fork))))
					(rooms `(iand (iand (iand ,nat-0 ,(fst (core-of old 'room))) (iand ,(pth fork 'anl 'anl 'anr 'anl 'anl 'anr) ,(pth sums 'anr 'anl))) ,(fst sums)))
					(on-end `(Lsyl blr_branchOn (iand (iand (iand ,nat-0 ,(pth fork 'anl 'anl 'anl 'anl 'anl 'anr)) ,(pth two 'anl 'anr)) ,(pth two 'anr 'anl 'anl)))))
				(list (cons 'mem 'hM) (cons 'own (field "args")) (cons 'room room) (cons 'next 0) (cons 'proofs proof-keys) (cons 'size arena-size) (cons 'field field) (cons 'words '())
					(cons 'core `(Lsyl bls_coreCut (iand (iand (Lsyl blr_coreComes (iand (iand ,old ,(pth rest 'anl 'anl 'anl)) ,(load (pth fork 'anl 'anl 'anl)))) (sylc pAddNat ,(n room) ,(n 0)))
						(Lsyl ,lemma (iand (iand ,rooms ,on-end) ,(pth sums 'anr 'anr))))))
					(cons 'nat-q (n 0)) (cons 'nat-n (pth ready-0 'anl 'anr)) (cons 'same #false) (cons 'ahead #false) (cons 'nat-0 nat-0) (cons 'area (snd ready-0))
					(cons 'layout (pth ready-0 'anl 'anl 'anl)) (cons 'has (pth ready-0 'anl 'anl 'anr)) (cons 'more #false) (cons 'row #false) (cons 'left 0) (cons 'pre 'Lid)
					(cons 'rest rest) (cons 'labels (snd regs)) (cons 'past #false) (cons 'nat-start nat-0) (cons 'hv 'hV) (cons 'hk 'hK)
					(cons 'old old) (cons 'more-0 (pth all-0 'anl 'anl 'anr)) (cons 'regs regs) (cons 'name name) (cons 'named `(iand ,name (Lsyl (!! blr_homedOf ,(car pool)) (iand ,(pth regs 'anl 'anl) ,(fst name)))))
					(cons 'num '(La1i (ax_mp abl_numLit anl))) (cons 'item (l 'anr 'anl)) (cons 'was all-0)
					(cons 'fork fork) (cons 'sixth (pth two 'anr 'anl 'anl)) (cons 'rooms rooms) (cons 'spots (on 'anr 'anr 'anl)) (cons 'later (on 'anr 'anr 'anr 'anr)))))
		# `bls_core` in the state ST with the room that is left, which NAT-LEFT proves to be a number, where SUM proves the sum of the octets
		(define (row-room st nat-left sum)
			(let ((core (λ (k) (core-of (has st 'core) k))) (old (λ (k) (core-of (has st 'old) k))))
				`(iand ,(core 'ground) (iand (iand ,(core 'to) ,(core 'pos))
					(iand (iand ,nat-left (Lsyl blr_rowEnd (iand (iand (iand (iand ,(pth (has st 'rooms) 'anl 'anl) (iand ,(core 'nat-i) ,nat-left)) (iand ,(old 'nat-o) (Lsyl bls_natEnd ,(core 'order)))) ,sum) ,(snd (old 'room)))))
						(iand ,(core 'places-type) ,(core 'places)))))))
		(define row-classes '(J V Vf M A B C O S G I Q H Sr D W Z F Rn Ls Ad Nb K Cx Ni Ai Ci Di Vi Pi Ti Mi U In Im Qn P L R N))
		(define set-hyps '((hM "xSet M") (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z") (hV "xSet V") (hK "xSet K")))
		# the row TAG with its item opened, from GIVEN on, by CHAIN from START. It binds USED names, but only within
		(define (add-row-run F tag more hyps given steps used left start chain)
			(define goal (str given " -> blp_ok P L R bln_sink_branch M " (args-text '("A")) " b (pAdd " (number-text steps) " N)"))
			(define names (take pool used))
			(define run (str "blr_rowRun" tag))
			(add-theorem
				(add-linked F run `((,@row-classes ,@more class) (b set) (bound ,@names set) ,@set-hyps ,@hyps) goal steps used
					(list `(Lsyl bls_natA ,(core-of (apply on (append left '(anl anr anl anl anl))) 'order))) '(#false) (apply on (append left '(anl anl anl anr))) start chain)
				(string->symbol (str "blr_rowDoes" tag)) `((,@row-classes ,@more class) (b set) ,@set-hyps ,@hyps) goal
				(named `(!! ,(string->symbol run) ,@names ,@(map car set-hyps) ,@(map car hyps)))))

		# --The end: the test and all behind it
		(define (ends st)
			(let* ((names (map (λ (i) (name-at st i)) (iota 0 1 13))) (four (map (λ (i) (list-ref names i)) '(3 4 5 6))) (now (settled st four)) (rest (car now)) (past (cdr now))
					(core (λ (k) (core-of (has st 'core) k))) (ord (core 'order)) (fork (has st 'fork)) (rooms (has st 'rooms))
					(nat-qq `(sylc pAddNat ,(n 6) ,(pth rooms 'anl 'anr 'anr))) (seven `(Lsyl blr_sevenLong (iand ,(core 'nat-i) ,(snd (core 'to)))))
					(sums `(Lsyl blr_branchSum (iand (iand ,rooms (iand ,(core 'nat-i) ,(pth fork 'anl 'anl 'anl 'anl 'anl 'anr))) (iand ,seven ,(has st 'sixth)))))
					(whole (row-room st `(sylc pAddNat ,(n 7) ,nat-qq) (snd sums)))
					(call (pth past 'anl 'anl)) (wide `(Lsyl blm_sameLess (iand (Lsyl blr_calledTexts ,ord) ,call)))
					(more `(Lsyl (blr_moreAny hZ) (iand (iand ,ord ,call) ,(has st 'more-0))))
					(num `(Lsyl (!! blr_regNum ,@(map (λ (i) (list-ref names i)) (iota 3 1 11))) (iand (iand ,(core 'places) ,(has st 'named)) ,(has st 'num))))
					(again `(Lsyl (!! blr_againTexts ,@four) (iand (iand ,ord (Lsyl blm_sameLess (iand (Lsyl blr_textsFlat ,ord) ,wide))) (La1i (ax_mp tru (!! blr_againSelf ,@four)))))))
				(list `(Lsyl (!! blr_testOpens ,@names xSetS hA hB hC hO hG hZ xSetS blm_addSet xSetS)
						(iand (iand (iand ,(ready st '()) (iand ,whole ,nat-qq))
								(iand (iand (iand ,more ,(has st 'regs)) ,rest) (iand ,num (Lsyl blr_noneWaits (iand ,(pth more 'anl 'anr) ,same)))))
							(iand (iand (iand ,(has st 'spots) (iand (iand ,wide ,(snd past)) ,again))
									(iand (iand ,(pth fork 'anl 'anl 'anr) ,(pth fork 'anl 'anr)) ,(snd fork)))
								(iand (iand ,(fst sums) ,(pth rooms 'anl 'anr 'anr)) ,(has st 'later)))))
					(list test-steps first-steps) (+ (has st 'next) 13))))
		(define plain-steps (+ (apply way-steps branch-plain) (+ (list-ref fetch-any 3) (+ test-steps first-steps))))
		(define plain-jump "(sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))")
		(define plain-test "(bl_test Sr (sx_bWord Cx))")
		(define F
			(add-row-run F "Plain" '() '() (str (left-text "mz") #" /\ " (right-text plain-test plain-jump (later-text "Sr" "D" (forked-text plain-jump "mz")))) plain-steps 43 '(anl)
				(row-start '(anl) 10 'blr_branchRoom (λ (text) `(Lmpd ,text (Lsyl blr_testText ,same))))
				(via-way branch-plain
					(λ (st) (append (item-proofs st 'Qb "b")
						(list (cons '(load A "item") (item-at st)) (cons '(below X) (snd (has st 'name))) (cons '(fact (ltu X 4096)) (snd (snd (has st 'name))))
							(cons '(load A "held") `(Lsyl blr_noneWaits (iand ,(pth (has st 'more-0) 'anl 'anr) ,same))))))
					(passing (list #false #false (λ (st) '(La1i (Teqcom natv_Z))))
						(via-any fetch-any (λ (st) `(iand ,(has st 'named) ,(has st 'num)))
							(returned branch-test ends))))))

		# --The row
		(define (after m v k w f e)
			(str "((blr_all J " v " Vf " m " A B C O S G In Qn (blo_and H " e ") Sa Da " w " " next-end " " f " Rn mz Ls Ad Nb " k #" /\ ((blm_same (blr_opening A B C S Z) E " m #" /\ blr_blocks E " m #" A Nb) /\ "
				"pr " m " (pr " w " (pr " f " " e ")) e. Br)) -> blp_ok P L R bln_next " m " (sxd_from1 (cgr_w A mz)) b N)"))
		(define vars '(m v k w f e))
		(define F
			(add-theorem F 'blr_afterOpenIs `((J Vf E A B C O S G In Qn H Sa Da Z Rn Ls Ad Nb Br P L R N class) (b set) (bound ,@vars set))
				(str "A. m A. v A. k A. w A. f A. e " (after "m" "v" "k" "w" "f" "e") " -> blr_afterOpen J Vf E A B C O S G In Qn H Sa Da Z Rn Ls Ad Nb Br P L R N b") (named 'Lid)))
		(define whole-classes '(J V Vf M A B C O S G I Q H Sr D W Z F Rg Rn Ls Ad Nb K Cx Fi E X In Im Qn))
		(define item-names '(m a c d w))
		(define (elim names body) (foldr (λ (x r) `(!! opsElim ,x ,r)) `(exp ,body) names))
		# `blr_opens` for the branch TAG, with the texts as above and the word FU of what the jump has fused, from (RUN LEFT EXTRA RIGHT), which has the row with its item
		# opened from the proofs of `left-text`, of EXTRA and of `right-text`. EXTRA is what is given besides, or #false, and MORE are its classes
		(define (add-opens F tag more hyps extra hw test jump sa da fu steps run)
			(define (name head) (string->symbol (str head tag)))
			(define br (forked-text jump fu))
			(define base (if extra '(anl) '()))
			(define pre (let ((own (str #"(blt_branch Fi Cx /\ " near ")"))) (if extra (str "(" own #" /\ " extra ")") own)))
			(define opens-given
				(str #"((blm_ready P L M A N /\ blr_item M A S Fi E X) /\ (" (all-text "Rg" hw) " /\\ blt_fork Vf Ls " test " " jump #" I In Im)) /\ (" spots #" /\ (" sums #" /\ (Rg = ms Rn /\ pNat Rn)))"))
			# behind the 3 eliminations: what is given; and behind D of them the parts of PRE
			(define (x . steps) (apply on (append '(anl anl anl anr anl) steps)))
			(define (its d . steps) (apply on (append (map (λ (_) 'anl) (iota 0 1 (+ d 1))) (append base steps))))
			(define (branch d) `(Lsyl (!! blr_branchOut ,@item-names) ,(its d 'anl)))
			(define item (on 'anl 'anl 'anr))
			(define its-words (snd `(Lsyl (blr_headWords ,(num (offset "blc_op-branch")) xSetS xSetS sxd_natvSet xSetS xSetS xSetS) (mpbid (Lsyl blr_headC ,(on 'anl 'anr)) ,(snd item)))))
			(define rg (x 'anr 'anr 'anr))
			(define left `(iand (iand ,(x 'anl 'anl 'anl) (mpbid (Lsyl blr_allC ,(fst rg)) ,(x 'anl 'anr 'anl))) (iand (iand ,(fst item) ,its-words) ,(fst (branch 3)))))
			(define right `(iand (iand anr ,(its 3 'anr)) (iand (iand ,(x 'anr 'anl) ,(snd rg)) (iand ,(x 'anr 'anr 'anl) ,(on 'anl 'anl 'anl 'anr 'anr)))))
			(define binders `((,@whole-classes ,@more P L R N class) (b set) ,@set-hyps ,@hyps))
			(add-theorem
				(add-theorem F (name "blr_rowOpens") binders
					(str pre #" /\ ((" opens-given #") /\ " (later-text sa da br) ") -> blp_ok P L R bln_sink_branch M " (args-text '("A")) " b (pAdd " (number-text steps) " N)")
					(named `(Lmpd (Lsyl (!! blr_itemOut p t) ,(on 'anr 'anl 'anl 'anl 'anr)) ,(elim '(p t)
						`(Lmpd ,(snd (branch 1)) ,(elim item-names
							`(Lmpd (Lsyl (!! blr_forkOut o u) ,(on 'anl 'anl 'anr 'anl 'anl 'anr 'anr)) ,(elim '(o u)
								(run left (on 'anl 'anl 'anl 'anl 'anr) right)))))))))
				(name "blr_opens") binders
				(str pre " -> blr_opens J V Vf M A B C O S G I Q H Sr D W Z F Rg " hw " Ls Ad Nb K Fi E X " test " " jump " " sa " " da " In Im Qn Rn " br " " (number-text steps) " bln_sink_branch P L R N b")
				(named `(exp (Lsyl (,(name "blr_rowOpens") ,@(map car set-hyps) ,@(map car hyps)) (iand anl (iand ,(on 'anr 'anl) (Lsyl (!! blr_afterOpenIs ,@vars) ,(on 'anr 'anr)))))))))
		(define F
			(add-opens F "Plain" '() '() #false "mz" plain-test plain-jump "Sr" "D" "mz" plain-steps
				(λ (left extra right) `(Lsyl (blr_rowDoesPlain ,@(map car set-hyps)) (iand ,left ,right)))))
))
