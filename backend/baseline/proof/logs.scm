# The log within a row: K changes since it was at F, in the memory W, and at each mark at or before F what the places had there is still known
#
# `bll_open` is that when a branch is open, and that the log is at F when none is. The emission of octets keeps it, a change that is logged adds to it
(define-library (backend baseline proof logs)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field offset)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof relate) F) backend/baseline/proof/relate:))
	(export F logged)
	(begin
		(define F (unit "backend/baseline/proof/logs"))
		(import-unit F backend/baseline/proof/relate:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define arena (offset "blc_size_arena"))
		(define change (offset "blc_size_change"))
		(define places (field "places"))
		(define (sized text) (foldr (λ (c r) (str (if (eqv? c #\@) (number-text change) (list->string (list c))) r)) "" (string->list text)))

		# --What is known
		(define logged '(("open" "opens-end") ("change" "changes-end") ("places" "arena") (C O)))
		(def F bls_logged ((A C O class)) class (region-text logged))
		(def F bll_since ((W M A C F K class) (dummy c j n x y set)) wff
			(str #"A. c A. j (((pNat j /\ F = blu_at c j) /\ (blk_behind A c /\ ~ paLT c C)) -> blu_kept W M c j /\ "
				"A. n A. x A. y (blk_isName n -> blu_had W c j (blk_name A n) x y -> blu_had M c (pAdd j K) (blk_name A n) x y))"))
		# K changes behind F and R more are among those from C to before O
		(def F bll_fits ((C O F K R class)) wff #"(pNat F /\ (pNat K /\ pNat R)) /\ (~ paLT F C /\ ~ paLT O (blu_at F (pAdd K R)))")
		(def F bll_known ((W M A B C O Z F R class) (dummy k set)) wff
			(str #"E. k ((mem_raw_loadRel M (pAdd A blf_change) u8 (blu_at F k) /\ bll_fits C O F k R) /\ "
				#"((Z = B /\ k = mz) \/ (~ Z = B /\ (blk_log M A F k /\ bll_since W M A C F k))))"))
		(def F bll_open ((W M A B C O Z F R class)) wff #"mem_raw_loadRel M (pAdd A blf_open) u8 Z /\ bll_known W M A B C O Z F R")
		(define F (congr-lemmas F '((bla_log 2 #f))))

		# --Numbers
		(theorem F bll_over ((Z C D class)) #"((pNat Z /\ pNat C) /\ pNat D) /\ (~ paLT C Z /\ ~ paLT D C) -> ~ paLT D Z" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bll_entryTo ((D I K W O class))
			(sized #"(((pNat D /\ pNat I) /\ (pNat K /\ pNat O)) /\ pNat W) /\ ((paLT I K /\ ~ paLT u10 W) /\ ~ paLT O (pAdd D (pMul @ K))) -> ~ paLT O (pAdd (pAdd (pAdd D (pMul @ I)) W) u8)")
			(proof (by lia :cert ((0 24) (1 1) (2 1)))))
		(theorem F bll_entryFrom ((D I W C class)) (sized #"(((pNat D /\ pNat I) /\ pNat W) /\ pNat C) /\ ~ paLT D C -> ~ paLT (pAdd (pAdd D (pMul @ I)) W) C") (proof (by lia :cert ((0 1)))))
		(theorem F bll_markTo ((D J K R F O class))
			(sized #"((((pNat D /\ pNat J) /\ (pNat K /\ pNat R)) /\ pNat O) /\ F = pAdd D (pMul @ J)) /\ ~ paLT O (pAdd F (pMul @ (pAdd K R))) -> ~ paLT O (pAdd D (pMul @ (pAdd J K)))")
			(proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F bll_nextTo ((F K R O class))
			(sized #"((pNat F /\ pNat K) /\ (pNat R /\ pNat O)) /\ ~ paLT O (pAdd F (pMul @ (pAdd K (ms R)))) -> ~ paLT O (pAdd (pAdd F (pMul @ K)) @)") (proof (by lia :cert ((0 1)))))
		(theorem F bll_partTo ((F K R O class))
			(sized #"((pNat F /\ pNat K) /\ (pNat R /\ pNat O)) /\ ~ paLT O (pAdd F (pMul @ (pAdd K R))) -> ~ paLT O (pAdd F (pMul @ K))") (proof (by lia :cert ((0 1)))))
		(theorem F bll_partFits ((C O F K R class)) #"pNat O /\ bll_fits C O F K R -> ~ paLT O (blu_at F K)"
			`(Lsyl bll_partTo (iand (iand (iand ,(on 'anr 'anl 'anl) ,(on 'anr 'anl 'anr 'anl)) (iand ,(on 'anr 'anl 'anr 'anr) anl)) ,(on 'anr 'anr 'anr))))
		(theorem F bll_lessTo ((F K R O class))
			(sized #"((pNat F /\ pNat K) /\ (pNat R /\ pNat O)) /\ ~ paLT O (pAdd F (pMul @ (pAdd K (ms R)))) -> ~ paLT O (pAdd F (pMul @ (pAdd K R)))") (proof (by lia :cert ((0 1)))))
		(theorem F bll_aboveA ((A Q K class)) #"((pNat A /\ pNat Q) /\ pNat K) /\ ~ paLT Q (pAdd A K) -> ~ paLT Q A" (proof (by lia :cert ((0 1)))))
		(theorem F bll_nextFrom ((F K C class))
			(sized #"((pNat F /\ pNat K) /\ pNat C) /\ ~ paLT F C -> ~ paLT (pAdd (pAdd F (pMul @ K)) mz) C") (proof (by lia :cert ((0 1)))))
		(theorem F bll_addLess ((I J K class)) #"((pNat I /\ pNat J) /\ pNat K) /\ paLT I J -> paLT I (pAdd J K)" (proof (by lia :cert ((0 1)))))
		(theorem F bll_moveOne ((K R class)) #"pNat K /\ pNat R -> pAdd K (ms R) = pAdd (ms K) R" (proof (by lia)))

		(theorem F bll_behind ((A B C O S F K R class)) #"bls_order A B C O S /\ bll_fits C O F K R -> blk_behind A F"
			`(iand (iand (Lsyl bls_natA anl) ,(on 'anr 'anl 'anl)) (Lsyl bll_over (iand (iand (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA anl) ,(n arena))) (Lsyl bls_natC anl)) ,(on 'anr 'anl 'anl))
				(iand (Lsyl bls_upC (iand anl (La1i (iani ,(bkM-nat arena) ,(le arena arena))))) ,(on 'anr 'anr 'anl))))))

		# --The first J of J + K changes; from M by way of N
		(theorem F blu_keptLess ((M N C J K class)) #"(pNat J /\ pNat K) /\ blu_kept M N C (pAdd J K) -> blu_kept M N C J"
			(named `(!! iald i (exp (Lmpd (iand anrl (Lsyl bll_addLess (iand (iand (iand anrl ,(on 'anl 'anl 'anl)) ,(on 'anl 'anl 'anr)) anrr))) (Lsyl (!! eal i) anlr))))))
		(theorem F blu_keptThen ((M N O C K class)) #"blu_kept M N C K /\ blu_kept N O C K -> blu_kept M O C K"
			(named `(!! iald i (exp (!! iald p (!! iald x (!! iald y ,(let ((at (λ (side) `(Lsyl (!! eal y) (Lsyl (!! eal x) (Lsyl (!! eal p) (Lmpd anr (Lsyl (!! eal i) ,(on 'anl side))))))))) `(syld ,(at 'anl) ,(at 'anr))))))))))
		(theorem F blk_logSame ((W M A C K class)) #"blu_kept W M C K /\ blk_log W A C K -> blk_log M A C K"
			(named `(!! iald i (exp (Lmpd
				(Lmpd anr (Lsyl (!! eal i) anlr))
				(!! eximd n (!! eximd x (!! eximd y (anim2d (Lsyl (blu_keptAt xSetS blm_addSet xSetS xSetS) (iand ,(on 'anl 'anl) anr)))))))))))
		(theorem F blk_logMore ((N A F K class)) #"(pNat K /\ blk_log N A F K) /\ blk_change N A F K -> blk_log N A F (ms K)"
			(named `(!! iald i (exp (casesd
				(exp (Lmpd (iand (Lsyl anl anlr) anr) (Lsyl (!! eal i) ,(on 'anl 'anl 'anl 'anr))))
				(exp (mpbird ,(congr 'congr_blk_change same same same `(Lsyl blu_ltOr (iand (iand (iand (Lsyl anl anlr) ,(on 'anl 'anl 'anl 'anl)) (Lsyl anr anlr)) anr))) ,(on 'anl 'anl 'anr))))))))
		(theorem F blu_hadStays ((M N C K Q X Y class) (hQ "xSet Q") (hX "xSet X") (hY "xSet Y"))
			#"(blu_kept M N C K /\ pNat K) /\ (bla_words M Q X Y -> bla_words N Q X Y) -> blu_had M C K Q X Y -> blu_had N C K Q X Y"
			(let ((kept (on 'anl 'anl 'anl)) (nat (on 'anl 'anl 'anr)) (i (on 'anr 'anl 'anl 'anl)) (lt (on 'anr 'anl 'anl 'anr)))
				(named `(eord
					(exp (orld (iand ,(mps 'blu_noneKept `(iand (iand ,kept ,nat) (iand ,nat (Lsyl blu_leSelf ,nat))) (on 'anr 'anl)) (Lmpd ,(on 'anr 'anr) ,(on 'anl 'anr)))))
					(exp (orrd (imp (!! eximd i (exp (iand
						(iand (iand ,i ,lt) ,(mps '(!! blu_keptAt i2 p2 x2 y2 xSetS hQ hX hY) `(iand ,kept (iand ,i ,lt)) (on 'anr 'anl 'anr)))
						,(mps 'blu_noneKept `(iand (iand ,kept ,nat) (iand ,i (Lsyl blu_ltNot (iand (iand ,i ,nat) ,lt)))) (on 'anr 'anr))))))))))))

		# --From M to N only octets of Sx change, none of them of the log or a place
		(define emitted #"bls_order A B C O S /\ (blm_far Sx (bls_logged A C O) /\ blm_same Sx M N)")
		(theorem F bls_farLogged ((A B C O S class)) "bls_order A B C O S -> blm_far (bls_emits A O S blf_args) (bls_logged A C O)"
			(region-far 'Lid '(("pos" "out-end") ("head-frame" "args") (O End)) logged))
		(theorem F bll_entriesStay ((A B C O S Sx M N D K class))
			(str "((" emitted #") /\ ((blk_behind A D /\ ~ paLT D C) /\ pNat K)) /\ ~ paLT O (blu_at D K) -> blu_kept M N D K")
			(let* ((g (λ xs (apply on (append '(anl anl) xs)))) (order (g 'anl 'anl 'anl)) (behind (g 'anl 'anr 'anl 'anl)) (c `(Lsyl bls_natC ,order)) (d `(Lsyl anr (Lsyl anl ,behind)))
					(i (on 'anl 'anr 'anl)) (o `(Lsyl bls_natO ,order))
					(word (λ (at p)
						(define nat `(Lsyl anl (Lsyl blk_logWord (iand ,behind (iand ,i ,(n at))))))
						(define from `(Lsyl bll_entryFrom (iand (iand (iand (iand ,d ,i) ,(n at)) ,c) ,(g 'anl 'anr 'anl 'anr))))
						(define to `(Lsyl bll_entryTo (iand (iand (iand (iand ,d ,i) (iand ,(g 'anl 'anr 'anr) ,o)) ,(n at)) (iand (iand ,(on 'anl 'anr 'anr) (La1i ,(le at 16))) ,(g 'anr)))))
						`(Lmpd ,p (Lsyl (blm_sameLoad blm_addSet xSetS) (iand ,(g 'anl 'anl 'anr 'anr) (iand ,nat (Lsyl blm_farClear (iand ,(g 'anl 'anl 'anr 'anl) (iand ,nat
							(Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underEnds (iand (iand (iand ,nat (sylc pAddNat ,nat ,(n 8))) (iand ,c ,o)) (iand ,from ,to))))))))))))))))
				(named `(!! iald i (exp (!! iald p (!! iald x (!! iald y (exp (iand ,(word 0 (on 'anr 'anl)) (iand ,(word 8 (on 'anr 'anr 'anl)) ,(word 16 (on 'anr 'anr 'anr)))))))))))))
		(define arena-is `(La1i (iani ,(bkM-nat arena) ,(le arena arena))))
		# the parts behind the struct may as well all be at its end
		(theorem F bll_structOrder ((A B C O S class)) #"bls_order A B C O S -> bls_order A (pAdd A blc_size_arena) (pAdd A blc_size_arena) (pAdd A blc_size_arena) S"
			(let* ((end `(Lsyl blr_fieldNat (iand bls_natA ,(n arena)))) (self `(Lsyl ordIrrefl ,end)))
				`(iand (iand (iand bls_natA ,end) (iand ,end (iand ,end bls_natS))) (iand (iand ,self ,self) (iand ,self (iand (Lsyl bls_upEnd (iand Lid ,arena-is)) bls_upLow))))))
		(theorem F bll_wordsStay ((A B C O S Sx M N T X Y class) (hX "xSet X") (hY "xSet Y"))
			(str "(" emitted #") /\ blk_isName T -> bla_words M (blk_name A T) X Y -> bla_words N (blk_name A T) X Y")
			`(Lsyl (bls_nameWords hX hY) (iand (iand (Lsyl bll_structOrder anll) (iand (Lsyl blm_farLess (iand ,(on 'anl 'anr 'anl) ,(region-less 'anll '(("places" "arena")) logged))) ,(on 'anl 'anr 'anr))) anr)))
		(theorem F bll_markFits ((A B C O S D J F K R class))
			#"((bls_order A B C O S /\ bll_fits C O F K R) /\ ((pNat J /\ F = blu_at D J) /\ blk_behind A D)) -> pNat (pAdd J K) /\ ~ paLT O (blu_at D (pAdd J K))"
			(let ((j (on 'anr 'anl 'anl)) (k (on 'anl 'anr 'anl 'anr 'anl)))
				`(iand (sylc pAddNat ,j ,k) (Lsyl bll_markTo (iand (iand (iand (iand (iand ,(on 'anr 'anr 'anl 'anr) ,j) ,(on 'anl 'anr 'anl 'anr)) (Lsyl bls_natO ,(on 'anl 'anl))) ,(on 'anr 'anl 'anr)) ,(on 'anl 'anr 'anr 'anr))))))
		(define (since-at c j) `(Lmpd ,c (Lsyl (!! eal j) (Lsyl (!! eal c) ,j))))
		(theorem F bll_sinceStays ((A B C O S Sx W M N F K R class))
			(str "((" emitted #") /\ bll_fits C O F K R) /\ bll_since W M A C F K -> bll_since W N A C F K")
			(let* ((all (on 'anl 'anl 'anl)) (behind (on 'anr 'anr 'anl)) (j (on 'anr 'anl 'anl)) (k (on 'anl 'anl 'anr 'anl 'anr 'anl)) (since (since-at 'anr (on 'anl 'anr)))
					(fits `(Lsyl bll_markFits (iand (iand (Lsyl anl ,all) ,(on 'anl 'anl 'anr)) (iand anrl ,behind))))
					(kept `(Lsyl bll_entriesStay (iand (iand ,all (iand ,(on 'anr 'anr) ,(fst fits))) ,(snd fits)))))
				(named `(!! iald c (!! iald j (exp (iand
					(Lsyl blu_keptThen (iand ,(fst since) (Lsyl blu_keptLess (iand (iand ,j ,k) ,kept))))
					(!! iald n (!! iald x (!! iald y (exp (syld
						(Lmpd anr (Lsyl (!! eal y) (Lsyl (!! eal x) (Lsyl (!! eal n) (Lsyl ,(snd since) anl)))))
						(Lsyl (blu_hadStays blm_addSet xSetS xSetS) (iand (Lsyl (iand ,kept ,(fst fits)) anl) (Lsyl (bll_wordsStay xSetS xSetS) (iand (Lsyl ,all anl) anr))))))))))))))))
		(define (word name set order from p)
			`(Lmpd ,p (Lsyl (blm_sameLoad blm_addSet ,set) (iand ,(snd from) (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,order) ,(n (field name)))) ,(region-far-word order name (fst from) logged))))))
		(theorem F pub bll_stays ((A B C O S Sx W M N Z F R class) (hZ "xSet Z"))
			(str "(" emitted #") /\ bll_open W M A B C O Z F R -> bll_open W N A B C O Z F R")
			(let* ((all (on 'anl 'anl)) (order (on 'anl 'anl 'anl)) (fits (on 'anr 'anl 'anr)) (some (λ (p) `(Lsyl ,p anl)))
					(logs (λ (p) `(Lsyl ,p (Lsyl anr anr)))) (k (pth fits 'anl 'anr 'anl))
					(at-none `(Lsyl bll_entriesStay (iand (iand ,all (iand (iand (Lsyl bll_behind (iand ,order ,fits)) ,(pth fits 'anr 'anl)) ,k)) (Lsyl bll_partFits (iand (Lsyl bls_natO ,order) ,fits))))))
				(named `(iand ,(word "open" 'hZ (on 'anl 'anl) (on 'anl 'anr) (on 'anr 'anl))
					(Lmpd ,(on 'anr 'anr) (!! eximd k (exp (iand (iand ,(word "change" 'blm_addSet order (on 'anl 'anl 'anr) (on 'anr 'anl 'anl)) ,fits)
						(Lmpd ,(on 'anr 'anr) (eord (exp (orld anr)) (exp (orrd (iand (Lsyl anl anr) (iand
							(Lsyl blk_logSame (iand ,(some at-none) ,(logs 'anl)))
							(Lsyl bll_sinceStays (iand ,(some `(iand ,all ,fits)) ,(logs 'anr)))))))))))))))))

		# --Changes up to T only, which is at most O
		(define upto #"(pNat T /\ (~ paLT T C /\ ~ paLT O T))")
		(theorem F pub bll_orderTo ((A B C O S T class)) (str #"bls_order A B C O S /\ " upto " -> bls_order A B C T S")
			`(iand (iand ,(on 'anl 'anl 'anl) (iand ,(on 'anl 'anl 'anr 'anl) (iand ,(on 'anr 'anl) ,(on 'anl 'anl 'anr 'anr 'anr))))
				(iand ,(on 'anl 'anr 'anl) (iand ,(on 'anr 'anr 'anl)
					(iand (Lsyl bll_over (iand (iand (iand ,(on 'anr 'anl) (Lsyl bls_natO anl)) (Lsyl bls_natEnd anl)) (iand ,(on 'anr 'anr 'anr) (Lsyl bls_upOut anl))))
						,(on 'anl 'anr 'anr 'anr 'anr))))))
		(theorem F bll_loggedTo ((A B C O S T class)) (str #"bls_order A B C O S /\ " upto " -> blm_less (bls_logged A C T) (bls_logged A C O)")
			(let ((c '(Lsyl bls_natC anl)))
				(foldr (λ (part rest) `(Lsyl blm_lessAnd (iand (Lsyl blm_lessSpan ,(region-under 'anl part logged)) ,rest)))
					`(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underEnds
						(iand (iand (iand ,c ,(on 'anr 'anl)) (iand ,c (Lsyl bls_natO anl))) (iand (Lsyl ordIrrefl ,c) ,(on 'anr 'anr 'anr))))))))
					(take logged 3))))
		(def F bll_within ((W M A B C O Z F R class) (dummy f t set)) wff #"E. f E. t ((F = pr f t /\ (pNat t /\ (~ paLT t C /\ ~ paLT O t))) /\ bll_open W M A B C t Z f R)")
		(define at-pair #"(F = pr f t /\ (pNat t /\ (~ paLT t C /\ ~ paLT O t))) /\ bll_open W M A B C t Z f R")
		(theorem F bll_withinSet ((W M A B C O Z F R class) (bound f t set)) (str at-pair " -> bll_within W M A B C O Z F R") (named (ex '(f t) 'Lid)))
		(theorem F bll_withinIs ((W M A B C O Z F R class) (bound f t set)) (str "bll_within W M A B C O Z F R -> E. f E. t (" at-pair ")") (named 'Lid))
		(theorem F pub bll_withinStays ((A B C O S Sx W M N Z F R class) (hZ "xSet Z"))
			(str "(" emitted #") /\ bll_within W M A B C O Z F R -> bll_within W N A B C O Z F R")
			(let ((bounds `(iand ,(on 'anl 'anl 'anl) ,(on 'anr 'anl 'anr))))
				(named `(Lmpd anr (!! eximd f (!! eximd t (exp (iand ,(on 'anr 'anl) (Lsyl (bll_stays hZ) (iand (iand (Lsyl bll_orderTo ,bounds)
					(iand (Lsyl blm_farLess (iand ,(on 'anl 'anl 'anr 'anl) (Lsyl bll_loggedTo ,bounds))) ,(on 'anl 'anl 'anr 'anr))) ,(on 'anr 'anr)))))))))))
))
