# What is known of the names after a row with `known!`, and at the start of a 2nd arm, where they are as they were in front of the branch
(define-library (backend baseline proof arming)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof objects) add-public)
		(backend baseline proof regions)
		(only (backend baseline proof calms) far-writes own-far own-spans key-set weakly kinds)
		(prefix (only (backend baseline proof branches) F) backend/baseline/proof/branches:)
		(prefix (only (backend baseline proof tells) F) backend/baseline/proof/tells:)
		(prefix (only (backend baseline proof calms) F) backend/baseline/proof/calms:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/arming"))
		(import-unit F backend/baseline/proof/branches:F)
		(import-unit F backend/baseline/proof/tells:F)
		(import-unit F backend/baseline/proof/calms:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define names (offset "blc_names"))
		(define order "bls_order A B C O S")
		(define S3 '(xSetS xSetS xSetS))
		(define (at-field p name) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA ,p) ,(n (field name)))))
		(define (load-nat p) `(Lsyl anl (Lsyl anr (Lsyl blm_loadBits ,p))))
		(define (eals names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))
		(define (load m f x) (str "mem_raw_loadRel " m " (pAdd A blf_" f ") u8 " x))

		# --A row with `known!`, which writes the place of a name of rank 1
		(theorem F blr_graspOwn ((A B C O S class)) (str order " -> " (own-far "(blr_grasp A B C S)" own-spans))
			(let ((also (λ (span . steps) `(Lsyl blm_farAnd (iand ,(apply pth (cons 'blr_walksOwn steps)) ,(region-far 'Lid '(("known" "arena")) (list span)))))))
				`(iand ,(also (car own-spans) 'anl) (iand ,(also (cadr own-spans) 'anr 'anl) ,(also (caddr own-spans) 'anr 'anr)))))
		(theorem F blr_keyNot ((X class)) "blr_isKnown X -> ~ blr_lispKey = X" '(mtd blr_keyFar (exp (opsSym anr))))
		(define put-set '(abp_setSet xSetS (xSetP xSetS xSetS)))
		(define F (fold (λ (F kind)
			(let* ((at (λ steps (apply on (append '(anl anr) steps)))))
				(add-public F (string->symbol (str "blr_lispLearns" (car kind))) '((A B C O S Nb Lo class))
					(str order #" /\ blr_loLearns A B C S Nb Lo -> blr_learns A B C S Nb (blr_lispRanked A) " (cadr kind) " Lo")
					(named `(iand (iand
						(!! iald m (!! iald n (!! iald y (!! iald x (!! iald v (exp (Lmpd (Lsyl anr (Lsyl (!! blr_rankOut k z xSetS xSetS) ,(on 'anr 'anl 'anr 'anr))) (!! opsElim k (!! opsElim z (exp ,(weakly kind 'xSetS
							`(Lsyl (blr_rankNext xSetS xSetS xSetS ,put-set xSetS xSetS) (iand
								(iand (iand ,(on 'anl 'anl 'anl) (iand (Lsyl blr_graspOwn ,(on 'anl 'anl 'anl)) ,(at 'anl 'anl 'anl))) anrr)
								(iand ,(at 'anr) (Lsyl (!! blr_putIn i j ,key-set (xSetP xSetS xSetS)) (orrd (iand (Lsyl blr_keyNot ,(at 'anl 'anr 'anl)) anrl)))))))))))))))))
						anr)
						(!! iald m (!! iald n (!! iald o (!! iald y (!! iald x (!! iald v (La1i
							,(if (equal? (car kind) "")
								`(Lsyl (blr_lispGrowsIn ,@S3) (Lsyl blr_strongThen (iand (Lsyl (blr_lispGrowsOut ,@S3) anrl) (Lsyl (blr_lispGrowsOut xSetS xSetS ,put-set) anrr))))
								`(Lsyl (bi2i (blr_laterIs ,@S3)) (Lsyl blr_grownThen (iand (Lsyl (bi1i (blr_laterIs ,@S3)) anrl) (Lsyl (bi1i (blr_laterIs xSetS xSetS ,put-set)) anrr)))))))))))))))))
			F kinds))

		# --What is known from 1 memory to the next is known by steps
		(define (links out in then) (named `(!! iald m (!! iald n (!! iald o (!! iald y (!! iald z (La1i (Lsyl ,in (Lsyl ,then (iand (Lsyl ,out anl) (Lsyl ,out anr))))))))))))
		(define F (add-public F 'blr_lispLinks '((A class)) "T. -> blr_links (blr_lispGrows A)" (links `(blr_lispGrowsOut ,@S3) `(blr_lispGrowsIn ,@S3) 'blr_strongThen)))
		(define F (add-public F 'blr_laterLinks '((A class)) "T. -> blr_links (blr_later A)" (links `(bi1i (blr_laterIs ,@S3)) `(bi2i (blr_laterIs ,@S3)) 'blr_grownThen)))

		# --What the start of a 2nd arm writes, and what it sets back
		(define arming "(blr_arming A B C S)")
		(define armed '(("body" "last-block") ("gen" "opens") ("open" "opens-end") ("places" "arena")))
		(define counts '(("last-block" "gen") ("block-count" "blocks-seen")))
		(theorem F blr_armsOwn ((A B C O S class)) (str order " -> " (own-far arming (cdr own-spans))) `(iand ,(far-writes (list (cadr own-spans)) armed) ,(far-writes (cddr own-spans) armed)))
		(theorem F blr_armsCounts ((A B C O S class)) (str order " -> blm_far " arming " " (region-text counts)) (far-writes counts armed))
		(define lo #"A. m A. n A. o A. x A. y ((blm_same (blr_arming A B C S) n o /\ blr_blocks n o A Nb) -> (blr_again m o A /\ (pr m x e. Lo /\ pr x y e. Cr)) -> (pr n y e. Lo -> pr o y e. Lo))")
		(def F pub blr_loArms ((A B C S Nb Lo Cr class) (dummy m n o x y set)) wff lo)
		(theorem F blr_loArmsAll ((A B C S Nb Lo Cr class) (bound m n o x y set)) (str "blr_loArms A B C S Nb Lo Cr -> " lo) 'Lid)
		(define (one-again x w v) (str "((blk_isName " x #" /\ ~ bls_isName " x ") -> bla_words M (blk_name A " x ") " w " " v " -> bla_words N (blk_name A " x ") " w " " v ")"))
		(define (word-again f) (str "(" (load "M" f "u") " -> " (load "N" f "u") ")"))
		(theorem F blr_againOut ((M N A class) (bound n x y u set)) (str "blr_again M N A -> A. n A. x A. y " (one-again "n" "x" "y") #" /\ A. u (" (word-again "scope") #" /\ " (word-again "wide") ")") (named 'Lid))
		(theorem F blr_againC ((M N A X class) (n w v set)) (str "n = X -> (" (one-again "n" "w" "v") " <-> " (one-again "X" "w" "v") ")") (proof (by congr)))
		(theorem F blr_againName ((M N A X class) (bound n w v u set)) (str #"blr_again M N A /\ pNat X -> " (one-again "X" "w" "v"))
			`(!! opsUse n (Lsyl abl_natSet anr) (mpbid (Lsyl blr_againC anr) ,(eals '(n w v) `(Lsyl (Lsyl anl (!! blr_againOut n w v u)) anll)))))
		(define known-n (str "(pAdd " (number-text names) " X)"))
		(theorem F blr_armingNat ((X class)) (str "pNat X -> pNat " known-n) (proof (by lia)))
		(theorem F blr_highBelow ((X class)) (str #"pNat X /\ paLT X " (number-text names) " -> paLT " known-n " u2000") (proof (by lia :cert ((0 1)))))
		(theorem F blr_highNot ((X class)) (str "pNat X -> ~ paLT " known-n " " (number-text names)) (proof (by lia)))
		(theorem F blr_highName ((X class)) #"blr_isKnown X -> blk_isName (pAdd blc_names X) /\ ~ bls_isName (pAdd blc_names X)"
			(named '(iand (iand (Lsyl blr_armingNat anl) blr_highBelow) (inotda (sylc absurd (Lsyl blr_highNot anll) anrr)))))
		(theorem F blr_againRestored ((M N A class) (bound x n w v u s set)) "blr_again M N A -> blr_restored M N A"
			`(Lsyl (!! blr_restoredOf s) (iand
				(!! iald x (!! iald w (!! iald v (exp (Lmpd (Lsyl blr_highName anr) (Lsyl (!! blr_againName n w v u) (iand anl (Lsyl blr_armingNat anrl))))))))
				(!! iald s (Lsyl anl (Lsyl (!! eal s) (Lsyl anr (!! blr_againOut n w v s))))))))
		(theorem F blr_armGrown ((A B C O S M N K class) (bound k l i j x set)) (str "(" order #" /\ blm_same " arming #" N K) /\ blr_grown M N A -> blr_grown M K A")
			(let ((stays (λ (name p) (let ((ord (on 'anl 'anl 'anl)))
					`(Lmpd ,p (Lsyl (!! blt_loadStays x blm_addSet) (iand ,(on 'anl 'anl 'anr) (iand ,(at-field ord name) ,(region-far-word ord name `(Lsyl blr_armsCounts ,ord) counts)))))))))
				(named `(iand
					(Lmpd (Lsyl anl anr) (!! opsElim k (!! opsElim l (exp (Lsyl blr_numberedIn (iand (iand ,(on 'anr 'anl 'anl) ,(stays "last-block" (on 'anr 'anl 'anr))) anrr))))))
					(Lmpd (Lsyl anr anr) (!! opsElim i (!! opsElim j (exp (Lsyl blr_widerIn (iand (iand ,(on 'anr 'anl 'anl) ,(stays "block-count" (on 'anr 'anl 'anr))) anrr))))))))))

		# --The names of rank 1
		(theorem F blr_rankedUndo ((A B C O S M N K Y class) (hM "xSet M") (hK "xSet K") (hY "xSet Y"))
			(str "((" order #" /\ blm_same " arming #" N K) /\ (pr M Y e. blr_ranked A /\ blr_grown M N A)) /\ blr_again M K A -> pr K Y e. blr_ranked A /\ blr_grown M K A")
			(let ((grown `(Lsyl (!! blr_armGrown k l i j x) (iand anll ,(on 'anl 'anr 'anr)))))
				(named `(iand (Lsyl (blr_rankedAgain hM hK hY) (iand (iand ,(on 'anl 'anr 'anl) (Lsyl (!! blr_againRestored x n w v u s) anr)) ,grown)) ,grown))))

		# --Those of rank 2: their words are pointwise the same
		(define (type-at k) (str "(pAdd L (pMul u8 " k "))"))
		(define same-words (str #"A. k A. v ((pNat k /\ paLT k E) -> mem_raw_loadRel M " (type-at "k") #" u8 v -> mem_raw_loadRel N " (type-at "k") " u8 v)"))
		(def F local blr_sameWords ((M N L E class) (dummy k v set)) wff same-words)
		(theorem F blr_sameWordsAll ((M N L E class) (bound k v set)) (str "blr_sameWords M N L E -> " same-words) (named 'Lid))
		(theorem F blr_sameWordsOf ((M N L E class) (bound k v set)) (str same-words " -> blr_sameWords M N L E") (named 'Lid))
		(theorem F blr_wordsEach ((M N T Q L E X class) (bound j w k v set))
			#"blt_words M T Q mz L mz E X /\ blr_sameWords M N L E -> blt_words N T Q mz L mz E X"
			(let ((was '(Lmpd anr (Lsyl (!! blr_wordOf j w) anll))))
				(named `(iand (Lsyl anl (Lsyl (!! blr_wordsAll j w) anl))
					(!! iald j (!! iald w (exp (iand ,(fst was) (Lmpd ,(snd was) (exp (Lmpd (Lsyl (!! blr_wordOut k v) anr) (eord
						(exp (sylc absurd (Lsyl blr_notBelow (Lsyl ,(pth was 'anl 'anl) anll)) anrl))
						(!! opsElim k (!! opsElim v (exp (Lsyl (!! blr_wordBack k v) (iand ,(on 'anr 'anl)
							(iand (iand (iand
								(Lmpd ,(on 'anr 'anr 'anl 'anl 'anl) (Lmpd
									(iand ,(on 'anr 'anl 'anl) (mpbird ,(congr 'congr_paLT `(Lsyl blr_zeroIs ,(on 'anr 'anl)) '(La1i mEqId)) (Lsyl ,(pth was 'anl 'anr) anll)))
									,(eals '(k v) `(Lsyl (!! blr_sameWordsAll k v) ,(on 'anl 'anl 'anl 'anr)))))
								,(on 'anr 'anr 'anl 'anl 'anr)) ,(on 'anr 'anr 'anl 'anr)) ,(on 'anr 'anr 'anr)))))))))))))))))))
		(define (calm m n) (str "(blr_widens " m " " n #" A /\ blr_typesStay " m " " n " A)"))
		(theorem F blr_undoBook ((A B C O S M N K class) (bound u z n x y i j k w v set))
			(str "((" order #" /\ blm_same " arming #" N K) /\ (blr_lispBook M A u z /\ ~ paLT blc_names (ms (ms u)))) /\ (" (calm "M" "N") #" /\ blr_again M K A) -> blr_lispBook K A u z /\ " (calm "M" "K"))
			(let* ((ord (on 'anl 'anl 'anl)) (kept (on 'anl 'anl 'anr)) (book (λ steps (apply on (append '(anl anr anl) steps)))) (wide (book 'anl)) (stay (on 'anr 'anl 'anr)) (far `(Lsyl blr_armsOwn ,ord))
					(wide-now `(Lmpd ,wide (Lsyl anr (Lsyl (!! eal u) (Lsyl anr (Lsyl (!! blr_againOut n x y u) anrr)))))) (nat-n (load-nat wide))
					(fits `(iand (iand ,ord (Lsyl blp_natUp (Lsyl blp_natUp ,nat-n))) ,(on 'anl 'anr 'anr))) (lift (λ (p) `(Lsyl ,p anl)))
					(numbers `(syld (Lsyl anr (Lsyl (!! blr_staysOut i k w) ,stay)) (Lsyl blt_words_keep (iand ,kept ,(fst far))))))
				(named `(iand
					(iand ,wide-now (iand (Lmpd ,(book 'anr 'anl) ,numbers) (Lmpd
						(Lsyl (!! blr_wordsEach j w k v) (iand ,(book 'anr 'anr)
							(Lsyl (!! blr_sameWordsOf k v) (!! iald k (!! iald v (exp (Lmpd (iand ,(lift wide) anr) ,(eals '(u k v) (lift `(Lsyl anl (Lsyl (!! blr_staysOut u k v) ,stay)))))))))))
						(Lsyl blt_words_keep (iand ,kept (Lsyl blm_farLess (iand ,(snd far) (Lsyl blr_ownTypes ,fits))))))))
					(iand (Lsyl (!! blr_widensOf i j xSetS xSetS) (iand (iand ,wide ,wide-now) (iand (iand ,nat-n ,nat-n) (Lsyl ordIrrefl ,nat-n))))
						(Lsyl (!! blr_staysOf i k w) (iand
							(!! iald i (!! iald k (!! iald w (exp (syld
								(Lmpd anr ,(eals '(i k w) (lift `(Lsyl anl (Lsyl (!! blr_staysOut i k w) ,stay)))))
								(Lsyl (!! blr_typeStays x) (iand (iand ,(lift fits) (iand ,(lift (snd far)) ,(lift kept))) (iand ,(on 'anr 'anr 'anl)
									(Lsyl blr_wideSame (iand (iand anrl ,(lift wide)) ,(on 'anr 'anr 'anr)))))))))))
							,numbers)))))))

		# --Both, as the loop asks for them
		# UNDO is what is known of the 3 memories, in the context of the loop
		(define (undoes undo) (named `(!! iald m (!! iald n (!! iald o (!! iald x (!! iald y (exp (iand (exp ,undo) (Lmpd anr ,(eals '(m n o x y) `(Lsyl (!! blr_loArmsAll m n o x y) ,(on 'anl 'anr)))))))))))))
		(define arms `(iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anr 'anl)))
		(define had (on 'anr 'anl 'anl))
		(define grew (on 'anr 'anl 'anr))
		(define again (on 'anr 'anr 'anl))
		(define (undone was grown) `(Lsyl (blr_rankedUndo ,@S3) (iand (iand ,arms (iand ,was ,grown)) ,again)))
		(define F (add-public F 'blr_rankedUndoes '((A B C O S Nb Lo Cr class)) (str order #" /\ blr_loArms A B C S Nb Lo Cr -> blr_undoes A B C S Nb (blr_ranked A) (blr_later A) Lo Cr")
			(undoes (let ((r (undone had `(Lsyl (bi1i (blr_laterIs ,@S3)) ,grew)))) `(iand ,(fst r) (Lsyl (bi2i (blr_laterIs ,@S3)) ,(snd r)))))))
		(define F (add-public F 'blr_lispUndoes '((A B C O S Nb Lo Cr class)) (str order #" /\ blr_loArms A B C S Nb Lo Cr -> blr_undoes A B C S Nb (blr_lispRanked A) (blr_lispGrows A) Lo Cr")
			(undoes (let* ((was `(Lsyl (!! blr_rankOut u z xSetS xSetS) ,had)) (row `(Lsyl (blr_lispGrowsOut ,@S3) ,grew)) (r (undone (fst was) (fst row))) (lift (λ (p) `(Lsyl ,p anl)))
					(book `(Lsyl (!! blr_undoBook u z n2 x2 y2 i j k w v) (iand (iand ,(lift arms) (iand ,(on 'anr 'anr 'anl) ,(on 'anr 'anr 'anr 'anl))) (iand ,(lift (snd row)) ,(lift again))))))
				`(Lmpd ,(snd was) (!! opsElim u (!! opsElim z (exp (iand
					(Lsyl (blr_rankIn xSetS xSetS xSetS xSetS) (iand ,(lift (fst r)) (iand anrl (iand ,(fst book) ,(on 'anr 'anr 'anr)))))
					(Lsyl (blr_lispGrowsIn ,@S3) (iand ,(lift (snd r)) ,(snd book))))))))))))
	))
