# The calls of `linux_amd64_askRel`: an address has at most 1 path, and a memory with the same octets has the same calls
(define-library (backend amd64-bootstrap proof asks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (backend object proof tac) up at fst snd pth ex ne num same pS named)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (logic bytes literal one) F) logic/bytes/literal/one:)
		(prefix (only (logic bytes boundary) F) logic/bytes/boundary:)
		(prefix (only (logic bytes lookup) F) logic/bytes/lookup:)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/asks"))
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F logic/word/lia:F)
		(import-unit F logic/bytes/lookup:F)
		(import-unit F logic/bytes/literal/one:F)
		(import-unit F logic/bytes/boundary:F)
		(import-unit F model/yair/bottom/example:F)

		# -- The octets of a path

		(def F local ask_text ((M A S N class) (dummy i b set)) wff
			#"((bytes_seq S N /\ paLT N u1000) /\ ~ E. i E. b (b = mz /\ bytes_at S i b)) /\ (mem_raw_readable M A (ms N) /\ bytes_slice M A (ms N) = bytes_cat S N (bytes_one mz))")
		(theorem F ask_seq ((M A S N class)) #"ask_text M A S N -> bytes_seq S N" (named (pth 'anl 'anl 'anl)))
		(theorem F ask_nat ((M A S N class)) #"ask_text M A S N -> pNat N" '(Lsyl bytes_nat ask_seq))
		(theorem F ask_clean ((M A S N class) (bound i b set)) #"ask_text M A S N -> ~ E. i E. b (b = mz /\ bytes_at S i b)" (pth 'anl 'anr))
		(theorem F ask_there ((M A S N class)) #"ask_text M A S N -> mem_raw_readable M A (ms N)" (named (pth 'anr 'anl)))
		(theorem F ask_octets ((M A S N class)) #"ask_text M A S N -> bytes_slice M A (ms N) = bytes_cat S N (bytes_one mz)" (named (pth 'anr 'anr)))
		(theorem F ask_atC ((X Y class) (i b set)) #"X = Y -> (bytes_at X i b <-> bytes_at Y i b)" (proof (by congr)))
		(theorem F ask_ltS ((I N class)) #"pNat I /\ pNat N -> paLT I N -> paLT I (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F ask_oneSeq ((bound b set)) #"bytes_seq (bytes_one mz) (ms mz)"
			`(ax_mp ,(num 0) (!! eex b (sylc bytes_oneSeq
				(iand (Lsyl lit_fin (mpbird (Lsyl bNatCong Lid) (La1i ,(bkM-nat 0)))) (mpbird (Lsyl word_ltCongL Lid) (La1i ,(bkM-lt 0 256)))) Lid))))
		(theorem F ask_out ((M A S N class) (bound i b j set))
			#"ask_text M A S N /\ (word_below N i /\ bytes_at S i b) -> E. j (pAdd A i = j /\ bytes_at M j b)"
			(named
				`(Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt j)) (mpbird (Lsyl ask_atC (Lsyl ask_octets anl))
					(mpbird (Lsyl (bytes_catLeftAt (!! ask_oneSeq d)) ,(pth 'anr 'anl)) ,(pth 'anr 'anr)))))))
		(theorem F ask_from ((M A S N class) (bound i b j set))
			#"ask_text M A S N /\ (word_below N i /\ E. j (pAdd A i = j /\ bytes_at M j b)) -> bytes_at S i b"
			(named
				`(mpbid (Lsyl (bytes_catLeftAt (!! ask_oneSeq d)) ,(pth 'anr 'anl)) (mpbid (Lsyl ask_atC (Lsyl ask_octets anl)) (Lsyl (bi2i (!! bytes_sliceAt j))
					(iand (iand ,(pth 'anr 'anl 'anl) (sylc ask_ltS (iand (word_belowNat ,(pth 'anr 'anl)) (Lsyl ask_nat anl)) ,(pth 'anr 'anl 'anr))) ,(pth 'anr 'anr)))))))
		# the 0 behind it
		(theorem F ask_end ((M A S N class) (bound i y z j set))
			#"ask_text M A S N /\ (i = N /\ (y = mz /\ z = mz)) -> E. j (pAdd A i = j /\ bytes_at M j z)"
			(let ((y0 (pth 'anr 'anr 'anl)) (z0 (pth 'anr 'anr 'anr)))
				(named
					`(Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt j)) (mpbird (Lsyl ask_atC (Lsyl ask_octets anl))
						(mpbird (Lmpd (mEqTrd (Lsyl Taddeq2 ,y0) (mEqTrd (Lsyl pAdd0 (Lsyl ask_nat anl)) (opsSym ,(pth 'anr 'anl))))
								(Lmpd (Lsyl lit_fin (mpbird (Lsyl bNatCong ,y0) (La1i ,(bkM-nat 0))))
									(sylc (!! bytes_catRightAt i y z) (Lsyl ask_seq anl) (La1i (!! ask_oneSeq d)))))
							(Lsyl (bi2i bytes_oneAt) (iand ,y0 ,z0)))))))))
		(theorem F ask_notLess ((M A S T class) (n m set) (bound i b set)) #"ask_text M A S n /\ ask_text M A T m -> ~ paLT n m"
			(named
				`(Lsyl inot (exp (!! opsUse i (La1i xSetS) (!! opsUse y (La1i ,(num 0)) (!! opsUse b (La1i ,(num 0))
					(sylc absurd
						(Lsyl (!! ask_clean i b) ,(pth (up 4) 'anr))
						(Lsyl (!! iex i) (Lsyl (!! iex b) (iand anr (Lsyl (!! ask_from i b j) (iand ,(pth (up 4) 'anr) (iand
							(iand (Lsyl lit_fin (mpbird (Lsyl bNatCong ,(at 4 2)) (Lsyl ask_nat ,(pth (up 4) 'anl))))
								(mpbird (Lsyl word_ltCongL ,(at 4 2)) ,(at 4 1)))
							(Lsyl (!! ask_end i y b j) (iand ,(pth (up 4) 'anl) (iand ,(at 4 2) (iand ,(at 4 3) ,(at 4 4)))))))))))))))))))
		(theorem F ask_ltLt ((I N M class)) #"(pNat I /\ (pNat N /\ pNat M)) -> paLT I N -> ~ paLT M N -> paLT I M" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F ask_half ((M A S T class) (n m set) (bound i b set)) #"(ask_text M A S n /\ ask_text M A T m) /\ bytes_at S i b -> bytes_at T i b"
			(let* ((s (pth 'anl 'anl)) (t (pth 'anl 'anr)) (below `(Lsyl anl (sylc bytes_bound (Lsyl ask_seq ,s) anr))))
				(named
					`(Lsyl (!! ask_from i b j) (iand ,t (iand
						(iand (Lsyl anl ,below) (Lmpd (Lsyl (!! ask_notLess a c) (iand ,t ,s))
							(sylc ask_ltLt (iand (word_belowNat ,below) (iand (Lsyl ask_nat ,s) (Lsyl ask_nat ,t))) (Lsyl anr ,below))))
						(Lsyl (!! ask_out i b j) (iand ,s (iand ,below anr)))))))))
		(theorem F ask_sameText ((M A S T class) (n m set) (bound i b set)) #"ask_text M A S n /\ ask_text M A T m -> S = T"
			`(Lmpd (!! iald i (!! iald b (ibid (exp (!! ask_half i b)) (exp (Lsyl (!! ask_half i b) (iand (iand (Lsyl anr anl) (Lsyl anl anl)) anr))))))
				(sylc (!! bytes_ext i b) (Lsyl ask_seq anl) (Lsyl ask_seq anr))))
		(theorem F ask_pathE ((M A S class) (bound n set)) "linux_amd64_path M A S -> E. n ask_text M A S n" (named 'Lid))
		(theorem F ask_pathI ((M A S class) (bound n set)) "E. n ask_text M A S n -> linux_amd64_path M A S" (named 'Lid))
		(theorem F pub ask_pathOnce ((M A S T class)) #"linux_amd64_path M A S /\ linux_amd64_path M A T -> S = T"
			(named
				'(Lmpd (Lsyl (!! ask_pathE n) anl) (!! opsElim n (exp (Lmpd (Lsyl (!! ask_pathE m) (Lsyl anr anl)) (!! opsElim m (exp
					(Lsyl (!! ask_sameText a c) (iand (Lsyl anr anl) anr))))))))))

		# -- The paths in another memory

		# N has the octets of M where M has a window
		(def F ask_in ((M N class) (dummy a k set)) wff #"A. a A. k (pNat a -> mem_raw_readable M a k -> bytes_slice N a k = bytes_slice M a k)")
		(theorem F ask_natSet ((A class)) #"pNat A -> xSet A" '(!! eximi a anr))
		(theorem F ask_inC ((M N A B K L class))
			#"A = B /\ K = L -> ((pNat A -> mem_raw_readable M A K -> bytes_slice N A K = bytes_slice M A K) <-> (pNat B -> mem_raw_readable M B L -> bytes_slice N B L = bytes_slice M B L))"
			(proof (by congr)))
		(theorem F ask_inAt ((M N A K class)) #"(ask_in M N /\ pNat A) /\ pNat K -> mem_raw_readable M A K -> bytes_slice N A K = bytes_slice M A K"
			(named
				`(!! opsUse a (Lsyl ask_natSet ,(pth 'anl 'anr)) (!! opsUse k (Lsyl ask_natSet (Lsyl anr anl))
					(Lmpd ,(pth (up 2) 'anl 'anr) (mpbid (Lsyl ask_inC (iand ,(at 2 1) anr)) (Lsyl (!! eal k) (Lsyl (!! eal a) ,(pth (up 2) 'anl 'anl)))))))))
		(theorem F ask_seqC ((A B N class)) #"A = B -> (bytes_seq A N <-> bytes_seq B N)" (proof (by congr)))
		(theorem F ask_textIn ((M N A S class) (n set)) #"ask_in M N /\ pNat A -> ask_text M A S n -> ask_text N A S n"
			(let ((eq `(Lmpd (Lsyl ask_there anr) (Lsyl ask_inAt (iand anl (Lsyl pSuccNat (Lsyl ask_nat anr)))))))
				(named `(exp (iand ,(pth 'anr 'anl) (iand (mpbird (Lsyl ask_seqC ,eq) (Lsyl ask_there anr)) (mEqTrd ,eq (Lsyl ask_octets anr))))))))
		(theorem F ask_pathIn ((M N A S class)) #"ask_in M N /\ pNat A -> linux_amd64_path M A S -> linux_amd64_path N A S"
			(named '(exp (Lsyl (!! ask_pathI n) (Lmpd (Lsyl (!! ask_pathE n) anr) (!! eximd n (exp (sylc ask_textIn anll anr))))))))
		(def F local ask_some ((M A class) (dummy s set)) wff #"E. s linux_amd64_path M A s")
		(theorem F ask_pathC ((M A S T class)) #"S = T -> (linux_amd64_path M A S <-> linux_amd64_path M A T)" (proof (by congr)))
		(theorem F ask_pathBack ((M N A S class)) #"(ask_in M N /\ pNat A) /\ ask_some M A -> linux_amd64_path N A S -> linux_amd64_path M A S"
			(named `(exp (Lmpd ,(pth 'anl 'anr) (!! opsElim s (exp
				(mpbid (Lsyl ask_pathC (Lsyl ask_pathOnce (iand (sylc ask_pathIn ,(pth (up 2) 'anl) anr) ,(at 2 1)))) anr)))))))

		# -- What a call needs

		(define (str . xs) (fold string-append "" xs))
		(define ask "linux_amd64_askRel M C X Y Z W R E")
		# M has the paths that call C with the words Y and W needs
		(def F local ask_ok ((M C Y W class) (dummy s t set)) wff
			#"(C = linux_amd64_seekNr \/ (C = linux_amd64_closeNr \/ C = linux_amd64_fsyncNr)) \/ E. s (linux_amd64_path M Y s /\ ((C = linux_amd64_openNr \/ (C = linux_amd64_mkdirNr \/ C = linux_amd64_unlinkNr)) \/ C = linux_amd64_renameNr /\ E. t linux_amd64_path M W t))")
		(theorem F ask_relOk ((M C X Y Z W R E class)) (str ask " -> ask_ok M C Y W")
			(named
				`(Lsyl (!! eex a (Lsyl (eori (eori (Lsyl orl (Lsyl orl anl)) (Lsyl orl (Lsyl orr anl)))
					(Lsyl orr (!! eximi s (iand anl (Lsyl
						(eori (Lsyl orl (eori (Lsyl orl anl) (Lsyl orr anl))) (Lsyl orr (iand anl (Lsyl (!! eximi t anl) anr)))) anr))))) anr)) anr)))
		(theorem F ask_neOf ((C A N class) (h #"~ A = N")) #"C = A -> ~ C = N" '(mtd (La1i h) (exp (sylc Teqtr3 anl anr))))
		(theorem F ask_clash ((C A N class) (Q wff) (h #"~ A = N")) #"C = A -> C = N -> Q" '(exp (sylc absurd (La1i h) (sylc Teqtr3 anl anr))))
		(theorem F ask_no ((M C X Y Z W R E N class) (h1 #"~ linux_amd64_seekNr = N") (h2 #"~ linux_amd64_closeNr = N") (h3 #"~ linux_amd64_fsyncNr = N")
				(h4 #"~ linux_amd64_openNr = N") (h5 #"~ linux_amd64_mkdirNr = N") (h6 #"~ linux_amd64_unlinkNr = N") (h7 #"~ linux_amd64_renameNr = N"))
			(str ask " -> ~ C = N")
			(named
				'(Lsyl (eori (eori (ask_neOf h1) (eori (ask_neOf h2) (ask_neOf h3)))
					(!! eex s (Lsyl (eori (eori (ask_neOf h4) (eori (ask_neOf h5) (ask_neOf h6))) (Lsyl (ask_neOf h7) anl)) anr))) ask_relOk)))
		(define (no-number n) `(ask_no . ,(map (λ (m) (ne m n)) '(8 3 74 257 258 263 264))))
		(theorem F pub ask_noRead ((M C X Y Z W R E class)) (str ask " -> ~ C = mz") (no-number 0))
		(theorem F pub ask_noWrite ((M C X Y Z W R E class)) (str ask " -> ~ C = u1") (no-number 1))
		(theorem F pub ask_noMmap ((M C X Y Z W R E class)) (str ask " -> ~ C = Tb1 u4") (no-number 9))
		(theorem F pub ask_noExit ((M C X Y Z W R E class)) (str ask " -> ~ C = Tb0 (Tb0 (Tb1 (Tb1 (Tb1 u1))))") (no-number 60))
		(theorem F pub ask_noList ((M C X Y Z W R E class)) (str ask " -> ~ C = linux_amd64_listNr") (no-number 217))
		(theorem F ask_okY ((M C Y W N class) (h1 #"~ linux_amd64_seekNr = N") (h2 #"~ linux_amd64_closeNr = N") (h3 #"~ linux_amd64_fsyncNr = N"))
			#"ask_ok M C Y W -> C = N -> ask_some M Y"
			(named '(eori (eori (ask_clash h1) (eori (ask_clash h2) (ask_clash h3))) (exp (Lsyl (!! eximi s anl) anl)))))
		(theorem F ask_okW ((M C Y W class)) #"ask_ok M C Y W -> C = linux_amd64_renameNr -> ask_some M W"
			(let ((c (λ (m) `(ask_clash ,(ne m 264)))))
				(named `(eori (eori ,(c 8) (eori ,(c 3) ,(c 74))) (!! eex s (Lsyl (eori (eori ,(c 257) (eori ,(c 258) ,(c 263))) (exp (Lsyl anr anl))) anr))))))

		# -- The calls in another memory

		# G -> the call in one memory -> that in the other: Y proves G -> path Y /\ arms -> the path in the other, W proves G /\ C = rename -> the same of W
		(theorem F ask_both ((a b c d wff) (h1 #"a -> b /\ c -> d") (h2 #"a -> c -> c")) #"a -> b /\ c -> d /\ c" '(exp (iand (imp h1) (Lsyl anr anr))))
		(theorem F ask_with ((a b c d wff) (h #"a /\ b -> c -> d")) #"a -> b /\ c -> b /\ d" '(exp (iand (Lsyl anl anr) (sylc h (iand anl (Lsyl anl anr)) (Lsyl anr anr)))))
		(theorem F ask_pair ((a b c d e wff) (h1 #"a -> b /\ c -> d") (h2 #"a -> c -> e")) #"a -> b /\ c -> d /\ e" '(exp (iand (imp h1) (imp (syl5 anr h2)))))
		(define (moved y w)
			(named `(anim2d (!! eximd a (anim2d (orim2d (!! eximd s (ask_pair ,y (orim2d (ask_with (!! eximd t (anim1d ,w))))))))))))
		(define y-of '(iand anl (Lsyl anl anr)))
		(define w-of '(iand anl (Lsyl anr anr)))
		(theorem F pub ask_relIn ((M N C X Y Z W R E class))
			(str #"ask_in M N /\ (pNat Y /\ pNat W) -> " ask " -> linux_amd64_askRel N C X Y Z W R E")
			(moved `(exp (sylc ask_pathIn (Lsyl ,y-of anl) (Lsyl anl anr))) `(Lsyl ask_pathIn (Lsyl ,w-of anl))))
		(define back-facts #"(ask_in M N /\ (pNat Y /\ pNat W)) /\ ask_ok M C Y W")
		(theorem F ask_yBack ((M N C Y W S class) (p q r wff))
			(str back-facts #" -> linux_amd64_path N Y S /\ ((C = linux_amd64_openNr /\ p \/ (C = linux_amd64_mkdirNr \/ C = linux_amd64_unlinkNr) /\ q) \/ C = linux_amd64_renameNr /\ r) -> linux_amd64_path M Y S")
			(let* ((ok (pth 'anl 'anr)) (at-n (λ (n) `(Lsyl (ask_okY ,(ne 8 n) ,(ne 3 n) ,(ne 74 n)) ,ok))))
				`(exp (Lmpd (Lsyl anl anr) (Lsyl ask_pathBack (iand (Lsyl ,y-of (Lsyl anl anl)) (Lmpd (Lsyl anr anr)
					(eord (eord (syl5 anl ,(at-n 257)) (syl5 anl (eord ,(at-n 258) ,(at-n 263)))) (syl5 anl ,(at-n 264))))))))))
		(theorem F ask_wBack ((M N C Y W S class))
			(str "(" back-facts #") /\ C = linux_amd64_renameNr -> linux_amd64_path N W S -> linux_amd64_path M W S")
			`(Lsyl ask_pathBack (iand (Lsyl ,w-of (Lsyl anl anl)) (sylc ask_okW (Lsyl anr anl) anr))))
		(theorem F ask_relBackOf ((M N C X Y Z W R E class)) (str back-facts " -> linux_amd64_askRel N C X Y Z W R E -> " ask) (moved 'ask_yBack 'ask_wBack))
		(theorem F pub ask_relBack ((M N C X Y Z W R E R2 E2 class))
			(str #"(ask_in M N /\ (pNat Y /\ pNat W)) /\ " ask " -> linux_amd64_askRel N C X Y Z W R2 E2 -> linux_amd64_askRel M C X Y Z W R2 E2")
			'(Lsyl ask_relBackOf (iand anl (Lsyl ask_relOk anr))))
		(theorem F ask_countLt ((R class)) #"pNat R -> ~ paLT u80000000 R -> paLT R u10000000000000000" (proof (by lia :cert ((0 1)))))
		(theorem F ask_errorLt ((R C class)) #"(pNat R /\ (pNat C /\ paLT mz C)) -> pAdd R C = u10000000000000000 -> paLT R u10000000000000000"
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub ask_relWord ((M C X Y Z W R E class)) (str ask " -> pNat R /\\ paLT R word_mod64")
			(named
				`(Lsyl (eori (eori (iand anl (sylc ask_countLt anl anr))
					(iand anl (imp (Lcom12 (!! eex e (exp (sylc ask_errorLt
						(iand anr (iand (word_belowNat ,(pth 'anl 'anl 'anl)) ,(pth 'anl 'anl 'anr))) (Lsyl anr anl))))))))
					anr) anl)))
		(theorem F pub ask_relSmall ((M C X Y Z W R E class)) (str ask " -> paLT C u100000000")
			(let ((lt (λ (n) `(mpbird (Lsyl word_ltCongL Lid) (La1i ,(bkM-lt n #x100000000))))))
				(named
					`(Lsyl (eori (eori ,(lt 8) (eori ,(lt 3) ,(lt 74)))
						(!! eex s (Lsyl (eori (eori ,(lt 257) (eori ,(lt 258) ,(lt 263))) (Lsyl ,(lt 264) anl)) anr))) ask_relOk))))))
