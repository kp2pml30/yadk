# The calls of WASIp1 for the events of the language
(define-library (frontend lisp lower proof fdcalls)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof calls) F) frontend/lisp/lower/proof/calls:)
		(prefix (only (frontend lisp source wasip1) F) frontend/lisp/source/wasip1:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/fdcalls"))
		(import-unit F frontend/lisp/lower/proof/calls:F)
		(import-unit F frontend/lisp/source/wasip1:F)
		(define V 'xSetS)
		(define (exs names p) (foldr (λ (x p) `(!! exeqd ,x ,p)) p names))
		(define (each names p) (foldr (λ (x p) `(!! eximi ,x ,p)) p names))

		# -- A class of triples
		(define rows "E. e E. g E. h (x = pr e (pr g h) /\\ P)")
		(define P3 (pS V V V))
		(define same-names '((bound x e g h y set) (a b c set) (P (wff e g h)) (Q wff) (is #"e = a /\ (g = b /\ h = c) -> (P <-> Q)")))
		(theorem F lzwTriplesIn ((bound x e g h set) (y set) (P (wff e g h)))
			#"y ec. {x | E. e E. g E. h (x = pr e (pr g h) /\ P)} <-> E. e E. g E. h (y = pr e (pr g h) /\ P)"
			`(!! mBeta x ,(exs '(e g h) '(aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))))
		(theorem F lzwRowTo ((bound e g h set) (a b c y set) (P (wff e g h)) (Q wff) (is #"e = a /\ (g = b /\ h = c) -> (P <-> Q)"))
			#"y = pr a (pr b c) /\ E. e E. g E. h (y = pr e (pr g h) /\ P) -> Q"
			`(imp ,(case-ex '(e g h)
				(note `(xInjD ,V ,(pS V V) ,V ,(pS V V) (mEqTrd (opsSym ,(fst 'anr)) anl))
					`(mpbid (Lsyl is (iand ,(fst 'anr) (xInjD ,V ,V ,V ,V ,(snd 'anr)))) ,(snd (at 2 1)))))))
		(theorem F lzwRowFrom ((bound e g h set) (a b c y set) (P (wff e g h)) (Q wff) (is #"e = a /\ (g = b /\ h = c) -> (P <-> Q)"))
			#"Q /\ y = pr a (pr b c) -> E. e E. g E. h (y = pr e (pr g h) /\ P)"
			(put-as 'e V (put-as 'g V (put-as 'h V
				`(iand (mEqTrd ,(snd (up 3)) (opsSym ,(cong2 (at 3 1) (cong2 (at 3 2) (at 3 3)))))
					(mpbird (Lsyl is (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(fst (up 3))))))))
		(theorem F lz_triplesAt ((bound x e g h y set) (a b c set) (P (wff e g h)) (Q wff) (is #"e = a /\ (g = b /\ h = c) -> (P <-> Q)"))
			#"pr a (pr b c) e. {x | E. e E. g E. h (x = pr e (pr g h) /\ P)} <-> Q"
			`(ibii
				(Lsyl (!! eex y (Lsyl (!! lzwRowTo e g h is) (iand anl (Lsyl (bi1i (!! lzwTriplesIn x e g h)) anr)))) (bi1i (!! df_clel y)))
				(!! opsUse y (La1i ,P3) (Lsyl (bi2i (!! df_clel y)) (Lsyl (!! iex y) (iand anr (Lsyl (bi2i (!! lzwTriplesIn x e g h)) (!! lzwRowFrom e g h is))))))))

		# -- The calls
		(def F lz_wasip1Calls ((dummy x e g h set)) class #"{x | E. e E. g E. h (x = pr e (pr g h) /\ lw_event e g h)}")
		(theorem F lzwEventC ((e g h a b c set)) #"e = a /\ (g = b /\ h = c) -> (lw_event e g h <-> lw_event a b c)" (proof (by congr)))
		(theorem F lzwCallsAt ((e g h set) (bound x e1 g1 h1 y set)) #"pr e (pr g h) e. lz_wasip1Calls <-> lw_event e g h" '(!! lz_triplesAt x e1 g1 h1 y lzwEventC))
		(theorem F pub lz_wasip1CallsAt ((e g h set)) #"pr e (pr g h) e. lz_wasip1Calls <-> lw_event e g h" '(!! lzwCallsAt x e1 g1 h1 y))
		(theorem F lzwStep () #"lz_eventStep lz_wasip1Calls = lw_step"
			`(!! lzRelCong x y (ax_mp tru ,(exs '(h g e k) '(aneq2d (La1i lz_wasip1CallsAt))))))
		(theorem F pub lz_wasip1Is ((H class)) #"lz_callsOf lz_wasip1Calls H = lm_wasip1 H"
			`(ax_mp tru (!! mAbsCond g ,(exs '(x y h k) '(aneq1d (aneq2d (aneq2d (La1i (ax_mp lzwStep lzChainR)))))))))

		# -- Those of Linux are among them
		(theorem F lzwNone ((n r set)) #"pNat n /\ r = mz -> linux_amd64_count n r"
			'(iand (mpbird (Lsyl bNatCong anr) (La1i pZeroNat)) (mpbird (noteqd (Lsyl ordLtCongR anr)) (Lsyl ordZeroLeast anl))))
		(theorem F lzwFails ((F S T G H class) (bound b n r set)) #"lk_fails F S T G H -> lw_fails F S T G H"
			`(orrd ,(map-ex '(b n r) 'Lid
				`(iand (iand ,(pth 'anr 'anl 'anl) ,(split (pth 'anr 'anl 'anr) `(orld (Lsyl lzwNone (iand (Lsyl bytes_nat ,(pth (up 1) 'anr 'anl 'anl 'anr 'anl)) anr))) '(orrd anr))) ,(snd 'anr)))))
		(theorem F lz_failsToo ((F S T G H class)) #"lk_fails F S T G H -> lw_fails F S T G H" '(!! lzwFails b n r))
		(theorem F lzwTells ((S G H class) (bound t g set)) #"lk_tells S G H -> lw_tells S G H"
			(map-ex '(t g) 'Lid `(iand ,(fst 'anr) (Lmpd ,(snd 'anr) (orim2d (exp (Lsyl lz_failsToo anr)))))))
		(theorem F lz_tellsToo ((S G H class)) #"lk_tells S G H -> lw_tells S G H" '(!! lzwTells t g))
		(define (moved n r d)
			(str "(paLT mz " n " /\\ (linux_amd64_count " n " " r " /\\ bytes_seq " d " " r #" \/ linux_amd64_error " r " /\\ " d " = mz)) /\\ H = pr (linux_amd64_readEvent mz " n " " r " " d ") G"))
		(theorem F lzwMovedC ((G H class) (n r d a b c set)) (str #"(a = n /\ b = r) /\ c = d -> (" (moved "a" "b" "c") " <-> " (moved "n" "r" "d") ")") (proof (by congr)))
		(theorem F lzwMoved ((G H class) (bound a b c set)) (str (moved "a" "b" "c") " -> lw_readFails G H") `(orrd ,(ex '(a b c) 'Lid)))
		(theorem F lzwReadFailed ((G H class) (n r d set) (bound a b c set)) (str (moved "n" "r" "d") " -> lw_readFails G H")
			(wits `((a ,V) (b ,V) (c ,V)) `(Lsyl (!! lzwMoved a b c) (mpbird (Lsyl lzwMovedC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3))) ,(up 3)))))
		(theorem F pub lz_readFailsBy ((G H class) (n r d set)) (str (moved "n" "r" "d") " -> lw_readFails G H") '(!! lzwReadFailed a b c))
		(theorem F lzwReadC ((G class) (n r d set)) #"d = mz -> pr (linux_amd64_readEvent mz n r d) G = pr (linux_amd64_readEvent mz n r mz) G" (proof (by congr)))
		(theorem F lzwNotRead ((G H class) (bound n r d set))
			#"H = pr (linux_amd64_readEvent mz n r mz) G /\ (paLT mz n /\ linux_amd64_error r) -> lw_readFails G H"
			(wits `((d ,(num 0))) `(Lsyl lz_readFailsBy
				(iand (iand ,(pth 'anl 'anr 'anl) (orrd (iand ,(pth 'anl 'anr 'anr) anr))) (mEqTrd ,(pth 'anl 'anl) (opsSym (Lsyl lzwReadC anr)))))))
		(define (event-rows tells fails last)
			(str #"E = lm_ok /\ H = pr (linux_amd64_exitEvent mz) G \/ E. m E. g ((E = lm_err m /\ " tells #" (lk_said m) G g) /\ H = pr (linux_amd64_exitEvent u1) g) \/ "
				#"E. n E. m E. g ((E = lm_gaveUp /\ (bytes_seq m n /\ " tells #" m G g)) /\ H = pr (linux_amd64_exitEvent u2) g) \/ "
				#"E. s E. t E. g ((E = lm_out s t /\ lk_writes u1 s t G g) /\ (t = s /\ H = g \/ ~ t = s /\ " fails #" u1 s t g H)) \/ "
				#"E. s E. n E. r ((E = lm_in s /\ H = pr (linux_amd64_readEvent mz n r s) G) /\ (io_moved n r /\ bytes_seq s r \/ paLT mz n /\ (r = mz /\ s = mz))) \/ "
				last))
		(define old-rows (event-rows "lk_tells" "lk_fails" #"E. n E. r ((E = lm_inFailed /\ H = pr (linux_amd64_readEvent mz n r mz) G) /\ (paLT mz n /\ linux_amd64_error r))"))
		(define new-rows (event-rows "lw_tells" "lw_fails" #"E = lm_inFailed /\ lw_readFails G H"))
		(theorem F lzwOldRows ((E G H class) (bound n m s t g r set)) (str "lk_event E G H -> " old-rows) 'Lid)
		(theorem F lzwNewRows ((E G H class) (bound n m s t g r set)) (str new-rows " -> lw_event E G H") 'Lid)
		(define (case i p) (dis i 6 p))
		(theorem F lzwRowsToo ((E G H class) (bound n m s t g r d set)) (str old-rows " -> " new-rows)
			(let
				((cases
					(list
						'Lid
						(each '(m g) `(iand (iand ,(fst 'anl) (Lsyl lz_tellsToo ,(snd 'anl))) anr))
						(each '(n m g) `(iand (iand ,(fst 'anl) (iand ,(pth 'anl 'anr 'anl) (Lsyl lz_tellsToo ,(pth 'anl 'anr 'anr)))) anr))
						(each '(s t g) `(iand anl (Lmpd anr (orim2d (exp (iand ,(fst 'anr) (Lsyl lz_failsToo ,(snd 'anr))))))))
						'Lid
						(foldr (λ (x p) `(!! eex ,x ,p)) `(iand ,(pth 'anl 'anl) (Lsyl (!! lzwNotRead n r d) (iand ,(pth 'anl 'anr) anr))) '(n r)))))
				(let loop ((i 5))
					(let ((here (case i (list-ref cases i)))) (if (= i 0) here `(eori ,(loop (- i 1)) ,here))))))
		(theorem F pub lz_eventToo ((E G H class)) #"lk_event E G H -> lw_event E G H"
			'(Lsyl (!! lzwNewRows n m s t g r) (Lsyl (!! lzwRowsToo n m s t g r d) (!! lzwOldRows n m s t g r))))
))
