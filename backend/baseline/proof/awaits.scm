# How many bodies are still to end in the items to come
(define-library (backend baseline proof awaits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs)
		(backend object proof tac)
		(only (backend baseline proof items) ind-one ind-none)
		(prefix (only (backend baseline proof loopshapes) F) backend/baseline/proof/loopshapes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/awaits"))
		(import-unit F backend/baseline/proof/loopshapes:F)
		(define str string-append)
		(define rows #"y = pr mz mz \/ E. f E. r E. a E. b E. k (((pr r (pAdd k b) e. i /\ pr f (pr a b) e. Wt) /\ pNat k) /\ y = pr (pr f r) (pAdd k a))")
		(def F blt_awaitsRule ((Wt class) (dummy i y f r a b k set)) class (str "relationClass i y (" rows ")"))
		(def F blt_awaits ((Wt R N class)) wff "sx_ind (blt_awaitsRule Wt) (pr R N)")
		(def F local blt_awaitsRow ((Wt class) (i y set) (dummy f r a b k set)) wff rows)
		(theorem F blt_awaitsRowC ((Wt class) (i y j z set)) #"i = j /\ y = z -> (blt_awaitsRow Wt i y <-> blt_awaitsRow Wt j z)" (proof (by congr)))
		(theorem F blt_awaitsAt ((Wt class) (i y set)) #"iterEdge i y (blt_awaitsRule Wt) <-> blt_awaitsRow Wt i y"
			(with-dummies (d1 d2 d3 d4 d5) `(!! relationAt i1 y1 @ exp @ Lsyl blt_awaitsRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F blt_awaitsNoneRow ((Wt class) (i y set)) "y = pr mz mz -> blt_awaitsRow Wt i y" (named 'orl))
		(theorem F pub blt_awaitsNone ((Wt class)) "blt_awaits Wt mz mz" `(ax_mp tru ,(ind-none 'blt_awaitsAt (pS (num 0) (num 0)) 'blt_awaitsNoneRow)))
		(theorem F blt_awaitsMoreRow ((Wt class) (i y set) (bound f r a b k set))
			#"((pr r (pAdd k b) e. i /\ pr f (pr a b) e. Wt) /\ pNat k) /\ y = pr (pr f r) (pAdd k a) -> blt_awaitsRow Wt i y" (named `(orrd ,(ex '(f r a b k) 'Lid))))
		(theorem F pub blt_awaitsMore ((Wt class) (bound f r a b k set))
			#"(blt_awaits Wt r (pAdd k b) /\ pr f (pr a b) e. Wt) /\ pNat k -> blt_awaits Wt (pr f r) (pAdd k a)"
			(ind-one 'blt_awaitsAt '(xSetP (xSetP xSetS xSetS) blm_addSet) '(Lsyl anl anl)
				`(Lsyl (!! blt_awaitsMoreRow f r a b k) (iand (iand (iand (Lsyl blt_mem (iand (Lsyl anr (Lsyl anl anl)) anr)) (Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl))))) (Lsyl anr (Lsyl anl (Lsyl anl anl))))
					(Lsyl anr anl)))))
		(def F blt_weighsLow ((Wt class) (dummy f e x t d n g w set)) wff
			(flat #"blr_single Wt /\ A. f A. e A. x (
				(A. t (blt_end f e x t -> pr (blt_with f e x) (pr u1 mz) e. Wt) /\ A. n ((blt_branch f n \/ blt_starts f n) -> pr (blt_with f e x) (pr mz u1) e. Wt)) /\
				(A. d A. n A. g A. w (blt_let d f n g w -> pr (blt_with f e x) (pr mz mz) e. Wt) /\ A. g (blt_do f g -> pr (blt_with f e x) (pr mz mz) e. Wt)))"))
		(def F blt_weighsHigh ((Rr Wt class) (dummy h f r k c n set)) wff
			#"A. h A. f A. r A. k A. c A. n ((pr (pr h (pr f r)) (pr k c) e. Rr /\ blt_awaits Wt c n) -> blt_awaits Wt (pr f r) n)")
		(def F blr_topmost ((A S Zs Dp Lo Wt class) (dummy m u f r n set)) wff
			(flat #"A. m A. u A. f A. r A. n (((pr m (pr u (pr f r)) e. Lo /\ blr_coming m A S Zs Dp (pr f r)) /\ (mem_raw_loadRel m (pAdd A blf_top) u8 (pAdd A blf_stack) /\
				(mem_raw_loadRel m (pAdd A blf_rank) u8 u2 /\ blt_opens f))) /\ blt_awaits Wt (pr f r) n -> n = mz)"))
))
