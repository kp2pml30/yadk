(define-library (model wasm wasm32 example edge)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-refl w32ex-transport w32ex-nset)
		(only (model wasm wasm32 example program) w32ex-resultSet w32ex-exportSet)
		(prefix (only (model wasm wasm32 example program) F) program:))
	(export F w32ex-querySet w32ex-bootSet w32ex-elementsSet w32ex-dataSet w32ex-labelsSet w32ex-runSet w32ex-step)
	(begin
		(define F (unit "model/wasm/wasm32/example/edge"))
		(import-unit F program:F)
		(def F w32ex_query () class #"w32_exportRequest mz mz")
		(def F w32ex_initial () class #"w32_boot w32ex_query mz")
		(def F w32ex_elements ((G E class)) class #"w32_boot w32ex_query (w32_bootElems G E mz)")
		(def F w32ex_data ((G class)) class #"w32_boot w32ex_query (w32_bootData G mz)")
		(def F w32ex_labels () class #"bytes_one (w32_funcLabel (bytes_one u20))")
		(def F w32ex_run ((G C V class)) class #"w32_run G C V mz w32ex_labels w32_afterRequest")
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define two (w32ex-nset 2))
		(define w32ex-querySet w32ex-exportSet)
		(define (w32ex-bootSet phase) (w32ex-pairs two w32ex-querySet phase))
		(define (w32ex-elementsSet g e) (w32ex-bootSet (w32ex-pairs z g e z)))
		(define (w32ex-dataSet g) (w32ex-bootSet (w32ex-pairs one g z)))
		(define w32ex-labelsSet `(xOneSet (xSetP ,one ,w32ex-resultSet)))
		(define (w32ex-runSet g c v) (w32ex-pairs z g c v z w32ex-labelsSet two z))
		# Choose exactly one of the nine w32_step alternatives, in declaration order.
		(define (w32ex-step n live fact)
			`(iani ,live ,(fold (lambda (p i) `(orl ,p)) (if (= n 1) fact `(orr ,fact)) (iota n 1 9))))
		(theorem F pub w32ex_start ((M class) (valid #"wasm32_valid M") (linked #"w32_linked M mz")
				(req #"w32_requestOk M w32ex_query")) #"w32ex_initial e. wasm32_starts M mz w32ex_query"
			`(ax_mp tru @ !! xPut s ,(w32ex-bootSet z) @ iand anr @ Lsyl
				(bi2i (!! mBeta v @ aneq1d @ aneq1d @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
				,(w32ex-ands 'anr '(La1i valid) '(La1i linked) '(La1i req))))
		(theorem F w32ex_stepEq ((M S E T A B C class))
			#"S = A /\ (E = B /\ T = C) -> (w32_step M mz S E T <-> w32_step M mz A B C)"
			(proof (by congr)))
		(theorem F pub w32ex_edge ((M S E T class) (ss #"xSet S") (se #"xSet E") (st #"xSet T")
				(step #"w32_step M mz S E T")) #"pr S (pr E T) e. w32_steps M mz"
			`(ax_mp tru @ Lsyl (!! xRelI s p ss (xSetP se st)) @ !! xPut s ss @ !! xPut p (xSetP se st) @ iand
				(iand anlr anr) @ !! xPut e se @ !! xPut t st @ iand
				(mEqTrd ,(w32ex-at 4 2) (opsSym (sylc xPairEq anlr anr)))
				,(w32ex-transport 'w32ex_stepEq 'step (w32ex-at 4 1) 'anlr 'anr)))))
