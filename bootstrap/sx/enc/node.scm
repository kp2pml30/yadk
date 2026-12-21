# SX nodes: a head symbol paired with its argument list, `mz` or `ws_pr X L` (SX-pilot.md)
(define-library (bootstrap sx enc node)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-arg-decls)
		(prefix (only (bootstrap sx enc num) F) bootstrap/sx/enc/num:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/enc/node"))
		(import-unit F bootstrap/sx/enc/num:F)
		(def F sx_node ((S A class)) class #"ws_pr S A")
		(def F sx_head ((X class)) class #"ws_fst X")
		(def F sx_args ((X class)) class #"ws_snd X")
		(theorem F pub sx_nodeEq ((S A T B class)) #"S = T -> A = B -> sx_node S A = sx_node T B"
			'ws_prEq)
		(theorem F pub sx_headEq ((X Y class)) #"X = Y -> sx_head X = sx_head Y"
			'ws_fstEq)
		(theorem F pub sx_argsEq ((X Y class)) #"X = Y -> sx_args X = sx_args Y"
			'ws_sndEq)
		(theorem F pub sx_headNode ((S A class)) #"sx_head (sx_node S A) = S"
			'ws_fstPr)
		(theorem F pub sx_argsNode ((S A class)) #"sx_args (sx_node S A) = A"
			'ws_sndPr)
		(theorem F pub sx_nodeInj ((S A T B class)) #"sx_node S A = sx_node T B <-> S = T /\ A = B"
			'(ibii ws_prInj (imp ws_prEq)))
		(theorem F pub sx_nodeNe ((S A class)) #"~ sx_node S A = mz"
			'ws_prNe)
		(theorem F pub sx_nodeNeHead ((S A T B class) (h #"~ S = T")) #"~ sx_node S A = sx_node T B"
			'(mt (Lsyl anl ws_prInj) h))
		(theorem F pub sx_nilSet () #"ws_isSet mz"
			'(ax_mp pZeroNat ws_natSet))
		(theorem F pub sx_consSet ((X L class) (h1 #"ws_isSet X") (h2 #"ws_isSet L")) #"ws_isSet (ws_pr X L)"
			'(ax_mp h2 (ax_mp h1 ws_prSet)))
		(theorem F pub sx_nodeSet ((S A class) (h1 #"ws_isSet S") (h2 #"ws_isSet A")) #"ws_isSet (sx_node S A)"
			'(ax_mp h2 (ax_mp h1 ws_prSet)))
		(generate F (λ (env param) (sx-arg-decls 8)))))
