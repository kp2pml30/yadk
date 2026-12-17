(define-library (R3.1.3 top deepP)
	(import (owl toplevel)
		(core file)
		(prefix (only (R3.1.3 top main) F) R3.1.3/top/main:)
		(prefix (only (R3.1.3 top deep) F) R3.1.3/top/deep:))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/deepP"))
		(import-unit F R3.1.3/top/main:F)
		(import-unit F R3.1.3/top/deep:F)
		# `r34_prog` without the depth premise
		(theorem F pub r34_progV ((M class)) #"ws_valid M -> bk_prog (r34_blocks M) = fe_prog M"
			'(sylc r34_prog Lid (Lsyl anr r34_deep)))
		# `r34_halt` without the depth premise
		(theorem F pub r34_haltV ((M class)) #"ws_valid M -> r34_halts M"
			'(sylc r34_halt Lid (Lsyl anr r34_deep)))
		# `fe_simGen2` at the least depth: the resource premise is the only depth-dependent one left
		(theorem F pub r34_simGen ((M B Args class) (c w set))
			#"ws_valid M -> fg_room M B (r34_depth M) -> fg_stk (ws_params (fe_fn M mz)) Args -> fe_world word_V (fe_prog M) B w -> fe_mentry M Args c w -> fe_simAll word_V M (fe_prog M) B Args c"
			'(exp @ exp @ exp @ exp @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lmpd an3lr @ Lmpd
				(Lsyl anr (Lsyl r34_deep an4l)) @ Lsyl fe_simGen2 an4l))))
