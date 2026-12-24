# The way from objects to an ELF without a collector
(define-library (frontend lisp compiler arena)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp compiler linux) F) frontend/lisp/compiler/linux:)
		(prefix (only (backend object proof correct) F) backend/object/proof/correct:)
		(prefix (only (backend amd64-baseline proof correct) F) backend/amd64-baseline/proof/correct:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/arena"))
		(import-unit F frontend/lisp/compiler/linux:F)
		(import-unit F backend/object/proof/correct:F)
		(import-unit F backend/amd64-baseline/proof/correct:F)

		(def F lcc_arenaElf ((dummy p o b set)) class
			#"relationClass p o (sx_isList sxt_OBlock p /\ E. b (ol_program p = sx_Some b /\ bl_image b = sx_Some o))")
		(def F local lccArena ((P O class) (dummy b set)) wff #"sx_isList sxt_OBlock P /\ E. b (ol_program P = sx_Some b /\ bl_image b = sx_Some O)")
		(theorem F lccArenaC ((p o v w set)) #"p = v /\ o = w -> (lccArena p o <-> lccArena v w)" (proof (by congr)))
		(theorem F lccArenaAt ((p o set)) #"pr p o e. lcc_arenaElf <-> lccArena p o"
			`(bitr (ax_mp xEdge bicom) (!! relationAt a1 b1 (exp (Lsyl lccArenaC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F lccArenaTy ((P O class) (bound b1 set))
			#"sx_isList sxt_OBlock P /\ E. b1 (ol_program P = sx_Some b1 /\ bl_image b1 = sx_Some O) -> sx_isList sxt_OBlock P" 'anl)
		(theorem F lccArenaOne((p o set)) #"pr p o e. lcc_arenaElf -> refines (elf_regTraces (sxd_bytes o)) (yo_traces (yod_prog p))"
			(open '(Lsyl anr (bi1i lccArenaAt))
				(list '(b1)
					(note `(Lmpd ,(fst 'anr) (Lmpd (Lsyl (Lsyl (!! lccArenaTy b2) (bi1i lccArenaAt)) anl) (La1i obl_lower)))
						`(sylc refines_trans
							(Lsyl (ax_mp ws_setSet (ax_mp ws_setSet (!! abl_sound b2 o2))) (iand ,(fst 'anr) ,(snd (snd 'anl))))
							,(snd 'anr))))))
		(theorem F pub lcc_arenaMakesElf () #"lcc_makesElf lcc_arenaElf" '(!! ax_gen p (!! ax_gen o lccArenaOne)))))
