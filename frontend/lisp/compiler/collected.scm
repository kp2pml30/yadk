# The compiler of the Lisp to ELFs with a collector
(define-library (frontend lisp compiler collected)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp compiler amd64) F) frontend/lisp/compiler/amd64:)
		(prefix (only (backend collector proof elf) F) backend/collector/proof/elf:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/collected"))
		(import-unit F frontend/lisp/compiler/amd64:F)
		(import-unit F backend/collector/proof/elf:F)

		(def F lcc_collectedElf ((dummy p o b set)) class
			#"relationClass p o (sx_isList sxt_OBlock p /\ E. b (cg_program cgc_amd64 p = sx_Some b /\ bl_image b = sx_Some o))")
		(def F local lccCollected ((P O class) (dummy b set)) wff #"sx_isList sxt_OBlock P /\ E. b (cg_program cgc_amd64 P = sx_Some b /\ bl_image b = sx_Some O)")
		(theorem F lccCollectedOf ((P O class) (bound b set))
			#"lccCollected P O -> sx_isList sxt_OBlock P /\ E. b (cg_program cgc_amd64 P = sx_Some b /\ bl_image b = sx_Some O)" 'Lid)
		(theorem F lccCollectedDoes ((P O class))
			#"lccCollected P O -> refines (elf_regTraces (sxd_bytes O)) (yo_traces (yod_prog P))"
			(open '(Lsyl anr (!! lccCollectedOf b))
				(list '(b) `(Lsyl cgc_elf (iand (iand (Lsyl (Lsyl anl (!! lccCollectedOf b)) anl) ,(fst 'anr)) ,(snd 'anr))))))
		# `cg_program` has too many dummies for a congruence, so what a pair of the relation has is about sets that are equal to its own
		(theorem F lccRelated ((n v set) (bound a b p set) (P (wff a b)) (q wff) (h #"a =s n -> b =s v -> P -> q"))
			#"iterEdge n v (relationClass a b P) -> q"
			'(!! eex p @ Lmpd (Lsyl (bi1i relationBit) anr) @ Lsyl
				(Lcom12 @ !! eex a @ !! eex b @ Lcom12 @ exp @ Lmpd anrr @ Lmpd
					(anrd @ sylc opInject anrl anl) (Lsyl h (anld @ sylc opInject anrl anl)))
				anl))
		(theorem F lccFileC ((A B class)) #"A = B -> elf_regTraces (sxd_bytes A) = elf_regTraces (sxd_bytes B)" (proof (by congr)))
		(theorem F lccProgramC ((A B class)) #"A = B -> yo_traces (yod_prog A) = yo_traces (yod_prog B)" (proof (by congr)))
		(theorem F lccRefinesC ((A B C D class)) #"A = B /\ C = D -> (refines A C <-> refines B D)" (proof (by congr)))
		(theorem F lccCollectedOne ((n v set))
			#"pr n v e. lcc_collectedElf -> refines (elf_regTraces (sxd_bytes v)) (yo_traces (yod_prog n))"
			`(Lsyl
				(!! lccRelated p o p1
					(exp (exp (Lmpd (Lsyl lccCollectedDoes anr)
						(Lsyl Lbi1 (Lsyl lccRefinesC (iand (Lsyl lccFileC (Lsyl ,(eqs 'anr) anl)) (Lsyl lccProgramC (Lsyl ,(eqs 'anl) anl)))))))))
				(bi1i (ax_mp xEdge bicom))))
		(theorem F pub lcc_collectedMakesElf () #"lcc_makesElf lcc_collectedElf" '(!! ax_gen n (!! ax_gen v lccCollectedOne)))
		(def F lcc_amd64Collected () class #"lcc_compiler lcc_lowerLinux lcc_collectedElf")
		(theorem F pub lm_amd64CollectedCorrect () #"lm_correct lcc_amd64Collected"
			'(ax_mp lcc_collectedMakesElf (ax_mp (!! ax_gen q (!! ax_gen p1 lccLowerOne)) lm_linuxCorrect)))))
