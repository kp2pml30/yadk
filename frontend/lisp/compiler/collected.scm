# The compiler of the Lisp to ELFs with a collector
(define-library (frontend lisp compiler collected)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp compiler amd64) F) frontend/lisp/compiler/amd64:)
		(prefix (only (backend collector proof settings) F) backend/collector/proof/settings:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/compiler/collected"))
		(import-unit F frontend/lisp/compiler/amd64:F)
		(import-unit F backend/collector/proof/settings:F)

		(def F lcc_collectedElf ((dummy p o b set)) class
			#"relationClass p o (sx_isList sxt_OBlock p /\ E. b (cg_program cgc_amd64 p = sx_Some b /\ bl_image b = sx_Some o))")
		(def F local lccCollected ((P O class) (dummy b set)) wff #"sx_isList sxt_OBlock P /\ E. b (cg_program cgc_amd64 P = sx_Some b /\ bl_image b = sx_Some O)")
		(theorem F lccCollectedOf ((P O class) (bound b set))
			#"lccCollected P O -> sx_isList sxt_OBlock P /\ E. b (cg_program cgc_amd64 P = sx_Some b /\ bl_image b = sx_Some O)" 'Lid)
		(theorem F lccCollectedDoes ((bound p b o set)
				(h #"A. p A. b A. o ((sx_isList sxt_OBlock p /\ cg_program cgc_amd64 p = sx_Some b) /\ bl_image b = sx_Some o -> refines (elf_regTraces (sxd_bytes o)) (yo_traces (yod_prog p)))"))
			#"lccCollected p o -> refines (elf_regTraces (sxd_bytes o)) (yo_traces (yod_prog p))"
			(open '(Lsyl anr (!! lccCollectedOf b))
				(list '(b)
					`(Lsyl (ax_mp (ax_mp (ax_mp h (!! eal p)) (!! eal b)) (!! eal o))
						(iand (iand (Lsyl (Lsyl anl (!! lccCollectedOf b)) anl) ,(fst 'anr)) ,(snd 'anr))))))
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
		(theorem F lccCollectedOne ((n v set) (bound p b o set)
				(h #"A. p A. b A. o ((sx_isList sxt_OBlock p /\ cg_program cgc_amd64 p = sx_Some b) /\ bl_image b = sx_Some o -> refines (elf_regTraces (sxd_bytes o)) (yo_traces (yod_prog p)))"))
			#"pr n v e. lcc_collectedElf -> refines (elf_regTraces (sxd_bytes v)) (yo_traces (yod_prog n))"
			`(Lsyl
				(!! lccRelated p o p1
					(exp (exp (Lmpd (Lsyl (lccCollectedDoes h) anr)
						(Lsyl Lbi1 (Lsyl lccRefinesC (iand (Lsyl lccFileC (Lsyl ,(eqs 'anr) anl)) (Lsyl lccProgramC (Lsyl ,(eqs 'anl) anl)))))))))
				(bi1i (ax_mp xEdge bicom))))
		(theorem F pub lcc_collectedMakesElf ((bound p b o set)
				(h #"A. p A. b A. o ((sx_isList sxt_OBlock p /\ cg_program cgc_amd64 p = sx_Some b) /\ bl_image b = sx_Some o -> refines (elf_regTraces (sxd_bytes o)) (yo_traces (yod_prog p)))"))
			#"lcc_makesElf lcc_collectedElf" '(!! ax_gen n (!! ax_gen v (lccCollectedOne h))))
		(def F lcc_amd64Collected () class #"lcc_compiler lcc_lowerLinux lcc_collectedElf")
		(theorem F pub lm_amd64CollectedCorrect ((bound p b o set)
				(h #"A. p A. b A. o ((sx_isList sxt_OBlock p /\ cg_program cgc_amd64 p = sx_Some b) /\ bl_image b = sx_Some o -> refines (elf_regTraces (sxd_bytes o)) (yo_traces (yod_prog p)))"))
			#"lm_correct lcc_amd64Collected"
			'(ax_mp (lcc_collectedMakesElf h) (ax_mp (!! ax_gen q (!! ax_gen p1 lccLowerOne)) lm_linuxCorrect)))))
