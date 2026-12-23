# Hand-written functions in the exporter's shape (SX-pilot.md): match as ws_if on head tests, let as a helper def
(define-library (bootstrap sx eval test fns)
	(import (owl toplevel)
		(core file)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/eval/test/fns"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		# (match n ('Z 'Z) (_ `(B0 ,n)))
		(def F nat_dbl ((X class)) class #"ws_if (sx_head X = sym_Z) sx_Z (sx_B0 X)")
		# (match n ('Z 'Z) (('B0 m) m) (('B1 m) m))
		(def F nat_half ((X class)) class #"ws_if (sx_head X = sym_Z) sx_Z (ws_if (sx_head X = sym_B0) (sx_arg1 X) (sx_arg1 X))")
		# (match n (('B1 _) 'True) (_ 'False))
		(def F nat_odd_p ((X class)) class #"ws_if (sx_head X = sym_B1) sx_True sx_False")
		# (let ((d (nat-dbl n))) (nat-dbl d))
		(def F quad_d ((X class)) class #"nat_dbl X")
		(def F quad ((X class)) class #"nat_dbl (quad_d X)")
		# (match p (('pair a b) `(pair ,b ,a)))
		(def F swap ((X class)) class #"sx_pair (sx_arg2 X) (sx_arg1 X)")
		# (if (nat-odd? n) `(Some (pair ,(quad n) ,(quad n))) 'None)
		(def F both ((X class)) class #"ws_if (nat_odd_p X = sx_True) (sx_Some (sx_pair (quad X) (quad X))) sx_None")
		# (if (not (equal? a b)) 'True 'False) on a pair
		(def F differ ((X class)) class #"ws_if (~ sx_arg1 X = sx_arg2 X) sx_True sx_False")
		# (match n ((or 'Z ('B0 _)) 'True) (_ 'False))
		(def F even_p ((X class)) class #"ws_if (sx_head X = sym_Z \/ sx_head X = sym_B0) sx_True sx_False")
		# (match p (('pair ('B1 _) ('B1 _)) 'True) (_ 'False)), the pattern a conjunction
		(def F both_odd ((X class)) class #"ws_if (sx_head (sx_arg1 X) = sym_B1 /\ sx_head (sx_arg2 X) = sym_B1) sx_True sx_False")
		# a congruence through \/
		(def F even_dbl ((X class)) class #"even_p (quad_d X)")
		# a second constructor of B1's body, and one of B1 with 2 arguments
		(def F sx_B1b ((X class)) class #"sx_node sym_B1 (ws_pr X mz)")
		(def F sx_B1p ((X Y class)) class #"sx_node sym_B1 (ws_pr X (ws_pr Y mz))")
		(def F same_b1 ((X class)) class #"ws_if (sx_B1b X = sx_B1 X) sx_Z (sx_B1 sx_Z)")
		(def F arity_ne ((X class)) class #"ws_if (sx_B1p X X = sx_B1 X) sx_Z (sx_B1 sx_Z)")
		(def F arity_ne2 ((X class)) class #"ws_if (sx_B1 X = sx_B1p X X) sx_Z (sx_B1 sx_Z)")
		# a test 2 constructors deep
		(def F deep2 ((X class)) class #"ws_if (sx_head (sx_arg1 X) = sym_B1) sx_Z (sx_B1 sx_Z)")
		# no test, only a projection
		(def F second ((X class)) class #"sx_arg2 X")
		# arguments ignored, under a congruence, in an equality and below a constructor
		(def F ign_all ((X class)) class #"sx_Z")
		(def F ign_fst ((X Y class)) class #"Y")
		(def F ign_const ((X class)) class #"ws_if (sx_head X = sym_Z) sx_Z (sx_B0 (ign_all X))")
		(def F ign_snd ((X class)) class #"ws_if (sx_head X = sym_Z) sx_Z (sx_B0 (ign_fst X sx_Z))")
		(def F ign_eq ((X Y class)) class #"ws_if (~ ign_fst (nat_dbl X) Y = ign_fst Y (ign_fst X Y)) X (sx_Some (sx_pair (ign_fst (nat_dbl X) Y) (ign_fst (ign_fst X Y) (nat_dbl X))))")
		# C used twice on a path, in a branch only
		(def F twice ((X C class)) class #"ws_if (sx_head X = sym_Z) sx_Z (nat_half (sx_arg1 (sx_pair (nat_half C) (nat_dbl C))))")
		(def F nest ((X class)) class #"twice (sx_arg1 X) (twice (sx_arg1 X) (twice (sx_arg1 X) (twice (sx_arg1 X) (twice (sx_arg1 X) (twice (sx_arg1 X) (twice (sx_arg1 X) (twice (sx_arg1 X) (twice (sx_arg1 X) (twice (sx_arg1 X) (twice (sx_arg1 X) (twice (sx_arg1 X) (nat_dbl (sx_arg1 X)))))))))))))")
		# a constant computed by an if
		(def F kk () class #"ws_if (sx_Z = sx_Z) (sx_B1 sx_Z) sx_Z")
		# a def of mz, and a second constructor of None
		(def F zero () class #"mz")
		(def F none2 () class #"sx_node sym_None mz")
		(def F zz ((X class)) class #"ws_if (zero = mz) X sx_Z")
		(def F nn ((X class)) class #"ws_if (sx_Some none2 = sx_Some sx_None) X sx_Z")))
