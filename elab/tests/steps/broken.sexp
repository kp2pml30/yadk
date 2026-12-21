# Broken variants of steps-unit.scm's theorems (core/main.scm check-variants), for tests/steps.sh: a
# proof in steps is (:steps STEP ... LAST) here, and a step's name is in the path

(variant step (theorem stated) (proof (:steps (h3 #"b" (ax_mp h2 h1)) (h4 #"b /\ a" (by conj h1 h3)) h4)) (expect unify (h4)))
(variant nested-term (theorem stated) (proof h1) (expect unify ()))
(variant statement (theorem certified) (statement #"b -> a -> b") (expect stale ()))
(variant certificate (theorem certified) (proof (:steps (by search))) (expect uncertified ()))
(variant fuel (theorem stated) (fuel 1) (expect fuel (h3 1)))
