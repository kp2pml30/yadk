# Broken variants of peano-prop.scm theorems: each runs its theorem alone with the changes given and
# must fail with the error kind at the path into its proof term (core/file.scm check-variants)

# a lemma with the wrong conclusion: a2i proves (a -> b) -> (a -> c), mpd wants a -> b -> c
(variant wrong-lemma (theorem syl) (proof (mpd h2 (a2i h1))) (expect unify (2)))
# the hypotheses swapped
(variant swapped-hypotheses (theorem syl) (proof (mpd (a1i h1) h2)) (expect unify (2)))
# id at a, where b -> b is needed
(variant wrong-bang-argument (theorem idd) (proof (a1i (! id a))) (expect unify (1)))
# a hypothesis of mpd not given: refine leaves a goal
(variant missing-hole (theorem mpi) (proof (mpd (a1i h1))) (expect goals ()))
# a named hole ?rest left open
(variant open-named-hole (theorem mpi) (proof (mpd (a1i h1) ?rest)) (expect goals (2)))
# more arguments than hypotheses where no refine-extra-args is set
(variant extra-argument (theorem mpi) (proof (mpd (a1i h1) h2 h2)) (extra-args #false) (expect arity (3)))
# no such theorem
(variant unknown-name (theorem mpi) (proof (mpd (a1x h1) h2)) (expect unknown (1 0)))
# a term the environment does not have, given to !; a bare unknown name would be a new dummy, as in mm0-rs
(variant unknown-term (theorem id) (proof (mpd (! ax_1 _ (zz a)) ax_1)) (expect unknown (1 3 0)))
# the statement changed to a -> b: the proof no longer fits, deep inside
(variant wrong-statement (theorem syl) (statement "a -> b") (expect unify (2 1)))
# a public theorem whose statement differs from the .mm0
(variant wrong-public-statement (theorem ifppos) (statement "p -> (ifp p a b <-> b)") (expect statement #false))
# ?q := ?q -> a: a cycle through a metavariable
(variant cycle (theorem id) (proof (mpd (! ax_1 _ ?q) (! ax_1 _ ?q))) (expect occurs (2)))
# 20 unification steps are not enough
(variant fuel (theorem bitrd) (fuel 20) (expect fuel (1 2)))
# ifp without its value, as peano.mm0 declares it: ifpnot's proof needs it unfolded
(variant sealed-definition (theorem ifpnot) (sealed ifp) (expect unify (1)))
# ! before a hypothesis
(variant bang-hypothesis (theorem a1i) (proof (! h)) (expect syntax (1)))
