# Closing a proof with gather

Import `(logic zf gather)` and register `(tactic F gather gather)` once in
the unit or its imports. The unit needs the theorems of `(logic zf logic)`.
This is a `(proof ...)` tactic, not a replacement for `,collect` in refine.
Use `(by gather)` on a closed `G -> T`. The only optional argument is `or`;
certificates are not accepted.

Start with only the last line of this proof, i.e. `(proof (by gather))`:

```scheme
(theorem F gatherExample
  ((a b c d e wff) (hc #"a -> c") (hd #"b -> d") (he #"e"))
  #"a /\ b -> (c /\ d) /\ (c /\ e)"
  (proof
    (gotC #"a /\ b -> c" (Lsyl hc (by gather)))
    (gotD #"a /\ b -> d" (Lsyl hd (by gather)))
    (by gather)))
```

The first check reports `missing 2 facts: #"a /\ b -> c"; #"a /\ b -> d"`.
Insert the named steps with those statements and check again. The same
closing line now gives `(iand (iand gotC gotD) (iand gotC (La1i he)))`.
A failed stated step can still supply its statement to later steps for
diagnostics, but the theorem fails. A failed unstated step can suppress
later errors. Fix earlier errors before relying on the missing list.

`state it first` means the goal still has unknowns before gather runs.
In `backend/baseline/tests/gather.scm`, the final area fixes the new memory,
B and K, but not the agreement set S or old memory M. Pin just those two:

```scheme
(Lsyl (! blm_sameArea S M _ _ _ hB hK) (by gather))
```

To see the missing fact, delete only the named `sameAfterStore` step in a
scratch copy. Keep the closing line unchanged. Gather should now report
`blm_same S M N /\ blm_sub S Q -> blm_same S M (blm_put N Q V)`;
`oldArea` already supplies the other conjunct.

For each target subtree, try in order:

1. Match a whole subtree of G, including G itself, breadth first and left
   first. Start with `Lid` and project explicit `wa` children with `anld`
   and `anrd`.
2. Use the earliest named hypothesis or earlier step stating exactly
   `G -> subtree`, then the earliest stating just `subtree` via `La1i`.
3. Split an unmatched `wa` with `iand`. Report distinct unmatched leaves
   in left-to-right order, not as residual goals.

Matching is structural. No unfolding, descent through binders or nested
implications, chaining, or projection from named conjunctions. A step
`reordered` proving `b /\ a -> c` does not supply `a /\ b -> c`; use
`(Lsyl reordered (iand anr anl))` explicitly. Shadowing any of the five
construction theorems with a visible hypothesis or step is rejected.

The helper counts occurrences even for shared terms. Limits are 4096 symbols
for the goal and visible named hypotheses and steps (including names), 256
visits each for G and T, and 4096 symbols for the resulting proof. A partial
G index may suffice for success; otherwise a cut index or exhausted target
walk reports a limit, not a confirmed absence. Split or prove explicitly.
The diagnostic shows at most 16 complete statements in 2048 characters
including separators, skipping oversized entries and counting omissions.
These limits do not bound elaboration, replay, or the surrounding error
printer, which can also print hypotheses.

## Disjunctions

For `a \/ b -> b \/ a`, the usual closing line reports the missing fact
and suggests adding `or`. Use `(by gather or)` to prove the swapped
choice. The ordinary search still runs first; only an ordinary miss
starts the [shared disjunction search](collect.md#disjunctions).

In each branch gather can still use a named `G -> fact` for the original
G, or a bare fact. It weakens the proof into the branch context, without
splitting named statements. The suggestion requires a complete local plan
with available, unshadowed construction theorems. It does not check earlier
steps or guarantee replay under external limits.
