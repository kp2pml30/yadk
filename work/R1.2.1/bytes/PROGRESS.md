# Sequence Core

`seq.mm0` was published first and announced to the integration lead before implementation. SHA-256: `4560c6091bd91c980c35f052492b7a2f4bc08ae0f60decd6025fdfa76cb4ea63`

Import `boundary.mm0` for all checked operations. `lookup.mm0` gives raw lookup equivalences and single-valuedness, `empty.mm0` proves the empty graph, `slice.mm0` proves length and indexing, `closure.mm0` proves concatenation has the sum length, and `boundary.mm0` gives exact branch lookups, both empty concatenation identities, end exclusion and the empty end slice. The aggregate imports the sibling `literals/one.mm0` and `sets/sets.mm0` for singletons and graph extensionality/materialization

`./check.sh` creates a fresh artifact directory; strict normal and stripped MM1 compilations and both stock parser-enabled C replays pass. It checks every primitive declaration against R0.2b’s basis, counts 23 axioms and rejects a changed concatenation length (exit 255). No R0.2c waiver needed. Replay `check.BJOlhe`: normal 491624 B, stripped 312497 B, joined specification 39768 B, final `OK`
