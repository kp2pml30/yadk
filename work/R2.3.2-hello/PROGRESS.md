# R2.3.2-Hello Progress

Done; report `.local/roadmap/reports/R2.3.2-hello.md`. Replay: `bash .local/work/R2.3.2-hello/check.sh` from root (prints OK)

Public interfaces frozen for consumers: `source/trace.mm0` defines chronological event cons, silent lifting/erasure, returning write and terminal rules; `source/images.mm0` and `source/imageLiterals.mm0` name concrete request vectors and world construction. The returning host chooses result and delivery at each call; this choice does not determine the exit bit

Frozen additive surfaces: `source/{fixtureTraces,fixtures,rawFixtures,lets,span,readSpan,sparse,output,order,hello,block,blockHello,fullReturn,runStdout,closure}.mm0`. `closure.mm0` is the configuration-level headline: all-run inversion (`block_helloInv`, `block_twoInv`), full-count stdout (`block_helloStdout`, `block_twoStdout`), memory-level progress (`block_helloMem`, `block_twoMem`), jump typing for any entry class, `ySafe` over `block_entries pc`, and progress from every entry whose world holds the bytes under every host response (`block_helloStart`, `block_twoStart`)

`stage.py --verify` checks the 239-file snapshot including one copy of the basis; `binding.py` cross-checks both text fixtures against the terms (Python, not R2.5.1 validation). `replay.py` runs 14 stock-C statement controls. `build/checkpoint/` is an old partial aggregate used only to test the replay gate. No `yProgress`, `tyValidated` or 16-bit load is used
