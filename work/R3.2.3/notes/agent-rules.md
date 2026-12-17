# Rules For R3.2.3 Agents

Repo `/home/kp2pml30/work/personal/ya/yadk`, task dir `.local/work/R3.2.3` (below: `$W`). Read `$W/PROGRESS.md`
("Design", "Frozen interface") and the definitions `$W/a64/model.mm1`, `$W/bk/defs.mm1`, `$W/bk/inv.mm1` first.

1. **Where you write.** Only `$W/wip/<X>/` (your working copy, `<X>` is your agent name) and the scratchpad
   `/tmp/claude-1000/-home-kp2pml30-work-personal-ya-yadk/b6d2561c-b7ae-41f3-89bf-e29b2e16e168/scratchpad/r323/<X>/`.
   Never edit shared files (`$W/a64`, `$W/bk`, `$W/x`, `$W/gen`, other `wip/*`), other tasks' dirs, bare `/tmp`,
   `$HOME`, `.claude`. No git state changes, no commits, no sudo. Never do anything that needs a permission prompt; if
   something would, skip it and report it.
2. **Editing `.mm1`.** Only with the Edit / Write tools. Never `sed`, `perl`, heredocs or Python string replacement
   on `.mm1` files. `cp` of whole files to set up your copy is fine. A generator script that writes a whole `.mm1`
   from scratch is allowed only where your brief says so, and must be reproducible (the final `check.sh` reruns it
   and compares with `cmp`).
3. **Compiling.** `cd $W && OVERLAY=wip/<X> TMO=600 ./mc.sh bk/<module>` copies the staged tree, lays your copy over
   the shared files and runs strict `mm0-rs compile -W` pinned to one CPU (`taskset -c 0`; mm0-rs races otherwise),
   under `timeout`, failing on any panic; log in `$W/logs/last.<X>.<module>.log`. Three agents share 16 GB: keep a
   compile below about 5 GB (measure with `/run/current-system/sw/bin/time -f "%e s %M KiB"` if in doubt).
   Long logs go to files (`tee`), never only to a terminal tail.
4. **Statements.** Your frozen exports must be proved verbatim (same name, binders and text) as `pub theorem`.
   If one is false, stop on it, write the counterexample to `wip/<X>/notes/false.txt` and report it; never weaken it.
   Internal lemmas are plain `theorem`s named with your prefix (`bk<X>_...`) so files never clash. No new `axiom`,
   `term`, `sort`, no `sorry`. You may import the shared stub modules of other agents (`bk/table.mm1`,
   `bk/image.mm1`, `bk/exec.mm1`, `bk/flow.mm1`, `bk/main.mm1`) and use their frozen statements: they are being
   proved in parallel.
5. **Resume notes.** Keep `wip/<X>/NOTES.md` current: what is proved, what remains, the plan. Usage may run out at
   any time and a successor must resume from it.
6. **Final message.** Exports proved (0 axioms left in your files, compile time / peak memory), anything false or
   suspicious, files to integrate. Do not write report `.md` files beyond `NOTES.md`.

Style: R3.2.2 (`.local/work/R3.2.2/a64`, `bk`, `sum`) is the model to copy from; its tactics (`with-dummies`, `!!`, Lisp
`do` blocks) work here. Comments: one line, `--|` before a definition or exported theorem only when useful.
