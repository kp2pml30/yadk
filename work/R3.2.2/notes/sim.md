# R3.2.2 simulation design (for phase agents)

Read W/bk/defs.mm1 (compiler) and W/bk/inv.mm1 (invariant) first. W = .local/work/R3.2.2.

## Layout

- Block list `L`; node `m` of block `j` is `bk_node L j m` (the `m`-th continuation of the body); `bk_n L j` is the
  terminator position. Node `m` uses `bk_size L j m` consecutive slots `bk_idx L j m q = bs(j) + no(j,m) + q`.
- Slot `k` is a 10-octet class `x_at (bk_E L) k`; `bk_EAt` gives it from `bk_ins L j m q E`. Its octets are at
  `bk_addr k + 0 .. 9` (`bk_imageAt`, needs `bytes_seq E bk_ten`, from the `bk_e*Seq` lemmas); octet values from
  `bk_e*At`, `bk_e3Pad`, `bk_e2Pad`, `bk_eNopAt`; GPR fields from `bk_hiLo`.
- Instruction steps: `a64_*Next` / `a64_*Live` in W/a64/sem.mm1 (every step from a configuration at those octets is
  exactly the described one / one exists). `a64_atShift` moves between `a64_at M (P+K) mz` and `a64_at M P K`.
- Slot codes (from `bk_ins`), D = slot `K + m` (K params), regOf x = register of index x:
  - const1/const64 l: q0 `movI reg(D), l`
  - add/sub (args x y): q0 `mov rcx, regOf x`; q1 `add/sub rcx, regOf y`; q2 `mov reg(D), rcx`
  - eq: q0 `mov rcx, regOf x`; q1 `sub rcx, regOf y`; q2 `movI reg(D), 1`; q3 `jrcxz +18` (to the next node);
    q4 `movI reg(D), 0`
  - addr: q0 `nop` slot (10 NOPs)
  - exit x: q0 `mov rdi, regOf x`; q1 `movI rax, 60`; q2 `syscall`
  - jump x A (k = bk_len A args) at phase offset O: q = O + t (t < k): `mov reg(D + t), regOf A_t`;
    q = O + k + t: `mov reg(t), reg(D + t)`; q = O + 2k: `movI rcx, bk_addr (bk_bs L target)`; q = O + 2k + 1: `jmp rcx`
  - br x B C (B, C jumps): q0 `mov rcx, regOf x`; q1 `jrcxz (20 k1 + 28)` to the else jump; then-jump at O = 2,
    else-jump at O = 2 + bk_jsz a1
  Ops fall through to the next node; a node's last slot is followed by the next node's first slot.
- Slot `s` is GPR `bk_reg s = 5 + s`; index `i` at node `m` sits in slot `s` with `s + i + 1 = K + m` (`bk_regOfSlot`).

## Invariant (`bk_inv`)

A configuration `<p, <r, tr>>` (remaining trace always the initial `tr`) with `x_state` and one of:
1. `p = x_entry` (before the writer's `mov rax, 0`);
2. `p = bk_addr k` and `bk_ph L c0 k r`: slot `k` is phase `(j, m, q)` and `r` satisfies that phase's predicate
   (`bk_phOp`, `bk_phExit`, `bk_phJmp` (offset O, term T), `bk_phBr`);
3. inside the NOP padding of slot `k` at offset `j` (all octets from `j` to 9 are NOPs) and `r` already satisfies the
   phase of slot `k + 1`.
So after a 3-octet instruction at slot `k` the next configuration is case 3 at offset 3 with the phase of `k + 1`;
after a `movI` (10 octets) it is case 2 at `k + 1`; `bk_addrSucc` gives `bk_addr (k+1) = bk_addr k + 10`. At the
last slot of an operation node the next phase is the next node's first phase: use `bk_advance` (it builds the
phase from the pushed result) or `bk_enter`; at a jump's `jmp rcx` use `bk_enterBlock`.

Source side (`bk_srcAt`): the block's configuration `c` reached from `c0`, its start state `s0`, and the current
state `s` on term T with environment `g`, with every outcome of `s` an outcome of `s0`. Source steps come from
W/bk/src.mm1 (`bk_srcConst64` ... `bk_srcJmp`, all `ir_out` equivalences); `bk_srcAdv` repackages `bk_srcAt`.
At a jump: `bk_srcJmp` gives the outcome `yJmp o v q`; `bk_runIff` (with `ir_valid`, distinct code values in
`bk_src`) turns `ir_out s0 o` into `yRun (bk_mach L) c o`; `bk_reachJump` extends the reachability; R2.3.2b
`ir_jumpTyped` types the new entry `q`; `bk_argvLast` gives its world.

`bk_next L c0 tr t`: (a) every successor satisfies `bk_inv`; (b) a successor exists or `t` is an `x_exitStep`;
(c) any `x_exitStep` at `t` has a source `exit` with the same status (`bk_exits`). For (c) away from the `exit`
syscall use `a64_notExit` (first octet is not 0F).
