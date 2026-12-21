# Bridges from exported SX defs to the old defs

A bridge of an exported def `g` to an old def `o` is `to_Y (g X) = o (to_X X)` (or `<->` when `o` is a wff) for
typed `X`, where `to_T` decodes an SX value into the old encoding. Gate: `elab/corpus/check.sh --test SX-bridge
SX-bridge-nat SX-bridge-nat-inj` (the Nat library `decode/nat/`: `SX-bridge-nat` headline `decode/nat/demo`, `SX-bridge-nat-inj`
headline `decode/nat/inj`, over the compiler's `export/base` and `export/bk/emit`); the generated `decode/nat/case.mm0` and
`decode/nat/lcase.mm0` against their items: `elab/tests/sx-bridge/mm0.scm`, run by `elab/tests/sx-export.sh`.
Check 1 unit: `nix build .#ya-prove -o .local/prove`, then
`.local/prove/bin/ya-prove bootstrap/sx-compiler/decode/bridge.scm bootstrap/sx-compiler/decode/bridge.mm0` (new files must be in the Git index).

| Unit of `decode/` | Contents |
| --- | --- |
| `ap` | class functions as graphs: `sxb_fn y E`, `sxb_fn2 y b E`, application `sxb_ap F X`, `sxb_apFn`, `sxb_apFn2` |
| `spine` | recursion along 1 argument: `sxb_sp R C S0 N X` with `sxb_spZ`, `sxb_spS`, `sxb_spSet`, `sxb_spEx` |
| `list` | list types `sxbr_lt Nl Cs T` (`sxb_isList`), the list decoder `sxb_lst Nl E K N` with `sxb_lstNil`, `sxb_lstCons` |
| `nth` | `bk_nth` on `ir_pair` chains: `sxb_nthZ`, `sxb_nthS`, `sxb_nthNil`, `sxb_nthEq` |
| `bridge` | the decoders below, the 4 generic bridge theorems and their demos |
| `bytes` | `(List Nat)` to byte strings `sxb_bytes`, `bytes_cat` laws, lookup, injectivity, append, the `sxb-bridge` tactic |

## Decoders

- Nat: `natv` (B), equations `natv_Z`, `natv_B0`, `natv_B1`; a literal: Lisp `(sxb-lit n)` is its SX value,
  `(sxb-isnat n)` proves `sx_isNat`, `(sxb-natv n)` proves `natv LIT = NUMERAL` in any context. As a graph `sxb_natE`
- List to cons chain: `sxb_irl Ed X` (`ir_pair`, ends in `cz`), `Ed` the element graph, e.g.
  `sxb_fn x (natv x)`; `sxb_irlNil`, `sxb_irlCons` (premise `hE`: `a ec. T -> ws_isSet (sxb_ap Ed a)`).
  `sxb_natl` = `sxb_irl sxb_natE`, `sxb_natlCons`. Other chains: `sxb_lst Nl E K N` with your own `K`
- List to index-defined sequence: `sxb_ix (sxb_irl Ed X)` = `relationClass i b (bk_nth .. i b)`
- `(List Nat)` to byte string (`seq_cons` chain ending in `bytes_empty`): `sxb_bytes X` (`bytes`), `sxb_bytesNCons`,
  `sxb_bytesSeq`; `sxb_bytesIx` relates it to `sxb_ix (sxb_natl X)`. Lisp `(sxb-bridge ELEMS T)` proves
  `G -> sxb_bytes L = T` for an old `bytes_cat` tree `T` and SX Cons chain `L` of elements `(G -> sx_isNat e . G -> natv e = X)`
- Enum to tags (IR unary tags `ir_s`, WASM tags): chain `sxb_case S A B X` per constructor; `sxb_caseT`,
  `sxb_caseF` with `sym_S_ne_T` (and `sxn_necom`)
- Bool: the export writes `if C A B` as `ws_if (C = sx_True) A B`, the wff decoder is `C = sx_True`; `sxb_iteIf`
  turns `ws_if` into the old `wr_ite`
- Option: `sxb_opt E N X`, `sxb_optSome`, `sxb_optNone` (`N` the old none value)
- A new recursive decoder: `sxb_sp R C S0 N` (`R` the argument of the recursive call, `C` the combination, both
  graphs); prove its `hT`/`hs` like `sxbr_lT`/`sxbr_lS` in `decode/list.scm`

## The 4 generic theorems, by the shape of the old def

- (a) `relationClass i b (P i b)` over indices: `!! wrCode_relCong i b`, with `i b` the old def's own binder names
  (`i t` for `bk_T0`), reduces it to `bk_nth L i b <-> P`; compute the lookup by `sxb_slot`/`sxb_slotLast`. Demo
  `sxc_bk_T0` in `bridge/layout.scm`
- (b) a relation `(Q = k0 /\ E = A0) \/ (Q = u1 /\ ..) \/ ..`: unfold, once per slot,
  `sxb_slot: ir_isSet A -> ir_isSet R -> (bk_nth (ir_pair A R) J Y <-> (J = mz /\ Y = A) \/ E. k (finiteNat k /\
  (J = ms k /\ bk_nth R k Y)))`, the last slot by `sxb_slotLast`. Numerals: Lisp `(sxb-num n)` is the text of
  numeral n (`u1`, `u2`, `u4` .. unfold to it), `(sxb-ms n)` proves `NUM n = ms NUM (n - 1)`, `(sxb-unary n)`
  proves `NUM n = ms (.. mz)` (`sxb_num15`); `sxb_u1`, `sxb_u2`. Demo `sxb_p4cSlots`, and `sxb_p4c` from the
  exported 3-element list
- (c) `pThe (pAb n P)`: `sxb_theI` with the congruences `hs`, `hA` and uniqueness `hu` under a context `G`; with
  no witness `pThe0` gives `mz`, so the SX side must return the old junk value there. Demo `sxb_bkLo`
- (d) `bk_sum F N` (`foldVal`): `sxb_sum`, a unary snoc recursion over ZF Nat (`A 0 = 0`, `A (y+1) = A y + x_at F y`),
  `x_at` of a graph by its `..At` lemma (e.g. `bkL_szAt`). Demo `sxb_bkNs` takes that recursion as premises: the real
  SX sums are cons-step list recursions over binary Nat (`c-p4c-ns`), whose form is not here yet

## Writing the bridge of 1 def

1. Find `g` (exported, e.g. `sxb_cT0`) and `o` (e.g. `bk_T0` in `backend/amd64/block/defs.scm`)
2. Pick the decoders of the arguments and the result; state
   `theorem g_br (X..): $ typing of X -> DECODE (g X..) = o (DECODE X)..$`
3. Unfold `g`: a non-recursive def unfolds by itself; a recursive one is `def f (X) = rec_app f_G X` (track C,
   `bootstrap/sx/rec`), several arguments packed as `ws_pr X1 (ws_pr X2 ..)`, unfolded by
   `f_eq: ws_isSet X -> ws_isSet (f_step f_G X) -> f X = f_step f_G X` (the body, calls written `f t`), or
   `f_eqst` without the body's sethood; callee bridges are proved by induction on the typed argument
4. Rewrite with the decoder equations (`..Nil`, `..Cons`, `natv_..`, `sxb_caseT`) and the bridges of the
   callees, then close with the generic theorem of `o`'s shape
5. Add the theorem to the unit's `.mm0` in the same order as in the `.scm`; run `ya-prove`

Worked example, (a) on `bk_T0 = relationClass i t (i = mz /\ t = x_movRax)`, SX `(Cons (c-x-movRax) Nil)`, in
`bridge/layout.scm` (`one` with `n` = #xB8):

```scheme
(lets ((nv (sxb-natv n)) # natv n = its numeral
		(d `(mEqTrd (La1i (ax_mp sx_isList_Nil (ax_mp ,(sxb-isnat n) sxb_natlCons)))
			(sylc ir_pairEq ,nv (La1i sxb_natlNil)))) # decoded list = ir_pair numeral cz
		(sa `(sylc sxb_setEq ,nv (La1i (ax_mp (ax_mp ,(sxb-isnat n) natvNat) ws_natSet)))))
	`(ax_mp sx_isNat_Z @ !! wrCode_relCong i t @ # (a): equal relations by equal lookups
		bitrd (Lsyl sxb_nthEq ,d) (Lsyl sxb_slotLast ,sa))) # lookup in a 1-element chain
```

The bridges of the generated SX compiler (`export/`, E's export) are under `bridge/`, 1 unit per old source file; a Nat
constant is `natv c_K = K`, by `sxb-natv` or, for `nat_dbl`, by `sxc_natDbl` (`bridge/x86.scm`). Byte-string bridges
of `backend/amd64/block/defs` are in `bridge/bytes`, not `bridge/bk`, to keep them out of `SX-wave1`'s closure.

Pitfalls: ya-elab checks disjoint variables syntactically, so `eex x`/`iald x` fail while `x` occurs in the context,
even bound (take a fresh name through `opsUse`, eliminate before adding the hypothesis, as `ex2` in `decode/spine.scm`);
bound variables of a lemma go first after `!!`; an unnamed def dummy needs `(with-dummies (y) ..)`; a bound
variable named only in a hypothesis is still listed in the binders; do not name a Lisp variable `cons`.

The demos `sxb_bkLo`, `sxb_bkNs` and `sxb_p4c` take the bridges of recursive callees (`nat-sub`, list sums) as
premises, written before track C gave them `f_eq`. A def that is not exported at all gets a shape theorem `sxc_..S`:
its body's SX form decodes to the old def, the callees' bridges as premises (`sxc_wr_le64S`, `sxc_bk_le32S`).

## Nat arithmetic (`decode/nat/`)

E's `export/` exports the compiler's functions; `decode/nat/arith`
and `decode/nat/shift` give each
its value under `natv` (names and statements in `decode/nat/*.mm0`). A def built from them bridges by rewriting with these,
as `decode/nat/demo` does for `c_bk_lo`:

1. Rewrite `natv` of each call: `sxa_addV`, `sxa_mulV`, `sxa_subV` (with `~ paLT`), `sxa_shlV`; a test
   `nat_lt X Y = sx_True` becomes `paLT` by `sxa_ltV`, then `ws_ifT`/`ws_ifF` against `wr_iteT`/`wr_iteF`
2. Literals: `sxb-natv N` (Lisp) proves `natv` of the SX numeral equal to the `Tb0`/`Tb1` numeral, which unfolds to
   `u8`, `u100` ..; `sxb-isnat N` proves its `sx_isNat`
3. Shifts and masks are relations: `sxa_shrV` gives `word_div`, `sxa_modV` and `sxa_lo8V` give `paRem`; close an old
   `pThe` with `sxb_theI` and uniqueness (`word_remUnique`)
4. A new function by binary recursion: prove its cases with `sxn-case` (in `decode/nat/eqs.scm`, listed in `sxn-cases`),
   then induct with `ind1` (1 Nat) or `sxa_ind2`/`sxa_indAll` (2 Nats) as `sxa_addV`/`sxa_shrV` do

## List sums and list facts (`decode/nat/lcase`, `decode/nat/lsum`, `decode/nat/p4c`)

An SX sum over a list, `S Nil = Z`, `S (Cons H L) = nat_add (V H) (S L)`, against an old `bk_sum F N`:

1. Add its 2 case equations to `sxl-cases` in `decode/nat/eqs.scm` (copy `sxa_ssumN`/`sxa_ssumC`); regenerate with
   `elab/tests/sx-bridge/mm0.scm --write`
2. In `decode/nat/p4c.scm`, copy the 8 forms of 1 instance (`ls-parts` and its `def`/`theorem` lines) with the new names, and
   their statements into `decode/nat/p4c.mm0`; `..Take` then gives `natv (S (list_take L N)) = bk_sum F (natv N)` for lists of
   `{w | sx_sized w /\ sx_isNat (V w)}`, given `x_at F (natv k) = natv (V (list_nth_or L k sx_Z))` below the length
3. Turn that premise into the old def's terms with `sxa_xatG` (an index graph `relationClass t s (s = E t)` at a Nat),
   as `hf-conv` does for `sxa_p4cNs` and `sxa_bkEnSpine`

A sum that recurses on its 2nd argument, `G l Z = Z`, `G (cons H l) K = nat_add (V H) (G l (nat_pred K))`, takes
`ls-parts-g` with a record of `G`'s builders instead (`GB` in `decode/nat/p4c.scm` for `c_p4c_bs_blocks`). The list type is a
kind: `KL` (`sx_Cons`, `decode/nat/lsum`) or `KI` (IrLists `sx_pair`, `decode/nat/irl`: `sxa_irlAll`, `sxa_irlSized`,
`sxa_irlLenTy`, `sxa_irlNthTy`).

Other list facts by induction: `sxa_listAll` (a list for every Nat), `sxa_incInd` (a Nat by its predecessor),
`sxa_allNat` (instantiate `A. k (sx_isNat k -> ..)` at a class); in Lisp `lst-all` builds the induction from its 2
cases. A bound variable that a context mentions cannot be generalized (`iald`) or substituted: hide the predicate in a
local def (`sxa_qN`, `sxa_iq`) or use a fresh variable.
