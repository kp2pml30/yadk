# Agent S4 notes (R3.2.3)

Compile: `wip/S4/tools/c.sh bk/image` (filtered log in `wip/S4/tools/err.txt`); paren balance per theorem:
`python3 -I wip/S4/tools/bal.py NAME1,NAME2 wip/S4/bk/FILE.mm1`; dependency closure of lemmas inside one file:
`python3 -I wip/S4/tools/deps.py FILE NAME...`; statements: `python3 -I wip/S3/tools/stmt.py wip/S3/notes/image.stub.txt wip/S4/bk/image.mm1`.

- Done, integrated: `bk/dcell.mm1` (imports table, bkScong; image imports it) holds the data-cell lemmas moved out of
  flow (`bkS_fdvFr/fdvTb/fdvAt/fencSet/fcellInj/fcellLt/jCan/jBlk/jBlkEq/fsig0VT/fvalTyCong` and helpers); flow 13/13
  with unchanged statements. `bk_imageCell` proved (image 5/6, open `bk_slotAt`).
- Reusable for `bk_slotAt` (dcell): `bkS_sumLe` (prefix sums monotone, `interpIndD` with a local-def predicate
  `bkS_leP`, cong/base/step lemmas), `bkS_bsLe` (`bk_bs L r <= bk_total L`), `bkS_addrLe`, `bkS_addrW` (an address
  `bk_addr K` with `K <= total` is `< 2^31`), `bkS_ca0Lt`, `bkS_31w`, `bkS_codeR` (a code value is `bk_bv` of a block),
  `bkS_encW` (encoded values of value types are words). Image: `bkI_codeAt` (octets of `bk_code` as an iff),
  `bkI_cellByte` (image octet via `wr_data` + `wrW_fetchAt` on the patched image: the template for slot octets).
- PITFALL (MM0 disjointness): an `eex`/`eximd` over `x` fails if the context or goal contains `x` even bound
  (`E. x ...` from an unfolded hypothesis). Do not `exp` a disjunction holding an `E.` into the context before
  eliminating it (use `syl5 anr (eord ...)` / curried `eord (sElim ...)`); eliminate with names that occur nowhere else,
  and re-introduce a statement binder with `!! put r (... jBlkP-style congruence ...)` instead of `iex`.
- PITFALL: a theorem's `{x}` binder can only be instantiated by a bound variable; declare set params `{c: set}` when
  they are passed to such binders (`bkS_fcellInj`, `bkI_codeAt`).

## Plan for `bk_slotAt` (statement frozen; T2's stepK uses it)

1. DONE (integrated): `bkS_sumSplit` and `bkS_idxCases {j m t q} (G P) (L K) (nK) (lt) (h: G /\ (K = bk_idx .. /\
   bounds) -> P): G -> P` (cases form, so no binder renaming at the call site). Original plan:
   `bkS_sumSplit (F N K) {i j a}: pNat K -> pNat N -> A. i (word_below N i -> pNat (x_at F i)) -> paLT K (bk_sum F N)
   -> E. j E. a ((word_below N j /\ word_below (x_at F j) a) /\ K = pAdd (bk_sum F j) a)`, by `interpIndD` on `N`
   like `bkS_sumLe`: step `K < sum y + F y`: if `K < sum y` use the hypothesis (lift `j < y` to `j < ms y`), else
   `bkM_nlt` gives `word_le (sum y) K`, i.e. `K = sum y + a`, and `a < F y` by contradiction (`F y <= a` makes
   `sum y + F y <= K`). Apply to `bk_bszG L` (N = nb, `bkL_bszAt`, `bkL_bszH`), `bk_gszG L j` (N = `ms (bk_n L j)`,
   `bkL_gszAt`, `bkL_gszH`), `bk_szG L j m` (N = `bk_gl L j m`, `bkL_szAt`, `bkL_szH`): `K = bk_idx L j m t q` with
   the four `word_below` facts of `bk_E`.
2. PARTLY DONE (integrated, image.mm1): `bkI_padSeq`, `bkI_e2Seq/e3Seq/e4Seq` (hypotheses: each octet `pNat /\ <
   word_mod8`), `bkI_absSeq (O G A)` (octets `O`, `8 G + 4`; `pNat A`), `bkI_movISeq (G X)` (the REX and opcode octets
   as bytes, `x_word X`), via the Lisp generator `iSeq`/`iSeqPf` (leaves `(one)`, `(seq w)`, `(pad n)`). Left for step 2:
   a lemma per `bk_ins` disjunct discharging those octet facts (REX/ModRM of `x_rax/x_rcx/x_rdx/x_rdi` are constants:
   `bkM-lt`; `bk_eLd/eSt` need `pNat` of the address: `bkK_caLt`/`bk_caNat`; immediates: `l` from `word_below`, code
   values `bkS_codeR`+`bkS_jBlkEq`+`bkS_addrW`+`bkS_31w`, handles `bk_ta` below `bk_ca L ncells`, branch targets
   `bk_addr (bk_idx ..)` via `bk_idxLt`+`bkS_addrW`), then the existence `E. e (bk_ins L D j m t q e /\ bytes_seq e
   bk_ten)` by `bk_kind` cases and phase `q < bk_size`. Original plan: Encoding at every position: `E. e (bk_ins L D j m t q e /\ bytes_seq e bk_ten)` by `bk_kind` cases and phases below
   `bk_size*` (table.mm1); `bytes_seq` of `bk_e2/e3/e4/eMovI/eAbs` via encM trees (`bkMe-fin/bkMe-bel`,
   `bytes_catSeq`); immediates `< 2^64` (code values: `bkS_codeR` + `bkS_jBlkEq` + `bkS_addrW`; handles:
   `bk_ta` below `bk_ca L ncells`; disp32 `< 2^31` from `bk_ok`, `bkK_caLt`-style).
3. `x_at (bk_E L D) K = e` by `bk_EAt`.
4. Octets: like `bkI_cellByte` with the first disjunct of `bkI_codeAt` (`10 K + J`), `wr_data` at
   `wr_rip T0 u1 + (10 K + J)`, `wrW_fetchAt` on `bk_image`, then `bkI_mByte`-style transfer to any memory with
   `bk_mem` (offset below the data start, `bkI_caOff`).
