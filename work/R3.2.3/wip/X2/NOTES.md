# X2 notes (x/image)

## Done
- `x/image.mm1`: `xc_wr8/7`, `xc_image8/7` are theorems (0 axioms) from `xs_wr8/7`, `xs_image8/7` of `x/xsImg.mm1`
- Generated: `python3 -I wip/X2/tools/gen.py x/xsGen.mm1` (closed `bk_src`, moved from X1; exit/br frame check added)
  and `XS_SLOTS=1 XS_DATA=1 XS_CHAIN=1 python3 -I wip/X2/tools/genimg.py x/xsImg.mm1` (layout sums, 162 encoding
  lemmas `xs_C_*`, 1274 slot lemmas `xs_S<k>` generic in the budget bits `BT`, 208 data cells `xs_V*`, prefix folds
  `xs_K<n>`/`xs_DP*`, octet sequences `xs_KS*`/`xs_DS*`, final `xs_code/xs_size/xs_wr/xs_image` for 8 and 7)
- Hand libraries: `x/xsImgLib.mm1` (class-level slot counts `xs_sz*`, numeral evaluator `xg-ev` with `wr_lo/wr_hi/bk_hi/bk_lo`,
  encoding shapes `xs_eAbsI/xs_eMovII/xs_le64I/xs_e3I`), `x/xsIns.mm1` (agent X2b: `bk_ins`/`bk_mcode`/data-cell intros),
  `x/xiImg.mm1` (agent X2a: prefix folds `xg_pre/xg_dpre`, `xg_code`, pads, patched header `xg_patch`, writer entry, `xg-seq`)
- Env switches of genimg: `XS_MAXK=n` emits only slots below n (fast iteration)

## Timing
- `x/xsImg` ~5 min on one CPU, `x/main` similar (dominated by xsImg)

## Pitfalls
- python dict literals with f-strings evaluate eagerly: use lambdas when each branch registers a lemma
- the elaborator unfolds definitions on both sides (`xc_q<d>`, `bk_eLd`, `u2`, ...), so literal trees need no reshaping
