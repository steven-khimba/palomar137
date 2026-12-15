# Desk update — Erdős 137 (for the next agent)

_Updated 2026-12-15 (second update same day). Original question still open.
Working directory files below are in `/Users/stevenkearney/dev/lefttosolve-work`._

## TL;DR

- **Solved (Lean, unconditional):** the multiple-prime variant +
  finiteness of powerful blocks. `erdos137/Result137.lean` compiles;
  axioms only `propext`, `Classical.choice`, `Quot.sound`.
- **Conditional explicit bounds (written, not Lean):** weighted
  $m=O(k^{28.29})$ assuming OpenAI's "Simple prime factors" corollary;
  effectivised length bound, now $k<\exp(4\times10^{20})$ after the
  $B=3K+1$ change below (previously $k<\exp(E+2)$,
  $E=120\cdot2^{12704}$), assuming Johnston–Yang's explicit PNT
  bounds. Exhaustion at that bound is infeasible; no length
  $k\ge3$ is excluded in general.
- **$k=3$:** 4-full subcase ($N<2^{37}$ via OpenAI Lean `c4_lt`)
  **searched — no hits**. Remainder: prime of exponent 2 or 3 in
  $N^2-1$ for $N\ge2^{37}$; even-$N$ case needs EMW (manuscript only,
  not in Lean).
- **In progress (do not redo):** spacing-aware AM–GM sharpening of
  `H1Cell.den_bound` in `Height137.lean`. Helper lemmas are inserted
  and compile; the `commonDen` redefinition and propagation are not
  yet done. Exact remaining steps are listed under "In progress".

## File map (erdos137/)

| File | What it is | Status |
|---|---|---|
| `weighted-dec15.md` | Desk note under review: overlapping triples, degree 28.282, k=3 condition, quantitative s bound | Reviewed OK (conditional) |
| `review-weighted-dec15.md` | Line-by-line review; 3 expository gaps (ceil bound, monotonicity, N² 4-full step) | Done |
| `openai-dec15.md` | Earlier disjoint-triples note (degree 116.9, k=3 bound $2.536\times10^{39}$, parity shapes) | Superseded by weighted |
| `effectivize-dec15.md` + `effectivize-check.py` | Explicit threshold derivation; $k<\exp(E+2)$ | Done (pre-spacing constants) |
| `openai-repo-check.md` | Audit of `openai/math@main` (= pinned `d8a83e95`) for #137-usable material | Done |
| `search_k3.py` + `search_k3.log` + `k3-search.md` | $k=3$ 4-full subcase enumeration to $2^{37}$ | **Executed: no hits** |
| `DESK-UPDATE-137.md` | This file | — |
| `Height137.lean` | **Modified in place** (not the `package/` snapshot): den_bound sharpened, $r=\max(D,1)$, spacing helpers added | Compiles (see below) |
| `Result137.lean`, `Finite137.lean`, `Inclusive137.lean`, `Cut137.lean`, `Block137.lean`, `Window137.lean`, `Pnt137.lean` | Lean variant proof chain | Compile via `bash check.sh` in `erdos137/` |

Build: `cd erdos137 && bash check.sh Height137 Result137` (uses
`env.sh` → toolchain in `../abc-downstream/standalone`). Last verified:
both exit 0, standard axioms only.

## What is proved (Lean, unconditional)

1. **Multiple-prime variant** (`Result137.multiple_powerful_factors`
   = `Target137`): for each fixed count $c$, every sufficiently long
   block $(m,m+n]$ has $\ge c$ primes of exponent one, uniformly in $m$.
   Proof: OpenAI abc finite obstruction (`Cut137`, defect 1/8) →
   fixed-window estimate (`Window137`, `Block137`) + polynomial-height
   case (`Height137`, quantitative PNT from `Pnt137`).
2. **Finiteness** (`finite_powerful_blocks`): only finitely many
   (length, offset) with powerful product, length $\ge3$. Non-effective.
3. **Sharpened `den_bound`** (this session, in `Height137.lean`):
   row $i$ of `commonDen` bounded by $M^{r-i}$ (factors $j\le i$ are 1
   by monotonicity), so $K(r)=(r(r+1)/2)r$ replaces $(r+1)^2r$;
   `bad_small`/`high` take $r=\max(D,1)$ (was $D+3$). Build-verified.

## Conditional (written) bounds — assumptions explicit

- **Weighted bound** (`weighted-dec15.md`, reviewed): from OpenAI
  "Simple prime factors" corollary (`A:simple`, progression manuscript):
  $N^\chi<(2345/2)P(N-1)P(N)^\rho P(N+1)$, $\rho=2-\sqrt{5/2}$,
  $\chi=5/3-\sqrt{5/2}$. Overlapping all centres +
  $B\le(4k)^k$ (primorial $\prod_{p\le n}p\le4^n$) gives
  $m+2<[(2345/2)(20k)^{4-\sqrt{5/2}}]^{1/\chi}$, degree $28.281566\ldots$
  Not Lean-formalised; rests on the manuscript theorem.
- **Effectivised length bound** (`effectivize-dec15.md`): combining the
  above ($m+k\le k^{29}$ for $k\ge10^{102}$) with the Lean
  polynomial-height skeleton made explicit via Johnston–Yang
  ($|\theta(x)-x|\le9.40x(\log x)^{1.515}e^{-0.8274\sqrt{\log x}}$)
  gives $k<\exp(E+2)$, $E=120\cdot2^{12704}$. Infeasible to exhaust.

## k = 3 status

- Parity reduction (written): powerful product ⇒ if $N$ even, all three
  powerful (EMW territory); if $N$ odd, shapes
  $A,A+1,(A+2)/2$ resp. $A/2,A+1,A+2$ powerful ($A=N-1$).
- **4-full subcase searched** (`search_k3.py`): $N^2-1$ 4-full ⇒
  $N<2^{37}$ by OpenAI Lean `Cyclic.RationalBounds.c4_lt`
  (primitive sum $1+(N^2-1)=N^2$). Enumerated all 797,999 powerful
  numbers $\le2^{37}$ ($u^2v^3$, $v$ squarefree; cross-checked vs
  direct factorisation to $10^7$): **no shape hits**, no even-middle
  triples either.
- **Remainder:** $N^2-1$ not 4-full ⇒ some prime of exponent 2 or 3,
  $N\ge2^{37}$ (conditionally $N<2.536\times10^{39}$). Manuscript
  Corollary 7.3 would sharpen to exponent exactly 2 (odd, one
  neighbour) — **not in Lean** (see repo audit). Even-$N$ needs EMW
  manuscript theorem — also **not in Lean** (`lean/docs/385.md`:
  formalization covers Beal only).

## openai/math repo (HEAD = pinned d8a83e95) — see openai-repo-check.md

- Usable: `OAI.NumberTheory.Beal` — `PrimitiveSum`, factorization-form
  `Full`, `Full.pow/mono`, proved `RationalBounds.c4_lt` ($<2^{74}$),
  `c3_lt` ($<2^{112}$); ABC `finite_obstruction` interface unchanged.
- EMW verification C++ enumeration in the progression preprint's
  `verification/computations/` (replayable; powerful pairs/triples).
- Absent: any #137 material, any Lean EMW, Corollary 7.3, $2^{42}$ bound
  (cf. `erdos939/SharperRoute.md` audit).

## Spacing-aware AM–GM in H1Cell — DONE (build-verified), with a correction

All steps completed in `Height137.lean` and build-verified
(`bash check.sh Height137 Result137` exit 0, standard axioms):

- Helpers before `namespace H1Cell`: `classFactor`, `classFactor_nonneg`,
  `prod_le_pow_mean_aux` (AM–GM corollary), `sum_diff_le_aux`
  ($\sum_{i<r+1-d}(u_{i+d}-u_i)\le dM$), `class_prod_le` (per class),
  `classFactor_factor_le_one`, `classFactor_reindex` ($d\mapsto r+1-d$),
  `classFactor_le_one` (via $F^2\le1$).
- `commonDen` redefined per-class:
  $\prod_{d\in\mathrm{Ioc}\,0\,r}\prod_{i<r+1-d}(u_{i+d}-u_i)$;
  `den_pos` now takes `StrictMono u`; `den_dvd` via $d=j-i$.
- `den_bound` is now the real spacing bound
  $((\text{commonDen}):\mathbb R)^r\le\mathrm{classFactor}(r)^r
  M^{(r(r+1)/2)r}$.
- Factor $(\text{classFactor }r)^r$ propagated through `impossible`
  (upper + `hdb`), `cell_card` hi, `bad_card` hi, and `bad_small`
  (`hupper_cf` derived from the old `hupper` by $\mathrm{cf}^r\le1$).

**Correction to the earlier projection:** the spacing factor does
**not** lower the `bad_small` threshold. The hi (upper cell) condition
gains $\mathrm{cf}^r$, but the lo condition (`hlow`, via `herr`)
still needs $E<L$ at the current $B=2K+1$ — lowering the filter to
$\mathrm{cf}^rE+1$ breaks `hlow` (attempted, reverted; `bad_small`
keeps threshold $E+1$). Numerics in `effectivize-check.py` part E:
$\log\mathrm{cf}(29)=-372.39$, $\log_{10}(\mathrm{cf}^rE)\approx-864$
(not binding).

**Threshold lever, now implemented:** $B$ in `bad_small`/`high`
raised from $2K+1$ to $3K+1$ (`def B (r) := 3*K r+1`), with a new
filter component $E<(\log n)^{K+1}$ (via `tendsto_pow_atTop`) feeding
`herr` ($E\cdot L^{2K}<L^{K+1}L^{2K}=L^{3K+1}=L^B$); the old $E+1$
filter component removed. Build-verified (`Height137`/`Result137`
exit 0). New component thresholds at $D=29$ (`effectivize-check.py`
parts B–C): hbig $\log n\ge329310$, hshort $\ge1.84\times10^7$,
high $\ge496372$, $E<L^{K+1}$ for $\log n\ge2.01$, supply
($B=37846$, crude Johnston–Yang sufficient) $\log n\ge3.29\times10^{20}$,
cubic $\log n\gtrsim8\times10^8$. Overall conditional bound:
$k<\exp(4\times10^{20})$ — still infeasible to exhaust.

## Parallel open branch: k = 3 remainder

- **Done:** `K3Reduction137.lean` formalizes the trichotomy
  (powerful triple ⟹ exponent-2-or-3 prime in $N^2-1$, or $N<2^{37}$)
  conditional on a copied `RationalBounds` hypothesis (`c4_lt` field);
  build-verified, standard axioms only. Discharge of `RationalBounds`
  still rests on upstream spectral proof (not imported).
- **Done:** `k3_remainder_structure` in `K3Reduction137.lean`
  (build-verified): the exponent-2-or-3 prime is odd and in exactly
  one neighbour with the same exponent, except $p=2$, exponent 3,
  $N$ odd. Remainder is now that disjunction at $N\ge2^{37}$.
- **Extended search done:** `search_k3_ext.py` — no shapes for odd
  powerful $N<10^{13}$ (unconditional, 6.84M powerful numbers).
- **Pair bound for remainder (conditional):** shapes + weighted
  corollary at centre $N$ give $Ns^3<2^{132.16}$ ($s$ = cube part of
  $N$). Adapting OpenAI's EMW lattice enumeration to this bound is
  blocked by: `__int128` overflow ($2^{132}>2^{127}$), bound
  orientation (upper vs lower pair element), and completeness
  re-derivation. See `k3-search.md` for details. Discharging
  `RationalBounds` from upstream needs the full Beal build
  (655 files, spectral machinery) — not attempted here.

## Warnings for agents

- `Height137.lean` in `erdos137/` is **ahead** of `erdos137/package/`
  and `palomar137/` snapshots — edit the former, ignore the latter.
- `effectivize-dec15.md` headline constants predate the $B=3K+1$
  change; use `effectivize-check.py` parts B–E (current) and the
  $k<\exp(4\times10^{20})$ bound above. Do not quote
  $\mathrm{cf}^rE$ as a threshold (lo binds, see above).
- Everything conditional on OpenAI manuscripts is labelled as such in
  the notes; do not quote $k<\exp(E+2)$ as unconditional.
