# Checking openai/math (HEAD = d8a83e95, the pinned commit) for #137

Checked 2026-12-15 against `openai/math@main` (HEAD is exactly
`d8a83e95f2784780115951f4e26343f0de305676`, the commit the desk notes cite).
Sparse checkout of `lean/OAI/NumberTheory` + `lean/docs` + `preprints`.

## Not there

- No Erdős 137 files or statements anywhere in the tree (no `137` paths;
  no `Full 2` / powerful-triple theorems in `lean/OAI/NumberTheory`).
- **No Lean EMW theorem.** `lean/docs/385.md` ("Beal's conjecture and
  powerful progressions") states the formalization covers Beal's
  conjecture only: *"the formalization does not cover the main results of
  the other three papers"* (including the progression/EMW manuscript).
  So the even-middle $k=3$ exclusion (all three powerful) cannot be
  imported from Lean; it remains a manuscript assumption.
- **No Corollary 7.3 / order-three witness and no $2^{42}$ bound in Lean**
  (confirming `erdos939/SharperRoute.md`): no constants
  `.12199/.05112/.10729/.10009/.02210/.00910/.0945` in the Lean tree.

## There, and usable

1. **ABC finite obstruction, unchanged interface at HEAD**
   (`lean/OAI/NumberTheory/ABC/FiniteObstruction.lean:16`,
   `public theorem finite_obstruction : FiniteObstruction`) — the same
   interface `Cut137.lean` already imports from the pinned commit.

2. **Beal machinery at HEAD (proved):**
   - `OAI.NumberTheory.Beal.conjecture` (`lean/OAI/NumberTheory/Beal/Main.lean:31`):
     Beal's conjecture, via `global_of_spectral @Spectral.inequality`.
   - `OAI.NumberTheory.Beal.PrimitiveSum` and factorization-form
     `Full k n := ∀ p, p.Prime → p ∣ n → k ≤ n.factorization p`
     (`lean/OAI/NumberTheory/Beal/PrimitiveSum.lean:25`), with
     `Full.mono` and `Full.pow : Full k (a^k)` for every $k$.
   - `OAI.NumberTheory.Beal.Cyclic.RationalBounds.c4_lt` (field of the
     proved structure `rationalBounds`, `Cyclic/Rational.lean:179`):
     a primitive sum of three 4-full integers has
     $\max(T,U,V)<2^{74}$. Also `c3_lt` ($<2^{112}$) and `c6`.

3. **EMW verification computations** in
   `preprints/The-Erdos-Mollin-Walsh-.../verification/computations/`
   (C++ lattice enumeration `verify/check.cpp`, `step2/step2.cpp`, plus
   `replay.sh`): these replay the manuscript's powerful-triple exclusion
   for steps 1 and 2. Not directly about product-powerful blocks, but the
   enumeration pattern/code is the nearest reusable tool for powerful
   pairs (relevant to the $k=3$ odd-middle shapes).

## Concrete application to #137, $k=3$ (new from `c4_lt`)

For a powerful product $(N-1)N(N+1)$ with $N\ge2$, $N$ and $N^2-1$ are
separately powerful (coprime factors). Apply `c4_lt` to the primitive
sum $1+(N^2-1)=N^2$:

- $\mathrm{Full}\,4\,1$ is vacuous; $\mathrm{Full}\,4\,(N^2)$ by `Full.pow`;
- hence **if $N^2-1$ is 4-full, then $N^2<2^{74}$, i.e. $N<2^{37}\approx1.4\times10^{11}$.**

So the $k=3$ case splits (in Lean-usable form) into:

- **4-full subcase:** $N<2^{37}$ — the parity shapes
  ($A,A+1,(A+2)/2$ resp. $A/2,A+1,A+2$ powerful) become a finite search
  over powerful numbers $\le2^{37}$ ($\approx2.17\sqrt{2^{37}}\approx8\times10^5$
  values) — computationally feasible as a written enumeration, though
  not yet done or Lean-checked.
- **Otherwise:** some prime occurs in $N^2-1$ with exponent $2$ or $3$
  (powerful + not 4-full). The manuscript's Corollary 7.3 sharpens this
  to exponent exactly $2$ at an odd prime; that sharpening is exactly
  what is missing from the Lean tree (SharperRoute audit), so in Lean
  only the weaker "exponent 2 or 3" trichotomy is currently available
  from `c4_lt` alone.

Note $2^{37}$ also improves the manuscript weighted bound
$N<2.536\times10^{39}$ in the 4-full subcase, but gives no exclusion by
itself. The even-$N$ subcase (all three powerful) still needs EMW
(manuscript-only). Net: the repo helps the $k=3$ odd-middle 4-full
subcase (finite, feasible search) and nothing else for #137.
