# Erdős 137 · Primes occurring exactly once in long products

Steven Kearney, with OpenAI Codex

The [problem page](https://www.erdosproblems.com/137) records two questions. The result here concerns the further conjecture attributed to Erdős (1982). For each fixed k, every sufficiently long block of consecutive positive integers has at least k distinct primes dividing its product exactly once. The threshold is uniform in the starting point.

[Solution.lean](Solution.lean) proves the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/137.lean#L60) for the interval (m, m+n] and the inclusive version [m, m+n] for every m ≥ 1. [Challenge.lean](Challenge.lean) gives the independent statements audited by Palomar, and [comparator.json](comparator.json) names all three compared results.

The original question asks whether **any** block of length at least three has a powerful product. [Finite137](Finite137.lean) proves that the set of possible pairs (length, starting offset) is finite. The inclusive result with k = 1 bounds the length. For bounded lengths, an exponent-one prime in any individual term must be at most the length if the whole product is powerful. The three-term estimate therefore bounds the starting offset.

The proof gives no explicit numerical cutoff and does not settle that existence question.

## Argument

Let rad(x) be the product of distinct prime divisors and d(x) the product of the primes occurring exactly once in x.

1. [Cut137](Cut137.lean) applies [OpenAI’s finite obstruction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/FiniteObstruction.lean) with defect 1/8. If the exceptional heights were unbounded, one could choose a forbidden finite list separated at the required scale. Hence (b+1)⁷ < rad(b(b+1))⁸ for all sufficiently large b.
2. [Window137](Window137.lean) substitutes b = (t+1)(t+3), so b+1 = (t+2)². This gives t⁷ < rad((t+1)(t+2)(t+3))⁴. Since rad(x)² ≤ x d(x), at least one of the three integers has d(x)⁸ > t for t sufficiently large.
3. [Block137](Block137.lean) uses disjoint windows and bounds the contribution from primes ≤ n. When m exceeds a suitable fixed power of n, this forces k distinct primes greater than n, each occurring exactly once in the block product.
4. [Height137](Height137.lean) handles m bounded by that power of n using the existing Left to Solve polynomial-height proof. This includes a quantitative prime number theorem in [Pnt137](Pnt137.lean). [Inclusive137](Inclusive137.lean) adjusts the endpoints and handles the initial factor 1.

See [sources and modifications](NOTICE137.md) for the individual contributions. This independent formalisation makes no claim of priority or official acceptance.

## Reproduce

Run `lake build Challenge Solution` with the pinned Lean toolchain and Mathlib revision. The Palomar mechanical workflow performs the authoritative clean rebuild, Comparator check, independent kernel checks and axiom audit for the submitted snapshot. The original standalone Lean 4.34.1 build and comparison logs remain in the [v1.0.0 release](https://github.com/steven-khimba/open-math-agents/releases/tag/erdos137-v1.0.0).

For the independent statement comparison, use [Formal Conjectures at the Left to Solve pin](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1. From that checkout run

```sh
lake build 'FormalConjectures.ErdosProblems.«137»'
lake env lean /absolute/path/to/Compare137.lean
```

The comparison proves definitional equality by reflexivity. It uses only the type of the reference theorem. The standalone proof never imports Formal Conjectures.
