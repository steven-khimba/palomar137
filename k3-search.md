# k = 3 search in the 4-full subcase (via OpenAI Lean `c4_lt`)

Script: [`search_k3.py`](search_k3.py) · output: [`search_k3.log`](search_k3.log)

## Argument searched

Let $(N-1)N(N+1)$ have powerful product, $N\ge2$. Coprimality gives $N$
and $N^2-1$ separately powerful. The primitive sum $1+(N^2-1)=N^2$ has
all terms 4-full **iff** $N^2-1$ is 4-full ($1$ vacuously, $N^2$ by
`Full.pow` since $N$ is powerful). By OpenAI Lean's
`Cyclic.RationalBounds.c4_lt` (see `openai-repo-check.md`), in that
subcase $N^2<2^{74}$, i.e. $N<2^{37}$.

For odd $N$ (even $N$ is the EMW all-powerful case, excluded by the
progression manuscript but not by Lean), powerful product is equivalent
to the two shapes, $A=N-1$:

- $A\equiv0\pmod4$: $A$, $A+1$, $(A+2)/2$ powerful;
- $A\equiv2\pmod4$: $A/2$, $A+1$, $A+2$ powerful.

## Computation (executed, this session)

- Enumerated all powerful numbers $\le2^{37}$ via $n=u^2v^3$, $v$
  squarefree (complete: prime exponent $e\ge2$ writes uniquely as
  $2\alpha$ or $2\alpha+3$): **797,999 values**.
- Cross-check: generated set agrees with direct sieve factorisation
  for all $n\le10^7$ (6,553 values, exact equality).
- Shape hits for odd powerful $N<2^{37}$: **none** in either case.
- Sanity: no all-powerful triples with even middle $N<2^{37}$ either
  (consistent with EMW).

Conclusion: **no $k=3$ powerful product with $N^2-1$ 4-full exists**
(conditional on the written c4_lt application above; the enumeration
itself is a plain computation, not Lean-checked).

## Remainder not excluded

- $N^2-1$ not 4-full: some prime has exponent $2$ or $3$ in $N^2-1$.
  For $N\ge2^{37}$ this is the only remaining $k=3$ territory, bounded
  conditionally by $N<2.536\times10^{39}$ from OpenAI's Theorem I.2(ii)
  (`openai-dec15.md`). The manuscript's Corollary 7.3 would sharpen
  "exponent 2 or 3" to "exponent exactly 2 at an odd prime, in exactly
  one neighbour" — that corollary is not in the Lean tree
  (`erdos939/SharperRoute.md` audit), so even that sharpening currently
  rests on the manuscript's computational proof.
- Even $N$: excluded only by the EMW manuscript theorem (not Lean).

## Lean reduction (done, conditional on RationalBounds)

`K3Reduction137.lean` (build-verified, standard axioms only) proves,
assuming a `RationalBounds` hypothesis (copied `c4_lt` field from
OpenAI's Beal tree at HEAD; discharge via upstream spectral proof
not imported):

`k3_trichotomy`: powerful $(N-1)N(N+1)$, $N\ge2$ ⟹ (some prime has
exponent 2 or 3 in $N^2-1$) ∨ $N<2^{37}$.

Proof: coprime split ($N$, $N^2-1$ separately powerful, via
`Powerful`↔`Full 2` conversion), case on `Full 4 (N^2-1)`; in the
positive case `c4_lt` on $1+(N^2-1)=N^2$ gives $N^2<2^{74}$.

Combined with the search above: a $k=3$ counterexample must have
$N\ge2^{37}$ and an exponent-2-or-3 prime in $N^2-1$.

`k3_remainder_structure` (same file, build-verified) sharpens this:
the prime is odd and lies in exactly one neighbour with the same
exponent 2 or 3 there, **except** possibly $p=2$ with exponent
exactly 3 at odd $N$ (which is exactly the shared-2 shapes case:
neighbours have 2-adic exponents 1 and 2). So the remainder is:
odd prime $p\ne2$, $v_p\in\{2,3\}$ in exactly one neighbour, or
$v_2(N^2-1)=3$ with $N$ odd — in both cases $N\ge2^{37}$.
Next: attack via the powerful-neighbour structure (the neighbour
containing $p$ is powerful up to the shared 2) or a Lean kernel
replay of the $2^{37}$ enumeration (`Beal.Pair.Verify` pattern).

## Extended unconditional search + pair bound for the remainder

`search_k3_ext.py` (numpy): all 6,840,384 powerful numbers $\le10^{13}$
enumerated; **no shape hits for odd powerful $N<10^{13}$** (either
parity shape). This extends the unconditional shapes exclusion from
$N<2^{37}\approx1.37\times10^{11}$ to $N<10^{13}$ (the $2^{37}$ search
above via `c4_lt` is subsumed in range; the extension needs no
`c4_lt` hypothesis beyond generation completeness).

For the remaining range, the shapes give a powerful pair
$(E_0,N)$ ($E_0$ the neighbour divisible by 4) plus $Z$ powerful
(other neighbour $=2Z$). Conditional on OpenAI's weighted corollary
at centre $N$ (shapes give $P(N-1)P(N)P(N+1)=2$), with
$N=r^2s^3$ ($s$ squarefree cube part), $W_*(N)\ge s^{3.09}$ since
$T(N)\ge s$, hence $N^\chi s^{\alpha}<2345$ with
$\alpha=3.09\cdot2A_0/R=0.25170$ ($A_0=0.17172414756\ldots$,
$R(b_*)=4.21637\ldots$). LP with $s^3\le N$ gives

$$N s^3 < 2^{132.16}\qquad\text{(conditional).}$$

Adapting OpenAI's EMW lattice enumeration
(`verification/computations/{verify,step2}` in the progression
preprint) to pairs up to this bound has three blockers: (i) their
code is `__int128` with bound $2^{114}$ hard-coded — $2^{132}$ needs
a multiprecision port; (ii) their completeness bound is on
$n\cdot b^3$ for the *lower* pair element, ours on $N s^3$ for the
*upper* (middle) element — the lattice reduction must be re-derived
for this orientation; (iii) the extra $Z$-powerful filter must be
added. Their step-1 search (bound $2^{114}$, 46 pairs) is the template.
