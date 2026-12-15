# Review of `weighted-dec15.md` (Desknotes #137, explicit polynomial bound)

## Verdict

The main conditional bound is mathematically correct, assuming OpenAI's
"Simple prime factors" corollary from the 14 December progression manuscript.
The degree calculation is right, the overlapping-triples optimisation is
sound, and the primorial estimate is valid. The quantitative prime-supply
formulation also follows as stated.

This does **not** solve Erdős 137. For each fixed length `k` it gives an
explicit polynomial height bound, but it does not bound `k` effectively and
does not exclude the residual blocks. The note itself says this correctly
(`weighted-dec15.md:23`).

There are three small expository gaps to fix (none fatal):

1. The direct bounds `B <= 4, 36, 72` for `k = 3, 4, 5` do not follow from the
   stated exponent bound `floor(k/p)+1` (for `k=4` that gives `72`, not
   `36`). They follow from the sharp bound `ceil(k/p)` on the number of
   multiples of `p` in a length-`k` interval, which should be stated.
2. Monotonicity of `(4k)^(2/(k-2))` for `k >= 6` is asserted without proof.
   It is true: for real `x >= 6`, `d/dx [2 log(4x)/(x-2)] < 0` since
   `log(4x) > 1 - 2/x`.
3. In the length-three section, applying Corollary 7.3 needs the missing
   explicit step: `N` powerful implies `N^2` is 4-full (hence 3-full), so
   `1 + (N^2-1) = N^2` is a primitive sum of 3-full terms *if* `N^2-1` is
   3-full. "1 and `N^2` have no prime of order three" alone does not meet
   the hypothesis. Also "the product is divisible by 8" should read
   `v_2(N^2-1) >= 3` for odd `N`, which is what excludes `2` as the
   exponent-two prime.

## Source check: the weighted corollary

In the pinned manuscript, Corollary "Simple prime factors" states, for
coprime `N > D > 0` at the optimal `b_* = 1+sqrt(5/8)`,

```
N^chi (W_*(N)/N)^(2A0/R) P(N)^(1-2Y/R) < (2345/2) D^(5/3) U,
U = P(N-D) P(N) P(N+D).
```

At this choice `Y/R = 1-sqrt(5/8)`, so with `rho = 2-sqrt(5/2) = 2Y/R`
we have `1-2Y/R = sqrt(5/2)-1 = 1-rho`. Setting `D=1` and moving the
centre factor across gives centre exponent `1-(1-rho) = rho`, as claimed.
Dropping `(W_*(N)/N)^(2A0/R)` is valid because `W_*(j) = j*T(j)^3.09*E_+(j)^1.801 >= j`
(`T, E_+ >= 1`) and `A0 > 0` (`A0 = 0.171724...` in the manuscript).
Primitivity/coprimality at `D=1` is automatic. So

```
N^chi < (2345/2) P(N-1) P(N)^rho P(N+1)
```

is a correct weakening of the corollary. The constant `2345/2 = 1172.5`
matches the desk note.

## Overlapping windows and the bound on `B`

Multiplying over all `k-2` centres is correct: each interior entry occurs
twice as a neighbour (exponent `1+1`) and once as centre (exponent `rho`),
endpoints less; since every `P(.) >= 1`, the product is at most
`B^(2+rho)` with `B = prod P(m+i)`. Taking `(k-2)`-nd roots gives the
displayed inequality at line 17.

The estimate `B <= (4k)^k` under powerfulness is correct:

- a contributing prime has at least two multiples in the block, hence
  `p <= k-1 < k` (two multiples differ by at least `p` and at most `k-1`);
- its exponent in `B` is at most the number of multiples, at most
  `floor(k/p)+1`;
- hence `B <= prod_{p<k} p^(floor(k/p)+1)`, the first factors divide `k!`
  (Legendre), and `prod_{p<k} p <= 4^k` by the primorial bound, while
  `k! <= k^k`.

The primorial induction in line 21 is the standard proof and is correct:
for odd `2r+1`, primes in `(r+1, 2r+1]` divide `C(2r+1, r) <= 2^(2r)`
(two central terms are maximal and equal), times `4^(r+1)` by induction;
even steps add no prime. It needs strong induction, as sketched.

For `k >= 6`, `(4k)^(2/(k-2)) <= sqrt(24) < 5`, giving
`B^(1/(k-2)) <= 20k`. For `k=3,4,5`, the values `4, 36, 72` are the sharp
`ceil(k/p)` bounds:
`2^2=4`; `2^2*3^2=36`; `2^3*3^2=72`. These are `< 20k` after rooting, so
the unified bound `B^(1/(k-2)) <= 20k` holds for all `k >= 3`, and
`2+rho = 4-sqrt(5/2)`. The final inequality follows.

## Numerics (computed)

```
sqrt(5/2) = 1.5811388300841897
chi       = 0.0855278365824770
L = 4-sqrt(5/2) = 2.4188611699158103
degree L/chi = 28.28156617270719      (note claims 28.281566...)
chi/L = 0.03535872072618944
chi/L - 1/60 = 0.01869205405952277     (note claims > 0.018 eventually)
old disjoint-triples degree 10/chi = 116.920997883...
```

The new bound beats the disjoint formula `(2345 k^10)^(1/chi)` from
`openai-dec15.md` already at `k=3` and increasingly thereafter, so
"improves for large k" is safe; but the sharper direct `k=3` bound
`N < 2345^(1/chi) < 2.536e39` there is much better than the unified
`k=3` bound (~`10^86`). The note's "take the smaller available bound"
is the right instruction.

## Length three extra condition

With the missing step inserted (see Verdict item 3), the argument is
correct: powerful product of `N-1, N, N+1` plus coprimality of `N` with
`N^2-1` makes both separately powerful; if `N^2-1` were 3-full, then
`1, N^2-1, -N^2` would be a primitive sum of 3-full integers in which
only the middle term could have a prime of order exactly three,
contradicting the Beal-manuscript corollary (at least two terms must).
Hence `N^2-1` has a prime of exponent exactly two; it is odd (for odd
`N`, `v_2(N^2-1) >= 3`; for even `N`, `N^2-1` is odd), and an odd prime
dividing `N^2-1` to order two does so in exactly one neighbour. Edge
case `N >= 2` (so `N^2-1 > 1` and nonzero) should be stated.

Trust boundary: this corollary's upstream proof is computer-assisted
(enumeration tables in the Beal manuscript), so the deduction inherits
that computational input, in addition to the progression manuscript.

## Quantitative version

For arbitrary blocks the bound `B <= (4k)^k (m+k)^s` is correct:
primes `p >= k` contribute to `B` only when the unique multiple in the
block has valuation exactly one, i.e. exactly when `p` is one of the
`s` counted primes, and then to the first power with `p <= m+k`; the
small-prime bound is unchanged. Taking logarithms in the overlapping
inequality gives exactly the displayed lower bound for `s` at line 33.

The asymptotic `s/k >= chi/L - 1/60 - o(1) > 0.018` under `m >= k^60`
is correct and uniform in `m`: `log(m+k)/log m -> 1` uniformly since
`k <= m^(1/60)`, and `log(4k)/log(m+k) <= 1/60 + o(1)`. Caveat worth
adding: the margin above `0.018` is only `0.00069`, and the `o(1)`
deficit decays like `1/log k`; evaluating the displayed formula at
the worst case `m = k^60`, the bound exceeds `0.018` only around
`log k ~ 110` (`k ~ 10^47`). So `0.018` is an asymptotic statement,
not a usable rate at moderate `k`; the formula at line 33 should be
quoted instead.

Minor wording: the earlier Lean theorem gives, for each fixed count,
eventually at least that many primes of exponent one in the block
product (uniformly in `m`), but its statement does not require those
primes to be `>= k` (the block length). "Arbitrarily many such simple
factors" is therefore slightly loose if "such" means the `s` primes
of the quantitative section.

## Formalisation boundary

No Lean proof of the weighted bound is claimed and none exists in the
package (the calculation is only in `weighted-dec15.md`). This is
stated honestly at lines 3, 7 and the end of line 36. The unconditional
Lean results in `Result137.lean` concern the multiple-prime variant
and finiteness of powerful blocks; `Result137.log` reports only
`propext`, `Classical.choice`, `Quot.sound`. The desk note does not
depend on them, and they do not depend on it.

## Status of Erdős 137

Not solved by this note. It reduces each fixed length to an explicit
finite check (`m = O(k^28.29)`), and the quantitative section gives a
linear supply of exponent-one primes for `m >= k^60`, but:

- there is still no effective bound on the length `k` from the
  weighted argument;
- the (separate) Lean finiteness proof bounds `k` only non-effectively
  (abc finite obstruction + PNT asymptotics), with no extractable
  numerical cutoff;
- short lengths, including `k=3` beyond the structural condition
  above, are not excluded.

Sanity check by brute force (not part of the desk proof): no powerful
block with `k = 3, 4, 5` and `m <= 200000` (sieve factorisation scan).

## Recommended edits

1. Line 19/23: state the `ceil(k/p)` multiples bound before the direct
   values `4, 36, 72` (or just use `72` for `k=4` from `floor+1`; the
   unified `20k` bound is unaffected either way).
2. Line 23: one-line justification of monotonicity (derivative sign).
3. Line 11: note `2A0/R > 0` alongside `W*(N) >= N`.
4. Line 27: insert "`N` powerful, so `N^2` is 4-full" before applying
   the corollary; replace "the product is divisible by 8" with
   "`v_2(N^2-1) >= 3`"; add `N >= 2`.
5. Line 35-36: flag that `> 0.018` is purely asymptotic (effective
   threshold enormous) and that the Lean statement gives exponent-one
   primes without the `>= k` restriction.
