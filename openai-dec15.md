# Erdős 137 from OpenAI's simple-prime-factor bound

## Outcome

Theorem 1.2(ii) of OpenAI's 14 December powerful-progressions paper gives a
far stronger effective reduction than the effective-abc cutoff used in the
earlier local work.  Put

\[
 \chi=\frac53-\sqrt{\frac52}=0.08552783658\ldots .
\]

If the product of the `k` integers in `(m,m+k]` is powerful and `k≥3`, then

\[
             m+2 < (2345\,k^{10})^{1/\chi}.             \tag{1}
\]

This is an explicit polynomial bound in `k`, with exponent
`10/χ = 116.9209978…`.  For each prescribed length, Erdős 137 is therefore
an entirely explicit finite computation.  The theorem still does not bound
`k`, so the original all-length question remains open.

For `k=3` there is a sharper direct bound.  If three consecutive positive
integers have powerful product and `N` is the middle one, then

\[
                 N < 2345^{1/\chi}<2.536\times10^{39}.  \tag{2}
\]

These deductions assume OpenAI's Theorem 1.2(ii).  That theorem has a long
manuscript proof and computational ingredients, and is not included in the
family's Lean formalisation.  No independent verification of it is claimed
here.

## The input theorem

For an integer `u`, write

\[
 P(u)=\prod_{p\parallel u}p,
\]

the product of primes occurring with valuation exactly one.  Theorem 1.2(ii)
states that, for every integer `N≥2`,

\[
 P(N^3-N)=P(N)P(N^2-1)>\frac{N^\chi}{2345}.             \tag{3}
\]

The paper states that this estimate is independent of its effective-abc
result.

## Multiplying disjoint triples

Write the block as

\[
 m+1,m+2,\ldots,m+k
\]

and take the `r=⌊k/3⌋` disjoint triples with centres

\[
 N_j=m+3j+2\qquad(0\le j<r).
\]

Let `P_j=P(N_j^3-N_j)`.  If a prime `p` occurs in `P_j`, it occurs exactly
once in that triple.  Since the whole block product is powerful, `p` must
divide another member of the block.  Two distinct multiples of `p` in a
length-`k` interval differ by less than `k`, so `p<k`.

Moreover, `p` can occur in at most `⌈k/p⌉` of the products `P_j`: every
occurrence uses a distinct multiple of `p` in one of the disjoint triples.
Consequently

\[
 \prod_{j<r}P_j
   \le B_k:=\prod_{p<k}p^{\lceil k/p\rceil}.             \tag{4}
\]

This is the key gain over applying (3) to one triple at a time.

An elementary estimate makes (4) explicit.  Since

\[
 \lceil k/p\rceil\le\lfloor k/p\rfloor+1,
\]

the first copy of `p^{⌊k/p⌋}` divides `k!`, while the extra product of the
primes below `k` also divides `k!`.  Hence

\[
                    B_k\le(k!)^2\le k^{2k}.             \tag{5}
\]

Multiplying (3) over the disjoint triples and using `N_j≥m+2` now gives

\[
 (m+2)^{\chi r}<2345^r B_k.
\]

For `k≥3`, `r=⌊k/3⌋≥1` and `k/r≤5`.  Taking `r`-th roots and applying (5)
gives

\[
 (m+2)^\chi<2345\,k^{2k/r}\le2345\,k^{10},
\]

which proves (1).

## The direct three-term bound

When `k=3`, the block product is `N^3-N`.  Its powerfulness says exactly
that `P(N^3-N)=1`.  Equation (3) therefore gives `N^χ<2345`, proving (2).
This does not require the separate theorem excluding three consecutive
powerful integers: a powerful product is a weaker condition than having all
three factors powerful.

There is a compatible structural reduction from the latter theorem.  If
`A(A+1)(A+2)` is powerful and `A` is odd, every odd prime belongs to only one
factor and `2` belongs only to the middle factor, so all three factors are
powerful.  The Erdős–Mollin–Walsh result excludes this.  Thus a
length-three counterexample must start at even `A`, in one of the shapes

* `A≡0 (mod 4)`, with `A`, `A+1`, and `(A+2)/2` powerful;
* `A≡2 (mod 4)`, with `A/2`, `A+1`, and `A+2` powerful.

OpenAI's signed Catalan classification removes the subcase in which the
adjacent powerful pair is made of perfect powers.  Two positive perfect
powers at distance one, with exponents at least two, are either both squares
(impossible except `0,1`) or the ordered pair `8,9`, corresponding to
`9−8=1`.  In the first shape `A=8` would leave `(A+2)/2=5`, which is not
powerful; in the second shape the lower member of the adjacent pair is odd,
so it cannot be `8`.  General powerful numbers need not be perfect powers,
which is why this does not finish `k=3`.

## Formal and verification boundary

[EffectiveFixed137.lean](EffectiveFixed137.lean) kernel-checks a related
combinatorial reduction from an explicit three-term defect estimate to the
finite bound

\[
 m<\max(C,(\prod_{p\le k}p)^8).
\]

That file reuses the previously checked unique-multiple argument and reports
only the standard `propext`, `Classical.choice`, and `Quot.sound` axioms.  It
does not formalise (3) or the stronger multiplication argument above.  A
Lean formalisation of (3) would first be needed for an end-to-end formal
version of (1).
